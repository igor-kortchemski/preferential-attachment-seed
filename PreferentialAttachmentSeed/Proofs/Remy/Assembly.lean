/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Remy.Limit
public import PreferentialAttachmentSeed.Proofs.Remy.Tail
public import PreferentialAttachmentSeed.Proofs.Remy.Fibres
public import PreferentialAttachmentSeed.Proofs.Remy.MarkedGH
public import PreferentialAttachmentSeed.Proofs.Remy.MatrixLaw
public import PreferentialAttachmentSeed.Proofs.Remy.Nets
public import BGW.Looptrees.BrownianLooptreeAuxMeasurable
public import BGW.Probability.SkorokhodRepresentationLift

/-!
# Joint convergence of the marked Rémy trees

The coupling retains the full trajectory and the Brownian excursion with its sampling times.
-/

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.ContinuumTrees.FiniteTree BGW.ContinuumTrees.LeafMeasure BGW.RandomGrowth
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BGW.RandomGrowth
attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.remyStateMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSingletonClass
  BGW.RandomGrowth.remyStateFinite

namespace PreferentialAttachmentSeed.Remy

open BGW.MetricMeasure

private theorem exists_sample_net {Y : Type} [MetricSpace Y] [CompactSpace Y]
    (y : ℕ → Y) (hy : DenseRange y) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, ∀ z, ∃ i ≤ K, dist z (y i) ≤ r := by
  have hcover : (Set.univ : Set Y) ⊆ ⋃ i, Metric.ball (y i) r := by
    intro z _
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp (hy z) r hr
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun i => Metric.ball (y i) r) (fun _ => Metric.isOpen_ball) hcover
  refine ⟨s.sup id, fun z => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ z))
  obtain ⟨his, hzi⟩ := Set.mem_iUnion.mp hi
  exact ⟨i, Finset.le_sup (f := id) his, le_of_lt (Metric.mem_ball.mp hzi)⟩

private theorem scaled_remy_dist (n : ℕ) (T : Marchal.LTree (n + 1)) (v w : Fin T.m) :
    letI := T.tree.connected.metricSpace
    dist (ScaledMetric.toScaled (remyScale n) v) (ScaledMetric.toScaled (remyScale n) w) =
      (T.G.dist v w : ℝ) / Real.sqrt (n + 1) := by
  rw [ScaledMetric.dist_toScaled]
  change (1 / Real.sqrt (n + 1)) * (T.G.dist v w : ℝ) = _
  rw [one_div, div_eq_mul_inv, mul_comm]

private theorem tendsto_marked_of_matrix {Y : Type} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (ω : (n : ℕ) → Marchal.State (n + 1)) (y : ℕ → Y) (hy : DenseRange y)
    (hω : ∀ n, (ω n).IsBinary) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, ∀ i j, i ≤ n + 1 → j ≤ n + 1 →
      scaledDist ω n i j ≤ 4 * dist (y i) (y j) + δ n)
    (hlim : ∀ i j, Tendsto (fun n => scaledDist ω n i j) atTop (𝓝 (dist (y i) (y j))))
    (k : ℕ) :
    Tendsto (fun n =>
      letI := (remyRep (ω n)).tree.connected.metricSpace
      markedGHDist k
        (fun i => ScaledMetric.toScaled (remyScale n) (remyLabels (remyRep (ω n)) i)) y)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := ε / 3
  have hr : 0 < r := div_pos hε (by norm_num)
  obtain ⟨L, hL⟩ := exists_sample_net y hy hr
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (exists_uniform_net y δ hδ ω hω exists_label_near hbound r hr)
  let K := max (max L M) k
  have hLK : L ≤ K := (le_max_left L M).trans (le_max_left _ _)
  have hMK : M ≤ K := (le_max_right L M).trans (le_max_left _ _)
  have hdist : ∀ᶠ n in atTop, ∀ i j : Fin (K + 1),
      dist (scaledDist ω n i j) (dist (y i) (y j)) < 2 * r := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    exact Metric.tendsto_nhds.mp (hlim i j) _ (mul_pos (by norm_num) hr)
  filter_upwards [eventually_ge_atTop K, hdist] with n hn hdist
  let T := remyRep (ω n)
  let := T.tree.connected.metricSpace
  let := T.tree.connected.nonempty
  let x := fun i => ScaledMetric.toScaled (remyScale n) (remyLabels T i)
  have hx (z : ScaledMetric (remyScale n) (Fin T.m)) : ∃ i ≤ K, dist z (x i) ≤ r := by
    let v := ScaledMetric.ofScaled (remyScale n) z
    obtain ⟨i, hi, hvi⟩ := hM K hMK n (hn.trans (Nat.le_succ n)) v
    refine ⟨i, hi, ?_⟩
    change dist (ScaledMetric.toScaled (remyScale n) v) (x i) ≤ r
    rw [scaled_remy_dist]
    exact hvi
  have hmatrix (i j : ℕ) : dist (x i) (x j) = scaledDist ω n i j :=
    scaled_remy_dist n T _ _
  have hgh := markedGHDist_le_of_nets x y k K (le_max_right _ _) hr hx
    (fun z => let ⟨i, hi, hzi⟩ := hL z; ⟨i, hi.trans hLK, hzi⟩)
    (by
      intro i hi j hj
      rw [hmatrix, ← Real.dist_eq]
      exact (hdist ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩).le)
  change dist (markedGHDist k x y) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (markedGHDist_nonneg k x y)]
  exact hgh.trans_lt (by dsimp [r]; linarith)

private theorem ae_dense_brownian_times :
    ∀ᵐ z ∂brownianSampleLaw, DenseRange z.2 := by
  unfold brownianSampleLaw
  exact (Measure.ae_prod_iff_ae_ae
    (measurable_snd BrownianLooptreeGluing.measurableSet_denseCodingTimes)).2
    (Eventually.of_forall fun _ =>
      BrownianLooptreeGluing.ae_denseCodingTimes _ ae_denseRange_iidMassSamples)

/-- The Rémy trajectory and the sampled Brownian tree admit a coupling with almost sure
convergence in marked Gromov–Hausdorff distance for every fixed number of marks. -/
theorem exists_remyPointed :
    ∃ ν : Measure (((n : ℕ) → Marchal.State (n + 1)) × (C(unitInterval, ℝ) × (ℕ → unitInterval))),
      IsProbabilityMeasure ν ∧ ν.map Prod.fst = remyProcessLaw ∧
      ν.map Prod.snd = brownianSampleLaw ∧
      ∀ k : ℕ, ∀ᵐ ω ∂ν, Tendsto (fun n =>
        letI := (remyRep (ω.1 n)).tree.connected.metricSpace
        markedGHDist k
          (fun i => BGW.MetricMeasure.ScaledMetric.toScaled (remyScale n)
            (remyLabels (remyRep (ω.1 n)) i))
          (fun i => BGW.MetricMeasure.ScaledMetric.toScaled brownianCRTScale
            (Coding.projection ω.2.1 (ω.2.2 i)))) atTop (𝓝 0) := by
  obtain ⟨D, hD, hlim⟩ := exists_limitMatrix
  obtain ⟨δ, hδ, hbound⟩ := exists_uniform_bound
  have hprob : IsProbabilityMeasure brownianSampleLaw := by
    unfold brownianSampleLaw
    infer_instance
  obtain ⟨ν, hfst, hsnd, heq⟩ := BGW.Probability.exists_lift_of_map_eq
    ⟨remyProcessLaw, inferInstance⟩ ⟨brownianSampleLaw, hprob⟩ hD measurable_sampleMatrix
    (map_limitMatrix D hD hlim)
  change ν.val.map Prod.fst = remyProcessLaw at hfst
  change ν.val.map Prod.snd = brownianSampleLaw at hsnd
  refine ⟨ν, inferInstance, hfst, hsnd, fun k => ?_⟩
  have hlim' := ae_of_ae_map measurable_fst.aemeasurable
    (hfst.symm ▸ (show ∀ᵐ w ∂remyProcessLaw, ∀ i j, _ from hlim))
  have hbound' := ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hbound D hD hlim)
  have hbin' := ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ ae_isBinary)
  have htimes := ae_of_ae_map measurable_snd.aemeasurable (hsnd.symm ▸ ae_dense_brownian_times)
  filter_upwards [hlim', hbound', hbin', htimes, heq] with ω hl hb hbin ht he
  let y (i : ℕ) := ScaledMetric.toScaled brownianCRTScale (Coding.projection ω.2.1 (ω.2.2 i))
  have hy : DenseRange y :=
    (ScaledMetric.equiv brownianCRTScale (Coding.Space ω.2.1)).surjective.denseRange.comp
      ((Coding.projection_surjective ω.2.1).denseRange.comp ht
        (Coding.continuous_projection ω.2.1))
      (ScaledMetric.continuous_toScaled _)
  have hd (i j : ℕ) : dist (y i) (y j) = D ω.1 i j := by
    rw [← he]
    exact congrArg ((brownianCRTScale : ℝ) * ·) (Coding.dist_projection _ _ _)
  refine tendsto_marked_of_matrix ω.1 y hy hbin δ hδ ?_ (fun i j => ?_) k
  · filter_upwards [hb] with n hn i j hi hj
    rw [hd]
    exact hn i j hi hj
  · rw [hd]
    exact (hl i j).2

end PreferentialAttachmentSeed.Remy
