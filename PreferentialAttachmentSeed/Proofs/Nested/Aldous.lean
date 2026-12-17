/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Nested.Defs
public import PreferentialAttachmentSeed.Proofs.Nested.FirstHit
public import PreferentialAttachmentSeed.Proofs.Nested.Recursion
public import PreferentialAttachmentSeed.Proofs.Splitting.MatrixLaw
public import PreferentialAttachmentSeed.Proofs.Splitting.Trajectory
public import BGW.Probability.SkorokhodRepresentationLift
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The nested subtrees of the Brownian tree: masses and coupling

The logarithmic subtree masses follow a random walk, and each rescaled subtree admits the marked
Brownian tree coupling, which proves Proposition 16.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

namespace PreferentialAttachmentSeed

open Splitting

noncomputable section

private abbrev Matrix := ℕ → ℕ → ℝ
private abbrev vol : Measure unitInterval := volume
private abbrev timesLaw := Measure.infinitePi fun _ : ℕ => vol
private abbrev excursionLaw : Measure C(unitInterval, ℝ) := VervaatBridge.law
private abbrev q : Measure Matrix := brownianSampleLaw.map distMatrix
private abbrev weightLaw : Measure ℝ := (gammaLaw (Fin 3)).map (fun g => gammaWeight g 1)
private abbrev stepLaw := expMeasure (1 / 2)

private local instance aldousBrownianProbability : IsProbabilityMeasure brownianSampleLaw := by
  unfold brownianSampleLaw
  infer_instance

private local instance aldousPointedProbability : IsProbabilityMeasure pointedSampleLaw := by
  unfold pointedSampleLaw
  infer_instance

private local instance aldousWeightProbability : IsProbabilityMeasure weightLaw := by
  let gammaProbability := isProbabilityMeasure_gammaLaw (Fin 3)
  exact (Measure.isProbabilityMeasure_map_iff (measurable_gammaWeight 1).aemeasurable).2 inferInstance

private local instance aldousStepProbability : IsProbabilityMeasure stepLaw :=
  isProbabilityMeasure_expMeasure (by norm_num)

private def nextMatrix : ℕ → PointedTreeSample → Matrix
  | 0 => distMatrix ∘ PointedTreeSample.reindex
  | n + 1 => fun y => branchMatrix (nextMatrix n y) 1

private def proportion (n : ℕ) (y : PointedTreeSample) : ℝ :=
  branchWeight (nextMatrix n y) 1

private theorem measurable_nextMatrix (n : ℕ) : Measurable (nextMatrix n) := by
  induction n with
  | zero => exact measurable_distMatrix.comp measurable_reindex
  | succ n ih => exact (measurable_branchMatrix 1).comp ih

private theorem measurable_proportion (n : ℕ) : Measurable (proportion n) :=
  (measurable_branchWeight 1).comp (measurable_nextMatrix n)

private theorem ae_nextMatrix : ∀ᵐ y ∂pointedSampleLaw, ∀ n,
    nextMatrix n y = y.subtreeMatrix (n + 1) := by
  filter_upwards [ae_subtree_recursion] with y hy
  intro n
  induction n with
  | zero => exact hy.2.1.symm
  | succ n ih =>
    change branchMatrix (nextMatrix n y) 1 = _
    rw [ih, (hy.2.2 (n + 1) (by omega)).2]

private theorem map_firstBranch :
    q.map (fun d => (branchWeight d 1, branchMatrix d 1)) = weightLaw.prod q := by
  let split : Matrix → (Fin 3 → ℝ) × (Fin 3 → Matrix) :=
    fun d => (fun c => branchWeight d c, fun c => branchMatrix d c)
  have hs : Measurable split :=
    (Measurable.of_eval (fun c : Fin 3 => measurable_branchWeight c)).prodMk
      (Measurable.of_eval (fun c : Fin 3 => measurable_branchMatrix c))
  let pick : ((Fin 3 → ℝ) × (Fin 3 → Matrix)) → ℝ × Matrix :=
    Prod.map (Function.eval 1) (Function.eval 1)
  have hp : Measurable pick := (measurable_pi_apply 1).prodMap (measurable_pi_apply 1)
  change q.map (pick ∘ split) = _
  rw [← Measure.map_map hp hs, show q.map split = _ from map_branch]
  rw [show pick = Prod.map (Function.eval 1) (Function.eval 1) from rfl,
    ← Measure.map_prod_map _ _ (measurable_pi_apply 1) (measurable_pi_apply 1),
    (measurePreserving_eval (μ := fun _ : Fin 3 => q) 1).map_eq,
    Measure.map_map (measurable_pi_apply 1) (Measurable.of_eval measurable_gammaWeight)]
  rfl

private theorem map_split_prefix {A : Type*} [MeasurableSpace A]
    {f : PointedTreeSample → A} (hf : Measurable f) {ν : Measure A} [SFinite ν] (n : ℕ)
    (h : pointedSampleLaw.map (fun y => (f y, nextMatrix n y)) = ν.prod q) :
    pointedSampleLaw.map (fun y => ((f y, proportion n y), nextMatrix (n + 1) y)) =
      (ν.prod weightLaw).prod q := by
  let split : Matrix → ℝ × Matrix := fun d => (branchWeight d 1, branchMatrix d 1)
  have hs : Measurable split := (measurable_branchWeight 1).prodMk (measurable_branchMatrix 1)
  let e : (A × ℝ × Matrix) ≃ᵐ (A × ℝ) × Matrix := MeasurableEquiv.prodAssoc.symm
  calc
    _ = ((pointedSampleLaw.map (fun y => (f y, nextMatrix n y))).map
          (Prod.map id split)).map e := by
      rw [Measure.map_map (measurable_id.prodMap hs) (hf.prodMk (measurable_nextMatrix n)),
        Measure.map_map e.measurable ((measurable_id.prodMap hs).comp
          (hf.prodMk (measurable_nextMatrix n)))]
      rfl
    _ = _ := by
      rw [h, ← Measure.map_prod_map _ _ measurable_id hs, Measure.map_id, map_firstBranch]
      apply e.symm.map_measurableEquiv_injective
      rw [e.map_symm_map]
      exact (Measure.prodAssoc_prod (μ := ν) (ν := weightLaw) (τ := q)).symm

private theorem snoc_preserving (n : ℕ) :
    MeasurePreserving (fun w : (Fin n → ℝ) × ℝ => Fin.snoc w.1 w.2)
      ((Measure.pi fun _ : Fin n => weightLaw).prod weightLaw)
      (Measure.pi fun _ : Fin (n + 1) => weightLaw) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => weightLaw)
    (Fin.last n)).symm
  have he := h.comp (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin n => weightLaw)
    (ν := weightLaw))
  convert he using 1
  funext w
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_last]
  rfl

private theorem map_prefix (n : ℕ) :
    pointedSampleLaw.map (fun y => ((fun j : Fin n => proportion j y), nextMatrix n y)) =
      (Measure.pi fun _ : Fin n => weightLaw).prod q := by
  induction n with
  | zero =>
    let x : Fin 0 → ℝ := fun j => j.elim0
    have he : (fun y : PointedTreeSample => ((fun j : Fin 0 => proportion j y), nextMatrix 0 y)) =
        Prod.mk x ∘ distMatrix ∘ PointedTreeSample.reindex := by
      funext y
      exact Prod.ext (Subsingleton.elim _ _) rfl
    have hx : Measurable (Prod.mk x : Matrix → (Fin 0 → ℝ) × Matrix) :=
      measurable_const.prodMk measurable_id
    rw [he, ← Measure.map_map hx
      (measurable_distMatrix.comp measurable_reindex), ← Measure.map_map measurable_distMatrix
      measurable_reindex, map_reindex, ← Measure.dirac_prod, Measure.pi_of_empty _ x]
  | succ n ih =>
    have hf : Measurable (fun y => fun j : Fin n => proportion j y) :=
      Measurable.of_eval fun j => measurable_proportion j
    let snoc : (Fin n → ℝ) × ℝ → Fin (n + 1) → ℝ := fun w => Fin.snoc w.1 w.2
    have hs : Measurable snoc := (snoc_preserving n).measurable
    have he : (fun y : PointedTreeSample => ((fun j : Fin (n + 1) => proportion j y),
        nextMatrix (n + 1) y)) =
        Prod.map snoc id ∘
          (fun y => (((fun j : Fin n => proportion j y), proportion n y), nextMatrix (n + 1) y)) := by
      funext y
      refine Prod.ext ?_ rfl
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [snoc]
      · simp [snoc]
    rw [he, ← Measure.map_map (hs.prodMap measurable_id)
      ((hf.prodMk (measurable_proportion n)).prodMk (measurable_nextMatrix (n + 1))),
      map_split_prefix hf n ih, ← Measure.map_prod_map _ _ hs measurable_id,
      (snoc_preserving n).map_eq, Measure.map_id]

private theorem map_prefix_weights (n : ℕ) :
    pointedSampleLaw.map (fun y (j : Fin n) => proportion j y) =
      Measure.pi fun _ : Fin n => weightLaw := by
  have hm := Measurable.of_eval (fun j : Fin n => measurable_proportion j)
  rw [← show Prod.fst ∘ (fun y => ((fun j : Fin n => proportion j y), nextMatrix n y)) =
      (fun y (j : Fin n) => proportion j y) from rfl,
    ← Measure.map_map measurable_fst (hm.prodMk (measurable_nextMatrix n)), map_prefix,
    Measure.map_fst_prod, measure_univ, one_smul]

private theorem ae_mass_product : ∀ᵐ y ∂pointedSampleLaw, ∀ n,
    (∏ j : Fin n, proportion j y) = y.subtreeMass (n + 1) := by
  filter_upwards [ae_subtree_recursion, ae_nextMatrix, ae_nestedGeometry] with y hy hD hg
  intro n
  induction n with
  | zero => simpa using hy.1.symm
  | succ n ih =>
    have hp := hg.mass_pos (n + 1) (by omega)
    rw [Fin.prod_univ_castSucc]
    change (∏ j : Fin n, proportion j y) * branchWeight (nextMatrix n y) 1 = _
    rw [ih, hD, (hy.2.2 (n + 1) (by omega)).1, mul_div_cancel₀ _ hp.ne']

private def logStep (y : PointedTreeSample) (n : ℕ) : ℝ := -Real.log (proportion n y)

private theorem measurable_logStep : Measurable logStep :=
  Measurable.of_eval fun n => (Real.measurable_log.comp (measurable_proportion n)).neg

private theorem map_logStep_prefix (n : ℕ) :
    pointedSampleLaw.map (fun y (j : Fin n) => logStep y j) =
      Measure.pi fun _ : Fin n => stepLaw := by
  have hlog : Measurable (fun x : ℝ => -Real.log x) := Real.measurable_log.neg
  have hm : Measurable (fun w : Fin n → ℝ => fun j => -Real.log (w j)) :=
    Measurable.of_eval fun j => hlog.comp (measurable_pi_apply j)
  change pointedSampleLaw.map ((fun w : Fin n → ℝ => fun j => -Real.log (w j)) ∘
    (fun y (j : Fin n) => proportion j y)) = _
  rw [← Measure.map_map hm (Measurable.of_eval fun j => measurable_proportion j),
    map_prefix_weights, Measure.pi_map_pi (fun _ => hlog.aemeasurable)]
  congr 1
  funext j
  rw [Measure.map_map hlog (measurable_gammaWeight 1)]
  exact map_neg_log_gammaWeight 1

private theorem map_logStep :
    pointedSampleLaw.map logStep = Measure.infinitePi (fun _ : ℕ => stepLaw) := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ j ∈ s, j < n :=
    ⟨s.sup id + 1, fun j hj => Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
  let box : Fin n → Set ℝ := fun j => if (j : ℕ) ∈ s then t j else univ
  have hb (j : Fin n) : MeasurableSet (box j) := by
    unfold box
    split_ifs
    · exact ht _
    · exact MeasurableSet.univ
  have he : logStep ⁻¹' Set.pi (↑s : Set ℕ) t =
      (fun y (j : Fin n) => logStep y j) ⁻¹' Set.pi univ box := by
    ext y
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_univ, forall_const]
    constructor
    · intro hy j
      by_cases hj : (j : ℕ) ∈ s
      · simpa only [box, ite_eq_left hj] using hy j hj
      · simp [box, hj]
    · intro hy j hj
      simpa only [box, ite_eq_left hj] using hy ⟨j, hn j hj⟩
  have hm : Measurable (fun y (j : Fin n) => logStep y j) :=
    Measurable.of_eval fun j => (measurable_pi_apply (j : ℕ)).comp measurable_logStep
  rw [Measure.map_apply measurable_logStep (.pi (Finset.countable_toSet s) (fun j _ => ht j)),
    he, ← Measure.map_apply hm (.univ_pi hb),
    map_logStep_prefix, Measure.pi_pi]
  rw [Fin.prod_univ_eq_prod_range (fun j => stepLaw (if j ∈ s then t j else univ))]
  exact (Finset.prod_subset (fun j hj => Finset.mem_range.mpr (hn j hj))
    (fun j _ hj => by simp [hj])).symm.trans (Finset.prod_congr rfl fun j hj => by simp [hj])

/-- The logarithmic subtree masses have the random walk law in Proposition 16. -/
theorem logMassWalk : LogMassWalk := by
  constructor
  · filter_upwards [ae_subtree_recursion] with y hy
    simp [hy.1]
  · suffices h : (fun y (n : ℕ) => -Real.log (y.subtreeMass (n + 2)) -
        -Real.log (y.subtreeMass (n + 1))) =ᵐ[pointedSampleLaw] logStep by
      exact (Measure.map_congr h).trans map_logStep
    filter_upwards [ae_subtree_recursion, ae_nextMatrix, ae_nestedGeometry] with y hy hD hg
    funext n
    unfold logStep proportion
    rw [hD, (hy.2.2 (n + 1) (by omega)).1, Real.log_div
      (hg.mass_pos (n + 2) (by omega)).ne' (hg.mass_pos (n + 1) (by omega)).ne']
    ring

private def massProduct (n : ℕ) (y : PointedTreeSample) : ℝ :=
  ∏ j : Fin n, proportion j y

private theorem measurable_massProduct (n : ℕ) : Measurable (massProduct n) :=
  Finset.measurable_prod _ fun j _ => measurable_proportion j

private theorem map_mass_matrix (n : ℕ) :
    pointedSampleLaw.map (fun y => (massProduct n y, nextMatrix n y)) =
      (pointedSampleLaw.map fun y => y.subtreeMass (n + 1)).prod q := by
  let multiply : (Fin n → ℝ) → ℝ := fun a => ∏ j, a j
  have hm : Measurable multiply := Finset.measurable_prod _ fun j _ => measurable_pi_apply j
  have hp : Measurable (fun y => fun j : Fin n => proportion j y) :=
    Measurable.of_eval fun j => measurable_proportion j
  have hmass : pointedSampleLaw.map (massProduct n) =
      pointedSampleLaw.map (fun y => y.subtreeMass (n + 1)) :=
    Measure.map_congr (ae_mass_product.mono fun y hy => hy n)
  calc
    _ = ((pointedSampleLaw.map (fun y => ((fun j : Fin n => proportion j y), nextMatrix n y))).map
        (Prod.map multiply id)) := (Measure.map_map (hm.prodMap measurable_id)
          (hp.prodMk (measurable_nextMatrix n))).symm
    _ = _ := by
      rw [map_prefix, ← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id,
        ← map_prefix_weights, Measure.map_map hm hp, ← hmass]
      rfl

private theorem ae_codingSample : ∀ᵐ z ∂brownianSampleLaw,
    DenseRange (fun j => Coding.projection z.1 (z.2 j)) ∧
    ∀ g : C(Coding.Space z.1, ℝ),
      Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, g (Coding.projection z.1 (z.2 (j + 2)))) / n)
        atTop (𝓝 (∫ x, g x ∂(Coding.mass z.1 : Measure (Coding.Space z.1)))) := by
  have ht : MeasurePreserving (Prod.snd : TreeSample → ℕ → unitInterval)
      brownianSampleLaw timesLaw := measurePreserving_snd
  have hs : MeasurePreserving (fun u : ℕ → unitInterval => fun j => u (j + 2))
      timesLaw timesLaw :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h => Nat.add_right_cancel h)⟩
  filter_upwards [ht.quasiMeasurePreserving.ae
      (BrownianLooptreeGluing.ae_denseCodingTimes timesLaw ae_denseRange_iidMassSamples),
    (hs.comp ht).quasiMeasurePreserving.ae ae_tendsto_empirical] with z hd he
  let π := Coding.projection z.1
  have hπ := Coding.continuous_projection z.1
  refine ⟨(Coding.projection_surjective z.1).denseRange.comp hd hπ, ?_⟩
  intro g
  let f : C(unitInterval, ℝ) := ⟨g ∘ π, g.continuous.comp hπ⟩
  have hi : (∫ x, g x ∂(Coding.mass z.1 : Measure (Coding.Space z.1))) = ∫ t, f t := by
    rw [Coding.coe_mass, integral_map hπ.measurable.aemeasurable
      g.continuous.aestronglyMeasurable]
    rfl
  rw [hi]
  simpa only [frontier_univ, Set.indicator_univ, Measure.restrict_univ, f, π,
    ContinuousMap.coe_mk, Function.comp_apply] using
    he univ MeasurableSet.univ (by rw [frontier_univ, measure_empty]) f

private theorem isCodedSubtree_of_matrix (y : PointedTreeSample) (z : TreeSample) (i : ℕ)
    (hm : 0 < y.subtreeMass i) (hD : distMatrix z = y.subtreeMatrix i)
    (hclosed : IsClosed (y.subtree i))
    (hmem : ∀ j, y.subtreePoint i j ∈ y.subtree i)
    (hsub : y.subtree i ⊆ closure (range (y.subtreePoint i)))
    (hd : DenseRange (fun j => Coding.projection z.1 (z.2 j)))
    (hu : ∀ g : C(Coding.Space z.1, ℝ),
      Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, g (Coding.projection z.1 (z.2 (j + 2)))) / n)
        atTop (𝓝 (∫ x, g x ∂(Coding.mass z.1 : Measure (Coding.Space z.1)))))
    (hv : ∀ g : C(Coding.Space y.1.1, ℝ),
      Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, g (y.subtreePoint i (j + 2))) / n) atTop
        (𝓝 (∫ x, g x ∂(ProbabilityTheory.cond (Coding.mass y.1.1 : Measure (Coding.Space y.1.1))
          (y.subtree i))))) :
    y.IsCodedSubtree i z.1 (z.2 0) (z.2 1) := by
  let u := fun j => Coding.projection z.1 (z.2 j)
  let a := Real.sqrt (y.subtreeMass i)
  have ha : 0 < a := Real.sqrt_pos.2 hm
  let μ : Measure (Coding.Space y.1.1) := Coding.mass y.1.1
  have hm0 : μ (y.subtree i) ≠ 0 := by
    intro he
    change 0 < (μ (y.subtree i)).toReal at hm
    simp [he] at hm
  let condProbability := cond_isProbabilityMeasure hm0
  have hdist (j k : ℕ) : dist (y.subtreePoint i j) (y.subtreePoint i k) = a * dist (u j) (u k) := by
    have h := congrFun (congrFun hD j) k
    rw [PointedTreeSample.subtreeMatrix] at h
    change _ = _ / a at h
    calc
      _ = distMatrix z j k * a := ((eq_div_iff ha.ne').1 h).symm
      _ = _ := by
        change _ = a * dist (Coding.projection z.1 (z.2 j)) (Coding.projection z.1 (z.2 k))
        rw [Coding.dist_projection, distMatrix, mul_comm]
  obtain ⟨f, _, hf, hr, hscale, hmeasure⟩ :=
    exists_similarity_of_sequences hclosed u (y.subtreePoint i) hd hmem hsub ha hdist
      (Coding.mass z.1 : Measure (Coding.Space z.1)) (ProbabilityTheory.cond μ (y.subtree i))
      2 hu (fun g _ => hv g)
  exact ⟨f, hscale, hr, hf 0, hf 1, hmeasure⟩

private abbrev MarkedCode := C(unitInterval, ℝ) × unitInterval × unitInterval

private def marks (z : TreeSample) : MarkedCode := (z.1, z.2 0, z.2 1)

private theorem continuous_marks : Continuous marks := by
  unfold marks
  fun_prop

private theorem map_marks :
    brownianSampleLaw.map marks = excursionLaw.prod (vol.prod vol) := by
  let firstTwo : (ℕ → unitInterval) → Fin 2 → unitInterval := fun u j => u j
  have hTwo : Measurable firstTwo := Measurable.of_eval fun j => measurable_pi_apply (j : ℕ)
  have hmap : timesLaw.map firstTwo = Measure.pi fun _ : Fin 2 => vol := by
    exact (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans
      (Measure.infinitePi_eq_pi _)
  have he := (measurePreserving_piFinTwo (fun _ : Fin 2 => vol)).map_eq
  change (excursionLaw.prod timesLaw).map (Prod.map id (MeasurableEquiv.finTwoArrow ∘ firstTwo)) = _
  rw [← Measure.map_prod_map _ _ measurable_id (MeasurableEquiv.finTwoArrow.measurable.comp hTwo),
    Measure.map_id, ← Measure.map_map MeasurableEquiv.finTwoArrow.measurable hTwo, hmap]
  exact congrArg (Measure.prod excursionLaw) he

/-- Each rescaled subtree admits the marked Brownian tree coupling in Proposition 16. -/
theorem codedSubtreeCoupling : CodedSubtreeCoupling := by
  intro i hi
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨i - 1, by omega⟩
  let ν : Measure ℝ := pointedSampleLaw.map (fun y => y.subtreeMass (n + 1))
  let massProbability : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_subtreeMass (n + 1) hi)).2 inferInstance
  let Y : PointedTreeSample → ℝ × Matrix := fun y => (massProduct n y, nextMatrix n y)
  let F : ℝ × TreeSample → ℝ × Matrix := Prod.map id distMatrix
  have hY : Measurable Y := (measurable_massProduct n).prodMk (measurable_nextMatrix n)
  have hF : Measurable F := measurable_id.prodMap measurable_distMatrix
  have hlaw : pointedSampleLaw.map Y = (ν.prod brownianSampleLaw).map F := by
    rw [map_mass_matrix]
    rw [show F = Prod.map id distMatrix from rfl, ← Measure.map_prod_map _ _ measurable_id
      measurable_distMatrix, Measure.map_id]
  obtain ⟨η, hfst, hsnd, he⟩ := BGW.Probability.exists_lift_of_map_eq
    ⟨pointedSampleLaw, inferInstance⟩ ⟨ν.prod brownianSampleLaw, inferInstance⟩ hY hF hlaw
  let L := (η : Measure (PointedTreeSample × (ℝ × TreeSample)))
  change L.map Prod.fst = pointedSampleLaw at hfst
  change L.map Prod.snd = ν.prod brownianSampleLaw at hsnd
  change ∀ᵐ w ∂L, F w.2 = Y w.1 at he
  have hpY : MeasurePreserving Prod.fst L pointedSampleLaw := ⟨measurable_fst, hfst⟩
  have hpZ : MeasurePreserving (fun w : PointedTreeSample × (ℝ × TreeSample) => w.2.2)
      L brownianSampleLaw :=
    (measurePreserving_snd (μ := ν)).comp ⟨measurable_snd, hsnd⟩
  let project : PointedTreeSample × (ℝ × TreeSample) → PointedTreeSample × MarkedCode :=
    fun w => (w.1, marks w.2.2)
  have hp : Continuous project :=
    continuous_fst.prodMk (continuous_marks.comp (continuous_snd.comp continuous_snd))
  have hr : ∀ᵐ w ∂L, w.2.1 = w.1.subtreeMass (n + 1) := by
    filter_upwards [he, hpY.quasiMeasurePreserving.ae ae_mass_product] with w hw hm
    exact (congrArg Prod.fst hw).trans (hm n)
  refine ⟨L.map project, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hp.measurable]
    exact hfst
  · let target := fun w : PointedTreeSample × MarkedCode => (w.1.subtreeMass (n + 1), w.2)
    change (L.map project).map target = _
    have htarget : AEMeasurable target (L.map project) := by
      have hproj : MeasurePreserving Prod.fst (L.map project) pointedSampleLaw := by
        refine ⟨measurable_fst, ?_⟩
        rw [Measure.map_map measurable_fst hp.measurable]
        exact hfst
      exact ((aemeasurable_subtreeMass (n + 1) hi).comp_quasiMeasurePreserving
        hproj.quasiMeasurePreserving).prodMk measurable_snd.aemeasurable
    have hcomp : target ∘ project =ᵐ[L]
        Prod.map id marks ∘ (Prod.snd : PointedTreeSample × (ℝ × TreeSample) → _) :=
      hr.mono fun w hw => Prod.ext hw.symm rfl
    rw [AEMeasurable.map_map_of_aemeasurable htarget hp.measurable.aemeasurable,
      Measure.map_congr hcomp, ← Measure.map_map (measurable_id.prodMap continuous_marks.measurable)
        measurable_snd, hsnd, ← Measure.map_prod_map _ _ measurable_id continuous_marks.measurable,
      Measure.map_id, map_marks]
  · have liftPolish : PolishSpace (PointedTreeSample × (ℝ × TreeSample)) := by
      have liftSecondCountable : SecondCountableTopology (PointedTreeSample × (ℝ × TreeSample)) :=
        inferInstance
      have liftCompletelyMetrizable :
          TopologicalSpace.IsCompletelyMetrizableSpace (PointedTreeSample × (ℝ × TreeSample)) := inferInstance
      exact PolishSpace.mk
    apply ae_map_of_continuous L hp
    filter_upwards [he, hpY.quasiMeasurePreserving.ae ae_nextMatrix,
      hpY.quasiMeasurePreserving.ae ae_nestedGeometry,
      hpY.quasiMeasurePreserving.ae ae_subtree_empirical,
      hpZ.quasiMeasurePreserving.ae ae_codingSample] with w hw hD hg hsub hz
    obtain ⟨hc, hm, hs, hv⟩ := hsub (n + 1) hi
    exact isCodedSubtree_of_matrix w.1 w.2.2 (n + 1) (hg.mass_pos (n + 1) hi)
      ((congrArg Prod.snd hw).trans (hD n)) hc hm hs hz.1 hz.2 hv

/-- Proposition 16 gives the logarithmic mass walk and the marked subtree coupling. -/
theorem proposition16_proof :
    ((∀ᵐ y ∂pointedSampleLaw, -Real.log (y.subtreeMass 1) = 0) ∧
      pointedSampleLaw.map (fun y (i : ℕ) =>
        -Real.log (y.subtreeMass (i + 2)) - -Real.log (y.subtreeMass (i + 1))) =
        Measure.infinitePi fun _ : ℕ => expMeasure (1 / 2)) ∧
    ∀ i, 1 ≤ i →
      ∃ ρ : Measure (PointedTreeSample × (C(unitInterval, ℝ) × unitInterval × unitInterval)),
        ρ.map Prod.fst = pointedSampleLaw ∧
        ρ.map (fun w => (w.1.subtreeMass i, w.2)) =
          (pointedSampleLaw.map fun y => y.subtreeMass i).prod
            ((ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
              ((volume : Measure unitInterval).prod volume)) ∧
        ∀ᵐ w ∂ρ, w.1.IsCodedSubtree i w.2.1 w.2.2.1 w.2.2.2 :=
  ⟨logMassWalk, codedSubtreeCoupling⟩

end

end PreferentialAttachmentSeed
