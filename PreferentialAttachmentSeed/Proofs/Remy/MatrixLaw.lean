/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Remy.Distance
public import PreferentialAttachmentSeed.Proofs.Remy.PlaneTrees
public import PreferentialAttachmentSeed.Proofs.Remy.BinaryLaw
public import PreferentialAttachmentSeed.Proofs.Remy.Stem
public import PreferentialAttachmentSeed.Proofs.Remy.Fibres
public import PreferentialAttachmentSeed.Proofs.Remy.Ranks
public import BGW.Fragmentation.BrownianCutDistanceLawAuxDefs
public import BGW.Probability.SkorokhodLift
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# The law of Rémy's limiting distance matrix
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

open BGW.Fragmentation
open scoped Nat Function

/-- The Brownian sampled distance matrix is a measurable function of the path and sample times. -/
theorem measurable_sampleMatrix : Measurable sampleMatrix := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have hm : Measurable (fun z : C(unitInterval, ℝ) × (ℕ → unitInterval) =>
      (z.1, z.2 i, z.2 j)) :=
    measurable_fst.prodMk (((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  have hd : Measurable (fun z : C(unitInterval, ℝ) × (ℕ → unitInterval) =>
      Coding.codingDist z.1 (z.2 i) (z.2 j)) :=
    BrownianCutDistanceLaw.continuous_codingDistance.measurable.comp hm
  exact measurable_const.mul hd

private noncomputable def timesLaw : Measure (ℕ → unitInterval) :=
  Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)

private theorem timesLaw_probability : IsProbabilityMeasure timesLaw := by
  unfold timesLaw
  infer_instance

private noncomputable def treeLaw (k : ℕ) : ProbabilityMeasure PlaneTree :=
  exactPlaneTreeLaw binaryOffspring (2 * k + 1)

private theorem treeLaw_singleton (k : ℕ) (t : PlaneTree) :
    (treeLaw k : Measure PlaneTree) {t} =
      if FullBinary t ∧ numLeaves t = k + 1 then (catalan k : ℝ≥0∞)⁻¹ else 0 :=
  exactPlaneTreeLaw_binary_singleton_of k (fun _ ht => ht.size_add_one) (ncard_fullBinary k) t

private theorem ae_treeLaw (k : ℕ) :
    ∀ᵐ t ∂(treeLaw k : Measure PlaneTree), FullBinary t ∧ numLeaves t = k + 1 := by
  rw [ae_iff]
  let S : Set PlaneTree := {t | ¬ (FullBinary t ∧ numLeaves t = k + 1)}
  change (treeLaw k : Measure PlaneTree) S = 0
  rw [← Measure.tsum_indicator_apply_singleton _ _ (S.to_countable.measurableSet)]
  apply ENNReal.tsum_eq_zero.mpr
  intro t
  by_cases ht : t ∈ S
  · rw [Set.indicator_of_mem ht, treeLaw_singleton, ite_eq_right ht]
  · exact Set.indicator_of_notMem ht _

private theorem catalan_factorial (k : ℕ) :
    catalan k * (k + 1).factorial = 2 ^ k * (2 * (k + 1) - 3).doubleFactorial := by
  cases k with
  | zero => simp [catalan_zero, Nat.doubleFactorial]
  | succ k =>
    have hfac := Nat.choose_mul_factorial_mul_factorial
      (show k + 1 ≤ 2 * (k + 1) by omega)
    rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega,
      ← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom] at hfac
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (k + 1))
    calc
      catalan (k + 1) * (k + 1 + 1).factorial * (k + 1).factorial =
          (2 * (k + 1)).factorial := by
        rw [Nat.factorial_succ (k + 1), ← hfac]
        ac_rfl
      _ = (2 ^ (k + 1) * (2 * (k + 1 + 1) - 3).doubleFactorial) * (k + 1).factorial := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
          Nat.factorial_eq_mul_doubleFactorial,
          show 2 * (k + 1 + 1) - 3 = 2 * k + 1 by omega,
          show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.doubleFactorial_two_mul]
        ac_rfl

private theorem measurable_stemRanks (k : ℕ) (J : (ℕ → unitInterval) → Equiv.Perm (Fin (k + 1)))
    (hJ : ∀ σ, MeasurableSet {u | J u = σ}) :
    Measurable (fun z : PlaneTree × (ℕ → unitInterval) => stemState k z.1 (J z.2)) := by
  intro s _
  have he : (fun z : PlaneTree × (ℕ → unitInterval) => stemState k z.1 (J z.2)) ⁻¹' s =
      ⋃ p : {p : PlaneTree × Equiv.Perm (Fin (k + 1)) // stemState k p.1 p.2 ∈ s},
        {p.1.1} ×ˢ {u | J u = p.1.2} := by
    ext z
    constructor
    · intro hz
      exact Set.mem_iUnion.mpr ⟨⟨(z.1, J z.2), hz⟩, rfl, rfl⟩
    · intro hz
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hz
      have ht : z.1 = p.1.1 := hp.1
      have hj : J z.2 = p.1.2 := hp.2
      change stemState k z.1 (J z.2) ∈ s
      rw [ht, hj]
      exact p.2
  rw [he]
  exact MeasurableSet.iUnion fun p => (measurableSet_singleton _).prod (hJ p.1.2)

private theorem map_stemRanks (k : ℕ) (J : (ℕ → unitInterval) → Equiv.Perm (Fin (k + 1)))
    (hJ : ∀ σ, MeasurableSet {u | J u = σ})
    (hJlaw : ∀ σ, timesLaw {u | J u = σ} = ((k + 1).factorial : ℝ≥0∞)⁻¹) :
    ((treeLaw k : Measure PlaneTree).prod timesLaw).map
      (fun z => stemState k z.1 (J z.2)) = remyProcessLaw.map (fun ω => ω k) := by
  classical
  let : IsProbabilityMeasure timesLaw := timesLaw_probability
  rw [map_coordinate]
  apply Measure.ext_of_singleton
  intro s
  rw [Measure.map_apply (measurable_stemRanks k J hJ) (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  -- Each ordered, labelled presentation contributes one rectangle to the fibre.
  let F : Set (PlaneTree × Equiv.Perm (Fin (k + 1))) :=
    {p | (FullBinary p.1 ∧ numLeaves p.1 = k + 1) ∧ stemState k p.1 p.2 = s}
  let R (p : F) : Set (PlaneTree × (ℕ → unitInterval)) :=
    {p.1.1} ×ˢ {u | J u = p.1.2}
  have hgood : ∀ᵐ z ∂((treeLaw k : Measure PlaneTree).prod timesLaw),
      FullBinary z.1 ∧ numLeaves z.1 = k + 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_treeLaw k)
  have he : (fun z : PlaneTree × (ℕ → unitInterval) => stemState k z.1 (J z.2)) ⁻¹' {s}
      =ᵐ[((treeLaw k : Measure PlaneTree).prod timesLaw)] ⋃ p : F, R p := by
    filter_upwards [hgood] with z hz
    change (stemState k z.1 (J z.2) = s) = (z ∈ ⋃ p : F, R p)
    apply propext
    constructor
    · intro hs
      exact Set.mem_iUnion.mpr ⟨⟨(z.1, J z.2), hz, hs⟩, rfl, rfl⟩
    · intro hs
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hs
      have ht : z.1 = p.1.1 := hp.1
      have hj : J z.2 = p.1.2 := hp.2
      rw [ht, hj]
      exact p.2.2
  have hd : Pairwise (Disjoint on R) := by
    intro p q hpq
    refine Set.disjoint_left.mpr fun z hp hq => hpq (Subtype.ext (Prod.ext ?_ ?_))
    · exact (show z.1 = p.1.1 from hp.1).symm.trans hq.1
    · exact (show J z.2 = p.1.2 from hp.2).symm.trans hq.2
  rw [measure_congr he, measure_iUnion hd
    (fun p => (measurableSet_singleton _).prod (hJ p.1.2))]
  by_cases hs : s.IsBinary
  · have hc : F.ncard = 2 ^ k := ncard_stemState_fibre k s hs
    have hF : F.Finite := Set.finite_of_ncard_ne_zero (hc.symm ▸ pow_ne_zero k (by decide))
    let : Fintype F := hF.fintype
    rw [Marchal.law_two_binary_apply k s hs]
    have hR (p : F) : ((treeLaw k : Measure PlaneTree).prod timesLaw) (R p) =
        (catalan k : ℝ≥0∞)⁻¹ * ((k + 1).factorial : ℝ≥0∞)⁻¹ := by
      change ((treeLaw k : Measure PlaneTree).prod timesLaw)
        ({p.1.1} ×ˢ {u | J u = p.1.2}) = _
      rw [Measure.prod_prod, treeLaw_singleton, ite_eq_left p.2.1, hJlaw]
    simp_rw [hR]
    have inv_mul_nat (a b : ℕ) :
        ((a : ℝ≥0∞) * (b : ℝ≥0∞))⁻¹ = (a : ℝ≥0∞)⁻¹ * (b : ℝ≥0∞)⁻¹ :=
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top b)) (Or.inl (ENNReal.natCast_ne_top a))
    have hpow : ((2 ^ k : ℕ) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0))
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Set.toFinset_card F,
      ← Set.ncard_eq_toFinset_card' F, hc, ← inv_mul_nat, ← Nat.cast_mul, catalan_factorial,
      Nat.cast_mul, inv_mul_nat, ENNReal.mul_inv_cancel_left hpow (ENNReal.natCast_ne_top _)]
  · have : IsEmpty F := ⟨fun p => hs (p.2.2 ▸ isBinary_stemState p.2.1.1 p.2.1.2 p.1.2)⟩
    rw [tsum_empty, (PMF.apply_eq_zero_iff _ _).mpr (fun hm => hs (Marchal.law_two_support_binary k hm))]

private noncomputable def contourScale (k : ℕ) : ℝ := 2 * Real.sqrt (2 * k + 1)

private noncomputable def normalizedContour (k : ℕ) (t : PlaneTree) : C(unitInterval, ℝ) :=
  (1 / contourScale k) • t.contourFunction

private theorem contourScale_pos (k : ℕ) : 0 < contourScale k := by
  unfold contourScale
  positivity

private theorem tendsto_contourScale_div :
    Tendsto (fun k : ℕ => contourScale k / Real.sqrt (k + 1)) atTop (𝓝 (2 * Real.sqrt 2)) := by
  have hv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hr : Tendsto (fun k : ℕ => 2 - 1 / ((k : ℝ) + 1)) atTop (𝓝 2) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hv
  refine (hr.sqrt.const_mul 2).congr fun k => ?_
  have h : 2 - 1 / ((k : ℝ) + 1) = (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) := by
    field_simp
    ring
  rw [h, Real.sqrt_div (by positivity), contourScale, mul_div_assoc]

private theorem tendsto_contourScale_div_nat :
    Tendsto (fun k : ℕ => contourScale k / k) atTop (𝓝 0) := by
  have hv : Tendsto (fun k : ℕ => (1 : ℝ) / k) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hr : Tendsto (fun k : ℕ => 2 * (1 / (k : ℝ)) + (1 / (k : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    simpa using (hv.const_mul 2).add (hv.pow 2)
  apply (show Tendsto (fun k : ℕ => 2 * Real.sqrt (2 * (1 / (k : ℝ)) + (1 / (k : ℝ)) ^ 2))
    atTop (𝓝 0) by simpa using hr.sqrt.const_mul 2).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h : 2 * (1 / (k : ℝ)) + (1 / (k : ℝ)) ^ 2 = (2 * (k : ℝ) + 1) / (k : ℝ)^2 := by
    field_simp
  rw [h, Real.sqrt_div (by positivity), Real.sqrt_sq hk'.le, contourScale, mul_div_assoc]

private noncomputable def rankedTime (K : ℕ → PlaneTree)
    (σ : (k : ℕ) → Equiv.Perm (Fin (k + 1))) (i k : ℕ) : unitInterval :=
  if hi : i < k + 1 then vertexTime (K k) (leafVertex (K k) (σ k ⟨i, hi⟩)) else 0

private theorem tendsto_rankedTime (K : ℕ → PlaneTree)
    (σ : (k : ℕ) → Equiv.Perm (Fin (k + 1))) (e : C(unitInterval, ℝ))
    (hK : ∀ k, FullBinary (K k) ∧ numLeaves (K k) = k + 1)
    (he : Tendsto (fun k => normalizedContour k (K k)) atTop (𝓝 e))
    (i : ℕ) (u : unitInterval)
    (hu : Tendsto (fun k => if hi : i < k + 1 then
      ((σ k ⟨i, hi⟩ : ℕ) : ℝ) / (k + 1) else 0) atTop (𝓝 (u : ℝ))) :
    Tendsto (rankedTime K σ i) atTop (𝓝 u) := by
  let r (k : ℕ) : ℝ := if hi : i < k + 1 then ((σ k ⟨i, hi⟩ : ℕ) : ℝ) / (k + 1) else 0
  -- Uniform contour convergence bounds the rescaled depth of every vertex.
  have hnorm : ∀ᶠ k in atTop, ‖normalizedContour k (K k)‖ < ‖e‖ + 1 :=
    he.norm.eventually_lt_const (by linarith)
  have hb : ∀ᶠ k in atTop,
      |(rankedTime K σ i k : ℝ) - r k| ≤
        (‖e‖ + 1) / 4 * (contourScale k / k) + 1 / (k : ℝ) := by
    filter_upwards [hnorm, eventually_ge_atTop (max i 1)] with k hn hk
    have hi : i < k + 1 := by omega
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    let j := σ k ⟨i, hi⟩
    let v := leafVertex (K k) j
    have htime := (hK k).1.abs_vertexTime_leaf_sub_le (by rw [(hK k).2]; omega) j
      (by rw [(hK k).2]; exact j.isLt)
    rw [(hK k).2, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at htime
    have hval : normalizedContour k (K k) (vertexTime (K k) v) =
        (v.val.length : ℝ) / contourScale k := by
      simp [normalizedContour, contourFunction_vertexTime, div_eq_mul_inv, mul_comm]
    have hdepth : (v.val.length : ℝ) ≤ (‖e‖ + 1) * contourScale k := by
      apply (div_le_iff₀ (contourScale_pos k)).mp
      rw [← hval]
      have hnorm_le : |normalizedContour k (K k) (vertexTime (K k) v)| ≤
          ‖normalizedContour k (K k)‖ := by
        simpa only [Real.norm_eq_abs] using
          (normalizedContour k (K k)).norm_coe_le_norm (vertexTime (K k) v)
      exact (le_abs_self _).trans (hnorm_le.trans hn.le)
    simp only [rankedTime, r, dite_eq_left hi]
    refine htime.trans ?_
    apply add_le_add_left
    calc
      (v.val.length : ℝ) / (4 * (k : ℝ)) ≤ (‖e‖ + 1) * contourScale k / (4 * (k : ℝ)) :=
        div_le_div_of_nonneg_right hdepth (by positivity)
      _ = (‖e‖ + 1) / 4 * (contourScale k / k) := by ring
  have hlim : Tendsto (fun k : ℕ => (‖e‖ + 1) / 4 * (contourScale k / k) + 1 / (k : ℝ))
      atTop (𝓝 0) := by
    simpa using (tendsto_contourScale_div_nat.const_mul ((‖e‖ + 1) / 4)).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hd := squeeze_zero' (Eventually.of_forall fun k => abs_nonneg ((rankedTime K σ i k : ℝ) - r k))
    hb hlim
  have hd' : Tendsto (fun k => (rankedTime K σ i k : ℝ) - r k) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq, sub_zero] using hd)
  apply tendsto_subtype_rng.mpr
  have hr : Tendsto r atTop (𝓝 (u : ℝ)) := hu
  simpa only [zero_add, sub_add_cancel] using hd'.add hr

private noncomputable def stateMatrix (k : ℕ) (s : Marchal.State (k + 1)) (i j : ℕ) : ℝ :=
  (stateDist s i j : ℝ) / Real.sqrt (k + 1)

private theorem tendsto_stemMatrix (K : ℕ → PlaneTree)
    (σ : (k : ℕ) → Equiv.Perm (Fin (k + 1))) (e : C(unitInterval, ℝ)) (u : ℕ → unitInterval)
    (hK : ∀ k, FullBinary (K k) ∧ numLeaves (K k) = k + 1)
    (he : Tendsto (fun k => normalizedContour k (K k)) atTop (𝓝 e))
    (hu : ∀ i, Tendsto (fun k => if hi : i < k + 1 then
      ((σ k ⟨i, hi⟩ : ℕ) : ℝ) / (k + 1) else 0) atTop (𝓝 (u i : ℝ))) :
    Tendsto (fun k => stateMatrix k (stemState k (K k) (σ k))) atTop (𝓝 (sampleMatrix (e, u))) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have ht (a : ℕ) := tendsto_rankedTime K σ e hK he a (u a) (hu a)
  have hd := BrownianCutDistanceLaw.continuous_codingDistance.continuousAt.tendsto.comp
    (he.prodMk_nhds ((ht i).prodMk_nhds (ht j)))
  apply (tendsto_contourScale_div.mul hd).congr'
  filter_upwards [eventually_ge_atTop (max i j)] with k hk
  have hi : i < k + 1 := by omega
  have hj : j < k + 1 := by omega
  let v := leafVertex (K k) (σ k ⟨i, hi⟩)
  let w := leafVertex (K k) (σ k ⟨j, hj⟩)
  have hdist := (isometry_vertexEmbedding (K k)).dist_eq v w
  change Coding.codingDist (K k).contourFunction (vertexTime (K k) v) (vertexTime (K k) w) =
    dist v w at hdist
  change contourScale k / Real.sqrt (k + 1) *
      Coding.codingDist (normalizedContour k (K k)) (rankedTime K σ i k) (rankedTime K σ j k) =
    stateMatrix k (stemState k (K k) (σ k)) i j
  rw [rankedTime, rankedTime, dite_eq_left hi, dite_eq_left hj, normalizedContour,
    Coding.codingDist_smul _ _ (one_div_nonneg.mpr (contourScale_pos k).le), hdist]
  have hs := stateDist_stemState (hK k).1 (hK k).2 (σ k) ⟨i, hi⟩ ⟨j, hj⟩
  change stateDist (stemState k (K k) (σ k)) i j = _ at hs
  rw [stateMatrix, hs, PlaneTree.vertexGraph_dist_cast]
  field_simp [(contourScale_pos k).ne']
  rfl

/-- The limit of Rémy's rescaled distances has the Brownian sampled matrix law. -/
theorem map_limitMatrix (D : ((n : ℕ) → Marchal.State (n + 1)) → ℕ → ℕ → ℝ) (hD : Measurable D)
    (h : IsLimitMatrix D) : remyProcessLaw.map D = brownianSampleLaw.map sampleMatrix := by
  obtain ⟨J, hJ, hJlaw, hJlim⟩ := exists_rankPerm
  -- Couple the trees through their contours before adding the independent sampling times.
  obtain ⟨K, X, Y, hK, hX, hY, hgraph, hYlaw, hconv⟩ :=
    BGW.Probability.exists_tendsto_ae_observed_lift treeLaw normalizedContour
      (fun _ => measurable_of_countable _) VervaatBridge.law tendsto_binary_contour
  let μ : Measure (unitInterval × (ℕ → unitInterval)) :=
    (volume : Measure unitInterval).prod timesLaw
  let : IsProbabilityMeasure timesLaw := timesLaw_probability
  let : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hKlaw (k : ℕ) : (volume : Measure unitInterval).map (K k) = treeLaw k := by
    have hh := congrArg (Measure.map Prod.fst) (hgraph k)
    rw [Measure.map_map measurable_fst ((hK k).prodMk (hX k)),
      Measure.map_map measurable_fst (measurable_of_countable _)] at hh
    exact hh.trans Measure.map_id
  have hgood : ∀ᵐ x ∂(volume : Measure unitInterval),
      ∀ k, FullBinary (K k x) ∧ numLeaves (K k x) = k + 1 := by
    apply ae_all_iff.mpr
    intro k
    apply ae_of_ae_map (hK k).aemeasurable
      (p := fun t => FullBinary t ∧ numLeaves t = k + 1)
    rw [hKlaw]
    exact ae_treeLaw k
  let A (k : ℕ) (ω : (n : ℕ) → Marchal.State (n + 1)) := stateMatrix k (ω k)
  let B (k : ℕ) (z : unitInterval × (ℕ → unitInterval)) :=
    stateMatrix k (stemState k (K k z.1) (J k z.2))
  let Z (z : unitInterval × (ℕ → unitInterval)) := (Y z.1, z.2)
  have hA (k : ℕ) : Measurable (A k) :=
    (measurable_of_countable (stateMatrix k)).comp (measurable_pi_apply k)
  have hB (k : ℕ) : Measurable (B k) := (measurable_of_countable (stateMatrix k)).comp
    ((measurable_stemRanks k (J k) (hJ k)).comp (((hK k).comp measurable_fst).prodMk measurable_snd))
  have hZ : Measurable Z := (hY.comp measurable_fst).prodMk measurable_snd
  have hZlaw : μ.map Z = brownianSampleLaw := by
    change μ.map (Prod.map Y id) = brownianSampleLaw
    dsimp only [μ]
    rw [← Measure.map_prod_map _ _ hY measurable_id, hYlaw, Measure.map_id]
    rfl
  have hAB (k : ℕ) : remyProcessLaw.map (A k) = μ.map (B k) := by
    have hprod : μ.map (Prod.map (K k) id) = (treeLaw k : Measure PlaneTree).prod timesLaw := by
      dsimp only [μ]
      rw [← Measure.map_prod_map _ _ (hK k) measurable_id, hKlaw, Measure.map_id]
    have hm : Measurable (Prod.map (K k) (id : (ℕ → unitInterval) → _)) :=
      ((hK k).comp measurable_fst).prodMk measurable_snd
    have hs := measurable_stemRanks k (J k) (hJ k)
    calc
      remyProcessLaw.map (A k) =
          (remyProcessLaw.map (fun ω => ω k)).map (stateMatrix k) :=
        (Measure.map_map (measurable_of_countable (stateMatrix k)) (measurable_pi_apply k)).symm
      _ = ((μ.map (Prod.map (K k) id)).map (fun z => stemState k z.1 (J k z.2))).map
          (stateMatrix k) := by
        rw [hprod, map_stemRanks k (J k) (hJ k) (hJlaw k)]
      _ = μ.map (B k) := by
        rw [Measure.map_map hs hm, Measure.map_map (measurable_of_countable _) (hs.comp hm)]
        rfl
  have hAlim : ∀ᵐ ω ∂remyProcessLaw, Tendsto (fun k => A k ω) atTop (𝓝 (D ω)) := by
    filter_upwards [h] with ω hω
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (hω i j).2
  have hBlim : ∀ᵐ z ∂μ, Tendsto (fun k => B k z) atTop (𝓝 (sampleMatrix (Z z))) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgood,
      Measure.quasiMeasurePreserving_fst.ae hconv] with z hz hc
    exact tendsto_stemMatrix (fun k => K k z.1) (fun k => J k z.2) (Y z.1) z.2 hz
      (hc.2.congr hc.1) (hJlim z.2)
  have ha := tendstoInDistribution_of_ae_tendsto (fun k => (hA k).aemeasurable) hD.aemeasurable hAlim
  have hb := tendstoInDistribution_of_ae_tendsto (fun k => (hB k).aemeasurable)
    (measurable_sampleMatrix.comp hZ).aemeasurable hBlim
  have he := tendsto_nhds_unique ha.tendsto
    (hb.tendsto.congr fun k => Subtype.ext (hAB k).symm)
  have hm := congrArg (fun p : ProbabilityMeasure (ℕ → ℕ → ℝ) => (p : Measure (ℕ → ℕ → ℝ))) he
  change remyProcessLaw.map D = μ.map (sampleMatrix ∘ Z) at hm
  rwa [← Measure.map_map measurable_sampleMatrix hZ, hZlaw] at hm

end PreferentialAttachmentSeed.Remy
