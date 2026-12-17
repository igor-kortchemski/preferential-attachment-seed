/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Remy.Defs
public import BGW.StableTrees.FiniteVarianceContour
public import BGW.LocallyFinite.NongenericHeight
public import BGW.Tree.Finite
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# The uniform full binary plane tree and its contour

The binary offspring law is critical, and its exact odd-size laws are uniform on full binary
plane trees. Their contours converge to the normalized Brownian excursion.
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

open BGW.LocallyFinite BGW.StableTrees.DiscreteForest BGW.StableTrees.ExactContour

@[simp] private theorem binaryOffspring_zero : binaryOffspring 0 = (2 : ℝ≥0∞)⁻¹ := by
  norm_num [binaryOffspring]

@[simp] private theorem binaryOffspring_two : binaryOffspring 2 = (2 : ℝ≥0∞)⁻¹ := by
  norm_num [binaryOffspring]

@[simp] private theorem binaryOffspring_one : binaryOffspring 1 = 0 := by
  norm_num [binaryOffspring]

private theorem binaryOffspring_apply_eq_zero {n : ℕ} (hn : n ≠ 0 ∧ n ≠ 2) :
    binaryOffspring n = 0 := by
  simp [binaryOffspring, hn.1, hn.2]

/-- The binary offspring law is critical. -/
theorem isCritical_binaryOffspring : IsCritical binaryOffspring := by
  rw [IsCritical, tsum_eq_sum (s := {0, 2})]
  · norm_num [binaryOffspring]
    exact ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [binaryOffspring_apply_eq_zero hn]

private def fullBinaryTree (k : ℕ) : PlaneTree :=
  Nat.rec PlaneTree.leaf (fun _ t => PlaneTree.node [t, PlaneTree.leaf]) k

private theorem fullBinaryTree_full (k : ℕ) : FullBinary (fullBinaryTree k) := by
  induction k with
  | zero => exact FullBinary.leaf
  | succ k ih => exact FullBinary.node ih FullBinary.leaf

private theorem fullBinaryTree_size (k : ℕ) : (fullBinaryTree k).size = 2 * k + 1 := by
  induction k with
  | zero => simp [fullBinaryTree]
  | succ k ih =>
      change 1 + ((fullBinaryTree k).size + PlaneTree.leaf.size) = _
      rw [ih, PlaneTree.size_leaf]
      omega

private theorem weight_fullBinary {t : PlaneTree} (ht : FullBinary t) :
    PlaneTree.weight (fun n => binaryOffspring n) t = (2 : ℝ≥0∞)⁻¹ ^ t.size := by
  induction ht with
  | leaf => simp
  | node hl hr ihl ihr =>
      simp only [PlaneTree.weight_node, List.length_cons, List.length_nil, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        PlaneTree.size_node, List.sum_cons, List.sum_nil, ihl, ihr]
      rw [pow_add, pow_add, pow_one]
      ac_rfl

private theorem weight_eq_zero_of_not_fullBinary {t : PlaneTree} (ht : ¬ FullBinary t) :
    PlaneTree.weight (fun n => binaryOffspring n) t = 0 := by
  induction t using PlaneTree.induction_on with
  | node ts ih =>
      cases ts with
      | nil => exact (ht FullBinary.leaf).elim
      | cons a ts =>
          cases ts with
          | nil => simp [PlaneTree.weight_node, binaryOffspring]
          | cons b ts =>
              cases ts with
              | nil =>
                  rw [PlaneTree.weight_node]
                  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
                    List.prod_cons, List.prod_nil, mul_one]
                  have hab : ¬ FullBinary a ∨ ¬ FullBinary b := by
                    by_contra h
                    push Not at h
                    exact ht (FullBinary.node h.1 h.2)
                  rcases hab with ha | hb
                  · rw [ih a (by simp) ha]
                    simp [binaryOffspring]
                  · rw [ih b (by simp) hb]
                    simp [binaryOffspring]
              | cons c ts =>
                  have hlen : ¬ (a :: b :: c :: ts).length = 0 ∧
                      ¬ (a :: b :: c :: ts).length = 2 := by simp
                  have hz := binaryOffspring_apply_eq_zero hlen
                  simp [PlaneTree.weight_node] at hz ⊢
                  exact Or.inl hz

/-- Every odd size is admissible for the binary offspring law. -/
theorem admissible_binaryOffspring (k : ℕ) : Admissible binaryOffspring (2 * k + 1) := by
  rw [Admissible, bienaymeLaw_sizeEvent_ne_zero_iff]
  refine ⟨fullBinaryTree k, fullBinaryTree_size k, ?_⟩
  simp only [binaryOffspring.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  rw [weight_fullBinary (fullBinaryTree_full k)]
  exact pow_ne_zero _ (by simp)

private theorem exactPlaneTreeLaw_binary_atom (k : ℕ) (t : PlaneTree) :
    (exactPlaneTreeLaw binaryOffspring (2 * k + 1) : Measure PlaneTree) {t} =
      (bienaymeLaw binaryOffspring.toMeasure)[|sizeEvent (2 * k + 1)] {t.toLocallyFinite} := by
  change Measure.map finiteTreeOrLeaf
    (DiscreteForest.exactTreeLaw binaryOffspring (2 * k + 1) : Measure _) {t} = _
  rw [Measure.map_apply measurable_finiteTreeOrLeaf (measurableSet_singleton t),
    DiscreteForest.exactTreeLaw_toMeasure _ _ (admissible_binaryOffspring k)]
  apply measure_congr
  filter_upwards [ae_cond_mem (measurableSet_sizeEvent (2 * k + 1))] with T hT
  obtain ⟨s, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT.1
  simp [finiteTreeOrLeaf_toLocallyFinite, PlaneTree.toLocallyFinite_injective.eq_iff]

private theorem binary_sizeEvent_mass (k : ℕ)
    (hsize : ∀ t : PlaneTree, FullBinary t → t.size + 1 = 2 * numLeaves t)
    (hcard : {t : PlaneTree | FullBinary t ∧ numLeaves t = k + 1}.ncard = catalan k) :
    bienaymeLaw binaryOffspring.toMeasure (sizeEvent (2 * k + 1)) =
      (catalan k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 1) := by
  let S : Set PlaneTree := {t | FullBinary t ∧ numLeaves t = k + 1}
  have hSsize : S ⊆ {t : PlaneTree | t.size = 2 * k + 1} := by
    intro t ht
    have h := hsize t ht.1
    rw [ht.2] at h
    change t.size = 2 * k + 1
    omega
  have hSfin : S.Finite := (PlaneTree.finite_size_eq (2 * k + 1)).subset hSsize
  let _ := hSfin.fintype
  have hterm (t : PlaneTree) :
      (if t.size = 2 * k + 1 then
        PlaneTree.weight (fun d => binaryOffspring.toMeasure {d}) t else 0) =
      if t ∈ S then (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 1) else 0 := by
    simp only [binaryOffspring.toMeasure_apply_singleton _ (measurableSet_singleton _)]
    by_cases ht : t.size = 2 * k + 1
    · by_cases hf : FullBinary t
      · have hl : numLeaves t = k + 1 := by
          have h := hsize t hf
          rw [ht] at h
          omega
        simp [ht, hf, hl, S, weight_fullBinary hf]
      · have hnot : t ∉ S := by simp [S, hf]
        simp [ht, hnot, weight_eq_zero_of_not_fullBinary hf]
    · have hnot : t ∉ S := fun h => ht (hSsize h)
      simp [ht, hnot]
  rw [bienaymeLaw_sizeEvent]
  simp_rw [hterm]
  have hind : (fun t : PlaneTree => if t ∈ S then (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 1) else 0) =
      S.indicator (fun _ => (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 1)) := by
    funext t
    by_cases ht : t ∈ S <;> simp [Set.indicator, ht]
  rw [hind, ← tsum_subtype, ENNReal.tsum_set_const, ← Set.coe_ncard_eq_encard, hcard]
  simp only [ENat.toENNReal_coe]

/-- At an odd size, the binary exact plane-tree law is uniform on full binary trees with the
prescribed number of leaves. -/
theorem exactPlaneTreeLaw_binary_singleton_of (k : ℕ)
    (hsize : ∀ t : PlaneTree, FullBinary t → t.size + 1 = 2 * numLeaves t)
    (hcard : {t : PlaneTree | FullBinary t ∧ numLeaves t = k + 1}.ncard = catalan k)
    (t : PlaneTree) :
    (exactPlaneTreeLaw binaryOffspring (2 * k + 1) : Measure PlaneTree) {t} =
      if FullBinary t ∧ numLeaves t = k + 1 then (catalan k : ℝ≥0∞)⁻¹ else 0 := by
  rw [exactPlaneTreeLaw_binary_atom, cond_sizeEvent_singleton]
  by_cases ht : FullBinary t ∧ numLeaves t = k + 1
  · have hts : t.size = 2 * k + 1 := by
      have h := hsize t ht.1
      rw [ht.2] at h
      omega
    rw [ite_eq_left ht, ite_eq_left hts, binary_sizeEvent_mass k hsize hcard]
    simp only [binaryOffspring.toMeasure_apply_singleton _ (measurableSet_singleton _)]
    rw [weight_fullBinary ht.1, hts]
    have hw0 : (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ (by simp)
    have hwt : (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 1) ≠ ∞ := by simp
    rw [mul_comm (catalan k : ℝ≥0∞)]
    calc
      _ = (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 1) * 1 /
          ((2 : ℝ≥0∞)⁻¹ ^ (2 * k + 1) * (catalan k : ℝ≥0∞)) := by rw [mul_one]
      _ = 1 / (catalan k : ℝ≥0∞) :=
        ENNReal.mul_div_mul_left 1 (catalan k : ℝ≥0∞) hw0 hwt
      _ = (catalan k : ℝ≥0∞)⁻¹ := one_div _
  · rw [ite_eq_right ht]
    by_cases hts : t.size = 2 * k + 1
    · have hf : ¬ FullBinary t := by
        intro hf
        apply ht
        refine ⟨hf, ?_⟩
        have h := hsize t hf
        rw [hts] at h
        omega
      simp only [binaryOffspring.toMeasure_apply_singleton _ (measurableSet_singleton _)]
      simp [hts, weight_eq_zero_of_not_fullBinary hf]
    · simp [hts]

private theorem binaryOffspring_ae_mem :
    ∀ᵐ n ∂binaryOffspring.toMeasure, n = 0 ∨ n = 2 := by
  rw [ae_iff, binaryOffspring.toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete]
  rw [Set.disjoint_left]
  intro n hn hnot
  simp only [Set.mem_ofPred_eq, not_or] at hnot
  have hz := binaryOffspring_apply_eq_zero hnot
  exact (PMF.mem_support_iff _ _).mp hn hz

private theorem binaryOffspring_memLp :
    MemLp (fun n : ℕ => (n : ℝ)) 2 binaryOffspring.toMeasure := by
  apply MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 2
  filter_upwards [binaryOffspring_ae_mem] with n hn
  rcases hn with rfl | rfl <;> norm_num

private theorem binaryOffspring_ne_one : binaryOffspring 1 ≠ 1 := by simp

private theorem binaryOffspring_stepVariance :
    ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw binaryOffspring = 1 := by
  have hint : Integrable (fun n : ℕ => ((n : ℝ) - 1) ^ 2) binaryOffspring.toMeasure := by
    have hm : MemLp (fun n : ℕ => ((n : ℝ) - 1) ^ 2) 1 binaryOffspring.toMeasure := by
      apply MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      filter_upwards [binaryOffspring_ae_mem] with n hn
      rcases hn with rfl | rfl <;> norm_num
    exact hm.integrable (by norm_num)
  rw [stepLaw, integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [PMF.integral_eq_tsum _ _ hint]
  rw [tsum_eq_sum (s := {0, 2})]
  · norm_num
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [binaryOffspring_apply_eq_zero hn]

private theorem binary_contour_map (k : ℕ) :
    (exactHeightLibContourLaw binaryOffspring
      (fun n => ((1 : ℝ) / 2) * Real.sqrt n) (2 * k + 1)
      (admissible_binaryOffspring k)).map Prod.snd =
    (exactPlaneTreeLaw binaryOffspring (2 * k + 1)).map
      (fun t => (1 / (2 * Real.sqrt (2 * k + 1))) • t.contourFunction) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map Prod.snd (Measure.map (heightLibContourPath
    (fun n => ((1 : ℝ) / 2) * Real.sqrt n) (2 * k + 1))
    (exactTreeLaw binaryOffspring (2 * k + 1) : Measure _)) = _
  rw [Measure.map_map measurable_snd (measurable_heightLibContourPath _ _)]
  change _ = Measure.map (fun t : PlaneTree =>
    (1 / (2 * Real.sqrt (2 * k + 1))) • t.contourFunction)
    (Measure.map finiteTreeOrLeaf (exactTreeLaw binaryOffspring (2 * k + 1) : Measure _))
  rw [Measure.map_map Measurable.of_discrete measurable_finiteTreeOrLeaf]
  apply Measure.map_congr
  filter_upwards [ae_exactTreeLaw_finite_size (admissible_binaryOffspring k)] with T hT
  obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT.1
  have ht : t.size = 2 * k + 1 := by simpa [finiteTreeOrLeaf_toLocallyFinite] using hT.2
  simp only [Function.comp_apply, heightLibContourPath, dite_eq_left t.finiteVertices_toLocallyFinite,
    finiteTreeOrLeaf_toLocallyFinite]
  change _ • (PlaneTree.equivFiniteVertices.symm (PlaneTree.equivFiniteVertices t)).contourFunction = _
  rw [Equiv.symm_apply_apply]
  rw [finiteVarianceNorming_div 1 (by omega : 0 < 2 * k + 1)]
  norm_num

/-- The normalized contours of the exact binary plane-tree laws converge to the Brownian
excursion. -/
theorem tendsto_binary_contour :
    Tendsto (fun k : ℕ => (exactPlaneTreeLaw binaryOffspring (2 * k + 1)).map
      (fun t => (1 / (2 * Real.sqrt (2 * k + 1))) • t.contourFunction)) atTop
      (𝓝 VervaatBridge.law) := by
  have hqtop : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2 * k + 1; omega) tendsto_id
  have h := tendsto_exactHeightLibContour_finiteVariance isCritical_binaryOffspring
    binaryOffspring_ne_one binaryOffspring_memLp hqtop admissible_binaryOffspring
  simp only [binaryOffspring_stepVariance, Real.sqrt_one] at h
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_snd
  have hlim : (VervaatBridge.law.map (fun e => (e, e))).map Prod.snd = VervaatBridge.law := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (f := fun e : C(unitInterval, ℝ) => (e, e)) measurable_snd (by fun_prop)]
    exact Measure.map_id
  rw [hlim] at ht
  apply ht.congr'
  filter_upwards with k
  exact binary_contour_map k

end PreferentialAttachmentSeed.Remy
