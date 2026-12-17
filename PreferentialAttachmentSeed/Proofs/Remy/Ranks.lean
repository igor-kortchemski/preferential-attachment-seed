/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Remy.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# Uniform permutations obtained from independent uniform times

The quantile ranks at successive stages describe a permutation by selection without replacement.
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

/-- A list of ranks, with one fewer possible choice at each stage. -/
private inductive RankWord : ℕ → Type
  | nil : RankWord 0
  | cons {k : ℕ} (head : Fin (k + 2)) (tail : RankWord k) : RankWord (k + 1)

/-- Insert a permutation around a distinguished position. -/
private def insertPerm {k : ℕ} (p : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.cases p fun i => p.succAbove (σ i)
  invFun x := (finSuccEquiv' p x).casesOn' 0 fun i => (σ.symm i).succ
  left_inv x := by induction x using Fin.cases <;> simp
  right_inv x := by induction x using Fin.succAboveCases p <;> simp

@[simp] private theorem insertPerm_zero {k : ℕ} (p : Fin (k + 1))
    (σ : Equiv.Perm (Fin k)) : insertPerm p σ 0 = p := rfl

/-- Delete the first position of a permutation and reindex the remaining positions. -/
private noncomputable def removePerm {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    Equiv.Perm (Fin k) :=
  Equiv.ofBijective
    (fun i => (finSuccAboveEquiv (σ 0)).symm
      ⟨σ i.succ, fun h => Fin.succ_ne_zero i (σ.injective h)⟩) (by
        apply Finite.injective_iff_bijective.mp
        intro i j h
        apply Fin.succ_injective
        apply σ.injective
        exact congrArg Subtype.val ((finSuccAboveEquiv (σ 0)).symm.injective h))

private theorem remove_insertPerm {k : ℕ} (p : Fin (k + 1))
    (σ : Equiv.Perm (Fin k)) : removePerm (insertPerm p σ) = σ := by
  apply Equiv.ext
  intro i
  change (finSuccAboveEquiv p).symm (finSuccAboveEquiv p (σ i)) = σ i
  exact (finSuccAboveEquiv p).symm_apply_apply (σ i)

private theorem insert_removePerm {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    insertPerm (σ 0) (removePerm σ) = σ := by
  apply Equiv.ext
  intro i
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    change (σ 0).succAbove
      ((finSuccAboveEquiv (σ 0)).symm ⟨σ i.succ, _⟩) = σ i.succ
    exact congrArg Subtype.val ((finSuccAboveEquiv (σ 0)).apply_symm_apply _)

/-- Rank words are equivalent to permutations. -/
private noncomputable def rankWordEquiv : (k : ℕ) → RankWord k ≃ Equiv.Perm (Fin (k + 1))
  | 0 =>
      { toFun := fun _ => 1
        invFun := fun _ => .nil
        left_inv := by intro w; cases w; rfl
        right_inv := by intro σ; apply Equiv.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero (σ i)).symm }
  | k + 1 =>
      { toFun
          | .cons p w => insertPerm p (rankWordEquiv k w)
        invFun σ := .cons (σ 0) ((rankWordEquiv k).symm (removePerm σ))
        left_inv := by
          intro w
          cases w with
          | cons p w => simp [remove_insertPerm]
        right_inv := by
          intro σ
          change insertPerm (σ 0) (rankWordEquiv k ((rankWordEquiv k).symm (removePerm σ))) = σ
          rw [Equiv.apply_symm_apply]
          exact insert_removePerm σ }

/-- Read a rank at one stage. -/
private def RankWord.get : {k : ℕ} → RankWord k → (i : Fin (k + 1)) → Fin (k + 1 - i)
  | 0, .nil, i => ⟨0, by have := i.isLt; omega⟩
  | k + 1, .cons p w, i =>
      Fin.cases (Fin.cast (by simp) p)
        (fun j => Fin.cast (by simp only [Fin.val_succ]; omega) (w.get j)) i

/-- Build the rank word associated with a sequence of uniform times. -/
private noncomputable def rankWordOfTimes (k : ℕ) (u : ℕ → unitInterval) : RankWord k :=
  match k with
  | 0 => .nil
  | k + 1 => .cons ⟨rank (k + 2) (u 0), rank_lt (k + 2) (by omega) _⟩
    (rankWordOfTimes k fun i => u i.succ)

/-- A rank word is determined by its stage ranks. -/
private theorem RankWord.get_injective {k : ℕ} (w v : RankWord k)
    (h : ∀ i, w.get i = v.get i) : w = v := by
  induction w with
  | nil => cases v; rfl
  | @cons k p w ih =>
    cases v with
    | cons q v =>
      have hp := h 0
      simp only [RankWord.get, Fin.cases_zero, Fin.cast_inj] at hp
      subst q
      have ht : w = v := ih v fun j => by
        have hj := h j.succ
        simpa only [RankWord.get, Fin.cases_succ, Fin.cast_inj] using hj
      rw [ht]

/-- The stage ranks in the word of a sequence of times. -/
private theorem rankWordOfTimes_get_val (k : ℕ) (u : ℕ → unitInterval) (i : Fin (k + 1)) :
    ((rankWordOfTimes k u).get i : ℕ) = rank (k + 1 - i) (u i) := by
  induction k generalizing u with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    have hr := rank_lt 1 (by omega) (u 0)
    change 0 = rank 1 (u 0)
    omega
  | succ k ih =>
    induction i using Fin.cases with
    | zero =>
      change rank (k + 2) (u 0) = rank (k + 1 + 1) (u 0)
      rfl
    | succ j =>
      simp only [rankWordOfTimes, RankWord.get, Fin.cases_succ, Fin.val_cast]
      convert ih (fun x => u x.succ) j using 1; simp [Fin.val_succ]

/-- The permutation selected by the rank word of a sequence of times. -/
private noncomputable def timePerm (k : ℕ) (u : ℕ → unitInterval) : Equiv.Perm (Fin (k + 1)) :=
  rankWordEquiv k (rankWordOfTimes k u)

private theorem timePerm_eq_iff (k : ℕ) (u : ℕ → unitInterval) (σ : Equiv.Perm (Fin (k + 1))) :
    timePerm k u = σ ↔ ∀ i : Fin (k + 1), rank (k + 1 - i) (u i) =
      (((rankWordEquiv k).symm σ).get i : ℕ) := by
  change rankWordEquiv k (rankWordOfTimes k u) = σ ↔ _
  constructor
  · intro h i
    have hw := (rankWordEquiv k).eq_symm_apply.mpr h
    rw [← rankWordOfTimes_get_val, hw]
  · intro h
    apply (rankWordEquiv k).eq_symm_apply.mp
    apply RankWord.get_injective
    intro i
    apply Fin.ext
    rw [rankWordOfTimes_get_val]
    exact h i

private theorem timePerm_fiber (k : ℕ) (σ : Equiv.Perm (Fin (k + 1))) :
    {u | timePerm k u = σ} = Set.pi (↑(Finset.range (k + 1)) : Set ℕ)
      (fun i => if h : i < k + 1 then
        {s | rank (k + 1 - i) s =
          (((rankWordEquiv k).symm σ).get ⟨i, h⟩ : ℕ)} else Set.univ) := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  constructor
  · intro h i hi
    simp only [dite_eq_left hi]
    exact (timePerm_eq_iff k u σ).mp h ⟨i, hi⟩
  · intro h
    apply (timePerm_eq_iff k u σ).mpr
    intro i
    have hi := i.isLt
    have hh := h (i : ℕ) hi
    rw [dite_eq_left hi] at hh
    exact hh

private theorem prod_range_sub_factorial (n : ℕ) :
    (∏ i ∈ Finset.range n, (n - i)) = n.factorial := by
  calc
    (∏ i ∈ Finset.range n, (n - i)) = ∏ i ∈ Finset.range n, (i + 1) := by
      rw [← Finset.prod_range_reflect]
      apply Finset.prod_congr rfl
      intro i hi
      have hin := Finset.mem_range.mp hi
      omega
    _ = n.factorial := Finset.prod_range_add_one_eq_factorial n

private theorem volume_timePerm_fiber (k : ℕ) (σ : Equiv.Perm (Fin (k + 1))) :
    Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) {u | timePerm k u = σ} =
      ((k + 1).factorial : ℝ≥0∞)⁻¹ := by
  rw [timePerm_fiber, Measure.infinitePi_pi]
  · have hprod :
        (∏ i ∈ Finset.range (k + 1), volume (if h : i < k + 1 then
          {s | rank (k + 1 - i) s =
            (((rankWordEquiv k).symm σ).get ⟨i, h⟩ : ℕ)} else Set.univ)) =
        ∏ i ∈ Finset.range (k + 1), ((k + 1 - i : ℕ) : ℝ≥0∞)⁻¹ := by
      apply Finset.prod_congr rfl
      intro i hi
      have hik := Finset.mem_range.mp hi
      rw [dite_eq_left hik, volume_rank_fiber (k + 1 - i) (by omega) _
        (((rankWordEquiv k).symm σ).get ⟨i, hik⟩).isLt]
    rw [hprod, ← ENNReal.prod_inv_distrib
      (f := fun i => ((k + 1 - i : ℕ) : ℝ≥0∞)) (by
        intro i hi j hj hij
        left
        simp only [Finset.mem_coe, Finset.mem_range] at hi
        exact_mod_cast (by omega : k + 1 - i ≠ 0))]
    congr 1
    norm_cast
    exact prod_range_sub_factorial (k + 1)
  · intro i hi
    split_ifs
    · exact (measurable_rank _) (measurableSet_singleton _)
    · exact MeasurableSet.univ

/-- The original rank differs from its stage rank by at most the number of earlier stages. -/
private theorem rankWord_perm_bounds {k : ℕ} (w : RankWord k) (i : Fin (k + 1)) :
    (w.get i : ℕ) ≤ (rankWordEquiv k w i : ℕ) ∧
      (rankWordEquiv k w i : ℕ) ≤ (w.get i : ℕ) + i := by
  induction w with
  | nil =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp [rankWordEquiv, RankWord.get]
  | @cons k p w ih =>
    induction i using Fin.cases with
    | zero =>
      change p.val ≤ p.val ∧ p.val ≤ p.val + 0
      omega
    | succ j =>
      have hb := ih j
      change (w.get j : ℕ) ≤ (p.succAbove (rankWordEquiv k w j) : ℕ) ∧
        (p.succAbove (rankWordEquiv k w j) : ℕ) ≤ (w.get j : ℕ) + (j : ℕ) + 1
      have hlo : ((rankWordEquiv k w j : Fin (k + 1)) : ℕ) ≤
          (p.succAbove (rankWordEquiv k w j) : ℕ) := by
        simp only [Fin.succAbove]
        split_ifs <;> simp
      have hhi : (p.succAbove (rankWordEquiv k w j) : ℕ) ≤
          ((rankWordEquiv k w j : Fin (k + 1)) : ℕ) + 1 := by
        simp only [Fin.succAbove]
        split_ifs <;> simp
      omega

private theorem tendsto_quantile_div_add_one (u : ℕ → unitInterval) (i : ℕ) :
    Tendsto (fun n : ℕ => (rank (n + 1) (u i) : ℝ) / (n + 1)) atTop (𝓝 (u i : ℝ)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (g := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun _ => dist_nonneg)
  · intro n
    simpa only [Real.dist_eq, Nat.cast_add, Nat.cast_one] using abs_rank_div_sub_time_le (n + 1) (by omega) (u i)
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

private theorem tendsto_timePerm (u : ℕ → unitInterval) (i : ℕ) :
    Tendsto (fun k => if h : i < k + 1 then
      ((timePerm k u ⟨i, h⟩ : ℕ) : ℝ) / (k + 1) else 0) atTop (𝓝 (u i : ℝ)) := by
  apply (tendsto_add_atTop_iff_nat i).mp
  have hik (n : ℕ) : i < n + i + 1 := by omega
  have hE : Tendsto (fun n : ℕ => (i : ℝ) / (n + i + 1)) atTop (𝓝 0) := by
    have h0 := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (i : ℝ)).comp
      (tendsto_add_atTop_nat (i + 1))
    apply h0.congr'
    filter_upwards with n
    simp [Nat.cast_add, Nat.cast_one, add_assoc]
  have hD : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n + i + 1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hE
    simp only [sub_zero] at h
    apply h.congr'
    filter_upwards with n
    have hn : ((n + i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring_nf
    simp only [Nat.cast_add, Nat.cast_one]
  have hQ := tendsto_quantile_div_add_one u i
  have hA : Tendsto (fun n : ℕ => (rank (n + 1) (u i) : ℝ) / (n + i + 1)) atTop
      (𝓝 (u i : ℝ)) := by
    have h := hQ.mul hD
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards with n
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hN : ((n + i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    simp only [Nat.cast_add, Nat.cast_one]
  have hB : Tendsto (fun n : ℕ => (rank (n + 1) (u i) : ℝ) / (n + i + 1) +
      (i : ℝ) / (n + i + 1)) atTop (𝓝 (u i : ℝ)) := by
    simpa only [add_zero] using hA.add hE
  apply hA.squeeze hB
  · intro n
    simp only [dite_eq_left (hik n)]
    have hb := (rankWord_perm_bounds (rankWordOfTimes (n + i) u) ⟨i, hik n⟩).1
    have hr := rankWordOfTimes_get_val (n + i) u ⟨i, hik n⟩
    have hr' : ((rankWordOfTimes (n + i) u).get ⟨i, hik n⟩ : ℕ) =
        rank (n + 1) (u i) := by
      have hsub : n + i + 1 - i = n + 1 := by omega
      simpa only [Fin.val_mk, hsub] using hr
    rw [hr'] at hb
    have hh := div_le_div_of_nonneg_right (show (rank (n + 1) (u i) : ℝ) ≤
      (timePerm (n + i) u ⟨i, hik n⟩ : ℕ) by exact_mod_cast hb)
      (show (0 : ℝ) ≤ ((n + i + 1 : ℕ) : ℝ) by positivity)
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hh
  · intro n
    simp only [dite_eq_left (hik n)]
    have hb := (rankWord_perm_bounds (rankWordOfTimes (n + i) u) ⟨i, hik n⟩).2
    have hr := rankWordOfTimes_get_val (n + i) u ⟨i, hik n⟩
    have hr' : ((rankWordOfTimes (n + i) u).get ⟨i, hik n⟩ : ℕ) =
        rank (n + 1) (u i) := by
      have hsub : n + i + 1 - i = n + 1 := by omega
      simpa only [Fin.val_mk, hsub] using hr
    rw [hr'] at hb
    have hb' : ((timePerm (n + i) u ⟨i, hik n⟩ : ℕ) : ℝ) ≤
        (rank (n + 1) (u i) : ℝ) + i := by exact_mod_cast hb
    have := div_le_div_of_nonneg_right hb' (show (0 : ℝ) ≤ ((n + i + 1 : ℕ) : ℝ) by positivity)
    simpa only [add_div, Nat.cast_add, Nat.cast_one, add_assoc] using this

/-- I.i.d. uniform times encode uniform leaf labellings. -/
theorem exists_rankPerm : ∃ J : (k : ℕ) → (ℕ → unitInterval) → Equiv.Perm (Fin (k + 1)),
    (∀ k σ, MeasurableSet {u | J k u = σ}) ∧
    (∀ k σ, Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) {u | J k u = σ} =
      ((k + 1).factorial : ℝ≥0∞)⁻¹) ∧
    ∀ u (i : ℕ), Tendsto (fun k => if h : i < k + 1 then
      ((J k u ⟨i, h⟩ : ℕ) : ℝ) / (k + 1) else 0) atTop (𝓝 (u i : ℝ)) := by
  refine ⟨timePerm, ?_, volume_timePerm_fiber, tendsto_timePerm⟩
  intro k σ
  rw [timePerm_fiber]
  apply MeasurableSet.pi (Finset.countable_toSet _)
  intro i hi
  split_ifs
  · exact (measurable_rank _) (measurableSet_singleton _)
  · exact MeasurableSet.univ

end PreferentialAttachmentSeed.Remy
