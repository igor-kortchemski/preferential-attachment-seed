/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Remy.Distance
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# A uniform comparison of graph distances with their limits

This file contains the lower-tail estimate for an old distance and its blockwise application to
all labels.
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

open BGW.StableTrees.Marchal

noncomputable local instance tailStateFintype (n : ℕ) : Fintype (Marchal.State n) := Fintype.ofFinite _

private noncomputable def tailFun (q x : ℕ) : ℝ :=
  if q < x then (((x - 1).descFactorial q : ℕ) : ℝ)⁻¹ else 0

private theorem measurable_stateDist (n i j : ℕ) :
    Measurable (fun ω : (k : ℕ) → Marchal.State (k + 1) => stateDist (ω n) i j) :=
  (measurable_of_countable (fun s : Marchal.State (n + 1) => stateDist s i j)).comp
    (measurable_pi_apply n)

private theorem tailFun_nonneg (q x : ℕ) : 0 ≤ tailFun q x := by
  unfold tailFun
  split_ifs <;> positivity

private theorem tailFun_le_one {q x : ℕ} : tailFun q x ≤ 1 := by
  unfold tailFun
  split_ifs with hx
  · have hpos : 0 < (x - 1).descFactorial q := Nat.descFactorial_pos.mpr (by omega)
    have hone : 1 ≤ (((x - 1).descFactorial q : ℕ) : ℝ) := by exact_mod_cast hpos
    exact inv_le_one₀ (by positivity) |>.mpr hone
  · norm_num

private theorem integrable_bounded {f : ((k : ℕ) → Marchal.State (k + 1)) → ℝ}
    (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1) :
    Integrable f remyProcessLaw := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (hf0 ω)]
  exact hf1 ω

/-- Old distances cannot strictly decrease in one step of the trajectory. -/
private theorem ae_stateDist_nondecreasing (i j : ℕ) :
    ∀ᵐ ω ∂remyProcessLaw, ∀ n, i < n + 2 → j < n + 2 →
      stateDist (ω n) i j ≤ stateDist (ω (n + 1)) i j := by
  have hnr (n r : ℕ) : ∀ᵐ ω ∂remyProcessLaw, i < n + 2 → j < n + 2 →
      stateDist (ω n) i j = r → ¬stateDist (ω (n + 1)) i j < r := by
    by_cases hi : i < n + 2
    · by_cases hj : j < n + 2
      · let H : ((k : Fin (n + 1)) → Marchal.State ((k : ℕ) + 1)) → ℝ :=
          fun h => if stateDist (h (Fin.last n)) i j = r then 1 else 0
        let g : ℕ → ℝ := fun x => if x < r then 1 else 0
        have hnext := integral_next n i j hi hj H g
        have hrhs : (fun ω => H (remyHistory n ω) *
            (g (stateDist (ω n) i j) + (stateDist (ω n) i j : ℝ) / (2 * n + 1) *
              (g (stateDist (ω n) i j + 1) - g (stateDist (ω n) i j)))) = 0 := by
          funext ω
          by_cases hdist : stateDist (ω n) i j = r <;> simp [H, g, remyHistory, hdist]
        rw [hrhs, integral_zero'] at hnext
        have hmeas0 := ((measurable_of_countable H).comp (measurable_remyHistory n)).mul
            ((measurable_of_countable g).comp (measurable_stateDist (n + 1) i j))
        have hmeas : Measurable (fun ω =>
            H (remyHistory n ω) * g (stateDist (ω (n + 1)) i j)) := by
          change Measurable (H ∘ remyHistory n *
            g ∘ fun ω => stateDist (ω (n + 1)) i j)
          exact hmeas0
        have hnonneg : 0 ≤ fun ω => H (remyHistory n ω) * g (stateDist (ω (n + 1)) i j) := by
          intro ω
          dsimp [H, g]
          split_ifs <;> norm_num
        have hbounded : ∀ ω, H (remyHistory n ω) * g (stateDist (ω (n + 1)) i j) ≤ 1 := by
          intro ω
          change (if stateDist (ω n) i j = r then (1 : ℝ) else 0) *
            (if stateDist (ω (n + 1)) i j < r then 1 else 0) ≤ 1
          split_ifs <;> norm_num
        have hzero := (integral_eq_zero_iff_of_nonneg hnonneg
          (integrable_bounded hmeas hnonneg hbounded)).mp hnext
        filter_upwards [hzero] with ω hω _ _ hdist hlt
        have hone : H (remyHistory n ω) * g (stateDist (ω (n + 1)) i j) = 1 := by
          simp [H, g, remyHistory, hdist, hlt]
        rw [hone] at hω
        exact one_ne_zero hω
      · filter_upwards with ω
        intro _ hj'
        exact (hj hj').elim
    · filter_upwards with ω
      intro hi'
      exact (hi hi').elim
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr fun r => hnr n r] with ω hω n hi hj
  exact le_of_not_gt fun hlt => hω n (stateDist (ω n) i j) hi hj rfl hlt

private theorem tailFun_succ {q x : ℕ} (hx : q < x) :
    tailFun q (x + 1) = (((x - q : ℕ) : ℝ) / (x : ℝ)) * tailFun q x := by
  have hx1 : 1 ≤ x := by omega
  have hdesc := Nat.succ_descFactorial (x - 1) q
  simp only [Nat.sub_add_cancel hx1] at hdesc
  have hxR : (x : ℝ) ≠ 0 := by positivity
  have hnew : (((x.descFactorial q : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega) : 0 < x.descFactorial q).ne'
  have hold : ((((x - 1).descFactorial q : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega) : 0 < (x - 1).descFactorial q).ne'
  unfold tailFun
  rw [ite_eq_left hx, ite_eq_left (by omega : q < x + 1)]
  simp only [Nat.add_sub_cancel]
  field_simp [hxR, hnew, hold]
  have heq : x * (x - 1).descFactorial q = x.descFactorial q * (x - q) := by
    simpa only [mul_comm] using hdesc.symm
  exact_mod_cast heq

private theorem inv_pow_le_tailFun {q x : ℕ} (hx : q < x) :
    (x : ℝ)⁻¹ ^ q ≤ tailFun q x := by
  rw [tailFun, ite_eq_left hx]
  have hpos : 0 < (x - 1).descFactorial q := Nat.descFactorial_pos.mpr (by omega)
  rw [inv_pow]
  have hxR : 0 < (x : ℝ) ^ q := pow_pos (by exact_mod_cast (show 0 < x by omega)) _
  have hBR : 0 < (((x - 1).descFactorial q : ℕ) : ℝ) := by exact_mod_cast hpos
  apply (inv_le_inv₀ hxR hBR).mpr
  exact_mod_cast (Nat.descFactorial_le_pow (x - 1) q).trans (Nat.pow_le_pow_left (by omega) q)

private theorem tailFun_le_inv_pow_sub {q x : ℕ} (hx : q < x) :
    tailFun q x ≤ (((x - q : ℕ) : ℝ)⁻¹) ^ q := by
  rw [tailFun, ite_eq_left hx, inv_pow]
  have hpos : 0 < (x - q) ^ q := pow_pos (by omega) _
  have hdesc : 0 < (((x - 1).descFactorial q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega) : 0 < (x - 1).descFactorial q)
  have hsub : 0 < (((x - q : ℕ) : ℝ) ^ q) := pow_pos (by exact_mod_cast (show 0 < x - q by omega)) _
  apply (inv_le_inv₀ hdesc hsub).mpr
  have h := Nat.pow_sub_le_descFactorial (x - 1) q
  have hx1 : 1 ≤ x := by omega
  simp only [Nat.sub_add_cancel hx1] at h
  exact_mod_cast h


private theorem stateDist_mono_of_le {n N i j : ℕ} (hn : n ≤ N)
    (ω : (k : ℕ) → Marchal.State (k + 1)) (hi : i < n + 2) (hj : j < n + 2)
    (hω : ∀ t, i < t + 2 → j < t + 2 →
      stateDist (ω t) i j ≤ stateDist (ω (t + 1)) i j) :
    stateDist (ω n) i j ≤ stateDist (ω N) i j := by
  induction N, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ N hn ih => exact ih.trans (hω N (by omega) (by omega))

private theorem one_step_tail {q x t : ℕ} (hx : q < x) :
    tailFun q x + (x : ℝ) / (2 * t + 1) * (tailFun q (x + 1) - tailFun q x) =
      (1 - (q : ℝ) / (2 * t + 1)) * tailFun q x := by
  rw [tailFun_succ hx, Nat.cast_sub (Nat.le_of_lt hx)]
  have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast (show 0 < x by omega).ne'
  field_simp
  ring

private theorem one_step_factor_le (a t : ℕ) :
    1 - (2 * a : ℕ) / (2 * t + 1) ≤ (((t + 1 : ℕ) : ℝ) / ((t + 2 : ℕ) : ℝ)) ^ a := by
  have ht1 : (0 : ℝ) < t + 1 := by positivity
  have ht2 : (0 : ℝ) < t + 2 := by positivity
  have hden : (0 : ℝ) < 2 * t + 1 := by positivity
  have hfrac : (a : ℝ) / (t + 2) ≤ (2 * a : ℕ) / (2 * t + 1) := by
    rw [div_le_div_iff₀ ht2 hden]
    push_cast
    have ha0 : (0 : ℝ) ≤ a := by positivity
    have ht0 : (0 : ℝ) ≤ t := by positivity
    nlinarith
  have hbarg : -2 ≤ -((1 : ℝ) / (t + 2)) := by
    have hpos : 0 ≤ (1 : ℝ) / (t + 2) := by positivity
    have hle : (1 : ℝ) / (t + 2) ≤ 1 := (div_le_one ht2).mpr (by linarith)
    linarith
  have hb := one_add_mul_le_pow (a := -((1 : ℝ) / (t + 2))) hbarg a
  calc
    1 - (2 * a : ℕ) / (2 * t + 1) ≤ 1 - (a : ℝ) / (t + 2) := sub_le_sub_left hfrac 1
    _ = 1 + (a : ℝ) * (-((1 : ℝ) / (t + 2))) := by ring
    _ ≤ (1 + -((1 : ℝ) / (t + 2))) ^ a := hb
    _ = (((t + 1 : ℕ) : ℝ) / ((t + 2 : ℕ) : ℝ)) ^ a := by
      congr 1
      push_cast
      field_simp
      ring


private noncomputable def historyPrefix (n N : ℕ) (hn : n ≤ N)
    (h : (k : Fin (N + 1)) → Marchal.State ((k : ℕ) + 1)) :
    (k : Fin (n + 1)) → Marchal.State ((k : ℕ) + 1) :=
  fun r => h ⟨r, by omega⟩

private noncomputable def pastApply {H : Type*} (n : ℕ)
    (W : ((k : Fin (n + 1)) → Marchal.State ((k : ℕ) + 1)) → H)
    (N : ℕ) (hn : n ≤ N) (h : (k : Fin (N + 1)) → Marchal.State ((k : ℕ) + 1)) : H :=
  W (historyPrefix n N hn h)

private theorem pastApply_apply (n : ℕ) {W : ((k : Fin (n + 1)) → Marchal.State ((k : ℕ) + 1)) → ℝ}
    (N : ℕ) (hn : n ≤ N) (ω : (k : ℕ) → Marchal.State (k + 1)) :
    pastApply n W N hn (remyHistory N ω) = W (remyHistory n ω) := rfl

private theorem integral_tail_step_gen {n a i j : ℕ}
    (W : ((k : Fin (n + 1)) → Marchal.State ((k : ℕ) + 1)) → ℝ)
    (hW : ∀ h, W h = 0 ∨ W h = 1)
    (hWgood : ∀ h, W h ≠ 0 → 4 * a ≤ stateDist (h (Fin.last n)) i j)
    (k : ℕ) (ha : 0 < a) (hi : i < n + 2) (hj : j < n + 2) :
    ∫ ω, W (remyHistory n ω) * tailFun (2 * a) (stateDist (ω (n + k + 1)) i j)
        ∂remyProcessLaw ≤
      (((n + k + 1 : ℕ) : ℝ) / ((n + k + 2 : ℕ) : ℝ)) ^ a *
        ∫ ω, W (remyHistory n ω) * tailFun (2 * a) (stateDist (ω (n + k)) i j)
          ∂remyProcessLaw := by
  have hn : n ≤ n + k := by omega
  have hnext := integral_next (n + k) i j (by omega) (by omega)
    (pastApply n W (n + k) hn) (tailFun (2 * a))
  simp only [pastApply_apply] at hnext
  have hae : (fun ω => W (remyHistory n ω) *
      (tailFun (2 * a) (stateDist (ω (n + k)) i j) +
        (stateDist (ω (n + k)) i j : ℝ) / (2 * (n + k) + 1) *
          (tailFun (2 * a) (stateDist (ω (n + k)) i j + 1) -
            tailFun (2 * a) (stateDist (ω (n + k)) i j)))) =ᵐ[remyProcessLaw]
      (fun ω => (1 - (2 * a : ℕ) / (2 * (n + k) + 1)) *
        (W (remyHistory n ω) * tailFun (2 * a) (stateDist (ω (n + k)) i j))) := by
    filter_upwards [ae_stateDist_nondecreasing i j] with ω hω
    have hbase : stateDist (ω n) i j ≤ stateDist (ω (n + k)) i j :=
      stateDist_mono_of_le hn ω hi hj hω
    by_cases hw : W (remyHistory n ω) = 0
    · simp [hw]
    · have hgood : 4 * a ≤ stateDist (ω n) i j := hWgood _ hw
      obtain hw0 | hw1 := hW (remyHistory n ω)
      · exact (hw hw0).elim
      · rw [hw1]
        simp only [one_mul]
        simpa only [Nat.cast_add] using one_step_tail (q := 2 * a)
          (x := stateDist (ω (n + k)) i j) (t := n + k) (by omega)
  simp only [Nat.cast_add] at hnext
  rw [integral_congr_ae hae, integral_const_mul] at hnext
  calc
    _ = (1 - (2 * a : ℕ) / (2 * (n + k) + 1)) *
        ∫ ω, W (remyHistory n ω) * tailFun (2 * a) (stateDist (ω (n + k)) i j)
          ∂remyProcessLaw := by simpa only [Nat.cast_add, Nat.cast_one] using hnext
    _ ≤ (((n + k + 1 : ℕ) : ℝ) / ((n + k + 2 : ℕ) : ℝ)) ^ a *
        ∫ ω, W (remyHistory n ω) * tailFun (2 * a) (stateDist (ω (n + k)) i j)
          ∂remyProcessLaw := by
      have hf := one_step_factor_le a (n + k)
      simp only [Nat.cast_add] at hf
      have hn : 0 ≤ ∫ ω, W (remyHistory n ω) *
          tailFun (2 * a) (stateDist (ω (n + k)) i j) ∂remyProcessLaw := by
        apply integral_nonneg
        intro ω
        obtain hw | hw := hW (remyHistory n ω) <;> simp [hw, tailFun_nonneg]
      simpa only [Nat.cast_add, Nat.cast_one] using mul_le_mul_of_nonneg_right hf hn

private theorem integral_tail_iter_gen {n a i j : ℕ}
    (W : ((k : Fin (n + 1)) → Marchal.State ((k : ℕ) + 1)) → ℝ)
    (hW : ∀ h, W h = 0 ∨ W h = 1)
    (hWgood : ∀ h, W h ≠ 0 → 4 * a ≤ stateDist (h (Fin.last n)) i j)
    (k : ℕ) (ha : 0 < a) (hi : i < n + 2) (hj : j < n + 2) :
    ∫ ω, W (remyHistory n ω) * tailFun (2 * a) (stateDist (ω (n + k)) i j)
        ∂remyProcessLaw ≤
      (((n + 1 : ℕ) : ℝ) / ((n + k + 1 : ℕ) : ℝ)) ^ a *
        ∫ ω, W (remyHistory n ω) * tailFun (2 * a) (stateDist (ω n) i j)
          ∂remyProcessLaw := by
  induction k with
  | zero =>
    rw [div_self (by positivity), one_pow, one_mul]
    simp only [Nat.add_zero]
    exact le_rfl
  | succ k ih =>
    calc
      _ ≤ (((n + k + 1 : ℕ) : ℝ) / ((n + k + 2 : ℕ) : ℝ)) ^ a *
          ∫ ω, W (remyHistory n ω) * tailFun (2 * a) (stateDist (ω (n + k)) i j)
            ∂remyProcessLaw := integral_tail_step_gen W hW hWgood k ha hi hj
      _ ≤ (((n + k + 1 : ℕ) : ℝ) / ((n + k + 2 : ℕ) : ℝ)) ^ a *
          ((((n + 1 : ℕ) : ℝ) / ((n + k + 1 : ℕ) : ℝ)) ^ a *
            ∫ ω, W (remyHistory n ω) * tailFun (2 * a) (stateDist (ω n) i j)
              ∂remyProcessLaw) := by
        exact mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (((n + 1 : ℕ) : ℝ) / ((n + (k + 1) + 1 : ℕ) : ℝ)) ^ a *
          ∫ ω, W (remyHistory n ω) * tailFun (2 * a) (stateDist (ω n) i j)
            ∂remyProcessLaw := by
        rw [← mul_assoc, ← mul_pow]
        congr 2
        push_cast
        field_simp
        ring

private theorem measurable_scaledDist (n i j : ℕ) :
    Measurable (fun ω : (k : ℕ) → Marchal.State (k + 1) => scaledDist ω n i j) := by
  exact ((measurable_of_countable (fun d : ℕ => (d : ℝ))).comp
    (measurable_stateDist n i j)).div measurable_const

private def finiteBad (n N a i j : ℕ) : Set ((k : ℕ) → Marchal.State (k + 1)) :=
  {ω | 4 * a ≤ stateDist (ω n) i j ∧
    scaledDist ω N i j < (stateDist (ω n) i j : ℝ) / (4 * Real.sqrt (n + 1))}

private def historyAtom (n : ℕ) (h : (k : Fin (n + 1)) → Marchal.State ((k : ℕ) + 1)) :
    Set ((k : ℕ) → Marchal.State (k + 1)) := {ω | remyHistory n ω = h}

private theorem measurableSet_historyAtom (n : ℕ)
    (h : (k : Fin (n + 1)) → Marchal.State ((k : ℕ) + 1)) : MeasurableSet (historyAtom n h) :=
  (measurable_remyHistory n) (measurableSet_singleton h)

private theorem measurableSet_finiteBad (n N a i j : ℕ) : MeasurableSet (finiteBad n N a i j) := by
  apply MeasurableSet.inter
  · exact measurableSet_le measurable_const (measurable_stateDist n i j)
  · exact measurableSet_lt (measurable_scaledDist N i j)
      (((measurable_of_countable (fun d : ℕ => (d : ℝ))).comp
        (measurable_stateDist n i j)).div measurable_const)

private theorem tail_algebra (n k a s : ℕ) (ha : 0 < a) (hs : 4 * a ≤ s) :
    (((n + 1 : ℕ) : ℝ) / ((n + k + 1 : ℕ) : ℝ)) ^ a *
        (((s - 2 * a : ℕ) : ℝ)⁻¹) ^ (2 * a) =
      ((s : ℝ) / (4 * ((s - 2 * a : ℕ) : ℝ))) ^ (2 * a) *
        (((s : ℝ) * Real.sqrt (n + k + 1) / (4 * Real.sqrt (n + 1)))⁻¹) ^ (2 * a) := by
  have hs2 : (2 * a : ℝ) ≤ s := by exact_mod_cast (show 2 * a ≤ s by omega)
  have hs4 : (4 * a : ℝ) ≤ s := by exact_mod_cast hs
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hspos : (0 : ℝ) < s - 2 * a := by nlinarith
  have hsposCast : (0 : ℝ) < ((s - 2 * a : ℕ) : ℝ) := by exact_mod_cast (show 0 < s - 2 * a by omega)
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (show 0 < s by omega).ne' 
  have hm : Real.sqrt ((n : ℝ) + 1) ^ (2 * a) = ((n : ℝ) + 1) ^ a := by
    rw [pow_mul, Real.sq_sqrt (by positivity)]
  have hM : Real.sqrt ((n : ℝ) + k + 1) ^ (2 * a) = ((n : ℝ) + k + 1) ^ a := by
    rw [pow_mul, Real.sq_sqrt (by positivity)]
  simp only [div_pow, inv_pow, mul_pow]
  field_simp
  rw [hm, hM]
  push_cast
  ring

private theorem tail_ratio_le (a s : ℕ) (ha : 0 < a) (hs : 4 * a ≤ s) :
    ((s : ℝ) / (4 * ((s - 2 * a : ℕ) : ℝ))) ^ (2 * a) ≤ ((4 : ℝ)⁻¹) ^ a := by
  have hs2 : (2 * a : ℝ) ≤ s := by exact_mod_cast (show 2 * a ≤ s by omega)
  have hs4 : (4 * a : ℝ) ≤ s := by exact_mod_cast hs
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hspos : (0 : ℝ) < s - 2 * a := by nlinarith
  have hsposCast : (0 : ℝ) < ((s - 2 * a : ℕ) : ℝ) := by exact_mod_cast (show 0 < s - 2 * a by omega)
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hratio : (s : ℝ) / (4 * ((s - 2 * a : ℕ) : ℝ)) ≤ (2 : ℝ)⁻¹ := by
    rw [div_le_iff₀ (by positivity), Nat.cast_sub (by omega : 2 * a ≤ s)]
    push_cast
    nlinarith
  calc
    _ ≤ ((2 : ℝ)⁻¹) ^ (2 * a) := pow_le_pow_left₀ (by positivity) hratio _
    _ = ((4 : ℝ)⁻¹) ^ a := by rw [pow_mul]; norm_num

private noncomputable def atomWeight {n : ℕ}
    (h : (k : Fin (n + 1)) → Marchal.State ((k : ℕ) + 1)) :
    (((k : Fin (n + 1)) → Marchal.State ((k : ℕ) + 1)) → ℝ) :=
  fun h' => if h' = h then 1 else 0

private theorem measureReal_finiteBad_atom (n k a i j : ℕ) (ha : 0 < a)
    (hi : i < n + 2) (hj : j < n + 2)
    (h : (k : Fin (n + 1)) → Marchal.State ((k : ℕ) + 1)) :
    remyProcessLaw.real (finiteBad n (n + k) a i j ∩ historyAtom n h) ≤
      ((4 : ℝ)⁻¹) ^ a * remyProcessLaw.real (historyAtom n h) := by
  by_cases hg : 4 * a ≤ stateDist (h (Fin.last n)) i j
  · let W := atomWeight h
    have hW : ∀ h', W h' = 0 ∨ W h' = 1 := by intro h'; by_cases hh : h' = h <;> simp [W, atomWeight, hh]
    have hWgood : ∀ h', W h' ≠ 0 → 4 * a ≤ stateDist (h' (Fin.last n)) i j := by
      intro h' hw
      have heq : h' = h := by simpa [W, atomWeight] using hw
      simpa [heq] using hg
    let s : ℕ := stateDist (h (Fin.last n)) i j
    let C : ℝ := (((s : ℝ) * Real.sqrt (n + k + 1) / (4 * Real.sqrt (n + 1)))⁻¹) ^ (2 * a)
    let Cb : ℝ := (((s - 2 * a : ℕ) : ℝ)⁻¹) ^ (2 * a)
    let R : ℝ := (((n + 1 : ℕ) : ℝ) / ((n + k + 1 : ℕ) : ℝ)) ^ a
    have hC : 0 < C := by
      have hsN : 0 < stateDist (h (Fin.last n)) i j := by omega
      have hsR : (0 : ℝ) < stateDist (h (Fin.last n)) i j := by exact_mod_cast hsN
      dsimp [C, s]
      positivity
    have hmarkov : (fun ω => (finiteBad n (n + k) a i j ∩ historyAtom n h).indicator 1 ω * C)
        ≤ᵐ[remyProcessLaw]
        (fun ω => W (remyHistory n ω) * tailFun (2 * a) (stateDist (ω (n + k)) i j)) := by
      filter_upwards [ae_stateDist_nondecreasing i j] with ω hω
      by_cases hb : ω ∈ finiteBad n (n + k) a i j ∩ historyAtom n h
      · have hb' := hb.1
        have heq : remyHistory n ω = h := hb.2
        have hbase : stateDist (ω n) i j ≤ stateDist (ω (n + k)) i j :=
          stateDist_mono_of_le (by omega) ω hi hj hω
        have heq' : ω n = h (Fin.last n) := congrFun heq (Fin.last n)
        have hs : stateDist (ω n) i j = s := by exact congrArg (fun z => stateDist z i j) heq' 
        have hdist : (stateDist (ω (n + k)) i j : ℝ) <
            (s : ℝ) * Real.sqrt (n + k + 1) / (4 * Real.sqrt (n + 1)) := by
          have hbad : (stateDist (ω (n + k)) i j : ℝ) / Real.sqrt (n + k + 1) <
              (s : ℝ) / (4 * Real.sqrt (n + 1)) := by simpa [scaledDist, hs] using hb'.2
          calc
            _ = ((stateDist (ω (n + k)) i j : ℝ) / Real.sqrt (n + k + 1)) *
                Real.sqrt (n + k + 1) := by field_simp
            _ < (s : ℝ) / (4 * Real.sqrt (n + 1)) * Real.sqrt (n + k + 1) := by
              gcongr
            _ = _ := by ring
        have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
        have hdR : (0 : ℝ) < (stateDist (ω (n + k)) i j : ℝ) := by
          exact_mod_cast (show 0 < stateDist (ω (n + k)) i j by omega)
        have htR : (0 : ℝ) < (s : ℝ) * Real.sqrt (n + k + 1) /
            (4 * Real.sqrt (n + 1)) := by positivity
        have hinv : (((s : ℝ) * Real.sqrt (n + k + 1) /
            (4 * Real.sqrt (n + 1)))⁻¹) ≤ (stateDist (ω (n + k)) i j : ℝ)⁻¹ :=
          (inv_le_inv₀ htR hdR).mpr hdist.le
        simp only [Set.indicator_of_mem hb, Pi.one_apply, one_mul]
        have hW1 : W (remyHistory n ω) = 1 := by simp [W, atomWeight, heq]
        rw [hW1, one_mul]
        exact (pow_le_pow_left₀ (by positivity) hinv _).trans
          (inv_pow_le_tailFun (by omega))
      · simp only [Set.indicator_of_notMem hb, zero_mul]
        obtain hw | hw := hW (remyHistory n ω) <;> simp [hw, tailFun_nonneg]
    have hInt1 : Integrable
        (fun ω => (finiteBad n (n + k) a i j ∩ historyAtom n h).indicator 1 ω * C)
        remyProcessLaw := by
      have hi' := (integrable_const (μ := remyProcessLaw) C).indicator
        ((measurableSet_finiteBad n (n + k) a i j).inter (measurableSet_historyAtom n h))
      apply hi'.congr
      filter_upwards with ω
      by_cases hω : ω ∈ finiteBad n (n + k) a i j ∩ historyAtom n h <;> simp [hω]
    have hInt2 : Integrable
        (fun ω => W (remyHistory n ω) * tailFun (2 * a) (stateDist (ω (n + k)) i j))
        remyProcessLaw := by
      apply integrable_bounded
      · exact ((measurable_of_countable W).comp (measurable_remyHistory n)).mul
          ((measurable_of_countable (tailFun (2 * a))).comp (measurable_stateDist (n + k) i j))
      · intro ω
        obtain hw | hw := hW (remyHistory n ω) <;> simp [hw, tailFun_nonneg]
      · intro ω
        obtain hw | hw := hW (remyHistory n ω) <;> simp [hw, tailFun_le_one]
    have hbase : ∫ ω, W (remyHistory n ω) * tailFun (2 * a) (stateDist (ω n) i j)
        ∂remyProcessLaw ≤ Cb * remyProcessLaw.real (historyAtom n h) := by
      have hpoint : (fun ω => W (remyHistory n ω) * tailFun (2 * a) (stateDist (ω n) i j)) ≤
          (fun ω => Cb * (historyAtom n h).indicator 1 ω) := by
        intro ω
        by_cases heq : remyHistory n ω = h
        · have heq' : ω n = h (Fin.last n) := congrFun heq (Fin.last n)
          have hs : stateDist (ω n) i j = s := congrArg (fun z => stateDist z i j) heq'
          have ht := tailFun_le_inv_pow_sub (q := 2 * a) (x := stateDist (ω n) i j) (by omega)
          have hW1 : W (remyHistory n ω) = 1 := by simp [W, atomWeight, heq]
          change W (remyHistory n ω) * tailFun (2 * a) (stateDist (ω n) i j) ≤
            Cb * (historyAtom n h).indicator 1 ω
          have hmem : ω ∈ historyAtom n h := heq
          rw [hW1, one_mul, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
          simpa only [hs, Cb] using ht
        · simp [W, atomWeight, historyAtom, heq]
      have hi1 : Integrable
          (fun ω => W (remyHistory n ω) * tailFun (2 * a) (stateDist (ω n) i j))
          remyProcessLaw := by
        apply integrable_bounded
        · exact ((measurable_of_countable W).comp (measurable_remyHistory n)).mul
            ((measurable_of_countable (tailFun (2 * a))).comp (measurable_stateDist n i j))
        · intro ω
          obtain hw | hw := hW (remyHistory n ω) <;> simp [hw, tailFun_nonneg]
        · intro ω
          obtain hw | hw := hW (remyHistory n ω) <;> simp [hw, tailFun_le_one]
      have hi2 : Integrable (fun ω => Cb * (historyAtom n h).indicator 1 ω) remyProcessLaw := by
        have hi' := (integrable_const (μ := remyProcessLaw) Cb).indicator
          (measurableSet_historyAtom n h)
        apply hi'.congr
        filter_upwards with ω
        by_cases hω : ω ∈ historyAtom n h <;> simp [hω]
      calc
        _ ≤ ∫ ω, Cb * (historyAtom n h).indicator 1 ω ∂remyProcessLaw :=
          integral_mono hi1 hi2 hpoint
        _ = Cb * remyProcessLaw.real (historyAtom n h) := by
          rw [integral_const_mul, integral_indicator_one (measurableSet_historyAtom n h)]
    have hmain : remyProcessLaw.real (finiteBad n (n + k) a i j ∩ historyAtom n h) * C ≤
        (((4 : ℝ)⁻¹) ^ a * remyProcessLaw.real (historyAtom n h)) * C := by
      calc
        _ = ∫ ω, (finiteBad n (n + k) a i j ∩ historyAtom n h).indicator 1 ω * C
            ∂remyProcessLaw := by
          rw [integral_mul_const, integral_indicator_one
            ((measurableSet_finiteBad n (n + k) a i j).inter (measurableSet_historyAtom n h))]
        _ ≤ _ := integral_mono_ae hInt1 hInt2 hmarkov
        _ ≤ R * ∫ ω, W (remyHistory n ω) * tailFun (2 * a) (stateDist (ω n) i j)
            ∂remyProcessLaw := integral_tail_iter_gen W hW hWgood k ha hi hj
        _ ≤ R * (Cb * remyProcessLaw.real (historyAtom n h)) :=
          mul_le_mul_of_nonneg_left hbase (by positivity)
        _ ≤ (((4 : ℝ)⁻¹) ^ a * remyProcessLaw.real (historyAtom n h)) * C := by
          have hAlg := tail_algebra n k a s ha hg
          have hle := tail_ratio_le a s ha hg
          dsimp [R, Cb, C]
          rw [← mul_assoc, hAlg]
          have hnon : 0 ≤ remyProcessLaw.real (historyAtom n h) := measureReal_nonneg
          have hC0 : 0 ≤ C := hC.le
          have hh := mul_le_mul_of_nonneg_right hle (mul_nonneg hnon hC0)
          calc
            _ = ((s : ℝ) / (4 * ((s - 2 * a : ℕ) : ℝ))) ^ (2 * a) *
                (remyProcessLaw.real (historyAtom n h) *
                  (((s : ℝ) * Real.sqrt (n + k + 1) / (4 * Real.sqrt (n + 1)))⁻¹) ^ (2 * a)) := by ring
            _ ≤ ((4 : ℝ)⁻¹) ^ a * (remyProcessLaw.real (historyAtom n h) *
                  (((s : ℝ) * Real.sqrt (n + k + 1) / (4 * Real.sqrt (n + 1)))⁻¹) ^ (2 * a)) := hh
            _ = _ := by ring
    exact le_of_mul_le_mul_right hmain hC
  · have hempty : finiteBad n (n + k) a i j ∩ historyAtom n h = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      intro hω
      have heq : remyHistory n ω = h := hω.2
      have heq' : ω n = h (Fin.last n) := congrFun heq (Fin.last n)
      have hs : stateDist (ω n) i j = stateDist (h (Fin.last n)) i j :=
        congrArg (fun z => stateDist z i j) heq' 
      exact hg (hs ▸ hω.1.1)
    rw [hempty]
    simp [measureReal_nonneg]


private theorem measureReal_finiteBad (n N a i j : ℕ) (ha : 0 < a)
    (hn : n ≤ N) (hi : i < n + 2) (hj : j < n + 2) :
    remyProcessLaw.real (finiteBad n N a i j) ≤ ((4 : ℝ)⁻¹) ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hdisj : Pairwise (fun h₁ h₂ => Disjoint (historyAtom n h₁) (historyAtom n h₂)) := by
    intro h₁ h₂ hne
    apply Set.disjoint_left.mpr
    intro ω hω₁ hω₂
    exact hne (hω₁.symm.trans hω₂)
  have hsum : ∑ h, remyProcessLaw.real (historyAtom n h) = 1 := by
    rw [← measureReal_iUnion_fintype hdisj (measurableSet_historyAtom n)]
    have hU : (⋃ h, historyAtom n h) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨remyHistory n ω, rfl⟩
    rw [hU]
    simp
  calc
    _ = remyProcessLaw.real (⋃ h, finiteBad n (n + k) a i j ∩ historyAtom n h) := by
      congr 1
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun hω => ⟨remyHistory n ω, hω, rfl⟩, fun ⟨h, hω, _⟩ => hω⟩
    _ ≤ ∑ h, remyProcessLaw.real (finiteBad n (n + k) a i j ∩ historyAtom n h) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ h, ((4 : ℝ)⁻¹) ^ a * remyProcessLaw.real (historyAtom n h) := by
      apply Finset.sum_le_sum
      intro h _
      exact measureReal_finiteBad_atom n k a i j ha hi hj h
    _ = ((4 : ℝ)⁻¹) ^ a := by rw [← Finset.mul_sum, hsum, mul_one]

private def limitBad (D : ((n : ℕ) → Marchal.State (n + 1)) → ℕ → ℕ → ℝ)
    (a n i j : ℕ) : Set ((k : ℕ) → Marchal.State (k + 1)) :=
  {ω | 4 * a ≤ stateDist (ω n) i j ∧ 4 * D ω i j < scaledDist ω n i j}

private theorem measureReal_le_of_subset_liminf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω) (B : ℕ → Set Ω) (c : ℝ) (hc : 0 ≤ c)
    (hE : E ⊆ ⋃ k, ⋂ N ≥ k, B N) (hB : ∀ N, μ.real (B N) ≤ c) : μ.real E ≤ c := by
  let C : ℕ → Set Ω := fun k => ⋂ N ≥ k, B N
  have hC : ∀ k, μ (C k) ≤ ENNReal.ofReal c := by
    intro k
    have hsub : C k ⊆ B k := by
      intro ω hω
      simp only [C, Set.mem_iInter] at hω
      exact hω k le_rfl
    calc
      μ (C k) ≤ μ (B k) := measure_mono hsub
      _ = ENNReal.ofReal (μ.real (B k)) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal (hB k)
  have hmono : Monotone C := by
    intro k l hkl ω hω
    simp only [C, Set.mem_iInter] at hω ⊢
    exact fun N hN => hω N (hkl.trans hN)
  have hu : μ (⋃ k, C k) ≤ ENNReal.ofReal c := by
    apply le_of_tendsto (tendsto_measure_iUnion_atTop hmono)
    exact Eventually.of_forall hC
  have he : μ E ≤ ENNReal.ofReal c := (measure_mono hE).trans hu
  exact ENNReal.toReal_le_of_le_ofReal hc he

private theorem measureReal_limitBad (D : ((n : ℕ) → Marchal.State (n + 1)) → ℕ → ℕ → ℝ)
    (a n i j : ℕ) (hi : i < n + 2) (hj : j < n + 2)
    (hD : ∀ᵐ ω ∂remyProcessLaw, 0 ≤ D ω i j ∧
      Tendsto (fun N => scaledDist ω N i j) atTop (𝓝 (D ω i j))) :
    remyProcessLaw.real (limitBad D a n i j) ≤ ((4 : ℝ)⁻¹) ^ a := by
  by_cases ha : a = 0
  · subst a
    simp
  have ha' : 0 < a := Nat.pos_of_ne_zero ha
  let G : Set ((k : ℕ) → Marchal.State (k + 1)) :=
    {ω | 0 ≤ D ω i j ∧ Tendsto (fun N => scaledDist ω N i j) atTop (𝓝 (D ω i j))}
  have hEq : limitBad D a n i j =ᵐ[remyProcessLaw] limitBad D a n i j ∩ G := by
    filter_upwards [hD] with ω hω
    simp [G, hω]
  rw [measureReal_congr hEq]
  apply measureReal_le_of_subset_liminf remyProcessLaw _ (fun k => finiteBad n (n + k) a i j)
    (((4 : ℝ)⁻¹) ^ a) (by positivity)
  · intro ω hω
    have hg : 4 * a ≤ stateDist (ω n) i j := hω.1.1
    have hb : 4 * D ω i j < scaledDist ω n i j := hω.1.2
    have hconv : Tendsto (fun N => scaledDist ω N i j) atTop (𝓝 (D ω i j)) := hω.2.2
    have hsN : 0 < stateDist (ω n) i j := by omega
    have hs : (0 : ℝ) < stateDist (ω n) i j := by exact_mod_cast hsN
    have hroot : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.2 (by positivity)
    have hscaled : scaledDist ω n i j =
        4 * ((stateDist (ω n) i j : ℝ) / (4 * Real.sqrt (n + 1))) := by
      simp only [scaledDist]
      ring
    have hDA : D ω i j < (stateDist (ω n) i j : ℝ) / (4 * Real.sqrt (n + 1)) := by
      rw [hscaled] at hb
      have hpos : 0 < (stateDist (ω n) i j : ℝ) / (4 * Real.sqrt (n + 1)) := by positivity
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hconv.eventually (Iio_mem_nhds hDA))
    apply Set.mem_iUnion.mpr
    refine ⟨N, Set.mem_iInter.mpr fun k => Set.mem_iInter.mpr fun hk => ?_⟩
    exact ⟨hg, hN (n + k) (by omega)⟩
  · intro k
    exact measureReal_finiteBad n (n + k) a i j ha' (by omega) hi hj

private noncomputable def blockBound (a : ℕ) : ℝ :=
  (((a + 1) ^ 4 : ℕ) : ℝ) * ((((a + 1) ^ 4 + 1 : ℕ) : ℝ) ^ 2) * ((4 : ℝ)⁻¹) ^ a

private def blockBad (D : ((n : ℕ) → Marchal.State (n + 1)) → ℕ → ℕ → ℝ) (a : ℕ) :
    Set ((k : ℕ) → Marchal.State (k + 1)) :=
  ⋃ n ∈ Finset.range ((a + 1) ^ 4), ⋃ i ∈ Finset.range ((a + 1) ^ 4 + 1),
    ⋃ j ∈ Finset.range ((a + 1) ^ 4 + 1),
      {ω | a ^ 4 ≤ n + 1 ∧ n + 1 < (a + 1) ^ 4 ∧ i ≤ n + 1 ∧ j ≤ n + 1 ∧
        ω ∈ limitBad D a n i j}

private theorem measureReal_blockBad (D : ((n : ℕ) → Marchal.State (n + 1)) → ℕ → ℕ → ℝ)
    (a : ℕ) (hbound : ∀ n i j, i < n + 2 → j < n + 2 →
      remyProcessLaw.real (limitBad D a n i j) ≤ ((4 : ℝ)⁻¹) ^ a) :
    remyProcessLaw.real (blockBad D a) ≤ blockBound a := by
  calc
    _ ≤ ∑ n ∈ Finset.range ((a + 1) ^ 4),
        remyProcessLaw.real (⋃ i ∈ Finset.range ((a + 1) ^ 4 + 1),
          ⋃ j ∈ Finset.range ((a + 1) ^ 4 + 1),
            {ω | a ^ 4 ≤ n + 1 ∧ n + 1 < (a + 1) ^ 4 ∧ i ≤ n + 1 ∧ j ≤ n + 1 ∧
              ω ∈ limitBad D a n i j}) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ n ∈ Finset.range ((a + 1) ^ 4), ∑ i ∈ Finset.range ((a + 1) ^ 4 + 1),
        remyProcessLaw.real (⋃ j ∈ Finset.range ((a + 1) ^ 4 + 1),
          {ω | a ^ 4 ≤ n + 1 ∧ n + 1 < (a + 1) ^ 4 ∧ i ≤ n + 1 ∧ j ≤ n + 1 ∧
            ω ∈ limitBad D a n i j}) := by
      apply Finset.sum_le_sum
      intro n _
      exact measureReal_biUnion_finset_le _ _
    _ ≤ ∑ n ∈ Finset.range ((a + 1) ^ 4), ∑ i ∈ Finset.range ((a + 1) ^ 4 + 1),
        ∑ j ∈ Finset.range ((a + 1) ^ 4 + 1),
          remyProcessLaw.real {ω | a ^ 4 ≤ n + 1 ∧ n + 1 < (a + 1) ^ 4 ∧
            i ≤ n + 1 ∧ j ≤ n + 1 ∧ ω ∈ limitBad D a n i j} := by
      apply Finset.sum_le_sum
      intro n _
      apply Finset.sum_le_sum
      intro i _
      exact measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _n ∈ Finset.range ((a + 1) ^ 4), ∑ _i ∈ Finset.range ((a + 1) ^ 4 + 1),
        ∑ _j ∈ Finset.range ((a + 1) ^ 4 + 1), ((4 : ℝ)⁻¹) ^ a := by
      apply Finset.sum_le_sum
      intro n _
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i ≤ n + 1 ∧ j ≤ n + 1
      · exact (measureReal_mono (fun ω hω => hω.2.2.2.2)).trans
          (hbound n i j (by omega) (by omega))
      · have hempty : {ω | a ^ 4 ≤ n + 1 ∧ n + 1 < (a + 1) ^ 4 ∧ i ≤ n + 1 ∧ j ≤ n + 1 ∧
            ω ∈ limitBad D a n i j} = ∅ :=
          Set.eq_empty_of_forall_notMem fun ω hω => hij ⟨hω.2.2.1, hω.2.2.2.1⟩
        rw [hempty, measureReal_empty]
        positivity
    _ = blockBound a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp [blockBound]
      push_cast
      ring

private theorem summable_blockBound : Summable blockBound := by
  have hs0 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 12
    (by norm_num : ‖(4 : ℝ)⁻¹‖ < 1)
  have hs1 := hs0.comp_injective (add_left_injective 1)
  have hs := hs1.mul_left 16
  apply Summable.of_nonneg_of_le (g := blockBound) (fun a => by unfold blockBound; positivity) _ hs
  intro a
  have hM : (1 : ℝ) ≤ (((a + 1) ^ 4 : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow 4 (a + 1) (Nat.succ_pos a)
  calc
    blockBound a ≤ (((a + 1) ^ 4 : ℕ) : ℝ) *
        (2 * (((a + 1) ^ 4 : ℕ) : ℝ)) ^ 2 * ((4 : ℝ)⁻¹) ^ a := by
      have hMadd : (((a + 1) ^ 4 + 1 : ℕ) : ℝ) ≤ 2 * (((a + 1) ^ 4 : ℕ) : ℝ) := by
        have hcast : (((a + 1) ^ 4 + 1 : ℕ) : ℝ) = (((a + 1) ^ 4 : ℕ) : ℝ) + 1 := by push_cast; rfl
        rw [hcast]
        linarith
      dsimp [blockBound]
      gcongr
    _ = 16 * ((fun n : ℕ => (n : ℝ) ^ 12 * ((4 : ℝ)⁻¹) ^ n) ∘ fun x => x + 1) a := by
      simp only [Function.comp_apply]
      rw [pow_succ ((4 : ℝ)⁻¹) a]
      push_cast
      ring

private def blockIndex (n : ℕ) : ℕ := Nat.sqrt (Nat.sqrt (n + 1))

private theorem blockIndex_pow_le (n : ℕ) : blockIndex n ^ 4 ≤ n + 1 := by
  calc
    blockIndex n ^ 4 = (blockIndex n ^ 2) ^ 2 := by ring
    _ ≤ (Nat.sqrt (n + 1)) ^ 2 := Nat.pow_le_pow_left (Nat.sqrt_le' (Nat.sqrt (n + 1))) 2
    _ ≤ n + 1 := Nat.sqrt_le' (n + 1)

private theorem blockIndex_lt_succ_pow (n : ℕ) : n + 1 < (blockIndex n + 1) ^ 4 := by
  have h₁ : Nat.sqrt (n + 1) < (blockIndex n + 1) ^ 2 := Nat.lt_succ_sqrt' (Nat.sqrt (n + 1))
  have h₂ : n + 1 < (Nat.sqrt (n + 1) + 1) ^ 2 := Nat.lt_succ_sqrt' (n + 1)
  calc
    n + 1 < (Nat.sqrt (n + 1) + 1) ^ 2 := h₂
    _ ≤ ((blockIndex n + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h₁ 2
    _ = (blockIndex n + 1) ^ 4 := by ring

private theorem tendsto_blockIndex : Tendsto blockIndex atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b ^ 4)] with n hn
  apply Nat.le_sqrt'.2
  apply Nat.le_sqrt'.2
  calc
    (b ^ 2) ^ 2 = b ^ 4 := by ring
    _ ≤ n := hn
    _ ≤ n + 1 := by omega

private noncomputable def remainder (n : ℕ) : ℝ := 4 * ((blockIndex n : ℝ)⁻¹)

private theorem tendsto_remainder : Tendsto remainder atTop (𝓝 0) := by
  have hb : Tendsto (fun n => (blockIndex n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_blockIndex
  have hinv : Tendsto (fun n => ((blockIndex n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hb
  have h := hinv.const_mul 4
  rw [mul_zero] at h
  exact h

/-- All current label distances are eventually controlled by their limits, with a
deterministic error tending to zero. -/
theorem exists_uniform_bound : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ D : ((n : ℕ) → Marchal.State (n + 1)) → ℕ → ℕ → ℝ, Measurable D → IsLimitMatrix D →
      ∀ᵐ ω ∂remyProcessLaw, ∀ᶠ n in atTop, ∀ i j, i ≤ n + 1 → j ≤ n + 1 →
        scaledDist ω n i j ≤ 4 * D ω i j + δ n := by
  refine ⟨remainder, tendsto_remainder, fun D _ hD => ?_⟩
  have hbound (a n i j : ℕ) (hi : i < n + 2) (hj : j < n + 2) :
      remyProcessLaw.real (limitBad D a n i j) ≤ ((4 : ℝ)⁻¹) ^ a :=
    measureReal_limitBad D a n i j hi hj (hD.mono fun ω hω => hω i j)
  have hsum : (∑' a, remyProcessLaw (blockBad D a)) ≠ ∞ := by
    apply ne_top_of_le_ne_top summable_blockBound.tsum_ofReal_ne_top
    apply ENNReal.tsum_le_tsum
    intro a
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (measureReal_blockBad D a (hbound a))
  filter_upwards [ae_eventually_notMem hsum, hD] with ω hω hDω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  filter_upwards [tendsto_blockIndex.eventually_ge_atTop N,
    tendsto_blockIndex.eventually_ge_atTop 1] with n hn ha i j hi hj
  let a := blockIndex n
  have ha' : 1 ≤ a := ha
  have hblock : a ^ 4 ≤ n + 1 := blockIndex_pow_le n
  have hnext : n + 1 < (a + 1) ^ 4 := blockIndex_lt_succ_pow n
  have hnot : ω ∉ blockBad D a := hN a hn
  by_cases hlarge : 4 * a ≤ stateDist (ω n) i j
  · have hle : scaledDist ω n i j ≤ 4 * D ω i j := by
      apply le_of_not_gt
      intro hlt
      apply hnot
      simp only [blockBad, Set.mem_iUnion]
      exact ⟨n, Finset.mem_range.mpr (by omega), i, Finset.mem_range.mpr (by omega),
        j, Finset.mem_range.mpr (by omega), hblock, hnext, hi, hj, hlarge, hlt⟩
    have hD0 : 0 ≤ D ω i j := (hDω i j).1
    have hr0 : 0 ≤ remainder n := by unfold remainder; positivity
    linarith
  · have hroot : (a : ℝ) ^ 2 ≤ Real.sqrt (n + 1) := by
      apply Real.le_sqrt_of_sq_le
      have hb : (a ^ 2) ^ 2 ≤ n + 1 := by
        calc
          (a ^ 2) ^ 2 = a ^ 4 := by ring
          _ ≤ n + 1 := hblock
      exact_mod_cast hb
    have haR : (0 : ℝ) < a := by exact_mod_cast ha'
    have hsqrt : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.2 (by positivity)
    have hnum : (stateDist (ω n) i j : ℝ) < 4 * a := by exact_mod_cast (Nat.lt_of_not_ge hlarge)
    have hscaled : scaledDist ω n i j < 4 * a / Real.sqrt (n + 1) := by
      dsimp [scaledDist]
      exact div_lt_div_of_pos_right hnum hsqrt
    have hrem : 4 * a / Real.sqrt (n + 1) ≤ remainder n := by
      rw [div_le_iff₀ hsqrt]
      change 4 * (a : ℝ) ≤ remainder n * Real.sqrt (n + 1)
      calc
        4 * (a : ℝ) = (4 * ((a : ℝ)⁻¹)) * (a : ℝ) ^ 2 := by field_simp
        _ ≤ (4 * ((a : ℝ)⁻¹)) * Real.sqrt (n + 1) := by
          exact mul_le_mul_of_nonneg_left hroot (by positivity)
        _ = remainder n * Real.sqrt (n + 1) := rfl
    have hD0 : 0 ≤ D ω i j := (hDω i j).1
    linarith

end PreferentialAttachmentSeed.Remy
