/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Remy.Distance
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Martingale.Convergence

/-!
# Almost sure convergence of the rescaled distances
-/

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.ContinuumTrees.FiniteTree BGW.ContinuumTrees.LeafMeasure BGW.RandomGrowth
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal BGW.RandomGrowth
attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.remyStateMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSingletonClass
  BGW.RandomGrowth.remyStateFinite
namespace PreferentialAttachmentSeed.Remy

private noncomputable def factorialMoment (b i j n : ℕ)
    (ω : (n : ℕ) → Marchal.State (n + 1)) : ℝ :=
  if n < b then 0 else
    (stateDist (ω n) i j : ℝ) * ((stateDist (ω n) i j : ℝ) + 1) / (2 * n + 1)

private theorem factorialMoment_nonneg (b i j n : ℕ)
    (ω : (n : ℕ) → Marchal.State (n + 1)) : 0 ≤ factorialMoment b i j n ω := by
  unfold factorialMoment
  split_ifs <;> positivity

private theorem stronglyAdapted_factorialMoment (b i j : ℕ) :
    StronglyAdapted (Filtration.piLE (X := fun n : ℕ => Marchal.State (n + 1)))
      (factorialMoment b i j) := by
  intro n
  apply Measurable.stronglyMeasurable
  rw [Filtration.piLE_eq_comap_frestrictLe]
  have hcoord : Measurable[MeasurableSpace.pi.comap (Preorder.frestrictLe n)]
      (fun ω : (n : ℕ) → Marchal.State (n + 1) => ω n) := by
    have h := (measurable_pi_apply (X := fun i : Finset.Iic n => Marchal.State ((i : ℕ) + 1))
      ⟨n, by simp⟩).comp
        (comap_measurable (Preorder.frestrictLe (π := fun n : ℕ => Marchal.State (n + 1)) n))
    convert h using 1
    funext ω
    rfl
  have hdist : Measurable[MeasurableSpace.pi.comap (Preorder.frestrictLe n)]
      (fun ω : (n : ℕ) → Marchal.State (n + 1) => (stateDist (ω n) i j : ℝ)) :=
    (measurable_of_countable (fun s : Marchal.State (n + 1) =>
      (stateDist s i j : ℝ))).comp hcoord
  unfold factorialMoment
  split
  · exact measurable_const
  · exact (hdist.mul (hdist.add measurable_const)).div measurable_const

private theorem integrable_factorialMoment (b i j n : ℕ) :
    Integrable (factorialMoment b i j n) remyProcessLaw := by
  let F : Marchal.State (n + 1) → ℝ := fun s =>
    if n < b then 0 else (stateDist s i j : ℝ) * ((stateDist s i j : ℝ) + 1) / (2 * n + 1)
  have hF : factorialMoment b i j n = fun ω => F (ω n) := rfl
  rw [hF]
  apply memLp_one_iff_integrable.mp
  obtain ⟨B, hB⟩ := (Set.finite_range (fun s => ‖F s‖)).bddAbove
  exact MemLp.of_bound
    ((measurable_of_countable F).comp (measurable_pi_apply n)).aestronglyMeasurable B
    (Eventually.of_forall fun ω => hB ⟨ω n, rfl⟩)

private theorem setIntegral_factorialMoment_succ (b i j n : ℕ)
    (hi : i ≤ b) (hj : j ≤ b) (hbn : b ≤ n) (s : Set ((n : ℕ) → Marchal.State (n + 1)))
    (hs : MeasurableSet[Filtration.piLE (X := fun n : ℕ => Marchal.State (n + 1)) n] s) :
    ∫ ω in s, factorialMoment b i j n ω ∂remyProcessLaw =
      ∫ ω in s, factorialMoment b i j (n + 1) ω ∂remyProcessLaw := by
  rw [Filtration.piLE_eq_comap_frestrictLe, MeasurableSpace.measurableSet_comap] at hs
  obtain ⟨A, hA, rfl⟩ := hs
  let e : ((m : Fin (n + 1)) → Marchal.State ((m : ℕ) + 1)) →
      ((m : Finset.Iic n) → Marchal.State ((m : ℕ) + 1)) := fun h m =>
    h ⟨m, Nat.lt_succ_of_le (Finset.mem_Iic.mp m.property)⟩
  let H : ((m : Fin (n + 1)) → Marchal.State ((m : ℕ) + 1)) → ℝ :=
    (e ⁻¹' A).indicator 1
  have hH (ω : (n : ℕ) → Marchal.State (n + 1)) :
      H (remyHistory n ω) = (Preorder.frestrictLe n ⁻¹' A).indicator 1 ω := by
    change (if e (remyHistory n ω) ∈ A then (1 : ℝ) else 0) =
      if Preorder.frestrictLe n ω ∈ A then 1 else 0
    rfl
  have hs0 : MeasurableSet (Preorder.frestrictLe n ⁻¹' A) :=
    (Preorder.measurable_frestrictLe (X := fun n : ℕ => Marchal.State (n + 1)) n) hA
  have hind (F : ((n : ℕ) → Marchal.State (n + 1)) → ℝ) :
      (Preorder.frestrictLe n ⁻¹' A).indicator F =
        fun ω => H (remyHistory n ω) * F ω := by
    funext ω
    by_cases hmem : ω ∈ Preorder.frestrictLe n ⁻¹' A
    · rw [Set.indicator_of_mem hmem]
      have h1 : H (remyHistory n ω) = 1 := by rw [hH]; simp [hmem]
      rw [h1, one_mul]
    · rw [Set.indicator_of_notMem hmem]
      have h0 : H (remyHistory n ω) = 0 := by rw [hH]; simp [hmem]
      rw [h0, zero_mul]
  rw [← integral_indicator hs0, ← integral_indicator hs0, hind, hind]
  have hnext := integral_next n i j (by omega) (by omega) H
    (fun x : ℕ => (x : ℝ) * ((x : ℝ) + 1))
  simp only [Nat.cast_add, Nat.cast_one] at hnext
  have hn : ¬n < b := Nat.not_lt.mpr hbn
  have hns : ¬n + 1 < b := Nat.not_lt.mpr (hbn.trans (Nat.le_succ n))
  simp only [factorialMoment, hn, hns, ↓reduceIte]
  have hd : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hd' : (2 * ((n : ℝ) + 1) + 1) ≠ 0 := by positivity
  calc
    _ = ((2 * (n : ℝ) + 1))⁻¹ * ∫ ω, H (remyHistory n ω) *
        ((stateDist (ω n) i j : ℝ) * ((stateDist (ω n) i j : ℝ) + 1)) ∂remyProcessLaw := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ω
      ring
    _ = ((2 * ((n : ℝ) + 1) + 1))⁻¹ * ∫ ω, H (remyHistory n ω) *
        ((stateDist (ω (n + 1)) i j : ℝ) * ((stateDist (ω (n + 1)) i j : ℝ) + 1))
        ∂remyProcessLaw := by
      rw [hnext, ← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ω
      field_simp
      ring
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ω
      norm_num only [Nat.cast_add, Nat.cast_one]
      ring

private theorem integral_factorialMoment (b i j n : ℕ) (hi : i ≤ b) (hj : j ≤ b)
    (hbn : b ≤ n) :
    ∫ ω, factorialMoment b i j n ω ∂remyProcessLaw =
      ∫ ω, factorialMoment b i j b ω ∂remyProcessLaw := by
  induction n, hbn using Nat.le_induction with
  | base => rfl
  | succ n hbn ih =>
    rw [← ih]
    have h := setIntegral_factorialMoment_succ b i j n hi hj hbn Set.univ MeasurableSet.univ
    exact (by simpa only [Measure.restrict_univ] using h.symm)

private theorem submartingale_factorialMoment (b i j : ℕ) (hi : i ≤ b) (hj : j ≤ b) :
    Submartingale (factorialMoment b i j)
      (Filtration.piLE (X := fun n : ℕ => Marchal.State (n + 1))) remyProcessLaw := by
  apply submartingale_of_setIntegral_le_succ (stronglyAdapted_factorialMoment b i j)
    (integrable_factorialMoment b i j)
  intro n s hs
  by_cases hbn : b ≤ n
  · exact (setIntegral_factorialMoment_succ b i j n hi hj hbn s hs).le
  · have hnb : n < b := Nat.lt_of_not_ge hbn
    calc
      ∫ ω in s, factorialMoment b i j n ω ∂remyProcessLaw = 0 := by
        simp [factorialMoment, hnb]
      _ ≤ ∫ ω in s, factorialMoment b i j (n + 1) ω ∂remyProcessLaw :=
        integral_nonneg fun ω => factorialMoment_nonneg b i j (n + 1) ω

private theorem eLpNorm_factorialMoment (b i j n : ℕ) :
    eLpNorm (factorialMoment b i j n) 1 remyProcessLaw =
      ENNReal.ofReal (∫ ω, factorialMoment b i j n ω ∂remyProcessLaw) := by
  rw [eLpNorm_one_eq_lintegral_enorm (integrable_factorialMoment b i j n).aestronglyMeasurable]
  simp_rw [← ofReal_norm, Real.norm_of_nonneg (factorialMoment_nonneg b i j n _)]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_factorialMoment b i j n)
    (Eventually.of_forall fun ω => factorialMoment_nonneg b i j n ω)).symm

private theorem ae_tendsto_factorialMoment (i j : ℕ) :
    ∀ᵐ ω ∂remyProcessLaw, ∃ c : ℝ, Tendsto
      (fun n => factorialMoment (max i j) i j n ω) atTop (𝓝 c) := by
  let b := max i j
  have hsub := submartingale_factorialMoment b i j (le_max_left _ _) (le_max_right _ _)
  let R : ℝ≥0 := ⟨∫ ω, factorialMoment b i j b ω ∂remyProcessLaw,
    integral_nonneg fun ω => factorialMoment_nonneg b i j b ω⟩
  apply hsub.exists_ae_tendsto_of_bdd (R := R)
  intro n
  by_cases hnb : n < b
  · have hzero : factorialMoment b i j n = 0 := by
      funext ω
      simp [factorialMoment, hnb]
    rw [hzero, eLpNorm_zero]
    positivity
  · rw [eLpNorm_factorialMoment, integral_factorialMoment b i j n
      (le_max_left _ _) (le_max_right _ _) (Nat.le_of_not_gt hnb)]
    rw [← ENNReal.ofReal_coe_nnreal]
    exact le_rfl

private theorem scaledDist_eq_sqrt (b i j n : ℕ) (hbn : b ≤ n)
    (ω : (n : ℕ) → Marchal.State (n + 1)) :
    scaledDist ω n i j =
      Real.sqrt (((2 * (n : ℝ) + 1) / (n + 1)) * factorialMoment b i j n ω +
        1 / (4 * (n + 1))) - 1 / (2 * Real.sqrt (n + 1)) := by
  have hn : ¬n < b := Nat.not_lt.mpr hbn
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hD : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hq : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 hN
  have hqsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hN.le
  simp only [factorialMoment, hn, ↓reduceIte]
  have hsq : ((2 * (n : ℝ) + 1) / (n + 1)) *
        ((stateDist (ω n) i j : ℝ) * ((stateDist (ω n) i j : ℝ) + 1) / (2 * n + 1)) +
        1 / (4 * (n + 1)) =
      (((stateDist (ω n) i j : ℝ) + 1 / 2) / Real.sqrt (n + 1)) ^ 2 := by
    field_simp
    nlinarith [hqsq]
  rw [hsq, Real.sqrt_sq (by positivity)]
  unfold scaledDist
  norm_num only [Nat.cast_add, Nat.cast_one]
  ring

private theorem ae_tendsto_scaledDist (i j : ℕ) :
    ∀ᵐ ω ∂remyProcessLaw, ∃ c : ℝ, Tendsto (fun n => scaledDist ω n i j) atTop (𝓝 c) := by
  filter_upwards [ae_tendsto_factorialMoment i j] with ω hω
  obtain ⟨c, hc⟩ := hω
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    apply h.congr'
    filter_upwards with n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN
  have hratio : Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) / (n + 1)) atTop (𝓝 2) := by
    have h : Tendsto (fun n : ℕ => (2 : ℝ) - ((n : ℝ) + 1)⁻¹) atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub hinv
    have heq : (fun n : ℕ => (2 : ℝ) - ((n : ℝ) + 1)⁻¹) =ᶠ[atTop]
        (fun n : ℕ => (2 * (n : ℝ) + 1) / (n + 1)) := by
      filter_upwards with n
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    simpa only [sub_zero] using h.congr' heq
  have hsmall : Tendsto (fun n : ℕ => 1 / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    convert hinv.const_mul (1 / 4 : ℝ) using 1 <;> simp [div_eq_mul_inv, mul_comm]
  have hsqrtTop : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hN
  have hlast : Tendsto (fun n : ℕ => 1 / (2 * Real.sqrt ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hi := tendsto_inv_atTop_zero.comp hsqrtTop
    convert hi.const_mul (1 / 2 : ℝ) using 1 <;> simp [div_eq_mul_inv, mul_comm]
  have harg : Tendsto (fun n : ℕ => ((2 * (n : ℝ) + 1) / (n + 1)) *
      factorialMoment (max i j) i j n ω + 1 / (4 * (n + 1))) atTop (𝓝 (2 * c)) := by
    simpa only [add_zero] using (hratio.mul hc).add hsmall
  have hsqrt := (Real.continuous_sqrt.tendsto (2 * c)).comp harg
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (((2 * (n : ℝ) + 1) / (n + 1)) *
      factorialMoment (max i j) i j n ω + 1 / (4 * (n + 1))) -
        1 / (2 * Real.sqrt (n + 1))) atTop (𝓝 (Real.sqrt (2 * c))) := by
    have heq : (fun n : ℕ => (Real.sqrt ∘ fun n : ℕ =>
        ((2 * (n : ℝ) + 1) / (n + 1)) * factorialMoment (max i j) i j n ω +
          1 / (4 * (n + 1))) n - 1 / (2 * Real.sqrt (n + 1))) =ᶠ[atTop]
      (fun n : ℕ => Real.sqrt (((2 * (n : ℝ) + 1) / (n + 1)) *
        factorialMoment (max i j) i j n ω + 1 / (4 * (n + 1))) -
          1 / (2 * Real.sqrt (n + 1))) := by
      filter_upwards with n
      rfl
    simpa only [sub_zero] using (hsqrt.sub hlast).congr' heq
  refine ⟨Real.sqrt (2 * c), ?_⟩
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (max i j)] with n hn
  exact (scaledDist_eq_sqrt (max i j) i j n hn ω).symm

private theorem measurable_scaledDist (n i j : ℕ) :
    Measurable (fun ω : (n : ℕ) → Marchal.State (n + 1) => scaledDist ω n i j) := by
  exact ((measurable_of_countable
    (fun s : Marchal.State (n + 1) => (stateDist s i j : ℝ))).comp
      (measurable_pi_apply n)).div measurable_const

/-- The rescaled distances have a measurable, almost surely nonnegative limit
matrix. -/
theorem exists_limitMatrix : ∃ D : ((n : ℕ) → Marchal.State (n + 1)) → ℕ → ℕ → ℝ,
    Measurable D ∧ IsLimitMatrix D := by
  have hlim : ∀ i j, ∃ L : ((n : ℕ) → Marchal.State (n + 1)) → ℝ,
      Measurable L ∧ ∀ᵐ ω ∂remyProcessLaw,
        Tendsto (fun n => scaledDist ω n i j) atTop (𝓝 (L ω)) := by
    intro i j
    exact measurable_limit_of_tendsto_metrizable_ae
      (fun n => (measurable_scaledDist n i j).aemeasurable) (ae_tendsto_scaledDist i j)
  let L : ℕ → ℕ → ((n : ℕ) → Marchal.State (n + 1)) → ℝ := fun i j => (hlim i j).choose
  have hconv : ∀ᵐ ω ∂remyProcessLaw, ∀ i j,
      Tendsto (fun n => scaledDist ω n i j) atTop (𝓝 (L i j ω)) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact (hlim i j).choose_spec.2
  have hnonneg : ∀ᵐ ω ∂remyProcessLaw, ∀ i j, 0 ≤ L i j ω := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    filter_upwards [(hlim i j).choose_spec.2] with ω hω
    exact ge_of_tendsto' hω fun n => by unfold scaledDist; positivity
  refine ⟨fun ω i j => L i j ω, ?_, ?_⟩
  · rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    exact (hlim i j).choose_spec.1
  · filter_upwards [hconv, hnonneg] with ω hω hω'
    intro i j
    exact ⟨hω' i j, hω i j⟩

end PreferentialAttachmentSeed.Remy
