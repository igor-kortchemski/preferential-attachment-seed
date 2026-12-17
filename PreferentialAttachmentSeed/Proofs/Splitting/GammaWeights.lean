/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Star
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.Order.ProjIcc

/-!
# Normalized Gamma weights

This file proves the positivity of normalized Gamma variables and the prediction rule for their
mixed moments.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open scoped ENNReal NNReal unitInterval BoundedContinuousFunction

namespace PreferentialAttachmentSeed.Splitting

/-- The law of independent Gamma variables of parameter `1/2`, one for each colour. -/
noncomputable def gammaLaw (C : Type*) [Fintype C] : Measure (C → ℝ) :=
  Measure.pi fun _ => gammaMeasure (1 / 2) 1

/-- Gamma variables divided by their sum. -/
noncomputable def gammaWeight {C : Type*} [Fintype C] (g : C → ℝ) (c : C) : ℝ :=
  g c / ∑ c', g c'

private instance gammaHalf_isProbabilityMeasure :
    IsProbabilityMeasure (gammaMeasure (1 / 2) 1) :=
  isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one

private theorem gammaHalf_singleton (x : ℝ) : gammaMeasure (1 / 2) 1 {x} = 0 := by
  simp [gammaMeasure]

/-- The product of one-dimensional probability measures is a probability measure. -/
theorem isProbabilityMeasure_gammaLaw (C : Type*) [Fintype C] : IsProbabilityMeasure (gammaLaw C) := by
  change IsProbabilityMeasure (Measure.pi fun _ : C => gammaMeasure (1 / 2) 1)
  infer_instance

/-- Every normalized weight is measurable, including at the possible division by zero. -/
@[fun_prop] theorem measurable_gammaWeight {C : Type*} [Fintype C] (c : C) :
    Measurable fun g : C → ℝ => gammaWeight g c := by
  unfold gammaWeight
  fun_prop

private theorem ae_gamma_pos (C : Type*) [Fintype C] (c : C) :
    ∀ᵐ g ∂gammaLaw C, 0 < g c := by
  have hnonneg : ∀ᵐ x ∂gammaMeasure (1 / 2) 1, 0 ≤ x := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬0 ≤ x} = Iio 0 := by ext x; simp
    rw [hset, gammaMeasure, withDensity_apply _ measurableSet_Iio]
    exact setLIntegral_eq_zero measurableSet_Iio fun x hx => gammaPDF_of_neg hx
  have hne : ∀ᵐ x ∂gammaMeasure (1 / 2) 1, x ≠ 0 :=
    compl_mem_ae_iff.mpr (gammaHalf_singleton 0)
  filter_upwards [(measurePreserving_eval (fun _ : C => gammaMeasure (1 / 2) 1)
      c).quasiMeasurePreserving.ae hnonneg,
    (measurePreserving_eval (fun _ : C => gammaMeasure (1 / 2) 1)
      c).quasiMeasurePreserving.ae hne] with g hg hne
  exact lt_of_le_of_ne hg (Ne.symm hne)

/-- Almost surely, the Gamma variables and their normalized weights are positive and
the normalized weights sum to one. -/
theorem ae_gammaWeight (C : Type*) [Fintype C] [Nonempty C] :
    ∀ᵐ g ∂gammaLaw C, (∀ c, 0 < g c) ∧ (∀ c, 0 < gammaWeight g c) ∧ ∑ c, gammaWeight g c = 1 := by
  filter_upwards [ae_all_iff.mpr (ae_gamma_pos C)] with g hg
  have hsum : 0 < ∑ c, g c := Finset.sum_pos (fun c _ => hg c) Finset.univ_nonempty
  refine ⟨hg, fun c => div_pos (hg c) hsum, ?_⟩
  simp_rw [gammaWeight, ← Finset.sum_div]
  exact div_self hsum.ne'

private theorem lintegral_gamma_pos (a r : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂gammaMeasure a r) = ∫⁻ x in Ioi 0, gammaPDF a r x * f x := by
  have hd : Measurable (gammaPDF a r) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hd hf]
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi]
  have hz : (∫⁻ x in Iic 0, gammaPDF a r x * f x) = 0 := by
    rw [← Iio_union_Icc_eq_Iic (le_refl (0 : ℝ)), lintegral_union measurableSet_Icc]
    · simp only [Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul,
        lintegral_zero_measure, add_zero]
      rw [setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Iio]
      · exact lintegral_zero
      · intro x hx
        dsimp only
        rw [gammaPDF_of_neg hx, zero_mul]
    · exact disjoint_left.mpr fun x hx hy => (not_le_of_gt hx) hy.1
  simp only [Pi.mul_apply, hz, add_zero]

private theorem lintegral_gamma_pow_exp {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (m : ℕ) :
    (∫⁻ x, ENNReal.ofReal (x ^ m * Real.exp (-(t * x))) ∂gammaMeasure a 1) =
      ENNReal.ofReal (Real.Gamma (a + m) / Real.Gamma a * (1 + t) ^ (-(a + m))) := by
  have htpos : 0 < 1 + t := by linarith
  have hm : 0 < a + (m : ℝ) := by positivity
  have hconst : 0 ≤ Real.Gamma (a + m) / Real.Gamma a * (1 + t) ^ (-(a + m)) := by
    positivity
  have hdensity (x : ℝ) (hx : 0 < x) :
      gammaPDF a 1 x * ENNReal.ofReal (x ^ m * Real.exp (-(t * x))) =
        ENNReal.ofReal (Real.Gamma (a + m) / Real.Gamma a * (1 + t) ^ (-(a + m))) *
          gammaPDF (a + m) (1 + t) x := by
    rw [gammaPDF_of_nonneg hx.le, gammaPDF_of_nonneg hx.le,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hconst]
    congr 1
    simp only [Real.one_rpow, one_div, one_mul]
    rw [Real.rpow_neg htpos.le, ← Real.rpow_natCast]
    have hp : x ^ (a - 1) * x ^ (m : ℝ) = x ^ (a + (m : ℝ) - 1) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have he : Real.exp (-x) * Real.exp (-(x * t)) =
        Real.exp (-(x * (1 + t))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    field_simp [ne_of_gt (Real.Gamma_pos_of_pos ha), ne_of_gt (Real.Gamma_pos_of_pos hm),
      ne_of_gt (Real.rpow_pos_of_pos htpos (a + m))]
    calc
      _ = (x ^ (a - 1) * x ^ (m : ℝ)) *
          (Real.exp (-x) * Real.exp (-(x * t))) := by ring
      _ = _ := by rw [hp, he]
  rw [lintegral_gamma_pos _ _ _ (by fun_prop)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hdensity]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hnorm : (∫⁻ x in Ioi 0, gammaPDF (a + m) (1 + t) x) = 1 := by
    have h := lintegral_gamma_pos (a + m) (1 + t) (fun _ => 1) measurable_const
    simp only [mul_one] at h
    rw [← h]
    let gammaWeighted_probability : IsProbabilityMeasure (gammaMeasure (a + m) (1 + t)) :=
      isProbabilityMeasure_gammaMeasure hm htpos
    simp
  rw [hnorm, mul_one]

private theorem inverse_nat_power {S : ℝ} (hS : 0 < S) {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (S ^ (-(n : ℝ))) = ENNReal.ofReal (1 / Real.Gamma n) *
      ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ ((n : ℝ) - 1) * Real.exp (-(S * t))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let f : ℝ → ℝ := fun t => t ^ ((n : ℝ) - 1) * Real.exp (-(S * t))
  have hf : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)).le
  have hvalue : (∫ t in Ioi 0, f t) = (1 / S) ^ (n : ℝ) * Real.Gamma n :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi hnR hS
  have hne : (∫ t in Ioi 0, f t) ≠ 0 := by rw [hvalue]; positivity
  have hi : Integrable f (volume.restrict (Ioi 0)) := Integrable.of_integral_ne_zero hne
  have htop : (∫⁻ t in Ioi 0, ENNReal.ofReal (f t)) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable hf).2 hi
  have hlin : (∫⁻ t in Ioi 0, ENNReal.ofReal (f t)) =
      ENNReal.ofReal ((1 / S) ^ (n : ℝ) * Real.Gamma n) := by
    rw [← hvalue, integral_eq_lintegral_of_nonneg_ae hf hi.aestronglyMeasurable]
    exact (ENNReal.ofReal_toReal htop).symm
  change ENNReal.ofReal (S ^ (-(n : ℝ))) = ENNReal.ofReal (1 / Real.Gamma n) *
    ∫⁻ t in Ioi 0, ENNReal.ofReal (f t)
  rw [hlin, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.rpow_neg hS.le, Real.div_rpow zero_le_one hS.le, Real.one_rpow, one_div]
  field_simp [ne_of_gt (Real.Gamma_pos_of_pos hnR)]

private theorem integrable_gamma_moment {C : Type*} [Fintype C] [Nonempty C] (r : C → ℕ) :
    Integrable (fun g => ∏ d, gammaWeight g d ^ r d) (gammaLaw C) := by
  let gammaLaw_probability : IsProbabilityMeasure (gammaLaw C) := isProbabilityMeasure_gammaLaw C
  apply Integrable.of_bound (by measurability) 1
  filter_upwards [ae_gammaWeight C] with g hg
  have hle (c : C) : gammaWeight g c ≤ 1 := by
    rw [← hg.2.2]
    exact Finset.single_le_sum (fun d _ => (hg.2.1 d).le) (Finset.mem_univ c)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun c _ => pow_nonneg (hg.2.1 c).le _)]
  exact Finset.prod_le_one₀ (fun c _ => pow_nonneg (hg.2.1 c).le _)
    (fun c _ => pow_le_one₀ (hg.2.1 c).le (hle c))

private theorem iIndep_gammaLaw (C : Type*) [Fintype C] :
    iIndepFun (fun (c : C) (g : C → ℝ) => g c) (gammaLaw C) := by
  let gammaHalf_probability (c : C) : IsProbabilityMeasure (gammaMeasure (1 / 2) 1) :=
    gammaHalf_isProbabilityMeasure
  change iIndepFun (fun (c : C) (g : C → ℝ) => g c)
    (Measure.pi fun _ : C => gammaMeasure (1 / 2) 1)
  rw [← Measure.infinitePi_eq_pi]
  exact iIndepFun_infinitePi fun _ => measurable_id

private theorem lintegral_eval_gammaLaw {C : Type*} [Fintype C] (c : C)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ g, f (g c) ∂gammaLaw C) = ∫⁻ x, f x ∂gammaMeasure (1 / 2) 1 := by
  rw [← lintegral_map hf (measurable_pi_apply c)]
  exact congrArg (fun μ : Measure ℝ => ∫⁻ x, f x ∂μ)
    (measurePreserving_eval (fun _ : C => gammaMeasure (1 / 2) 1) c).map_eq

private noncomputable def gammaRatio (m : ℕ) : ℝ :=
  Real.Gamma (1 / 2 + m) / Real.Gamma (1 / 2)

private theorem gammaRatio_pos (m : ℕ) : 0 < gammaRatio m := by
  unfold gammaRatio
  positivity

private theorem lintegral_product_gamma {C : Type*} [Fintype C] (r : C → ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ g, ∏ d, ENNReal.ofReal (g d ^ r d * Real.exp (-(t * g d))) ∂gammaLaw C) =
      ENNReal.ofReal (∏ d, gammaRatio (r d) * (1 + t) ^ (-(1 / 2 + (r d : ℝ)))) := by
  let X : C → (C → ℝ) → ℝ≥0∞ := fun d g =>
    ENNReal.ofReal (g d ^ r d * Real.exp (-(t * g d)))
  have hm (d : C) : Measurable (X d) := by fun_prop
  have hi : iIndepFun X (gammaLaw C) := by
    simpa only [X, Function.comp_def] using (iIndep_gammaLaw C).comp
      (fun d x => ENNReal.ofReal (x ^ r d * Real.exp (-(t * x)))) (fun d => by fun_prop)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ X hi hm]
  have heval (d : C) : (∫⁻ g, X d g ∂gammaLaw C) =
      ENNReal.ofReal (gammaRatio (r d) * (1 + t) ^ (-(1 / 2 + (r d : ℝ)))) := by
    rw [lintegral_eval_gammaLaw d (fun x => ENNReal.ofReal (x ^ r d * Real.exp (-(t * x))))
      (by fun_prop)]
    convert lintegral_gamma_pow_exp (a := 1 / 2) (by norm_num) ht (r d) using 1;
      simp only [gammaRatio]
  simp_rw [heval]
  rw [ENNReal.ofReal_prod_of_nonneg]
  intro d _
  exact mul_nonneg (gammaRatio_pos _).le (Real.rpow_nonneg (by linarith) _)

private noncomputable def momentCommon (C : Type*) [Fintype C] (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / Real.Gamma n) *
    ∫⁻ t in Ioi 0, ENNReal.ofReal
      (t ^ ((n : ℝ) - 1) * (1 + t) ^ (-((Fintype.card C : ℝ) / 2 + n)))

private theorem ae_normalized_factor {C : Type*} [Fintype C] (r : C → ℕ)
    {n : ℕ} (hn : ∑ d, r d = n) (hnpos : 0 < n) :
    (fun g => ENNReal.ofReal (∏ d, gammaWeight g d ^ r d)) =ᵐ[gammaLaw C]
      fun g => ENNReal.ofReal (1 / Real.Gamma n) * ∫⁻ t in Ioi 0,
        ENNReal.ofReal (t ^ ((n : ℝ) - 1)) *
          ∏ d, ENNReal.ofReal (g d ^ r d * Real.exp (-(t * g d))) := by
  filter_upwards [ae_all_iff.mpr (ae_gamma_pos C)] with g hg
  have hS : 0 < ∑ d, g d := by
    by_cases h : IsEmpty C
    · have : n = 0 := by simpa using hn.symm
      omega
    · let _ : Nonempty C := not_isEmpty_iff.mp h
      exact Finset.sum_pos (fun c _ => hg c) Finset.univ_nonempty
  have hnorm : (∏ d, gammaWeight g d ^ r d) =
      (∏ d, g d ^ r d) * (∑ d, g d) ^ (-(n : ℝ)) := by
    calc
      _ = (∏ d, g d ^ r d) / (∑ d, g d) ^ n := by
        simp_rw [gammaWeight, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hn]
      _ = _ := by rw [Real.rpow_neg hS.le, Real.rpow_natCast]; rfl
  calc
    ENNReal.ofReal (∏ d, gammaWeight g d ^ r d) =
        ENNReal.ofReal ((∏ d, g d ^ r d) * (∑ d, g d) ^ (-(n : ℝ))) := by rw [hnorm]
    _ = ENNReal.ofReal (∏ d, g d ^ r d) *
        (ENNReal.ofReal (1 / Real.Gamma n) *
          ∫⁻ t in Ioi 0, ENNReal.ofReal
            (t ^ ((n : ℝ) - 1) * Real.exp (-((∑ d, g d) * t)))) := by
      rw [← inverse_nat_power hS hnpos, ← ENNReal.ofReal_mul
        (Finset.prod_nonneg fun d _ => pow_nonneg (hg d).le _)]
    _ = (ENNReal.ofReal (1 / Real.Gamma n) * ENNReal.ofReal (∏ d, g d ^ r d)) *
          ∫⁻ t in Ioi 0, ENNReal.ofReal
            (t ^ ((n : ℝ) - 1) * Real.exp (-((∑ d, g d) * t))) := by ring
    _ = (ENNReal.ofReal (1 / Real.Gamma n) * ENNReal.ofReal (∏ d, g d ^ r d)) *
          ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ ((n : ℝ) - 1)) *
            ENNReal.ofReal (Real.exp (-((∑ d, g d) * t))) := by
      congr 1
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
    _ = ENNReal.ofReal (1 / Real.Gamma n) *
          ∫⁻ t in Ioi 0, ENNReal.ofReal (∏ d, g d ^ r d) *
            (ENNReal.ofReal (t ^ ((n : ℝ) - 1)) *
              ENNReal.ofReal (Real.exp (-((∑ d, g d) * t)))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      ring
    _ = _ := by
      congr 1
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp only
      calc
        _ = ENNReal.ofReal (t ^ ((n : ℝ) - 1)) *
            (ENNReal.ofReal (∏ d, g d ^ r d) *
              ENNReal.ofReal (Real.exp (-((∑ d, g d) * t)))) := by ring
        _ = _ := by
          congr 1
          rw [← ENNReal.ofReal_mul
            (Finset.prod_nonneg fun d _ => pow_nonneg (hg d).le _),
            ← ENNReal.ofReal_prod_of_nonneg (fun d _ =>
              mul_nonneg (pow_nonneg (hg d).le _) (Real.exp_pos _).le)]
          congr 1
          rw [Finset.prod_mul_distrib, ← Real.exp_sum]
          congr 2
          rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro d _
          ring

private theorem lintegral_momentCommon {C : Type*} [Fintype C] (r : C → ℕ)
    {n : ℕ} (hn : ∑ d, r d = n) (hnpos : 0 < n) :
    (∫⁻ g, ENNReal.ofReal (∏ d, gammaWeight g d ^ r d) ∂gammaLaw C) =
      momentCommon C n * ENNReal.ofReal (∏ d, gammaRatio (r d)) := by
  let gammaLaw_probability : IsProbabilityMeasure (gammaLaw C) := isProbabilityMeasure_gammaLaw C
  have hfactor (t : ℝ) (ht : 0 < t) :
      (∏ d, gammaRatio (r d) * (1 + t) ^ (-(1 / 2 + (r d : ℝ)))) =
        (∏ d, gammaRatio (r d)) *
          (1 + t) ^ (-((Fintype.card C : ℝ) / 2 + n)) := by
    rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (by linarith : 0 < 1 + t)]
    congr 1
    have hnR : (∑ d, (r d : ℝ)) = (n : ℝ) := by exact_mod_cast hn
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [hnR]
    ring_nf
  rw [lintegral_congr_ae (ae_normalized_factor r hn hnpos)]
  unfold momentCommon
  calc
    _ = ENNReal.ofReal (1 / Real.Gamma n) * ∫⁻ g, (∫⁻ t in Ioi 0,
        ENNReal.ofReal (t ^ ((n : ℝ) - 1)) *
          ∏ d, ENNReal.ofReal (g d ^ r d * Real.exp (-(t * g d)))) ∂gammaLaw C := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (1 / Real.Gamma n) * ∫⁻ t in Ioi 0, (∫⁻ g,
        ENNReal.ofReal (t ^ ((n : ℝ) - 1)) *
          ∏ d, ENNReal.ofReal (g d ^ r d * Real.exp (-(t * g d))) ∂gammaLaw C) := by
      rw [lintegral_lintegral_swap (μ := gammaLaw C) (ν := volume.restrict (Ioi 0))
        (f := fun g t => ENNReal.ofReal (t ^ ((n : ℝ) - 1)) *
          ∏ d, ENNReal.ofReal (g d ^ r d * Real.exp (-(t * g d)))) (by fun_prop)]
    _ = ENNReal.ofReal (1 / Real.Gamma n) *
        ((∫⁻ t in Ioi 0, ENNReal.ofReal
          (t ^ ((n : ℝ) - 1) * (1 + t) ^ (-((Fintype.card C : ℝ) / 2 + n)))) *
          ENNReal.ofReal (∏ d, gammaRatio (r d))) := by
      congr 1
      calc
        _ = ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ ((n : ℝ) - 1)) *
            ENNReal.ofReal (∏ d, gammaRatio (r d) *
              (1 + t) ^ (-(1 / 2 + (r d : ℝ)))) := by
          apply setLIntegral_congr_fun measurableSet_Ioi
          intro t ht
          dsimp only
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_product_gamma r ht.le]
        _ = ∫⁻ t in Ioi 0, ENNReal.ofReal
            (t ^ ((n : ℝ) - 1) * (1 + t) ^ (-((Fintype.card C : ℝ) / 2 + n))) *
              ENNReal.ofReal (∏ d, gammaRatio (r d)) := by
          apply setLIntegral_congr_fun measurableSet_Ioi
          intro t ht
          dsimp only
          rw [hfactor t ht]
          simp only [ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
            ENNReal.ofReal_mul (Finset.prod_nonneg fun d _ => (gammaRatio_pos _).le)]
          ring
        _ = _ := by rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ = _ := by ring

private def bump {C : Type*} [DecidableEq C] (r : C → ℕ) (c : C) : C → ℕ :=
  Function.update r c (r c + 1)

private theorem sum_bump {C : Type*} [Fintype C] [DecidableEq C] (r : C → ℕ) (c : C) :
    ∑ d, bump r c d = (∑ d, r d) + 1 := by
  classical
  rw [bump, Finset.sum_update_of_mem (Finset.mem_univ c),
    ← Finset.add_sum_erase Finset.univ r (Finset.mem_univ c)]
  simp only [Finset.sdiff_singleton_eq_erase]
  omega

private theorem gammaRatio_succ (m : ℕ) :
    gammaRatio (m + 1) = ((m : ℝ) + 1 / 2) * gammaRatio m := by
  unfold gammaRatio
  rw [show 1 / 2 + ((m + 1 : ℕ) : ℝ) = (1 / 2 + (m : ℝ)) + 1 by push_cast; ring,
    Real.Gamma_add_one (by positivity : (1 / 2 + (m : ℝ)) ≠ 0)]
  field_simp [ne_of_gt (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2))]
  ring

private theorem prod_gammaRatio_bump {C : Type*} [Fintype C] [DecidableEq C]
    (r : C → ℕ) (c : C) :
    (∏ d, gammaRatio (bump r c d)) =
      ((r c : ℝ) + 1 / 2) * ∏ d, gammaRatio (r d) := by
  classical
  have hfun : (fun d => gammaRatio (bump r c d)) =
      Function.update (fun d => gammaRatio (r d)) c (gammaRatio (r c + 1)) := by
    funext d
    by_cases h : d = c <;> simp [bump, Function.update, h]
  rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ c), gammaRatio_succ,
    ← Finset.mul_prod_erase Finset.univ (fun d => gammaRatio (r d)) (Finset.mem_univ c)]
  simp only [Finset.sdiff_singleton_eq_erase]
  ring

private theorem integral_moment_eq {C : Type*} [Fintype C] [Nonempty C] (r : C → ℕ)
    {n : ℕ} (hn : ∑ d, r d = n) (hnpos : 0 < n) :
    (∫ g, ∏ d, gammaWeight g d ^ r d ∂gammaLaw C) =
      (momentCommon C n).toReal * ∏ d, gammaRatio (r d) := by
  rw [integral_eq_lintegral_of_nonneg_ae]
  · rw [lintegral_momentCommon r hn hnpos, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun d _ => (gammaRatio_pos _).le)]
  · filter_upwards [ae_gammaWeight C] with g hg
    exact Finset.prod_nonneg fun d _ => pow_nonneg (hg.2.1 d).le _
  · measurability

private theorem prod_bump {C : Type*} [Fintype C] [DecidableEq C]
    (r : C → ℕ) (c : C) (g : C → ℝ) :
    (∏ d, gammaWeight g d ^ bump r c d) =
      gammaWeight g c * ∏ d, gammaWeight g d ^ r d := by
  have hfun : (fun d => gammaWeight g d ^ bump r c d) =
      Function.update (fun d => gammaWeight g d ^ r d) c
        (gammaWeight g c ^ (r c + 1)) := by
    funext d
    by_cases h : d = c <;> simp [bump, Function.update, h]
  rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ c),
    ← Finset.mul_prod_erase Finset.univ (fun d => gammaWeight g d ^ r d) (Finset.mem_univ c),
    pow_succ]
  simp only [Finset.sdiff_singleton_eq_erase]
  ring

private theorem moment_cross {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (r : C → ℕ) (c d : C) :
    ((r d : ℝ) + 1 / 2) * ∫ g, ∏ e, gammaWeight g e ^ bump r c e ∂gammaLaw C =
      ((r c : ℝ) + 1 / 2) * ∫ g, ∏ e, gammaWeight g e ^ bump r d e ∂gammaLaw C := by
  rw [integral_moment_eq (bump r c) (sum_bump r c) (Nat.succ_pos _),
    integral_moment_eq (bump r d) (sum_bump r d) (Nat.succ_pos _),
    prod_gammaRatio_bump, prod_gammaRatio_bump]
  ring

/-- Prediction rule: the mixed moments of the normalized Gamma variables. -/
theorem integral_gammaWeight_succ {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] (r : C → ℕ)
    (c : C) :
    ∫ g, gammaWeight g c * ∏ d, gammaWeight g d ^ r d ∂gammaLaw C =
      ((r c : ℝ) + 1 / 2) / ((∑ d, r d : ℕ) + (Fintype.card C : ℝ) / 2) *
        ∫ g, ∏ d, gammaWeight g d ^ r d ∂gammaLaw C := by
  have hsum : (∑ d, ∫ g, ∏ e, gammaWeight g e ^ bump r d e ∂gammaLaw C) =
      ∫ g, ∏ e, gammaWeight g e ^ r e ∂gammaLaw C := by
    rw [← integral_finsetSum Finset.univ (fun d _ => integrable_gamma_moment (bump r d))]
    apply integral_congr_ae
    filter_upwards [ae_gammaWeight C] with g hg
    simp_rw [prod_bump]
    rw [← Finset.sum_mul, hg.2.2, one_mul]
  have hden : ((∑ d, r d : ℕ) + (Fintype.card C : ℝ) / 2) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  calc
    _ = (∑ d, ((r d : ℝ) + 1 / 2)) *
        ∫ g, gammaWeight g c * ∏ e, gammaWeight g e ^ r e ∂gammaLaw C := by
      simp only [Nat.cast_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring
    _ = ∑ d, ((r d : ℝ) + 1 / 2) *
        ∫ g, gammaWeight g c * ∏ e, gammaWeight g e ^ r e ∂gammaLaw C := by
      rw [Finset.sum_mul]
    _ = ∑ d, ((r d : ℝ) + 1 / 2) *
        ∫ g, ∏ e, gammaWeight g e ^ bump r c e ∂gammaLaw C := by
      apply Finset.sum_congr rfl
      intro d _
      simp_rw [prod_bump]
    _ = ∑ d, ((r c : ℝ) + 1 / 2) *
        ∫ g, ∏ e, gammaWeight g e ^ bump r d e ∂gammaLaw C :=
      Finset.sum_congr rfl fun d _ => moment_cross r c d
    _ = _ := by rw [← Finset.mul_sum, hsum]

private theorem integral_gammaWeight_pow (c : Fin 3) (n : ℕ) :
    (∫ g, gammaWeight g c ^ n ∂gammaLaw (Fin 3)) = 1 / (2 * n + 1 : ℝ) := by
  induction n with
  | zero =>
      let gammaLaw_probability : IsProbabilityMeasure (gammaLaw (Fin 3)) :=
        isProbabilityMeasure_gammaLaw (Fin 3)
      simp
  | succ n ih =>
      let r : Fin 3 → ℕ := Pi.single c n
      have hprod (g : Fin 3 → ℝ) : ∏ d, gammaWeight g d ^ r d = gammaWeight g c ^ n := by
        classical
        rw [Finset.prod_eq_single_of_mem c (Finset.mem_univ c) (fun d _ hd => by
          simp [r, hd])]
        simp [r]
      have hrec := integral_gammaWeight_succ r c
      simp_rw [hprod] at hrec
      have hrsum : (∑ d, r d) = n := by classical simp [r]
      have hrval : r c = n := by simp [r]
      rw [hrsum, hrval] at hrec
      simp only [Fintype.card_fin, Nat.cast_ofNat] at hrec
      have hpow : (∫ g, gammaWeight g c * gammaWeight g c ^ n ∂gammaLaw (Fin 3)) =
          ∫ g, gammaWeight g c ^ (n + 1) ∂gammaLaw (Fin 3) := by
        apply integral_congr_ae
        filter_upwards [] with g
        rw [pow_succ, mul_comm]
      rw [hpow, ih] at hrec
      push_cast
      convert hrec using 1
      field_simp
      ring

private theorem integral_uniform_sq_pow (n : ℕ) :
    (∫ u : I, ((u : ℝ) ^ 2) ^ n) = 1 / (2 * n + 1 : ℝ) := by
  rw [unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe (fun x : ℝ => (x ^ 2) ^ n)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [← pow_mul]
  simp

private noncomputable def clampWeight (c : Fin 3) (g : Fin 3 → ℝ) : I :=
  Set.projIcc 0 1 zero_le_one (gammaWeight g c)

private theorem measurable_clampWeight (c : Fin 3) : Measurable (clampWeight c) :=
  (continuous_projIcc).measurable.comp (measurable_gammaWeight c)

private theorem ae_clampWeight (c : Fin 3) :
    ∀ᵐ g ∂gammaLaw (Fin 3), ((clampWeight c g : I) : ℝ) = gammaWeight g c := by
  filter_upwards [ae_gammaWeight (Fin 3)] with g hg
  have hle : gammaWeight g c ≤ 1 := by
    rw [← hg.2.2]
    exact Finset.single_le_sum (fun d _ => (hg.2.1 d).le) (Finset.mem_univ c)
  change ((Set.projIcc 0 1 zero_le_one (gammaWeight g c) : I) : ℝ) = gammaWeight g c
  rw [Set.projIcc_of_mem]
  exact ⟨(hg.2.1 c).le, hle⟩

private theorem integral_polynomial_eq (c : Fin 3) (p : Polynomial ℝ) :
    (∫ x : I, p.eval (x : ℝ) ∂(gammaLaw (Fin 3)).map (clampWeight c)) =
      ∫ x : I, p.eval (x : ℝ) ∂volume.map (fun u : I => u ^ 2) := by
  let gammaLaw_probability : IsProbabilityMeasure (gammaLaw (Fin 3)) :=
    isProbabilityMeasure_gammaLaw (Fin 3)
  let mapWeight_probability : IsProbabilityMeasure ((gammaLaw (Fin 3)).map (clampWeight c)) :=
    inferInstance
  let mapSquare_probability : IsProbabilityMeasure (volume.map (fun u : I => u ^ 2)) :=
    inferInstance
  have hint (μ : Measure I) [IsProbabilityMeasure μ] (q : Polynomial ℝ) :
      Integrable (fun x : I => q.eval (x : ℝ)) μ :=
    (BoundedContinuousFunction.mkOfCompact
      (⟨fun x : I => q.eval (x : ℝ), by fun_prop⟩ : C(I, ℝ))).integrable μ
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [Polynomial.eval_add]
      rw [integral_add (hint _ p) (hint _ q), integral_add (hint _ p) (hint _ q), hp, hq]
  | monomial n a =>
      simp only [Polynomial.eval_monomial]
      rw [integral_const_mul, integral_const_mul]
      congr 1
      rw [integral_map (measurable_clampWeight c).aemeasurable (by fun_prop),
        integral_map (by fun_prop : AEMeasurable (fun u : I => u ^ 2) volume) (by fun_prop)]
      calc
        _ = ∫ g, gammaWeight g c ^ n ∂gammaLaw (Fin 3) := by
          apply integral_congr_ae
          filter_upwards [ae_clampWeight c] with g hg
          rw [← hg]
        _ = _ := by rw [integral_gammaWeight_pow]
        _ = _ := by rw [← integral_uniform_sq_pow]; simp

private theorem map_clampWeight_eq_sq (c : Fin 3) :
    (gammaLaw (Fin 3)).map (clampWeight c) = volume.map (fun u : I => u ^ 2) := by
  let gammaLaw_probability : IsProbabilityMeasure (gammaLaw (Fin 3)) :=
    isProbabilityMeasure_gammaLaw (Fin 3)
  let mapWeight_probability : IsProbabilityMeasure ((gammaLaw (Fin 3)).map (clampWeight c)) :=
    inferInstance
  let mapSquare_probability : IsProbabilityMeasure (volume.map (fun u : I => u ^ 2)) :=
    inferInstance
  let A0 : StarSubalgebra ℝ C(I, ℝ) :=
    { polynomialFunctions I with
      star_mem' := by
        intro f hf
        simpa using hf }
  let A : StarSubalgebra ℝ (I →ᵇ ℝ) := A0.comap (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)
  have hsep : (A.map (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
    intro x y hxy
    obtain ⟨f, ⟨F, hF, rfl⟩, hfxy⟩ := polynomialFunctions_separatesPoints I hxy
    let g : I →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact F
    have hg : g ∈ A := by
      change BoundedContinuousFunction.toContinuousMapStarₐ ℝ g ∈ A0
      exact hF
    refine ⟨_, ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℝ g, ?_, rfl⟩, hfxy⟩
    exact ⟨g, hg, rfl⟩
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish hsep
  intro f hf
  change BoundedContinuousFunction.toContinuousMapStarₐ ℝ f ∈ polynomialFunctions I at hf
  have hfmem : BoundedContinuousFunction.toContinuousMapStarₐ ℝ f ∈
      (polynomialFunctions I : Set C(I, ℝ)) := hf
  rw [polynomialFunctions_coe] at hfmem
  obtain ⟨p, hp⟩ := hfmem
  change (∫ x, (BoundedContinuousFunction.toContinuousMapStarₐ ℝ f) x
    ∂(gammaLaw (Fin 3)).map (clampWeight c)) =
      ∫ x, (BoundedContinuousFunction.toContinuousMapStarₐ ℝ f) x
        ∂volume.map (fun u : I => u ^ 2)
  rw [← hp]
  exact integral_polynomial_eq c p

private theorem map_gammaWeight_eq_sq (c : Fin 3) :
    (gammaLaw (Fin 3)).map (fun g => gammaWeight g c) =
      volume.map (fun u : I => (u : ℝ) ^ 2) := by
  let gammaLaw_probability : IsProbabilityMeasure (gammaLaw (Fin 3)) :=
    isProbabilityMeasure_gammaLaw (Fin 3)
  calc
    _ = (gammaLaw (Fin 3)).map (fun g => ((clampWeight c g : I) : ℝ)) :=
      Measure.map_congr (Filter.EventuallyEq.symm (ae_clampWeight c))
    _ = ((gammaLaw (Fin 3)).map (clampWeight c)).map Subtype.val :=
      Measure.map_map measurable_subtype_coe (measurable_clampWeight c) |>.symm
    _ = (volume.map (fun u : I => u ^ 2)).map Subtype.val := by rw [map_clampWeight_eq_sq]
    _ = _ := Measure.map_map measurable_subtype_coe (by fun_prop)

private theorem map_neg_log_uniform_sq :
    volume.map (fun u : I => -Real.log ((u : ℝ) ^ 2)) = expMeasure (1 / 2) := by
  let map_probability : IsProbabilityMeasure
      (volume.map (fun u : I => -Real.log ((u : ℝ) ^ 2))) := inferInstance
  let exp_probability : IsProbabilityMeasure (expMeasure (1 / 2)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  apply Measure.eq_of_cdf _ _
  apply StieltjesFunction.ext
  intro x
  rw [cdf_eq_real, cdf_expMeasure_eq (by norm_num), map_measureReal_apply (by fun_prop)
    measurableSet_Iic]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]
    let a : ℝ := Real.exp (-x / 2)
    have ha : 0 < a := Real.exp_pos _
    have ha1 : a ≤ 1 := by
      dsimp [a]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hasq : a ^ 2 = Real.exp (-x) := by
      dsimp [a]
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hset : ((fun u : I => -Real.log ((u : ℝ) ^ 2)) ⁻¹' Iic x) =ᵐ[volume]
        {u : I | a ≤ (u : ℝ)} := by
      have hu0 : ∀ᵐ u : I, u ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
      filter_upwards [hu0] with u hu
      have huR : (u : ℝ) ≠ 0 := fun h => hu (Subtype.ext h)
      have hupos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm huR)
      have husq : 0 < (u : ℝ) ^ 2 := sq_pos_of_pos hupos
      apply propext
      change (-Real.log ((u : ℝ) ^ 2) ≤ x) ↔ a ≤ (u : ℝ)
      rw [neg_le, Real.le_log_iff_exp_le husq, ← hasq,
        sq_le_sq₀ ha.le u.2.1]
    rw [measureReal_congr hset]
    have himage : Subtype.val '' {u : I | a ≤ (u : ℝ)} = Icc a 1 := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hu, u.2.2⟩
      · rintro ⟨hay, hy1⟩
        exact ⟨⟨y, ha.le.trans hay, hy1⟩, hay, rfl⟩
    rw [measureReal_def, unitInterval.volume_apply, himage, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ha1)]
    congr 2
    dsimp [a]
    congr 1
    ring
  · rw [ite_eq_right hx]
    have hempty : (fun u : I => -Real.log ((u : ℝ) ^ 2)) ⁻¹' Iic x = ∅ := by
      ext u
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      have hle : (u : ℝ) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_of_nonneg u.2.1]
        exact u.2.2
      have := Real.log_nonpos (sq_nonneg (u : ℝ)) hle
      linarith
    rw [hempty]
    simp

/-- For three colours, `-log` of a normalized Gamma variable is exponential with parameter `1/2`. -/
theorem map_neg_log_gammaWeight (c : Fin 3) :
    (gammaLaw (Fin 3)).map (fun g => -Real.log (gammaWeight g c)) = expMeasure (1 / 2) := by
  let gammaLaw_probability : IsProbabilityMeasure (gammaLaw (Fin 3)) :=
    isProbabilityMeasure_gammaLaw (Fin 3)
  calc
    _ = ((gammaLaw (Fin 3)).map (fun g => gammaWeight g c)).map (fun x => -Real.log x) :=
      (Measure.map_map (by fun_prop) (measurable_gammaWeight c)).symm
    _ = (volume.map (fun u : I => (u : ℝ) ^ 2)).map (fun x => -Real.log x) := by
      rw [map_gammaWeight_eq_sq]
    _ = volume.map (fun u : I => -Real.log ((u : ℝ) ^ 2)) :=
      Measure.map_map (by fun_prop) (by fun_prop)
    _ = _ := map_neg_log_uniform_sq

end PreferentialAttachmentSeed.Splitting
