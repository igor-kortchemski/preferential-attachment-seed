/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Nested.Rates
public import BGW.Geometry.Dimension.LocalMassDistribution
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/-!
# Local mass and the lower bound for Hausdorff dimension
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

namespace PreferentialAttachmentSeed

private theorem measurable_proj (z : TreeSample) : Measurable z.proj :=
  (IdentificationQuotient.lipschitzWith_proj _ _).continuous.measurable

local instance looptreeMassProbability (z : TreeSample) : IsProbabilityMeasure z.looptreeMass :=
  Measure.isProbabilityMeasure_map_iff (measurable_proj z).aemeasurable |>.2 inferInstance

private noncomputable def scale (a : ℝ) (i : ℕ) : ℝ := Real.exp (-a * i)

private theorem scale_pos (a : ℝ) (i : ℕ) : 0 < scale a i := Real.exp_pos _

private theorem tendsto_exp_scale {a : ℝ} (ha : 0 < a) :
    Tendsto (scale a) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos ha))

/-- Exponentially spaced radii suffice to test the small-radius limit of a monotone mass. -/
private theorem tendsto_on_scale_iff {M : ℝ → ℝ} (hM : Monotone M) (hM₀ : ∀ r, 0 ≤ M r)
    {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    Tendsto (fun r : ℝ => M r / r ^ s) (𝓝[>] 0) (𝓝 0) ↔
      Tendsto (fun i : ℕ => M (scale a i) / scale a i ^ s) atTop (𝓝 0) := by
  constructor
  · intro h
    exact h.comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_exp_scale ha, Eventually.of_forall (scale_pos a)⟩)
  · intro h
    apply tendsto_order.2
    refine ⟨fun b hb => ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
      exact hb.trans_le (div_nonneg (hM₀ r) (Real.rpow_pos_of_pos hr _).le)
    · intro b hb
      have hc : 0 < Real.exp (a * s) := Real.exp_pos _
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h).2 (b / Real.exp (a * s))
        (div_pos hb hc))
      apply mem_nhdsGT_iff_exists_Ioc_subset.2
      refine ⟨scale a N, scale_pos a N, fun r hr => ?_⟩
      have hr₀ : 0 < r := hr.1
      have hlog : (N : ℝ) ≤ -Real.log r / a := by
        have hh := Real.log_le_log hr₀ hr.2
        rw [scale, Real.log_exp] at hh
        exact (le_div_iff₀ ha).2 (by linarith)
      let i := ⌊-Real.log r / a⌋₊
      have hi : N ≤ i := Nat.le_floor hlog
      have h₀ : 0 ≤ -Real.log r / a := (Nat.cast_nonneg N).trans hlog
      have hupper : r ≤ scale a i := by
        rw [scale, ← Real.exp_log hr₀, Real.exp_le_exp]
        have hh := (le_div_iff₀ ha).1 (Nat.floor_le h₀)
        linarith
      have hlower : scale a (i + 1) ≤ r := by
        rw [scale, ← Real.exp_log hr₀, Real.exp_le_exp, Nat.cast_add, Nat.cast_one]
        have hh := (div_lt_iff₀ ha).1 (Nat.lt_floor_add_one (-Real.log r / a))
        linarith
      have hden : 0 < scale a (i + 1) ^ s := Real.rpow_pos_of_pos (scale_pos a _) _
      calc
        M r / r ^ s ≤ M (scale a i) / scale a (i + 1) ^ s :=
          div_le_div₀ (hM₀ _) (hM hupper) hden
            (Real.rpow_le_rpow (scale_pos a _).le hlower hs)
        _ = (M (scale a i) / scale a i ^ s) * Real.exp (a * s) := by
          have he : scale a (i + 1) ^ s = scale a i ^ s / Real.exp (a * s) := by
            simp only [scale, ← Real.exp_mul, Nat.cast_add, Nat.cast_one, ← Real.exp_sub]
            congr 1
            ring
          rw [he, div_div_eq_mul_div, mul_div_right_comm]
        _ < b := (lt_div_iff₀ hc).1 (hN i hi)

/-- The logarithmic mass and crossing rates bound the mass on an exponential scale. -/
private theorem mass_limit {m c : ℕ → ℝ} {M : ℝ → ℝ} (hM : Monotone M)
    (hM₀ : ∀ r, 0 ≤ M r) (hm₀ : ∀ i ≥ 1, 0 < m i) (hc₀ : ∀ i ≥ 1, 0 < c i)
    (hm : Tendsto (fun i : ℕ => Real.log (m i) / i) atTop (𝓝 (-2)))
    (hc : Tendsto (fun i : ℕ => Real.log (c i) / i) atTop (𝓝 (-1)))
    (hMc : ∀ i ≥ 2, M (c i) ≤ m i) {s : ℝ} (hs : 0 ≤ s) (hs₂ : s < 2) :
    Tendsto (fun r : ℝ => M r / r ^ s) (𝓝[>] 0) (𝓝 0) := by
  let δ := (2 - s) / (2 * (1 + s))
  have hδ : 0 < δ := div_pos (sub_pos.2 hs₂) (by linarith)
  have hη : 0 < 2 - δ - (1 + δ) * s := by
    have he : δ * (2 * (1 + s)) = 2 - s := by
      dsimp [δ]
      exact div_mul_cancel₀ _ (by linarith)
    nlinarith
  apply (tendsto_on_scale_iff hM hM₀ (a := 1 + δ) (by linarith) hs).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_scale hη) (Eventually.of_forall fun i =>
      div_nonneg (hM₀ _) (Real.rpow_pos_of_pos (scale_pos _ i) _).le) ?_
  filter_upwards [(tendsto_order.1 hm).2 (-2 + δ) (by linarith),
    (tendsto_order.1 hc).1 (-1 - δ) (by linarith), eventually_ge_atTop (2 : ℕ)]
    with i hmi hci hi
  have hi₀ : 0 < (i : ℝ) := Nat.cast_pos.2 (by omega)
  have hm' : m i ≤ Real.exp ((-2 + δ) * i) := by
    rw [← Real.exp_log (hm₀ i (by omega)), Real.exp_le_exp]
    exact ((div_lt_iff₀ hi₀).1 hmi).le
  have hc' : scale (1 + δ) i ≤ c i := by
    rw [scale, ← Real.exp_log (hc₀ i (by omega)), Real.exp_le_exp]
    have hh := (lt_div_iff₀ hi₀).1 hci
    linarith
  calc
    M (scale (1 + δ) i) / scale (1 + δ) i ^ s
      ≤ Real.exp ((-2 + δ) * i) / scale (1 + δ) i ^ s :=
        div_le_div_of_nonneg_right ((hM hc').trans ((hMc i hi).trans hm'))
          (Real.rpow_pos_of_pos (scale_pos _ i) _).le
    _ = scale (2 - δ - (1 + δ) * s) i := by
      rw [scale, ← Real.exp_mul, ← Real.exp_sub, scale]
      congr 1
      ring

private theorem ballMass_le_subtreeMass (y : PointedTreeSample) (i : ℕ)
    (h : ∀ x ∉ y.subtree i, y.crossing i ≤ dist (y.1.proj x) (y.1.proj y.extra)) :
    y.1.looptreeMass.real (Metric.ball (y.1.proj y.extra) (y.crossing i)) ≤
      y.subtreeMass i := by
  rw [TreeSample.looptreeMass,
    map_measureReal_apply (measurable_proj y.1) Metric.isOpen_ball.measurableSet,
    PointedTreeSample.subtreeMass]
  have hfinite : (Coding.mass y.1.1 : Measure (Coding.Space y.1.1)) (y.subtree i) ≠ ∞ :=
    measure_ne_top _ _
  refine measureReal_mono ?_ hfinite
  intro x hx
  by_contra hn
  exact (not_lt_of_ge (h x hn)) hx

private theorem measurable_ballMass (z : TreeSample) (r : ℝ) :
    Measurable (fun x : BrownianLooptree z => z.looptreeMass.real (Metric.ball x r)) := by
  have h : MeasurableSet {p : BrownianLooptree z × BrownianLooptree z | dist p.2 p.1 < r} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  exact (measurable_measure_prodMk_left (ν := z.looptreeMass) h).ennreal_toReal

private theorem ae_ball_mass_of_exponent (h₁ : LogMassWalk) (h₂ : CodedSubtreeCoupling)
    {s : ℝ} (hs : 0 ≤ s) (hs₂ : s < 2) :
    ∀ᵐ (z : TreeSample) ∂brownianSampleLaw, ∀ᵐ x ∂z.looptreeMass,
      Tendsto (fun r : ℝ => z.looptreeMass.real (Metric.ball x r) / r ^ s) (𝓝[>] 0) (𝓝 0) := by
  have hmono (z : TreeSample) (x : BrownianLooptree z) :
      Monotone (fun r => z.looptreeMass.real (Metric.ball x r)) :=
    fun _ _ hab => measureReal_mono (Metric.ball_subset_ball hab)
  have hp : ∀ᵐ y ∂pointedSampleLaw,
      Tendsto (fun r : ℝ => y.1.looptreeMass.real (Metric.ball (y.1.proj y.extra) r) / r ^ s)
        (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [ae_tendsto_log h₁ h₂, ae_nestedGeometry, proposition17_proof]
      with y hlog g hsep
    exact mass_limit (hmono y.1 _) (fun _ => measureReal_nonneg) g.mass_pos g.crossing_pos
      hlog.1 hlog.2 (fun i hi => ballMass_le_subtreeMass y i (hsep i hi)) hs hs₂
  have hsections := Measure.ae_ae_of_ae_prod hp
  filter_upwards [hsections] with z hz
  have hmap : z.looptreeMass = volume.map (z.proj ∘ Coding.projection z.1) := by
    rw [TreeSample.looptreeMass, Coding.coe_mass,
      Measure.map_map (measurable_proj z) (Coding.measurable_projection z.1)]
  have hequiv (x : BrownianLooptree z) :=
    tendsto_on_scale_iff (hmono z x) (fun _ => measureReal_nonneg) (a := 1) zero_lt_one hs
  have hmeas : MeasurableSet {x : BrownianLooptree z | Tendsto
      (fun i : ℕ => z.looptreeMass.real (Metric.ball x (scale 1 i)) / scale 1 i ^ s)
      atTop (𝓝 0)} :=
    measurableSet_tendsto _ fun i => (measurable_ballMass z (scale 1 i)).div_const _
  have hf := (measurable_proj z).comp (Coding.measurable_projection z.1)
  have hseq : ∀ᵐ x ∂z.looptreeMass, Tendsto
      (fun i : ℕ => z.looptreeMass.real (Metric.ball x (scale 1 i)) / scale 1 i ^ s)
      atTop (𝓝 0) := by
    have hmapped := (ae_map_iff hf.aemeasurable hmeas).2
      (hz.mono fun t ht => (hequiv (z.proj (Coding.projection z.1 t))).1 ht)
    simpa only [← hmap] using hmapped
  exact hseq.mono fun x hx => (hequiv x).2 hx

/-- The small-ball mass bound of Lemma 15 holds at almost every point. -/
theorem ae_ball_mass (h₁ : LogMassWalk) (h₂ : CodedSubtreeCoupling) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ (z : TreeSample) ∂brownianSampleLaw, ∀ᵐ x ∂z.looptreeMass,
      Tendsto (fun r : ℝ => z.looptreeMass.real (Metric.ball x r) / r ^ (2 - ε)) (𝓝[>] 0) (𝓝 0) := by
  let s := max (2 - ε) 0
  have hs : 0 ≤ s := le_max_right _ _
  have hs₂ : s < 2 := max_lt (by linarith) (by norm_num)
  filter_upwards [ae_ball_mass_of_exponent h₁ h₂ hs hs₂] with z hz
  filter_upwards [hz] with x hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx ?_ ?_
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    exact div_nonneg measureReal_nonneg (Real.rpow_pos_of_pos hr _).le
  · have hsmall : Ioc (0 : ℝ) 1 ∈ 𝓝[>] 0 :=
      mem_nhdsGT_iff_exists_Ioc_subset.2 ⟨1, zero_lt_one, Subset.rfl⟩
    filter_upwards [hsmall] with r hr
    exact div_le_div_of_nonneg_left measureReal_nonneg (Real.rpow_pos_of_pos hr.1 _)
      (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (le_max_left _ _))

/-- The open-ball limit yields the closed-ball estimate needed for mass distribution. -/
private theorem dimH_ge_of_ballMass {z : TreeSample} (s : ℝ≥0)
    (h : ∀ᵐ x ∂z.looptreeMass, Tendsto
      (fun r : ℝ => z.looptreeMass.real (Metric.ball x r) / r ^ (s : ℝ)) (𝓝[>] 0) (𝓝 0)) :
    (s : ℝ≥0∞) ≤ dimH (univ : Set (BrownianLooptree z)) := by
  apply BGW.Geometry.Dimension.le_dimH_of_ae_small_closedBall_mass_bound
    (μ := z.looptreeMass)
  · rw [Measure.restrict_univ]
    filter_upwards [h] with x hx
    have hcoef : 0 < (2 : ℝ) ^ (-(s : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    obtain ⟨δ, hδ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
      ((tendsto_order.1 hx).2 _ hcoef)
    refine ⟨δ / 2, div_pos hδ zero_lt_two, fun r hr hrδ => ?_⟩
    have hr₂ : 0 < 2 * r := by positivity
    have hball := (div_lt_iff₀ (Real.rpow_pos_of_pos hr₂ (s : ℝ))).1
      (hsmall (show 2 * r ∈ Ioc 0 δ from ⟨hr₂, by linarith⟩))
    have hmul : (2 : ℝ) ^ (-(s : ℝ)) * (2 * r) ^ (s : ℝ) = r ^ (s : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne', one_mul]
    rw [hmul] at hball
    rw [← ofReal_measureReal (measure_ne_top z.looptreeMass _),
      ENNReal.ofReal_rpow_of_nonneg hr.le s.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    exact (measureReal_mono (Metric.closedBall_subset_ball (by linarith : r < 2 * r))).trans
      hball.le
  · simp

/-- The Brownian looptree almost surely has the lower bound in Proposition 4. -/
theorem ae_le_dimH (h₁ : LogMassWalk) (h₂ : CodedSubtreeCoupling) :
    ∀ᵐ (z : TreeSample) ∂brownianSampleLaw, 2 ≤ dimH (univ : Set (BrownianLooptree z)) := by
  let ε (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₁ (n : ℕ) : ε n ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let s (n : ℕ) : ℝ≥0 := ⟨2 - ε n, by linarith [hε₁ n]⟩
  have ha := ae_all_iff.2 (fun n => ae_ball_mass h₁ h₂ (ε n) (hε n))
  filter_upwards [ha] with z hz
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlim : Tendsto (fun n => (s n : ℝ≥0∞)) atTop (𝓝 2) := by
    have ht := ENNReal.tendsto_ofReal (tendsto_const_nhds.sub hεlim : Tendsto
      (fun n => 2 - ε n) atTop (𝓝 (2 - 0)))
    have hs (n : ℕ) : ENNReal.ofReal (2 - ε n) = (s n : ℝ≥0∞) :=
      ENNReal.ofReal_eq_coe_nnreal (s n).coe_nonneg
    simpa only [sub_zero, ENNReal.ofReal_ofNat, hs] using ht
  exact le_of_tendsto hlim (Eventually.of_forall fun n => dimH_ge_of_ballMass (s n) (hz n))

end PreferentialAttachmentSeed
