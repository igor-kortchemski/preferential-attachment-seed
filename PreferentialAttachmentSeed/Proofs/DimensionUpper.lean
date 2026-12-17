/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.LooptreeDefs
public import BGW.ContinuumTrees.Dimension
public import BGW.ContinuumTrees.VervaatBridge

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The upper bound for the dimension of the Brownian looptree

The upper bound in Proposition 4 follows from Hölder estimates for the Brownian excursion and
from the dimension bounds for coding and gluing.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.graphIsoClassMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSpace

namespace PreferentialAttachmentSeed

/-- A distance estimate in a pseudo-metric space implies the corresponding Hölder estimate. -/
private lemma holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y}
    (h : ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (r : ℝ)) : HolderWith C r f := by
  intro x y
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ r.coe_nonneg,
    ← ENNReal.coe_mul]
  norm_cast
  rw [← NNReal.coe_le_coe]
  simpa only [NNReal.coe_mul, NNReal.coe_rpow, ← dist_nndist] using h x y

/-- On a compact space, local Hölder estimates and continuity give a global Hölder estimate. -/
private lemma exists_holderWith_of_locally_holderOnWith {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] {r : ℝ≥0} {f : X → Y}
    (hf : Continuous f)
    (hlocal : ∀ x, ∃ U ∈ 𝓝 x, ∃ C : ℝ≥0, HolderOnWith C r f U) :
    ∃ C : ℝ≥0, HolderWith C r f := by
  classical
  choose U hU C hC using hlocal
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (U x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr
      ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩)
  obtain ⟨δ, hδ, hδcover⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun (i : T) => (isOpen_interior : IsOpen (interior (U i.1)))) (fun x _ => by
      rcases mem_iUnion₂.mp (hT (mem_univ x)) with ⟨i, hiT, hxi⟩
      exact mem_iUnion.mpr ⟨⟨i, hiT⟩, hxi⟩)
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_nndist.mp (isCompact_range hf).isBounded
  let δ' : ℝ≥0 := ⟨δ, hδ.le⟩
  refine ⟨T.sup C + M / δ' ^ (r : ℝ), holderWith_of_dist_le fun s t => ?_⟩
  by_cases hst : dist s t < δ
  · obtain ⟨i, hi⟩ := hδcover s (mem_univ s)
    have hs : s ∈ U i := interior_subset (hi (Metric.mem_ball_self hδ))
    have ht : t ∈ U i := interior_subset (hi (Metric.mem_ball'.mpr hst))
    calc
      dist (f s) (f t) ≤ (C i : ℝ) * dist s t ^ (r : ℝ) := (hC i).dist_le hs ht
      _ ≤ ((T.sup C + M / δ' ^ (r : ℝ) : ℝ≥0) : ℝ) * dist s t ^ (r : ℝ) := by
        gcongr
        exact_mod_cast (Finset.le_sup i.property).trans (le_add_right le_rfl)
  · have hδst : δ ≤ dist s t := le_of_not_gt hst
    have hpow : δ ^ (r : ℝ) ≤ dist s t ^ (r : ℝ) :=
      Real.rpow_le_rpow hδ.le hδst r.coe_nonneg
    have hMst : dist (f s) (f t) ≤ (M : ℝ) := by
      change (nndist (f s) (f t) : ℝ) ≤ (M : ℝ)
      exact_mod_cast hM (mem_range_self s) (mem_range_self t)
    have hsum : (M : ℝ) ≤
        (((T.sup C : ℝ≥0) : ℝ) + ((M / δ' ^ (r : ℝ) : ℝ≥0) : ℝ)) *
          dist s t ^ (r : ℝ) := by
      have hδpow : 0 < δ ^ (r : ℝ) := Real.rpow_pos_of_pos hδ _
      have hmain : (M : ℝ) ≤ ((M / δ' ^ (r : ℝ) : ℝ≥0) : ℝ) * dist s t ^ (r : ℝ) := by
        rw [show ((M / δ' ^ (r : ℝ) : ℝ≥0) : ℝ) = (M : ℝ) / δ ^ (r : ℝ) by
          rw [NNReal.coe_div, NNReal.coe_rpow]
          rfl]
        rw [div_mul_eq_mul_div, le_div_iff₀ hδpow]
        nlinarith [mul_le_mul_of_nonneg_left hpow M.coe_nonneg]
      exact hmain.trans (mul_le_mul_of_nonneg_right
        (show ((M / δ' ^ (r : ℝ) : ℝ≥0) : ℝ) ≤
          ((T.sup C : ℝ≥0) : ℝ) + ((M / δ' ^ (r : ℝ) : ℝ≥0) : ℝ) by
            exact le_add_of_nonneg_left (NNReal.coe_nonneg _))
        (Real.rpow_nonneg dist_nonneg _))
    calc
      dist (f s) (f t) ≤ (M : ℝ) := hMst
      _ ≤ ((T.sup C + M / δ' ^ (r : ℝ) : ℝ≥0) : ℝ) * dist s t ^ (r : ℝ) := by
        simpa only [NNReal.coe_add] using hsum

/-- Multiplication of a unit-interval time by a fixed real constant is Hölder of every
exponent at most one. -/
private lemma holderWith_unitInterval_mul (a : ℝ) {r : ℝ≥0} (hr : r ≤ 1) :
    HolderWith ‖a‖₊ r (fun t : unitInterval => (t : ℝ) * a) := by
  apply holderWith_of_dist_le
  intro s t
  have hdist : dist s t ≤ 1 := by
    change |(s : ℝ) - (t : ℝ)| ≤ 1
    rw [abs_le]
    constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
  have hpow : dist s t ≤ dist s t ^ (r : ℝ) :=
    Real.self_le_rpow_of_le_one dist_nonneg hdist (by exact_mod_cast hr)
  calc
    dist ((s : ℝ) * a) ((t : ℝ) * a) = dist s t * |a| := by
      change |(s : ℝ) * a - (t : ℝ) * a| = |(s : ℝ) - (t : ℝ)| * |a|
      rw [← sub_mul, abs_mul]
    _ ≤ dist s t ^ (r : ℝ) * |a| := mul_le_mul_of_nonneg_right hpow (abs_nonneg a)
    _ = (‖a‖₊ : ℝ) * dist s t ^ (r : ℝ) := by simp only [coe_nnnorm, Real.norm_eq_abs]; ring

/-- The constructed Brownian motion is globally Hölder on the unit interval for every
exponent strictly between zero and one half. -/
private lemma exists_holderWith_brownian_unitInterval (ω : ℝ≥0 → ℝ) {r : ℝ≥0}
    (hr : 0 < r) (hr_half : r < 2⁻¹) :
    ∃ C : ℝ≥0, HolderWith C r (fun t : unitInterval => brownian (BrownianBridge.time t) ω) := by
  apply exists_holderWith_of_locally_holderOnWith
    ((continuous_brownian ω).comp BrownianBridge.continuous_time)
  intro t
  obtain ⟨U, hU, C, hC⟩ := memHolder_brownian ω (BrownianBridge.time t) r hr hr_half
  refine ⟨BrownianBridge.time ⁻¹' U, BrownianBridge.continuous_time.continuousAt.preimage_mem_nhds hU,
    C, ?_⟩
  exact fun s hs u hu => hC (BrownianBridge.time s) hs (BrownianBridge.time u) hu

/-- Anchoring Brownian motion to have zero endpoints preserves global Hölder regularity. -/
private lemma exists_holderWith_brownianBridge (ω : ℝ≥0 → ℝ) {r : ℝ≥0}
    (hr : 0 < r) (hr_half : r < 2⁻¹) :
    ∃ C : ℝ≥0, HolderWith C r (BrownianBridge.path ω) := by
  obtain ⟨C, hC⟩ := exists_holderWith_brownian_unitInterval ω hr hr_half
  have hr_one : r ≤ 1 := by
    have h : (r : ℝ) < 2⁻¹ := by exact_mod_cast hr_half
    exact_mod_cast (show (r : ℝ) ≤ 1 by linarith)
  let a : ℝ := -(brownian 1 ω - brownian 0 ω)
  have hlin : HolderWith ‖a‖₊ r (fun t : unitInterval => (t : ℝ) * a) :=
    holderWith_unitInterval_mul a hr_one
  have hconst : HolderWith 0 r (fun _ : unitInterval => -brownian 0 ω) := .const
  refine ⟨C + 0 + ‖a‖₊, ?_⟩
  have heq : (BrownianBridge.path ω : unitInterval → ℝ) =
      ((fun t : unitInterval => brownian (BrownianBridge.time t) ω) +
        (fun _ : unitInterval => -brownian 0 ω)) + (fun t : unitInterval => (t : ℝ) * a) := by
    funext t
    simp only [Pi.add_apply, BrownianBridge.path_apply, a]
    ring
  rw [heq]
  exact (hC.add hconst).add hlin


/-- Values of a continuous loop are unchanged by reading time modulo one. -/
private lemma loop_value_fract (g : C(unitInterval, ℝ)) (hloop : g 0 = g 1)
    (x : ℝ) (u : unitInterval) (hx : Int.fract x = Int.fract (u : ℝ)) :
    g ⟨Int.fract x, unitInterval.fract_mem x⟩ = g u := by
  by_cases hu : (u : ℝ) = 1
  · have hu' : u = 1 := Subtype.ext hu
    subst u
    have hz : (⟨Int.fract x, unitInterval.fract_mem x⟩ : unitInterval) = 0 := by
      ext
      simp [hx]
    rw [hz, hloop]
  · have hlt : (u : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one u) hu
    congr 1
    ext
    change Int.fract x = (u : ℝ)
    rw [hx]
    exact Int.fract_eq_self.mpr ⟨unitInterval.nonneg u, hlt⟩

/-- Before crossing the seam, circular rotation is an ordinary time translation. -/
private lemma rotate_value_of_add_le (g : C(unitInterval, ℝ)) (hloop : g 0 = g 1)
    (r t : unitInterval) (h : (r : ℝ) + t ≤ 1) :
    ∃ a : unitInterval, (a : ℝ) = (r : ℝ) + t ∧
      g (Coding.circularShift r t) = g a := by
  let a : unitInterval := ⟨(r : ℝ) + t, add_nonneg r.2.1 t.2.1, h⟩
  exact ⟨a, rfl, loop_value_fract g hloop _ a rfl⟩

/-- After crossing the seam, circular rotation is a time translation by one less. -/
private lemma rotate_value_of_one_le_add (g : C(unitInterval, ℝ)) (hloop : g 0 = g 1)
    (r t : unitInterval) (h : 1 ≤ (r : ℝ) + t) :
    ∃ a : unitInterval, (a : ℝ) = (r : ℝ) + t - 1 ∧
      g (Coding.circularShift r t) = g a := by
  let a : unitInterval := ⟨(r : ℝ) + t - 1, by
    constructor <;> linarith [r.2.2, t.2.2]⟩
  refine ⟨a, rfl, loop_value_fract g hloop _ a ?_⟩
  exact (Int.fract_sub_one ((r : ℝ) + t)).symm

/-- Circular rotation of a Hölder continuous loop is Hölder continuous with twice the
constant. -/
private lemma holderWith_rotate {C r : ℝ≥0} {g : C(unitInterval, ℝ)}
    (hg : HolderWith C r g) (hloop : g 0 = g 1) (a : unitInterval) :
    HolderWith (2 * C) r (Vervaat.rotate g hloop a) := by
  apply holderWith_of_dist_le
  have aux : ∀ {s t : unitInterval}, s ≤ t →
      dist (g (Coding.circularShift a s)) (g (Coding.circularShift a t)) ≤
        ((2 * C : ℝ≥0) : ℝ) * dist s t ^ (r : ℝ) := by
    intro s t hst
    have hst' : (s : ℝ) ≤ t := hst
    by_cases ht : (a : ℝ) + t ≤ 1
    · have hs : (a : ℝ) + s ≤ 1 := (by linarith : (a : ℝ) + s ≤ 1)
      obtain ⟨u, hu, hgu⟩ := rotate_value_of_add_le g hloop a s hs
      obtain ⟨v, hv, hgv⟩ := rotate_value_of_add_le g hloop a t ht
      have hdist : dist u v = dist s t := by
        change |(u : ℝ) - (v : ℝ)| = |(s : ℝ) - (t : ℝ)|
        rw [hu, hv]
        congr 1
        ring
      calc
        dist (g (Coding.circularShift a s)) (g (Coding.circularShift a t)) =
            dist (g u) (g v) := by rw [hgu, hgv]
        _ ≤ (C : ℝ) * dist u v ^ (r : ℝ) := hg.dist_le u v
        _ ≤ ((2 * C : ℝ≥0) : ℝ) * dist s t ^ (r : ℝ) := by
          rw [← hdist]
          gcongr
          rw [two_mul]
          exact le_add_right le_rfl
    · have ht' : 1 ≤ (a : ℝ) + t := le_of_not_ge ht
      by_cases hs : 1 ≤ (a : ℝ) + s
      · obtain ⟨u, hu, hgu⟩ := rotate_value_of_one_le_add g hloop a s hs
        obtain ⟨v, hv, hgv⟩ := rotate_value_of_one_le_add g hloop a t ht'
        have hdist : dist u v = dist s t := by
          change |(u : ℝ) - (v : ℝ)| = |(s : ℝ) - (t : ℝ)|
          rw [hu, hv]
          congr 1
          ring
        calc
          dist (g (Coding.circularShift a s)) (g (Coding.circularShift a t)) =
              dist (g u) (g v) := by rw [hgu, hgv]
          _ ≤ (C : ℝ) * dist u v ^ (r : ℝ) := hg.dist_le u v
          _ ≤ ((2 * C : ℝ≥0) : ℝ) * dist s t ^ (r : ℝ) := by
            rw [← hdist]
            gcongr
            rw [two_mul]
            exact le_add_right le_rfl
      · have hs' : (a : ℝ) + s ≤ 1 := le_of_not_ge hs
        obtain ⟨u, hu, hgu⟩ := rotate_value_of_add_le g hloop a s hs'
        obtain ⟨v, hv, hgv⟩ := rotate_value_of_one_le_add g hloop a t ht'
        have hudist : dist u 1 ≤ dist s t := by
          change |(u : ℝ) - 1| ≤ |(s : ℝ) - (t : ℝ)|
          rw [hu]
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
        have hvdist : dist 0 v ≤ dist s t := by
          change |(0 : ℝ) - (v : ℝ)| ≤ |(s : ℝ) - (t : ℝ)|
          rw [hv]
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
        calc
          dist (g (Coding.circularShift a s)) (g (Coding.circularShift a t)) =
              dist (g u) (g v) := by rw [hgu, hgv]
          _ ≤ dist (g u) (g 1) + dist (g 1) (g v) := dist_triangle _ _ _
          _ = dist (g u) (g 1) + dist (g 0) (g v) := by rw [hloop]
          _ ≤ (C : ℝ) * dist u 1 ^ (r : ℝ) + (C : ℝ) * dist 0 v ^ (r : ℝ) :=
            add_le_add (hg.dist_le _ _) (hg.dist_le _ _)
          _ ≤ (C : ℝ) * dist s t ^ (r : ℝ) + (C : ℝ) * dist s t ^ (r : ℝ) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow dist_nonneg hudist r.coe_nonneg) C.coe_nonneg)
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow dist_nonneg hvdist r.coe_nonneg) C.coe_nonneg)
          _ = ((2 * C : ℝ≥0) : ℝ) * dist s t ^ (r : ℝ) := by
            simp only [NNReal.coe_mul, NNReal.coe_ofNat]
            ring
  intro s t
  rcases le_total s t with hst | hts
  · exact aux hst
  · rw [dist_comm, dist_comm s t]
    exact aux hts

/-- The Vervaat transform preserves global Hölder regularity, with twice the constant. -/
private lemma exists_holderWith_vervaatBridge (ω : ℝ≥0 → ℝ) {r : ℝ≥0}
    (hr : 0 < r) (hr_half : r < 2⁻¹) :
    ∃ C : ℝ≥0, HolderWith C r (VervaatBridge.path ω) := by
  obtain ⟨C, hC⟩ := exists_holderWith_brownianBridge ω hr hr_half
  have hloop : BrownianBridge.path ω 0 = BrownianBridge.path ω 1 :=
    (BrownianBridge.path_zero ω).trans (BrownianBridge.path_one ω).symm
  refine ⟨2 * C, ?_⟩
  apply holderWith_of_dist_le
  intro s t
  have h := (holderWith_rotate hC hloop (Vervaat.firstMinimum (BrownianBridge.path ω))).dist_le s t
  simpa only [VervaatBridge.path, Vervaat.vervaat_apply, Vervaat.rotate_apply, Real.dist_eq,
    sub_sub_sub_cancel_right] using h



/-- Having a finite Hölder constant is a Borel property of a continuous path. -/
private lemma measurableSet_exists_holderWith (r : ℝ≥0) :
    MeasurableSet {e : C(unitInterval, ℝ) | ∃ C : ℝ≥0, HolderWith C r e} := by
  have hclosed (C : ℝ≥0) : IsClosed {e : C(unitInterval, ℝ) | HolderWith C r e} := by
    have heq : {e : C(unitInterval, ℝ) | HolderWith C r e} = ⋂ s, ⋂ t,
        {e : C(unitInterval, ℝ) | dist (e s) (e t) ≤ (C : ℝ) * dist s t ^ (r : ℝ)} := by
      ext e
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h s t => h.dist_le s t, fun h => holderWith_of_dist_le h⟩
    rw [heq]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_le ((continuous_eval_const s).dist (continuous_eval_const t)) continuous_const
  have heq : {e : C(unitInterval, ℝ) | ∃ C : ℝ≥0, HolderWith C r e} =
      ⋃ n : ℕ, {e : C(unitInterval, ℝ) | HolderWith (n : ℝ≥0) r e} := by
    ext e
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨C, hC⟩
      obtain ⟨n, hn⟩ := exists_nat_gt C
      exact ⟨n, hC.mono hn.le⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, hn⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n => (hclosed n).measurableSet

/-- A sequence of admissible Hölder exponents increasing to one half. -/
private noncomputable def holderExponent (n : ℕ) : ℝ≥0 :=
  ⟨((n : ℝ) + 1) / (2 * ((n : ℝ) + 2)), by positivity⟩

private lemma holderExponent_pos (n : ℕ) : 0 < holderExponent n := by
  change 0 < ((n : ℝ) + 1) / (2 * ((n : ℝ) + 2))
  positivity

private lemma holderExponent_lt_half (n : ℕ) : holderExponent n < 2⁻¹ := by
  change ((n : ℝ) + 1) / (2 * ((n : ℝ) + 2)) < (2 : ℝ≥0)⁻¹
  norm_num only [NNReal.coe_inv, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
  have hn : 0 < (n : ℝ) + 2 := by positivity
  rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 2)) (by norm_num : (0 : ℝ) < 2)]
  nlinarith

private lemma one_div_holderExponent_eq (n : ℕ) :
    1 / (holderExponent n : ℝ≥0∞) =
      ENNReal.ofReal (1 / (((n : ℝ) + 1) / (2 * ((n : ℝ) + 2)))) := by
  have hpos : 0 < ((n : ℝ) + 1) / (2 * ((n : ℝ) + 2)) := by positivity
  rw [one_div, ← ENNReal.ofReal_coe_nnreal]
  change (ENNReal.ofReal (((n : ℝ) + 1) / (2 * ((n : ℝ) + 2))))⁻¹ = _
  rw [← ENNReal.ofReal_inv_of_pos hpos]
  simp only [one_div]

private lemma tendsto_one_div_holderExponent :
    Tendsto (fun n => 1 / (holderExponent n : ℝ≥0∞)) atTop (𝓝 2) := by
  have hq : Tendsto (fun n : ℕ =>
      (4 + 2 * (n : ℝ)) / (1 + (n : ℝ))) atTop (𝓝 2) := by
    convert tendsto_add_mul_div_add_mul_atTop_nhds (𝕜 := ℝ) 4 1 2 (d := (1 : ℝ)) (by norm_num) using 1 <;>
      norm_num
  have hrecip : (fun n : ℕ => 1 / (((n : ℝ) + 1) / (2 * ((n : ℝ) + 2)))) =
      fun n : ℕ => (4 + 2 * (n : ℝ)) / (1 + (n : ℝ)) := by
    funext n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hreal : Tendsto (fun n : ℕ => 1 / (((n : ℝ) + 1) / (2 * ((n : ℝ) + 2))))
      atTop (𝓝 2) := by rwa [hrecip]
  have hennreal := ENNReal.tendsto_ofReal hreal
  simp only [ENNReal.ofReal_ofNat] at hennreal
  exact hennreal.congr' (Eventually.of_forall fun n => (one_div_holderExponent_eq n).symm)

/-- A Hölder excursion gives the reciprocal-exponent upper bound after coding and gluing. -/
private lemma dimH_brownianLooptree_le_of_holder {z : TreeSample} {C r : ℝ≥0}
    (hz : HolderWith C r z.1) (hr : 0 < r) :
    dimH (Set.univ : Set (BrownianLooptree z)) ≤ 1 / (r : ℝ≥0∞) := by
  exact (dimH_univ_glu_le (Coding.fourPoint z.1) z.segments z.point ⊤).trans
    (Coding.dimH_univ_le_of_holder hz hr)

/-- For each fixed exponent below one half, the reciprocal exponent almost surely bounds the
looptree dimension. -/
private lemma ae_dimH_brownianLooptree_le_of_exponent {r : ℝ≥0}
    (hr : 0 < r) (hr_half : r < 2⁻¹) :
    ∀ᵐ (z : TreeSample) ∂brownianSampleLaw,
      dimH (Set.univ : Set (BrownianLooptree z)) ≤ 1 / (r : ℝ≥0∞) := by
  have hpath : ∀ᵐ (e : C(unitInterval, ℝ)) ∂(VervaatBridge.law : Measure C(unitInterval, ℝ)),
      ∃ C : ℝ≥0, HolderWith C r e := by
    rw [VervaatBridge.coe_law, ae_map_iff VervaatBridge.measurable_path.aemeasurable
      (measurableSet_exists_holderWith r)]
    exact ae_of_all _ fun ω => exists_holderWith_vervaatBridge ω hr hr_half
  have hz : ∀ᵐ (z : TreeSample) ∂brownianSampleLaw, ∃ C : ℝ≥0, HolderWith C r z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hpath
  filter_upwards [hz] with z hz
  obtain ⟨C, hC⟩ := hz
  exact dimH_brownianLooptree_le_of_holder hC hr

/-- The upper bound in Proposition 4: almost surely, the Hausdorff dimension of the Brownian looptree
is at most `2`. -/
theorem ae_dimH_brownianLooptree_le : ∀ᵐ (z : TreeSample) ∂brownianSampleLaw,
    dimH (Set.univ : Set (BrownianLooptree z)) ≤ 2 := by
  have h : ∀ n, ∀ᵐ (z : TreeSample) ∂brownianSampleLaw,
      dimH (Set.univ : Set (BrownianLooptree z)) ≤ 1 / (holderExponent n : ℝ≥0∞) :=
    fun n => ae_dimH_brownianLooptree_le_of_exponent (holderExponent_pos n)
      (holderExponent_lt_half n)
  filter_upwards [ae_all_iff.mpr h] with z hz
  exact ge_of_tendsto tendsto_one_div_holderExponent (Eventually.of_forall hz)

end PreferentialAttachmentSeed
