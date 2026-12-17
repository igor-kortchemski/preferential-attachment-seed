/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Nested.FirstHit
public import PreferentialAttachmentSeed.Proofs.Nested.Rescaled
public import BGW.BranchingRandomWalk.CriticalDaryNermanRatiosAuxMoments
public import BGW.Probability.ExponentialRace
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.StrongLaw

/-!
# Logarithmic rates of the nested subtrees

Almost sure logarithmic rates of the subtree masses and crossing lengths, and a bound on the
probability of a small crossing, used for Lemma 15.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

namespace PreferentialAttachmentSeed

noncomputable section

private local instance ratesSampleProbability : IsProbabilityMeasure pointedSampleLaw := by
  unfold pointedSampleLaw brownianSampleLaw
  infer_instance

private abbrev halfExp := expMeasure (1 / 2)
private abbrev walkLaw := Measure.infinitePi fun _ : ℕ => halfExp

private local instance ratesExponentialProbability : IsProbabilityMeasure halfExp :=
  isProbabilityMeasure_expMeasure (by norm_num)

private def increments (y : PointedTreeSample) (j : ℕ) : ℝ :=
  -Real.log (y.subtreeMass (j + 2)) - -Real.log (y.subtreeMass (j + 1))

private theorem aemeasurable_increments : AEMeasurable increments pointedSampleLaw := by
  apply AEMeasurable.of_eval
  intro j
  exact ((Real.measurable_log.comp_aemeasurable (aemeasurable_subtreeMass (j + 2) (by omega))).neg).sub
    ((Real.measurable_log.comp_aemeasurable (aemeasurable_subtreeMass (j + 1) (by omega))).neg)

private theorem ae_mass_rate (h : LogMassWalk) :
    ∀ᵐ y ∂pointedSampleLaw,
      Tendsto (fun i : ℕ => Real.log (y.subtreeMass i) / i) atTop (𝓝 (-2)) := by
  open BGW.BranchingRandomWalk.CriticalDaryNermanRatiosAux in
  have hint : Integrable (id : ℝ → ℝ) halfExp := by
    change Integrable (fun x : ℝ => x) (expMeasure (1 / 2))
    simpa only [pow_one] using integrable_expMeasure_natPow (1 / 2) (by norm_num) 1
  let X (j : ℕ) (u : ℕ → ℝ) := u j
  have hp (j : ℕ) : MeasurePreserving (X j) walkLaw halfExp :=
    measurePreserving_eval_infinitePi _ j
  have hindep : iIndepFun X walkLaw :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hmean : (∫ u, X 0 u ∂walkLaw) = 2 := by
    open BGW.BranchingRandomWalk.CriticalDaryNermanRatiosAux in
    have hm := integral_expMeasure_natPow (1 / 2) (by norm_num) 1
    have he := integral_map (μ := walkLaw) (hp 0).measurable.aemeasurable
      (f := id) (by rw [(hp 0).map_eq]; exact hint.aestronglyMeasurable)
    rw [(hp 0).map_eq] at he
    change (∫ x, id x ∂expMeasure (1 / 2)) = ∫ u, X 0 u ∂walkLaw at he
    rw [← he]
    norm_num [id] at hm ⊢
    exact hm
  have hs := strong_law_ae_real X ((hp 0).integrable_comp_of_integrable hint)
    (fun _ _ hij => hindep.indepFun hij)
    (fun j => ⟨(hp j).measurable.aemeasurable, (hp 0).measurable.aemeasurable,
      (hp j).map_eq.trans (hp 0).map_eq.symm⟩)
  rw [hmean] at hs
  have hmap : pointedSampleLaw.map increments = walkLaw := h.2
  have hw := ae_of_ae_map aemeasurable_increments (hmap.symm ▸ hs)
  filter_upwards [h.1, hw] with y hy ht
  change Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, increments y j) / n) atTop (𝓝 2) at ht
  have hsum (n : ℕ) : (∑ j ∈ Finset.range n, increments y j) =
      -Real.log (y.subtreeMass (n + 1)) := by
    induction n with
    | zero => simpa using hy.symm
    | succ n ih => rw [Finset.sum_range_succ, ih]; simp only [increments]; ring
  simp only [hsum] at ht
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hlim := ht.neg.mul hratio
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Nat.cast_add, Nat.cast_one, neg_div, neg_neg]
  field_simp

private abbrev vol : Measure unitInterval := volume
private abbrev excursionLaw := (VervaatBridge.law : Measure C(unitInterval, ℝ))
private abbrev PairMarks := C(unitInterval, ℝ) × unitInterval × unitInterval
private abbrev TripleMarks := C(unitInterval, ℝ) × unitInterval × unitInterval × unitInterval
private abbrev pairLaw : Measure PairMarks := excursionLaw.prod (vol.prod vol)
private abbrev tripleLaw : Measure TripleMarks := excursionLaw.prod (vol.prod (vol.prod vol))

private def distances (w : TripleMarks) : ℝ × ℝ × ℝ :=
  (Coding.codingDist w.1 w.2.1 w.2.2.2, Coding.codingDist w.1 w.2.1 w.2.2.1,
    Coding.codingDist w.1 w.2.2.2 w.2.2.1)

private theorem measurable_coding {α : Type*} [MeasurableSpace α]
    {e : α → C(unitInterval, ℝ)} {s t : α → unitInterval}
    (he : Measurable e) (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun x => Coding.codingDist (e x) (s x) (t x)) :=
  BGW.Fragmentation.BrownianCutDistanceLaw.continuous_codingDistance.measurable.comp
    (he.prodMk (hs.prodMk ht))

private theorem measurable_distances : Measurable distances := by
  unfold distances
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_) <;>
    apply measurable_coding <;> fun_prop

private def hitDistances (i : ℕ) (y : PointedTreeSample) :=
  y.rescaledDistances i (y.1.2 (y.index i))

private theorem map_hitDistances (h : CodedSubtreeCoupling) (i : ℕ) (hi : 1 ≤ i) :
    pointedSampleLaw.map (hitDistances i) = threeDistanceLaw := by
  have hm := aemeasurable_subtreeMass i hi
  have hd : AEMeasurable (hitDistances i) pointedSampleLaw :=
    aemeasurable_rescaledDistances_hit i hi
  have hlaw : IsProbabilityMeasure threeDistanceLaw := by
    change IsProbabilityMeasure (tripleLaw.map distances)
    infer_instance
  change pointedSampleLaw.map (Prod.snd ∘ fun y => (y.subtreeMass i, hitDistances i y)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hm.prodMk hd),
    show pointedSampleLaw.map (fun y => (y.subtreeMass i, hitDistances i y)) = _ from
      map_rescaledDistances_hit h i hi, Measure.map_snd_prod, measure_univ, one_smul]

private theorem real_preimage_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {f : α → γ} {g : β → γ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) (h : μ.map f = ν.map g)
    {s : Set γ} (hs : MeasurableSet s) :
    μ.real (f ⁻¹' s) = ν.real (g ⁻¹' s) := by
  rw [measureReal_def, measureReal_def, ← Measure.map_apply_of_aemeasurable hf hs,
    ← Measure.map_apply_of_aemeasurable hg hs, h]

private theorem real_hitDistances (h : CodedSubtreeCoupling) (i : ℕ) (hi : 1 ≤ i)
    {s : Set (ℝ × ℝ × ℝ)} (hs : MeasurableSet s) :
    pointedSampleLaw.real (hitDistances i ⁻¹' s) = tripleLaw.real (distances ⁻¹' s) :=
  real_preimage_eq (aemeasurable_rescaledDistances_hit i hi) measurable_distances.aemeasurable
    (map_hitDistances h i hi) hs

private theorem drop_last : MeasurePreserving
    (fun w : TripleMarks => (w.1, w.2.1, w.2.2.1)) tripleLaw pairLaw := by
  change MeasurePreserving (Prod.map id (Prod.map id Prod.fst)) _ _
  exact (MeasurePreserving.id excursionLaw).prod
    ((MeasurePreserving.id vol).prod (measurePreserving_fst (μ := vol) (ν := vol)))

private theorem swap_last : MeasurePreserving
    (fun w : TripleMarks => (w.1, w.2.1, w.2.2.2, w.2.2.1)) tripleLaw tripleLaw := by
  exact (MeasurePreserving.id excursionLaw).prod
    ((MeasurePreserving.id vol).prod (Measure.measurePreserving_swap (μ := vol) (ν := vol)))

private theorem swap_first : MeasurePreserving
    (fun w : TripleMarks => (w.1, w.2.2.1, w.2.1, w.2.2.2)) tripleLaw tripleLaw := by
  let assoc := measurePreserving_prodAssoc vol vol vol
  exact (MeasurePreserving.id excursionLaw).prod
    (assoc.comp (((Measure.measurePreserving_swap (μ := vol) (ν := vol)).prod
      (MeasurePreserving.id vol)).comp (MeasurePreserving.symm MeasurableEquiv.prodAssoc assoc)))

private def leftArm (d : ℝ × ℝ × ℝ) := (d.1 + d.2.1 - d.2.2) / 2
private def rightArm (d : ℝ × ℝ × ℝ) := (d.1 + d.2.2 - d.2.1) / 2
private def extraArm (d : ℝ × ℝ × ℝ) := (d.2.1 + d.2.2 - d.1) / 2

private theorem first_arms {y : PointedTreeSample} (g : NestedGeometry y) :
    y.crossing 1 = min (leftArm (hitDistances 1 y)) (rightArm (hitDistances 1 y)) ∧
      dist (y.root 2) y.extra = extraArm (hitDistances 1 y) := by
  let o := y.1.point 0
  let q := y.1.point 1
  let b := y.root 2
  have hm : y.subtreeMass 1 = 1 := by
    change (Coding.mass y.1.1 : Measure (Coding.Space y.1.1)).real Set.univ = 1
    simp [measureReal_def]
  have hb : b = y.branching o q := by
    change (y.nested 1).1 = _
    rw [PointedTreeSample.nested]
    change y.branching o (y.1.point (y.index 1)) = _
    rw [g.index_one]
  have hseg : dist o b + dist b y.extra = dist o y.extra :=
    mem_segment_iff.mp (g.root_mem 2 (by decide))
  have hh : dist o b = (dist o q + dist o y.extra - dist q y.extra) / 2 := by
    simpa only [g.index_one] using (g.height_step 1 le_rfl).2.2.1
  have hq : dist y.extra q = dist y.extra b + dist b q := by
    rw [hb]
    exact dist_eq_dist_spanProjection_add_dist (Coding.fourPoint _) y.1.segments ![o, q] y.extra
      (sample_mem_span ![o, q] (1 : Fin 2))
  have hd : hitDistances 1 y = (dist o q, dist o y.extra, dist q y.extra) := by
    simp [hitDistances, PointedTreeSample.rescaledDistances, hm, g.index_one, o, q,
      TreeSample.point, PointedTreeSample.root, PointedTreeSample.nested]
  rw [hd]
  have hc : y.crossing 1 = min (dist o b) (dist q b) := by
    unfold PointedTreeSample.crossing
    rw [g.index_one]
    rfl
  rw [hc]
  constructor
  · have hright : dist q b = rightArm (dist o q, dist o y.extra, dist q y.extra) := by
      unfold rightArm
      linarith [dist_comm y.extra q, dist_comm y.extra b, dist_comm b q]
    rw [hright, hh]
    rfl
  · unfold extraArm
    linarith

private theorem mass_sqrt_tail (h : LogMassWalk) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    pointedSampleLaw.real {y | Real.sqrt (y.subtreeMass 2) < u} = u := by
  have hmap : pointedSampleLaw.map (fun y => increments y 0) = halfExp := by
    change pointedSampleLaw.map (Function.eval 0 ∘ increments) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable
      aemeasurable_increments, show pointedSampleLaw.map increments = walkLaw from h.2]
    exact Measure.infinitePi_map_eval _ _
  let a := -(2 * Real.log u)
  have ha : 0 ≤ a := by
    dsimp [a]
    linarith [Real.log_nonpos hu.le hu']
  have heq : {y | Real.sqrt (y.subtreeMass 2) < u} =ᵐ[pointedSampleLaw]
      (fun y => increments y 0) ⁻¹' Ioi a := by
    filter_upwards [h.1, ae_nestedGeometry] with y hy g
    apply propext
    change Real.sqrt (y.subtreeMass 2) < u ↔ a < increments y 0
    rw [← Real.log_lt_log_iff (Real.sqrt_pos.2 (g.mass_pos 2 (by decide))) hu,
      Real.log_sqrt (g.mass_pos 2 (by decide)).le]
    simp only [increments, Nat.zero_add, hy, sub_zero, a]
    constructor <;> intro hh <;> linarith
  have hm : AEMeasurable (fun y => increments y 0) pointedSampleLaw :=
    (measurable_pi_apply 0).comp_aemeasurable aemeasurable_increments
  rw [measureReal_congr heq, measureReal_def, ← Measure.map_apply_of_aemeasurable
    hm measurableSet_Ioi,
    hmap, BGW.Probability.expMeasure_Ioi_of_nonneg (by norm_num) ha,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [show -(1 / 2 * a) = Real.log u by dsimp [a]; ring, Real.exp_log hu]

private theorem hit_radial_rayleigh (h : CodedSubtreeCoupling) {r : ℝ} (hr : 0 ≤ r) :
    pointedSampleLaw.real {y | (hitDistances 2 y).2.1 ≤ r} = 1 - Real.exp (-2 * r ^ 2) := by
  have hs : MeasurableSet {d : ℝ × ℝ × ℝ | d.2.1 ≤ r} :=
    measurableSet_le measurable_snd.fst measurable_const
  rw [show {y | (hitDistances 2 y).2.1 ≤ r} = hitDistances 2 ⁻¹' {d | d.2.1 ≤ r} from rfl,
    real_hitDistances h 2 (by decide) hs]
  let S : Set PairMarks := {w | Coding.codingDist w.1 w.2.1 w.2.2 ≤ r}
  have hS : MeasurableSet S := measurableSet_le
    (measurable_coding measurable_fst measurable_snd.fst measurable_snd.snd) measurable_const
  exact (drop_last.measureReal_preimage hS.nullMeasurableSet).trans (measureReal_codingDist_le r hr)

private theorem extra_arm_tail (h₁ : LogMassWalk) (h₂ : CodedSubtreeCoupling) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) :
    pointedSampleLaw.real {y | dist (y.root 2) y.extra ≤ a ^ 3} ≤ 3 * a ^ 2 := by
  -- Splitting the product at a squared threshold and a linear threshold yields a cubic one.
  let S : Set PointedTreeSample := {y | Real.sqrt (y.subtreeMass 2) < a ^ 2}
  let T : Set PointedTreeSample := {y | (hitDistances 2 y).2.1 ≤ a}
  have he : {y | dist (y.root 2) y.extra ≤ a ^ 3} ≤ᵐ[pointedSampleLaw] S ∪ T := by
    filter_upwards [ae_nestedGeometry] with y g hy
    by_contra hn
    have hS : a ^ 2 ≤ Real.sqrt (y.subtreeMass 2) :=
      le_of_not_gt (fun hm => hn (Or.inl hm))
    have hT : a < (hitDistances 2 y).2.1 :=
      lt_of_not_ge (fun hm => hn (Or.inr hm))
    have hp := Real.sqrt_pos.2 (g.mass_pos 2 (by decide))
    change a < dist (y.root 2) y.extra / Real.sqrt (y.subtreeMass 2) at hT
    have hprod := mul_le_mul_of_nonneg_left hS ha.le
    change dist (y.root 2) y.extra ≤ a ^ 3 at hy
    nlinarith [(lt_div_iff₀ hp).mp hT]
  calc
    _ ≤ pointedSampleLaw.real (S ∪ T) := by
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)
    _ ≤ pointedSampleLaw.real S + pointedSampleLaw.real T := measureReal_union_le _ _
    _ = a ^ 2 + (1 - Real.exp (-2 * a ^ 2)) := by
      rw [show pointedSampleLaw.real S = a ^ 2 from
        mass_sqrt_tail h₁ (by positivity) (pow_le_one₀ ha.le ha'),
        show pointedSampleLaw.real T = _ from hit_radial_rayleigh h₂ ha.le]
    _ ≤ _ := by linarith [Real.add_one_le_exp (-2 * a ^ 2)]

/-- A bound on the probability of a small crossing, sufficient for Lemma 15. -/
private theorem first_crossing_small (h₁ : LogMassWalk) (h₂ : CodedSubtreeCoupling)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    pointedSampleLaw.real {y | y.crossing 1 ≤ a ^ 3} ≤ 6 * a ^ 2 := by
  let L : Set (ℝ × ℝ × ℝ) := {d | leftArm d ≤ a ^ 3}
  let R : Set (ℝ × ℝ × ℝ) := {d | rightArm d ≤ a ^ 3}
  let E : Set (ℝ × ℝ × ℝ) := {d | extraArm d ≤ a ^ 3}
  have hL : MeasurableSet L := measurableSet_le
    (by unfold leftArm; fun_prop) measurable_const
  have hR : MeasurableSet R := measurableSet_le
    (by unfold rightArm; fun_prop) measurable_const
  have hE : MeasurableSet E := measurableSet_le
    (by unfold extraArm; fun_prop) measurable_const
  have hcross : {y | y.crossing 1 ≤ a ^ 3} =ᵐ[pointedSampleLaw] hitDistances 1 ⁻¹' L ∪
      hitDistances 1 ⁻¹' R := by
    filter_upwards [ae_nestedGeometry] with y g
    apply propext
    rw [(first_arms g).1]
    exact min_le_iff
  have hextra : {y | dist (y.root 2) y.extra ≤ a ^ 3} =ᵐ[pointedSampleLaw]
      hitDistances 1 ⁻¹' E := by
    filter_upwards [ae_nestedGeometry] with y g
    apply propext
    rw [(first_arms g).2]
    rfl
  have hEL : tripleLaw.real (distances ⁻¹' L) = tripleLaw.real (distances ⁻¹' E) := by
    rw [← swap_first.measureReal_preimage (measurable_distances hE).nullMeasurableSet]
    congr 1
    ext w
    unfold L E
    simp only [mem_preimage, mem_ofPred_eq, distances, leftArm, extraArm]
    rw [Coding.codingDist_comm w.1 w.2.2.1 w.2.1]
    rw [Coding.codingDist_comm w.1 w.2.2.2 w.2.1,
      Coding.codingDist_comm w.1 w.2.2.1 w.2.2.2,
      add_comm (Coding.codingDist w.1 w.2.1 w.2.2.2) (Coding.codingDist w.1 w.2.1 w.2.2.1)]
  have hER : tripleLaw.real (distances ⁻¹' R) = tripleLaw.real (distances ⁻¹' E) := by
    rw [← swap_last.measureReal_preimage (measurable_distances hE).nullMeasurableSet]
    congr 1
    ext w
    unfold R E
    simp only [mem_preimage, mem_ofPred_eq, distances, rightArm, extraArm]
    rw [Coding.codingDist_comm w.1 w.2.2.1 w.2.2.2]
  rw [measureReal_congr hcross]
  refine (measureReal_union_le _ _).trans ?_
  rw [real_hitDistances h₂ 1 le_rfl hL, real_hitDistances h₂ 1 le_rfl hR, hEL, hER,
    ← real_hitDistances h₂ 1 le_rfl hE, ← measureReal_congr hextra]
  linarith [extra_arm_tail h₁ h₂ ha ha']

private theorem first_crossing_large (h : CodedSubtreeCoupling) {t : ℝ} (ht : 0 ≤ t) :
    pointedSampleLaw.real {y | t < y.crossing 1} ≤ Real.exp (-8 * t ^ 2) := by
  let S : Set (ℝ × ℝ × ℝ) := {d | 2 * t < d.1}
  have hs : MeasurableSet S := measurableSet_lt measurable_const measurable_fst
  have hsub : {y | t < y.crossing 1} ≤ᵐ[pointedSampleLaw] hitDistances 1 ⁻¹' S := by
    filter_upwards [ae_nestedGeometry] with y g hy
    change t < y.crossing 1 at hy
    rw [(first_arms g).1, lt_min_iff] at hy
    change 2 * t < (hitDistances 1 y).1
    dsimp only [leftArm, rightArm] at hy
    linarith [hy.1, hy.2]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ?_
  change pointedSampleLaw.real (hitDistances 1 ⁻¹' S) ≤ _
  rw [real_hitDistances h 1 le_rfl hs]
  let U : Set PairMarks := {w | Coding.codingDist w.1 w.2.1 w.2.2 ≤ 2 * t}
  have hU : MeasurableSet U := measurableSet_le
    (measurable_coding measurable_fst measurable_snd.fst measurable_snd.snd) measurable_const
  have hpair := (drop_last.comp swap_last).measureReal_preimage hU.compl.nullMeasurableSet
  have hpre : distances ⁻¹' S =
      ((fun w : TripleMarks => (w.1, w.2.1, w.2.2.1)) ∘
        fun w => (w.1, w.2.1, w.2.2.2, w.2.2.1)) ⁻¹' Uᶜ := by
    ext w
    change 2 * t < Coding.codingDist w.1 w.2.1 w.2.2.2 ↔
      ¬ Coding.codingDist w.1 w.2.1 w.2.2.2 ≤ 2 * t
    exact not_le.symm
  rw [hpre, hpair, probReal_compl_eq_one_sub hU, show pairLaw.real U = _ from
    measureReal_codingDist_le (2 * t) (by positivity)]
  have he : -2 * (2 * t) ^ 2 = -8 * t ^ 2 := by ring
  rw [he]
  linarith

private def scaledCrossing (i : ℕ) (y : PointedTreeSample) :=
  y.crossing i / Real.sqrt (y.subtreeMass i)

private theorem real_scaledCrossing (h : CodedSubtreeCoupling) (i : ℕ) (hi : 1 ≤ i)
    {s : Set ℝ} (hs : MeasurableSet s) :
    pointedSampleLaw.real (scaledCrossing i ⁻¹' s) =
      pointedSampleLaw.real ((fun y => y.crossing 1) ⁻¹' s) :=
  real_preimage_eq ((aemeasurable_crossing i hi).div
    (Real.continuous_sqrt.measurable.comp_aemeasurable (aemeasurable_subtreeMass i hi)))
    (aemeasurable_crossing 1 le_rfl) (map_rescaled_crossing h i hi) hs

private theorem ae_scaledCrossing_bounds (h₁ : LogMassWalk) (h₂ : CodedSubtreeCoupling) :
    ∀ᵐ y ∂pointedSampleLaw, ∀ᶠ i : ℕ in atTop,
      (1 / (i : ℝ)) ^ 3 < scaledCrossing i y ∧ scaledCrossing i y ≤ i := by
  let B (i : ℕ) : Set PointedTreeSample :=
    scaledCrossing i ⁻¹' Iic ((1 / (i : ℝ)) ^ 3) ∪ scaledCrossing i ⁻¹' Ioi (i : ℝ)
  let A (i : ℕ) := if i = 0 then ∅ else B i
  have hb (i : ℕ) : pointedSampleLaw (A i) ≤ ENNReal.ofReal (7 * (1 / (i : ℝ)) ^ 2) := by
    by_cases hz : i = 0
    · simp [A, hz]
    have hi : 1 ≤ i := by omega
    have hp : (0 : ℝ) < i := by exact_mod_cast (Nat.pos_of_ne_zero hz)
    have hge : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have htail : Real.exp (-8 * (i : ℝ) ^ 2) ≤ (1 / (i : ℝ)) ^ 2 := by
      rw [show -8 * (i : ℝ) ^ 2 = -(8 * (i : ℝ) ^ 2) by ring, Real.exp_neg, div_pow, one_pow, one_div]
      have he := Real.add_one_le_exp (8 * (i : ℝ) ^ 2)
      have hn := sq_nonneg (i : ℝ)
      exact inv_anti₀ (by positivity) (by linarith)
    have hnonneg : 0 ≤ 7 * (1 / (i : ℝ)) ^ 2 := by positivity
    simp only [A, ite_eq_right hz]
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hnonneg]
    change pointedSampleLaw.real (B i) ≤ _
    unfold B
    refine (measureReal_union_le _ _).trans ?_
    rw [real_scaledCrossing h₂ i hi measurableSet_Iic, real_scaledCrossing h₂ i hi measurableSet_Ioi]
    have hinv : 1 / (i : ℝ) ≤ 1 := by
      simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hge
    have hs := first_crossing_small h₁ h₂ (one_div_pos.mpr hp) hinv
    have hl := first_crossing_large h₂ hp.le
    calc
      _ ≤ 6 * (1 / (i : ℝ)) ^ 2 + (1 / (i : ℝ)) ^ 2 := add_le_add hs (hl.trans htail)
      _ = _ := by ring
  have hs : Summable (fun i : ℕ => 7 * (1 / (i : ℝ)) ^ 2) := by
    simpa only [div_pow, one_pow] using
      ((Real.summable_one_div_nat_pow.2 (by decide : 1 < 2))).mul_left (7 : ℝ)
  have hae := ae_eventually_notMem
    (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hb))
  filter_upwards [hae] with y hy
  filter_upwards [hy, eventually_gt_atTop (0 : ℕ)] with i hi hp
  simpa only [A, ite_eq_right hp.ne', B, mem_union, mem_preimage, mem_Iic, mem_Ioi, not_or,
    not_le, not_lt] using hi

/-- The almost-sure logarithmic rates of the subtree masses and crossing lengths used in
Lemma 15 follow from the two laws of Proposition 16. -/
theorem ae_tendsto_log (h₁ : LogMassWalk) (h₂ : CodedSubtreeCoupling) :
    ∀ᵐ y ∂pointedSampleLaw,
      Tendsto (fun i : ℕ => Real.log (y.subtreeMass i) / i) atTop (𝓝 (-2)) ∧
      Tendsto (fun i : ℕ => Real.log (y.crossing i) / i) atTop (𝓝 (-1)) := by
  filter_upwards [ae_mass_rate h₁, ae_scaledCrossing_bounds h₁ h₂, ae_nestedGeometry]
    with y hm hb g
  refine ⟨hm, ?_⟩
  have hlog : Tendsto (fun i : ℕ => Real.log (i : ℝ) / i) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hw : Tendsto (fun i : ℕ => Real.log (scaledCrossing i y) / i) atTop (𝓝 0) := by
    have hlow : Tendsto (fun i : ℕ => (-3 : ℝ) * (Real.log (i : ℝ) / i)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlog.const_mul (-3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hlog ?_ ?_
    · filter_upwards [hb, eventually_gt_atTop (0 : ℕ)] with i hi hp
      have hp' : (0 : ℝ) < i := by exact_mod_cast hp
      have hl := Real.log_le_log (by positivity : 0 < (1 / (i : ℝ)) ^ 3) hi.1.le
      rw [Real.log_pow, one_div, Real.log_inv] at hl
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by simpa only [Nat.cast_ofNat, mul_neg, neg_mul] using hl) hp'.le
    · filter_upwards [hb, eventually_gt_atTop (0 : ℕ)] with i hi hp
      exact div_le_div_of_nonneg_right (Real.log_le_log ((by positivity : 0 < (1 / (i : ℝ)) ^ 3).trans
        hi.1) hi.2) (Nat.cast_nonneg i)
  have ht := (hm.const_mul (1 / 2 : ℝ)).add hw
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
  have hp := Real.sqrt_pos.2 (g.mass_pos i hi)
  have he : scaledCrossing i y * Real.sqrt (y.subtreeMass i) = y.crossing i :=
    div_mul_cancel₀ _ hp.ne'
  have hwpos : 0 < scaledCrossing i y := div_pos (g.crossing_pos i hi) hp
  conv_rhs => rw [← he, Real.log_mul hwpos.ne' hp.ne', Real.log_sqrt (g.mass_pos i hi).le]
  ring

end

end PreferentialAttachmentSeed
