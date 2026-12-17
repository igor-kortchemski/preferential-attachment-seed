/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Nested.FirstHit
public import BGW.Fragmentation.BrownianCutDistanceLawAuxTailLaw
public import BGW.ContinuumTrees.CodingScaling

/-!
# Rescaled distances in the nested subtrees

Laws of the subtree mass and of the rescaled distances between the root, the first label and the
extra mark, and of the rescaled crossing at each level.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

namespace PreferentialAttachmentSeed

noncomputable section

private abbrev vol : Measure unitInterval := volume
private abbrev PairMarks := C(unitInterval, ℝ) × unitInterval × unitInterval
private abbrev TripleMarks := C(unitInterval, ℝ) × unitInterval × unitInterval × unitInterval
private abbrev pairLaw : Measure PairMarks := (VervaatBridge.law : Measure C(unitInterval, ℝ)).prod (vol.prod vol)
private abbrev tripleLaw : Measure TripleMarks := (VervaatBridge.law : Measure C(unitInterval, ℝ)).prod (vol.prod (vol.prod vol))

private theorem measurable_coding {α : Type*} [MeasurableSpace α]
    {e : α → C(unitInterval, ℝ)} {s t : α → unitInterval}
    (he : Measurable e) (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun x => Coding.codingDist (e x) (s x) (t x)) :=
  BGW.Fragmentation.BrownianCutDistanceLaw.continuous_codingDistance.measurable.comp
    (he.prodMk (hs.prodMk ht))

private def threeDistances (w : TripleMarks) : ℝ × ℝ × ℝ :=
  (Coding.codingDist w.1 w.2.1 w.2.2.2, Coding.codingDist w.1 w.2.1 w.2.2.1,
    Coding.codingDist w.1 w.2.2.2 w.2.2.1)

private theorem measurable_threeDistances : Measurable threeDistances := by
  unfold threeDistances
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_) <;>
    apply measurable_coding <;> fun_prop

private def freshAverage (i : ℕ) (φ : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞)
    (y : PointedTreeSample) : ℝ≥0∞ :=
  ∫⁻ t, φ (y.subtreeMass i, y.rescaledDistances i t)
    ∂(ProbabilityTheory.cond vol {t | Coding.projection y.1.1 t ∈ y.subtree i})

private theorem aemeasurable_freshAverage (i : ℕ) (hi : 1 ≤ i)
    {φ : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    AEMeasurable (freshAverage i φ) pointedSampleLaw := by
  let μ := pointedSampleLaw.prod vol
  let m := fun w : PointedTreeSample × unitInterval => w.1.subtreeMass i
  let D := fun w : PointedTreeSample × unitInterval => w.1.rescaledDistances i w.2
  have hfst := measurePreserving_fst (μ := pointedSampleLaw) (ν := vol)
  have hm : AEMeasurable m μ := by
    have hm' := aemeasurable_subtreeMass i hi
    rw [← hfst.map_eq] at hm'
    exact hm'.comp_measurable hfst.measurable
  have hD : AEMeasurable D μ := aemeasurable_rescaledDistances i hi
  let height (w : PointedTreeSample × unitInterval) :=
    (Coding.codingDist w.1.1.1 (w.1.1.2 0) w.2 +
      Coding.codingDist w.1.1.1 (w.1.1.2 0) w.1.2 -
      Coding.codingDist w.1.1.1 w.2 w.1.2) / 2
  let radial (w : PointedTreeSample × unitInterval) :=
    Coding.codingDist w.1.1.1 (w.1.1.2 0) w.1.2
  have hh : Measurable height := by
    unfold height
    apply Measurable.div _ measurable_const
    refine Measurable.sub (Measurable.add ?_ ?_) ?_ <;> apply measurable_coding <;> fun_prop
  have hr : Measurable radial := by unfold radial; apply measurable_coding <;> fun_prop
  -- Recover the root height from its distance to the extra mark along the same segment.
  let a := fun w => radial w - (hD.mk D w).2.1 * Real.sqrt (hm.mk m w)
  have ha : Measurable a := hr.sub
    ((measurable_fst.comp (measurable_snd.comp hD.measurable_mk)).mul
      (Real.continuous_sqrt.measurable.comp hm.measurable_mk))
  let S := {w | (hD.mk D w).1 = 0 ∨ a w < height w}
  have hS : MeasurableSet S := (measurableSet_eq_fun
    (measurable_fst.comp hD.measurable_mk) measurable_const).union (measurableSet_lt ha hh)
  have heq : ∀ᵐ w ∂μ, w ∈ S ↔ Coding.projection w.1.1.1 w.2 ∈ w.1.subtree i := by
    filter_upwards [hm.ae_eq_mk, hD.ae_eq_mk,
      (measurePreserving_fst (μ := pointedSampleLaw) (ν := vol)).quasiMeasurePreserving.ae
        ae_nestedGeometry] with w hmw hDw g
    have hp := Real.sqrt_pos.2 (g.mass_pos i hi)
    have hseg := mem_segment_iff.mp (g.root_mem i hi)
    have ha' : a w = dist (w.1.1.point 0) (w.1.root i) := by
      dsimp only [a]
      rw [← hmw, ← hDw]
      change radial w - (dist (w.1.root i) w.1.extra / Real.sqrt (w.1.subtreeMass i)) *
        Real.sqrt (w.1.subtreeMass i) = _
      rw [div_mul_cancel₀ _ hp.ne']
      simpa only [radial, TreeSample.point, PointedTreeSample.extra, Coding.dist_projection,
        sub_eq_iff_eq_add] using hseg.symm
    rw [g.subtree_eq i hi]
    change ((hD.mk D w).1 = 0 ∨ a w < height w) ↔ _
    rw [← hDw, ha']
    change (dist (w.1.root i) (Coding.projection w.1.1.1 w.2) /
      Real.sqrt (w.1.subtreeMass i) = 0 ∨ _) ↔ _
    rw [div_eq_zero_iff, or_iff_left hp.ne', dist_eq_zero, Set.mem_insert_iff]
    simp only [eq_comm (a := w.1.root i), Set.mem_ofPred_eq, height, TreeSample.point,
      PointedTreeSample.extra, Coding.dist_projection]
  let F := fun w => φ (hm.mk m w, hD.mk D w)
  have hF : Measurable F := hφ.comp (hm.measurable_mk.prodMk hD.measurable_mk)
  refine ((measurable_measure_prodMk_left (ν := vol) hS).inv.mul
    (Measurable.lintegral_prod_right' (ν := vol) (hF.indicator hS))).aemeasurable.congr ?_
  have hsection := Measure.ae_ae_of_ae_prod (heq.and (hm.ae_eq_mk.and hD.ae_eq_mk))
  filter_upwards [hsection, ae_nestedGeometry] with y hy g
  let T := {t | Coding.projection y.1.1 t ∈ y.subtree i}
  have hT : MeasurableSet T := Coding.measurable_projection _ (g.measurableSet_subtree i hi)
  have hsets : (Prod.mk y ⁻¹' S) =ᵐ[vol] T := hy.mono fun _ h => propext h.1
  change (vol (Prod.mk y ⁻¹' S))⁻¹ * (∫⁻ t, S.indicator F (y, t) ∂vol) = freshAverage i φ y
  rw [measure_congr hsets, freshAverage, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_indicator hT]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hy] with t ht
  change S.indicator F (y, t) = T.indicator (fun u => φ (y.subtreeMass i, y.rescaledDistances i u)) t
  by_cases hs : (y, t) ∈ S
  · have ht' : t ∈ T := ht.1.mp hs
    rw [indicator_of_mem hs, indicator_of_mem ht']
    change φ (hm.mk m (y, t), hD.mk D (y, t)) = _
    rw [← ht.2.1, ← ht.2.2]
  · have ht' : t ∉ T := fun hmem => hs (ht.1.mpr hmem)
    rw [indicator_of_notMem hs, indicator_of_notMem ht']

private theorem freshAverage_eq (i : ℕ) (hi : 1 ≤ i) {y : PointedTreeSample}
    (g : NestedGeometry y) {w : PairMarks} (hw : y.IsCodedSubtree i w.1 w.2.1 w.2.2)
    {φ : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    freshAverage i φ y =
      ∫⁻ t, φ (y.subtreeMass i, threeDistances (w.1, w.2.1, w.2.2, t)) ∂vol := by
  obtain ⟨f, hf, _, hs, ht, hmass⟩ := hw
  have hpos := Real.sqrt_pos.2 (g.mass_pos i hi)
  have hLip : LipschitzWith ⟨Real.sqrt (y.subtreeMass i), hpos.le⟩ f :=
    LipschitzWith.of_dist_le_mul fun a b => (hf a b).le
  let G := fun q : Coding.Space y.1.1 =>
    φ (y.subtreeMass i, dist (y.root i) q / Real.sqrt (y.subtreeMass i),
      dist (y.root i) y.extra / Real.sqrt (y.subtreeMass i),
      dist q y.extra / Real.sqrt (y.subtreeMass i))
  have hG : Measurable G := by unfold G; exact hφ.comp (by fun_prop)
  have hp := Coding.measurable_projection y.1.1
  have he := Coding.measurable_projection w.1
  have hset := g.measurableSet_subtree i hi
  have hcond : (ProbabilityTheory.cond vol {t | Coding.projection y.1.1 t ∈ y.subtree i}).map
      (Coding.projection y.1.1) =
      ProbabilityTheory.cond (Coding.mass y.1.1 : Measure (Coding.Space y.1.1)) (y.subtree i) := by
    change (ProbabilityTheory.cond vol (Coding.projection y.1.1 ⁻¹' y.subtree i)).map _ = _
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ hp.aemeasurable,
      Coding.coe_mass, Measure.restrict_map hp hset, Measure.map_apply hp hset]
  calc
    _ = ∫⁻ q, G q ∂ProbabilityTheory.cond
        (Coding.mass y.1.1 : Measure (Coding.Space y.1.1)) (y.subtree i) := by
      rw [← hcond, lintegral_map hG hp]
      rfl
    _ = ∫⁻ t, G (f (Coding.projection w.1 t)) ∂vol := by
      rw [← hmass, lintegral_map hG hLip.continuous.measurable]
      change ∫⁻ q, G (f q) ∂vol.map (Coding.projection w.1) = _
      exact lintegral_map (hG.comp hLip.continuous.measurable) he
    _ = _ := by
      apply lintegral_congr
      intro t
      dsimp only [G, threeDistances]
      rw [← hs, ← ht, hf, hf, hf]
      simp only [mul_div_cancel_left₀ _ hpos.ne', Coding.dist_projection]

/-- The subtree mass and the rescaled distances between the root, the first label and the extra
mark have the product law in Proposition 16. -/
theorem map_rescaledDistances_hit (h : CodedSubtreeCoupling) (i : ℕ) (hi : 1 ≤ i) :
    pointedSampleLaw.map (fun y => (y.subtreeMass i, y.rescaledDistances i (y.1.2 (y.index i)))) =
      (pointedSampleLaw.map fun y => y.subtreeMass i).prod threeDistanceLaw := by
  obtain ⟨ρ, hfst, hmarg, hcoded⟩ := h i hi
  let M := pointedSampleLaw.map fun y => y.subtreeMass i
  let Z := fun w : PointedTreeSample × PairMarks => (w.1.subtreeMass i, w.2)
  have hm := aemeasurable_subtreeMass i hi
  have hZ : AEMeasurable Z ρ := by
    have hm' := hm
    rw [← hfst] at hm'
    exact (hm'.comp_measurable measurable_fst).prodMk measurable_snd.aemeasurable
  apply Measure.ext_of_lintegral
  intro φ hφ
  let H := fun z : ℝ × PairMarks =>
    ∫⁻ t, φ (z.1, threeDistances (z.2.1, z.2.2.1, z.2.2.2, t)) ∂vol
  have hH : Measurable H := by
    let J := fun w : (ℝ × PairMarks) × unitInterval =>
      φ (w.1.1, threeDistances (w.1.2.1, w.1.2.2.1, w.1.2.2.2, w.2))
    have hJ : Measurable J := hφ.comp (measurable_fst.fst.prodMk
      (measurable_threeDistances.comp (by fun_prop)))
    exact hJ.lintegral_prod_right'
  calc
    _ = ∫⁻ y, φ (y.subtreeMass i, y.rescaledDistances i (y.1.2 (y.index i))) ∂pointedSampleLaw :=
      lintegral_map' hφ.aemeasurable (hm.prodMk (aemeasurable_rescaledDistances_hit i hi))
    _ = ∫⁻ y, freshAverage i φ y ∂pointedSampleLaw := lintegral_first_hit i hi φ hφ
    _ = ∫⁻ w, freshAverage i φ w.1 ∂ρ := by
      rw [← lintegral_map' (μ := ρ) (f := freshAverage i φ) ?_ measurable_fst.aemeasurable, hfst]
      rw [hfst]
      exact aemeasurable_freshAverage i hi hφ
    _ = ∫⁻ w, H (Z w) ∂ρ := by
      have hg := ae_of_ae_map (μ := ρ) measurable_fst.aemeasurable
        (hfst ▸ ae_nestedGeometry)
      exact lintegral_congr_ae ((hg.and hcoded).mono fun _ hw => freshAverage_eq i hi hw.1 hw.2 hφ)
    _ = ∫⁻ z, H z ∂M.prod pairLaw := by rw [← lintegral_map' hH.aemeasurable hZ, hmarg]
    _ = ∫⁻ a, ∫⁻ w, φ (a, threeDistances w) ∂tripleLaw ∂M := by
      rw [lintegral_prod _ hH.aemeasurable]
      apply lintegral_congr
      intro a
      have htest : Measurable (fun w : TripleMarks => φ (a, threeDistances w)) :=
        hφ.comp (measurable_const.prodMk measurable_threeDistances)
      have houter : Measurable (fun w : PairMarks => H (a, w)) :=
        hH.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ htest.aemeasurable, lintegral_prod _ houter.aemeasurable]
      apply lintegral_congr
      intro e
      have htest' : Measurable (fun u : unitInterval × unitInterval × unitInterval =>
          φ (a, threeDistances (e, u))) := htest.comp (measurable_const.prodMk measurable_id)
      have houter' : Measurable (fun u : unitInterval × unitInterval => H (a, e, u)) :=
        houter.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ htest'.aemeasurable, lintegral_prod _ houter'.aemeasurable]
      apply lintegral_congr
      intro t
      have htest'' : Measurable (fun u : unitInterval × unitInterval =>
          φ (a, threeDistances (e, t, u))) := htest'.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ htest''.aemeasurable]
    _ = _ := by
      change _ = ∫⁻ z, φ z ∂M.prod (tripleLaw.map threeDistances)
      rw [lintegral_prod _ hφ.aemeasurable]
      apply lintegral_congr
      intro a
      exact (lintegral_map (hφ.comp (by fun_prop)) measurable_threeDistances).symm

private def crossingOf (d : ℝ × ℝ × ℝ) : ℝ :=
  min ((d.1 + d.2.1 - d.2.2) / 2) ((d.1 + d.2.2 - d.2.1) / 2)

private theorem measurable_crossingOf : Measurable crossingOf := by
  unfold crossingOf
  exact ((measurable_fst.add measurable_snd.fst).sub measurable_snd.snd |>.div
    measurable_const).min
    ((measurable_fst.add measurable_snd.snd).sub measurable_snd.fst |>.div measurable_const)

private theorem crossingOf_eq (y : PointedTreeSample) (i : ℕ) (hi : 1 ≤ i) :
    crossingOf (y.rescaledDistances i (y.1.2 (y.index i))) =
      y.crossing i / Real.sqrt (y.subtreeMass i) := by
  let p := y.root i
  let q := y.1.point (y.index i)
  let b := y.branching p q
  have hb : y.root (i + 1) = b := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    simp [PointedTreeSample.root, PointedTreeSample.nested, p, q, b, PointedTreeSample.index,
      PointedTreeSample.subtree, Nat.add_comm]
  let marks : Fin 2 → Coding.Space y.1.1 := ![p, q]
  have hbp : dist y.extra p = dist y.extra b + dist b p :=
    dist_eq_dist_spanProjection_add_dist (Coding.fourPoint _) y.1.segments marks y.extra
      (sample_mem_span marks (0 : Fin 2))
  have hbq : dist y.extra q = dist y.extra b + dist b q :=
    dist_eq_dist_spanProjection_add_dist (Coding.fourPoint _) y.1.segments marks y.extra
      (sample_mem_span marks (1 : Fin 2))
  have hspan : span marks = segment p q := by
    ext x
    simp only [span, mem_iUnion]
    constructor
    · rintro ⟨j, k, hk⟩
      fin_cases j <;> fin_cases k
      · change x ∈ segment p p at hk
        rw [mem_segment_iff, dist_self, dist_comm x p, add_self_eq_zero, dist_eq_zero] at hk
        rw [← hk]
        exact RealTree.left_mem_segment p q
      · exact hk
      · exact (segment_comm q p) ▸ hk
      · change x ∈ segment q q at hk
        rw [mem_segment_iff, dist_self, dist_comm x q, add_self_eq_zero, dist_eq_zero] at hk
        rw [← hk]
        exact RealTree.right_mem_segment p q
    · exact fun hx => ⟨0, 1, hx⟩
  have hsum : dist p b + dist b q = dist p q := by
    apply mem_segment_iff.mp
    rw [← hspan]
    exact spanProjection_mem (Coding.fourPoint _) y.1.segments marks y.extra
  have hp : (dist p q + dist p y.extra - dist q y.extra) / 2 = dist p b := by
    linarith [dist_comm p y.extra, dist_comm q y.extra, dist_comm p b]
  have hq : (dist p q + dist q y.extra - dist p y.extra) / 2 = dist q b := by
    linarith [dist_comm p y.extra, dist_comm q y.extra, dist_comm p b, dist_comm q b]
  change min ((_ + _ - _) / 2) ((_ + _ - _) / 2) = _
  unfold PointedTreeSample.crossing
  rw [hb]
  change min ((dist p q / _ + dist p y.extra / _ - dist q y.extra / _) / 2)
    ((dist p q / _ + dist q y.extra / _ - dist p y.extra / _) / 2) = _
  rw [← add_div, ← sub_div, ← add_div, ← sub_div, div_right_comm _ _ 2,
    div_right_comm _ _ 2, hp, hq, min_div_div_right (Real.sqrt_nonneg _)]

/-- The rescaled crossing in Proposition 16 has the same law at every level as the first crossing. -/
theorem map_rescaled_crossing (h : CodedSubtreeCoupling) (i : ℕ) (hi : 1 ≤ i) :
    pointedSampleLaw.map (fun y => y.crossing i / Real.sqrt (y.subtreeMass i)) =
      pointedSampleLaw.map (fun y => y.crossing 1) := by
  have hlaw (j : ℕ) (hj : 1 ≤ j) :
      pointedSampleLaw.map (fun y => y.crossing j / Real.sqrt (y.subtreeMass j)) =
        threeDistanceLaw.map crossingOf := by
    rw [← Measure.map_congr (ae_of_all _ fun y => crossingOf_eq y j hj)]
    let F := fun y : PointedTreeSample => (y.subtreeMass j, y.rescaledDistances j (y.1.2 (y.index j)))
    have hF : AEMeasurable F pointedSampleLaw :=
      (aemeasurable_subtreeMass j hj).prodMk (aemeasurable_rescaledDistances_hit j hj)
    change pointedSampleLaw.map ((crossingOf ∘ Prod.snd) ∘ F) = _
    rw [← AEMeasurable.map_map_of_aemeasurable
      (measurable_crossingOf.comp measurable_snd).aemeasurable hF, map_rescaledDistances_hit h j hj]
    have sampleLawProbability : IsProbabilityMeasure pointedSampleLaw := by
      unfold pointedSampleLaw brownianSampleLaw
      infer_instance
    have distanceLawProbability : IsProbabilityMeasure threeDistanceLaw := by
      change IsProbabilityMeasure (tripleLaw.map threeDistances)
      infer_instance
    rw [← Measure.map_map measurable_crossingOf measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul]
  rw [hlaw i hi, ← hlaw 1 le_rfl]
  congr 1
  funext y
  have hm : y.subtreeMass 1 = 1 := by
    change (Coding.mass y.1.1 : Measure (Coding.Space y.1.1)).real Set.univ = 1
    simp [measureReal_def]
  rw [hm, Real.sqrt_one, div_one]

/-- The two-point distance for the unscaled coding in Proposition 16 has a Rayleigh distribution. -/
theorem measureReal_codingDist_le (r : ℝ) (hr : 0 ≤ r) :
    ((ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
      ((volume : Measure unitInterval).prod volume)).real
        {w | Coding.codingDist w.1 w.2.1 w.2.2 ≤ r} = 1 - Real.exp (-2 * r ^ 2) := by
  let F := fun z : (C(unitInterval, ℝ) × (ℕ → unitInterval)) × unitInterval =>
    (z.1.1, z.1.2 0, z.2)
  have hF : Measurable F := by fun_prop
  have hlaw : BGW.Fragmentation.brownianProbeCoordinatesLaw.toMeasure.map F = pairLaw := by
    let timeLaw := Measure.infinitePi fun _ : ℕ => vol
    let eval := fun u : ℕ → unitInterval => u 0
    let A := Prod.map (Prod.map (id : C(unitInterval, ℝ) → C(unitInterval, ℝ)) eval)
      (id : unitInterval → unitInterval)
    let assoc : ((C(unitInterval, ℝ) × unitInterval) × unitInterval) ≃ᵐ PairMarks :=
      MeasurableEquiv.prodAssoc
    change (((VervaatBridge.law : Measure C(unitInterval, ℝ)).prod timeLaw).prod vol).map
      (assoc ∘ A) = _
    rw [← Measure.map_map assoc.measurable (by dsimp [A, eval]; fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
      ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, Measure.map_id]
    rw [show timeLaw.map eval = vol from Measure.infinitePi_map_eval _ 0, Measure.prodAssoc_prod]
  have hdist (z) : BGW.Fragmentation.brownianDistanceToProbe 1 z =
      2 * Coding.codingDist (F z).1 (F z).2.1 (F z).2.2 := by
    exact Coding.codingDist_smul z.1.1 2 (by norm_num) _ _
  obtain ⟨hd, hcdf⟩ := BGW.Fragmentation.brownianDistanceToProbe_rayleigh 1 (2 * r) (by positivity)
  have hS : MeasurableSet {w : PairMarks | Coding.codingDist w.1 w.2.1 w.2.2 ≤ r} :=
    measurableSet_le (measurable_coding measurable_fst measurable_snd.fst measurable_snd.snd)
      measurable_const
  change pairLaw.real _ = _
  rw [← hlaw, measureReal_def, Measure.map_apply hF hS]
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hd measurableSet_Iic] at hcdf
  have hpre : F ⁻¹' {w | Coding.codingDist w.1 w.2.1 w.2.2 ≤ r} =
      BGW.Fragmentation.brownianDistanceToProbe 1 ⁻¹' Iic (2 * r) := by
    ext z
    change Coding.codingDist (F z).1 (F z).2.1 (F z).2.2 ≤ r ↔
      BGW.Fragmentation.brownianDistanceToProbe 1 z ≤ 2 * r
    rw [hdist, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
  rw [hpre, hcdf]
  congr 2
  ring

end

end PreferentialAttachmentSeed
