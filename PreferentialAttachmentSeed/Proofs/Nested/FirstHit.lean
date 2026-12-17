/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Nested.Defs
public import PreferentialAttachmentSeed.Proofs.Nested.Geometry
public import BGW.Fragmentation.BrownianCutDistanceLawAuxDefs
public import Mathlib.Probability.Independence.InfinitePi

/-!
# First labels in the nested subtrees

A scan of the sampled coding times gives measurable versions of the subtree data.
Integrating the trial coordinate independently of its preceding coordinates gives
the conditional sampling identity used in Proposition 16.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

namespace PreferentialAttachmentSeed

noncomputable section

open scoped Classical

private abbrev vol : Measure unitInterval := volume

private def height (y : PointedTreeSample) (t : unitInterval) : ℝ :=
  (Coding.codingDist y.1.1 (y.1.2 0) t + Coding.codingDist y.1.1 (y.1.2 0) y.2 -
    Coding.codingDist y.1.1 t y.2) / 2

private def radial (y : PointedTreeSample) (t : unitInterval) : ℝ :=
  Coding.codingDist y.1.1 (y.1.2 0) t

private theorem measurable_coding {α : Type*} [MeasurableSpace α]
    {e : α → C(unitInterval, ℝ)} {s t : α → unitInterval}
    (he : Measurable e) (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun x => Coding.codingDist (e x) (s x) (t x)) :=
  BGW.Fragmentation.BrownianCutDistanceLaw.continuous_codingDistance.measurable.comp
    (he.prodMk (hs.prodMk ht))

private theorem measurable_height : Measurable (fun w : PointedTreeSample × unitInterval =>
    height w.1 w.2) := by
  unfold height
  apply Measurable.div _ measurable_const
  apply Measurable.sub (Measurable.add _ _) <;> apply measurable_coding <;> fun_prop

private theorem measurable_radial : Measurable (fun w : PointedTreeSample × unitInterval =>
    radial w.1 w.2) := by
  unfold radial
  apply measurable_coding <;> fun_prop

private def cut (y : PointedTreeSample) (a : ℝ) : Set unitInterval :=
  {t | a < height y t ∨ height y t = a ∧ radial y t = a}

private theorem measurableSet_cut {α : Type*} [MeasurableSpace α]
    {y : α → PointedTreeSample} {a : α → ℝ} {t : α → unitInterval}
    (hy : Measurable y) (ha : Measurable a) (ht : Measurable t) :
    MeasurableSet {x | t x ∈ cut (y x) (a x)} := by
  have hh := measurable_height.comp (hy.prodMk ht)
  have hr := measurable_radial.comp (hy.prodMk ht)
  exact (measurableSet_lt ha hh).union ((measurableSet_eq_fun hh ha).inter
    (measurableSet_eq_fun hr ha))

private def cutMass (y : PointedTreeSample) (a : ℝ) : ℝ := (vol (cut y a)).toReal

private theorem measurable_cutVolume {α : Type*} [MeasurableSpace α]
    {y : α → PointedTreeSample} {a : α → ℝ}
    (hy : Measurable y) (ha : Measurable a) : Measurable (fun x => vol (cut (y x) (a x))) :=
  measurable_measure_prodMk_left
    (measurableSet_cut (hy.comp measurable_fst) (ha.comp measurable_fst) measurable_snd)

private theorem measurable_cutMass {α : Type*} [MeasurableSpace α]
    {y : α → PointedTreeSample} {a : α → ℝ}
    (hy : Measurable y) (ha : Measurable a) : Measurable (fun x => cutMass (y x) (a x)) :=
  ENNReal.measurable_toReal.comp (measurable_cutVolume hy ha)

private def distances (y : PointedTreeSample) (a : ℝ) (t : unitInterval) : ℝ × ℝ × ℝ :=
  let r := Real.sqrt (cutMass y a)
  ((a + radial y t - 2 * min a (height y t)) / r,
    (radial y y.2 - a) / r, Coding.codingDist y.1.1 t y.2 / r)

private theorem measurable_distances {α : Type*} [MeasurableSpace α]
    {y : α → PointedTreeSample} {a : α → ℝ} {t : α → unitInterval}
    (hy : Measurable y) (ha : Measurable a) (ht : Measurable t) :
    Measurable (fun x => distances (y x) (a x) (t x)) := by
  have hh := measurable_height.comp (hy.prodMk ht)
  have hr := measurable_radial.comp (hy.prodMk ht)
  have hv := measurable_radial.comp (hy.prodMk (measurable_snd.comp hy))
  have hs := Real.continuous_sqrt.measurable.comp (measurable_cutMass hy ha)
  have hd := measurable_coding (measurable_fst.comp (measurable_fst.comp hy)) ht
    (measurable_snd.comp hy)
  exact (((ha.add hr).sub (measurable_const.mul (ha.min hh))).div hs).prodMk
    (((hv.sub ha).div hs).prodMk (hd.div hs))

private def rootHeight (y : PointedTreeSample) (i : ℕ) : ℝ :=
  dist (y.1.point 0) (y.root i)

private theorem height_eq_product (y : PointedTreeSample) (t : unitInterval) :
    height y t = Metric.gromovProduct (y.1.point 0) y.extra (Coding.projection y.1.1 t) := by
  simp only [height, Metric.gromovProduct_eq, TreeSample.point, PointedTreeSample.extra,
    Coding.dist_projection]
  rw [Coding.codingDist_comm y.1.1 t y.2, add_comm]

private theorem radial_eq_dist (y : PointedTreeSample) (t : unitInterval) :
    radial y t = dist (y.1.point 0) (Coding.projection y.1.1 t) :=
  (Coding.dist_projection _ _ _).symm

private theorem spine_dist {X : Type*} [MetricSpace X] (h4 : FourPoint X)
    {o v p : X} (hp : p ∈ segment o v) (q : X) :
    dist p q = dist o p + dist o q - 2 * min (dist o p) (Metric.gromovProduct o v q) := by
  let g : X → X → X → ℝ := Metric.gromovProduct
  have hpv : g o p v = dist o p := by
    change Metric.gromovProduct o p v = _
    rw [Metric.gromovProduct_eq]
    linarith [mem_segment_iff.mp hp]
  have hl := gromovProduct_ge_min h4 o p q v
  change min (g o p v) (g o v q) ≤ g o p q at hl
  rw [hpv] at hl
  have hu : g o p q ≤ min (dist o p) (g o v q) := by
    apply le_min (Metric.gromovProduct_le_dist_left _ _ _) _
    by_contra! h
    have hh := gromovProduct_ge_min h4 o v q p
    rw [Metric.gromovProduct_comm o v p] at hh
    change min (g o p v) (g o p q) ≤ g o v q at hh
    rw [hpv] at hh
    exact (not_lt_of_ge hh) (lt_min
      (h.trans_le (Metric.gromovProduct_le_dist_left _ _ _)) h)
  have h := le_antisymm hu hl
  change Metric.gromovProduct o p q = _ at h
  rw [Metric.gromovProduct_eq] at h
  linarith

private theorem root_dist (y : PointedTreeSample) (g : NestedGeometry y) {i : ℕ}
    (hi : 1 ≤ i) (t : unitInterval) :
    dist (y.root i) (Coding.projection y.1.1 t) =
      rootHeight y i + radial y t - 2 * min (rootHeight y i) (height y t) := by
  rw [height_eq_product, radial_eq_dist]
  exact spine_dist (Coding.fourPoint _) (g.root_mem i hi) _

private theorem cut_eq (y : PointedTreeSample) (g : NestedGeometry y) {i : ℕ} (hi : 1 ≤ i) :
    cut y (rootHeight y i) = {t | Coding.projection y.1.1 t ∈ y.subtree i} := by
  ext t
  rw [g.subtree_eq i hi, mem_ofPred_eq, mem_insert_iff, mem_ofPred_eq]
  have hh : height y t = (dist (y.1.point 0) (Coding.projection y.1.1 t) +
      dist (y.1.point 0) y.extra - dist (Coding.projection y.1.1 t) y.extra) / 2 := by
    rw [height_eq_product, Metric.gromovProduct_eq, dist_comm y.extra, add_comm]
  change (_ < height y t ∨ height y t = _ ∧ radial y t = _) ↔ _
  rw [← hh]
  apply or_comm.trans ?_
  apply or_congr_left
  constructor
  · rintro ⟨ht, hr⟩
    have hd := root_dist y g hi t
    rw [ht, hr, min_self] at hd
    exact (dist_eq_zero.mp (by linarith : dist (y.root i) (Coding.projection y.1.1 t) = 0)).symm
  · intro ht
    have hprod := height_eq_product y t
    have hs := mem_segment_iff.mp (g.root_mem i hi)
    rw [ht, Metric.gromovProduct_eq, dist_comm y.extra (y.root i)] at hprod
    rw [radial_eq_dist, ht]
    exact ⟨by unfold rootHeight; linarith, rfl⟩

private theorem cutMass_eq (y : PointedTreeSample) (g : NestedGeometry y) {i : ℕ} (hi : 1 ≤ i) :
    cutMass y (rootHeight y i) = y.subtreeMass i := by
  rw [cutMass, cut_eq y g hi]
  unfold PointedTreeSample.subtreeMass
  rw [measureReal_def, Coding.mass_apply _ (g.measurableSet_subtree i hi)]
  rfl

private theorem distances_eq (y : PointedTreeSample) (g : NestedGeometry y) {i : ℕ}
    (hi : 1 ≤ i) (t : unitInterval) :
    distances y (rootHeight y i) t = y.rescaledDistances i t := by
  have h := mem_segment_iff.mp (g.root_mem i hi)
  have hv : radial y y.2 - rootHeight y i = dist (y.root i) y.extra := by
    rw [radial_eq_dist]
    change dist (y.1.point 0) y.extra - dist (y.1.point 0) (y.root i) = _
    linarith
  simp only [distances, PointedTreeSample.rescaledDistances, cutMass_eq y g hi,
    ← root_dist y g hi, hv, ← Coding.dist_projection]
  rfl

/-- After reading the first positive labels, the scan stores the number of hits and the
height of the current subtree root. -/
private def scan (y : PointedTreeSample) : ℕ → ℕ × ℝ
  | 0 => (0, 0)
  | n + 1 =>
    let s := scan y n
    let t := y.1.2 (n + 1)
    if t ∈ cut y s.2 then (s.1 + 1, height y t) else s

private theorem measurable_time (k : ℕ) :
    Measurable (fun y : PointedTreeSample => y.1.2 k) :=
  (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)

private theorem measurable_scan (n : ℕ) : Measurable (fun y : PointedTreeSample => scan y n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let time : PointedTreeSample → unitInterval := fun y => y.1.2 (n + 1)
    have ht : Measurable time :=
      (measurable_pi_apply (n + 1)).comp (measurable_snd.comp measurable_fst)
    have hp : Measurable (fun y : PointedTreeSample => (y, time y)) :=
      measurable_id.prodMk ht
    have hm := measurable_height.comp hp
    simp only [scan]
    exact Measurable.ite (measurableSet_cut measurable_id ih.snd ht)
      ((ih.fst.add_const 1).prodMk hm) ih

private theorem geom_index_pos (y : PointedTreeSample) (g : NestedGeometry y) (i : ℕ)
    (hi : 1 ≤ i) : 1 ≤ y.index i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : i = 0
    · subst i
      rw [g.index_one]
    · exact (ih (by omega)).trans (g.index_lt i (by omega)).le

private theorem height_step (y : PointedTreeSample) (g : NestedGeometry y) {i : ℕ}
    (hi : 1 ≤ i) : rootHeight y (i + 1) = height y (y.1.2 (y.index i)) := by
  rw [height_eq_product, Metric.gromovProduct_eq, dist_comm y.extra,
    add_comm (dist (y.1.point 0) y.extra)]
  exact (g.height_step i hi).2.2.1

private theorem scan_spec (y : PointedTreeSample) (g : NestedGeometry y) (n : ℕ) :
    let c := (scan y n).1
    (c = 0 ∨ y.index c ≤ n) ∧ n < y.index (c + 1) ∧
      (scan y n).2 = rootHeight y (c + 1) := by
  induction n with
  | zero =>
    change (0 = 0 ∨ _) ∧ 0 < y.index 1 ∧ 0 = rootHeight y 1
    refine ⟨Or.inl rfl, by simp [g.index_one], ?_⟩
    simp [rootHeight, PointedTreeSample.root, PointedTreeSample.nested]
  | succ n ih =>
    let c := (scan y n).1
    change (c = 0 ∨ y.index c ≤ n) ∧ n < y.index (c + 1) ∧ _ at ih
    have he : y.1.2 (n + 1) ∈ cut y (scan y n).2 ↔ n + 1 = y.index (c + 1) := by
      rw [ih.2.2, cut_eq y g (by omega)]
      constructor
      · intro hm
        have hle : y.index (c + 1) ≤ n + 1 := Nat.sInf_le
          (show n + 1 ∈ {j | 1 ≤ j ∧ y.1.point j ∈ y.subtree (c + 1)} from
            ⟨by omega, hm⟩)
        omega
      · intro h
        rw [h]
        exact g.point_mem _ (by omega)
    rw [scan]
    split
    · rename_i h
      have hh := he.mp h
      change ((c + 1) = 0 ∨ y.index (c + 1) ≤ n + 1) ∧
        n + 1 < y.index (c + 1 + 1) ∧ height y (y.1.2 (n + 1)) = rootHeight y (c + 1 + 1)
      rw [hh]
      exact ⟨Or.inr le_rfl, g.index_lt _ (by omega), (height_step y g (by omega)).symm⟩
    · rename_i h
      have hne := mt he.mpr h
      have hl : n < y.index (c + 1) := ih.2.1
      have hl' : n + 1 < y.index (c + 1) := by omega
      exact ⟨ih.1.imp_right (fun hle => hle.trans (Nat.le_succ n)), hl', ih.2.2⟩

private def trial (i n : ℕ) (y : PointedTreeSample) : Prop :=
  (scan y n).1 + 1 = i ∧ y.1.2 (n + 1) ∈ cut y (scan y n).2

private theorem measurableSet_trial (i n : ℕ) :
    MeasurableSet {y | trial i n y} := by
  exact (measurableSet_eq_fun ((measurable_scan n).fst.add_const 1) measurable_const).inter
    (measurableSet_cut measurable_id (measurable_scan n).snd (by fun_prop))

private theorem trial_iff (y : PointedTreeSample) (g : NestedGeometry y) {i n : ℕ} (hi : 1 ≤ i) :
    trial i n y ↔ n + 1 = y.index i := by
  have hs := scan_spec y g n
  let c := (scan y n).1
  change (c = 0 ∨ y.index c ≤ n) ∧ n < y.index (c + 1) ∧
    (scan y n).2 = rootHeight y (c + 1) at hs
  have hmono : StrictMono (fun j => y.index (j + 1)) :=
    strictMono_nat_of_lt_succ fun j => g.index_lt (j + 1) (by omega)
  constructor
  · rintro ⟨hc, hm⟩
    rw [hs.2.2, hc, cut_eq y g hi] at hm
    have hle : y.index i ≤ n + 1 := Nat.sInf_le
      (show n + 1 ∈ {j | 1 ≤ j ∧ y.1.point j ∈ y.subtree i} from ⟨by omega, hm⟩)
    rw [hc] at hs
    omega
  · intro hh
    have hc : c + 1 = i := by
      rcases lt_trichotomy (c + 1) i with h | h | h
      · have hl := hmono (show c < i - 1 by omega)
        change y.index (c + 1) < y.index (i - 1 + 1) at hl
        rw [show i - 1 + 1 = i by omega] at hl
        have ht := hs.2.1
        exact (by omega : False).elim
      · exact h
      · have hl := hmono.monotone (show i - 1 ≤ c - 1 by omega)
        change y.index (i - 1 + 1) ≤ y.index (c - 1 + 1) at hl
        rw [show i - 1 + 1 = i by omega, show c - 1 + 1 = c by omega] at hl
        have ht := hs.1
        exact (by omega : False).elim
    refine ⟨hc, ?_⟩
    rw [hs.2.2, hc, cut_eq y g hi, hh]
    exact g.point_mem i hi

private def indexVersion (i : ℕ) (y : PointedTreeSample) : ℕ :=
  sInf {j | 1 ≤ j ∧ trial i (j - 1) y}

private theorem measurable_indexVersion (i : ℕ) : Measurable (indexVersion i) := by
  apply measurable_to_countable'
  intro j
  have hm (k : ℕ) : MeasurableSet {y | 1 ≤ k ∧ trial i (k - 1) y} :=
    (MeasurableSet.const _).inter (measurableSet_trial i (k - 1))
  by_cases hj : j = 0
  · subst j
    have he : indexVersion i ⁻¹' {0} = ⋂ k : ℕ, {y | 1 ≤ k ∧ trial i (k - 1) y}ᶜ := by
      ext y
      simp [indexVersion, Nat.sInf_eq_zero, Set.eq_empty_iff_forall_notMem]
    rw [he]
    exact MeasurableSet.iInter fun k => (hm k).compl
  · have he : indexVersion i ⁻¹' {j} =
        {y | 1 ≤ j ∧ trial i (j - 1) y} ∩
          ⋂ k : ℕ, {y | k < j → ¬ (1 ≤ k ∧ trial i (k - 1) y)} := by
      ext y
      change sInf {k | 1 ≤ k ∧ trial i (k - 1) y} = j ↔ _
      simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
      constructor
      · intro h
        have hn : {k | 1 ≤ k ∧ trial i (k - 1) y}.Nonempty := by
          by_contra hn
          rw [Set.not_nonempty_iff_eq_empty.mp hn, Nat.sInf_empty] at h
          exact hj h.symm
        exact ⟨h ▸ Nat.sInf_mem hn, fun k hk hm => (not_le_of_gt hk) (h ▸ Nat.sInf_le hm)⟩
      · rintro ⟨h, hmin⟩
        have hn : {k | 1 ≤ k ∧ trial i (k - 1) y}.Nonempty := ⟨j, h⟩
        exact le_antisymm (Nat.sInf_le h) (le_of_not_gt fun hl =>
          hmin _ hl (Nat.sInf_mem hn))
    rw [he]
    refine (hm j).inter (MeasurableSet.iInter fun k => ?_)
    by_cases hk : k < j
    · simp only [hk, true_implies]
      exact (hm k).compl
    · simp [hk]

private theorem indexVersion_eq (y : PointedTreeSample) (g : NestedGeometry y)
    {i : ℕ} (hi : 1 ≤ i) : indexVersion i y = y.index i := by
  have he : {j | 1 ≤ j ∧ trial i (j - 1) y} = {y.index i} := by
    ext j
    simp only [mem_ofPred_eq, mem_singleton_iff, trial_iff y g hi]
    have hp := geom_index_pos y g i hi
    omega
  simp [indexVersion, he]

private def heightVersion (i : ℕ) (y : PointedTreeSample) : ℝ :=
  (scan y (indexVersion i y - 1)).2

private theorem measurable_at_index {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → ℕ → β} {j : α → ℕ} (hf : ∀ n, Measurable (fun x => f x n))
    (hj : Measurable j) : Measurable (fun x => f x (j x)) :=
  (measurable_from_prod_countable_left (f := fun w : α × ℕ => f w.1 w.2) hf).comp (measurable_id.prodMk hj)

private theorem measurable_heightVersion (i : ℕ) : Measurable (heightVersion i) := by
  have hn : Measurable (fun y => indexVersion i y - 1) :=
    (measurable_of_countable (fun n : ℕ => n - 1)).comp (measurable_indexVersion i)
  exact (measurable_at_index measurable_scan hn).snd

private theorem heightVersion_eq (y : PointedTreeSample) (g : NestedGeometry y)
    {i : ℕ} (hi : 1 ≤ i) : heightVersion i y = rootHeight y i := by
  have hp := geom_index_pos y g i hi
  have hh : y.index i - 1 + 1 = y.index i := by omega
  have ht := (trial_iff y g hi).2 hh
  have hs := (scan_spec y g (y.index i - 1)).2.2
  rw [show (scan y (y.index i - 1)).1 + 1 = i from ht.1] at hs
  simpa only [heightVersion, indexVersion_eq y g hi] using hs

/-- The subtree mass has a measurable version. -/
theorem aemeasurable_subtreeMass (i : ℕ) (hi : 1 ≤ i) :
    AEMeasurable (fun y => y.subtreeMass i) pointedSampleLaw :=
  (measurable_cutMass measurable_id (measurable_heightVersion i)).aemeasurable.congr
    (ae_nestedGeometry.mono fun y g => by
      change cutMass y (heightVersion i y) = y.subtreeMass i
      rw [heightVersion_eq y g hi, cutMass_eq y g hi])

/-- The first label in a subtree has a measurable index. -/
theorem aemeasurable_index (i : ℕ) (hi : 1 ≤ i) :
    AEMeasurable (fun y => y.index i) pointedSampleLaw :=
  (measurable_indexVersion i).aemeasurable.congr
    (ae_nestedGeometry.mono fun y g => indexVersion_eq y g hi)

/-- The length of the crossing in a subtree has a measurable version. -/
theorem aemeasurable_crossing (i : ℕ) (hi : 1 ≤ i) :
    AEMeasurable (fun y => y.crossing i) pointedSampleLaw := by
  let t (y : PointedTreeSample) := y.1.2 (indexVersion i y)
  have ht : Measurable t :=
    measurable_at_index (fun n => by fun_prop) (measurable_indexVersion i)
  have hnext : 1 ≤ i + 1 := by omega
  have hm := ((measurable_heightVersion (i + 1)).sub (measurable_heightVersion i)).min
    ((measurable_radial.comp (measurable_id.prodMk ht)).sub (measurable_heightVersion (i + 1)))
  refine hm.aemeasurable.congr (ae_nestedGeometry.mono fun y g => ?_)
  dsimp only [Function.comp_def, id_eq] at *
  change min (heightVersion (i + 1) y - heightVersion i y)
    (radial y (t y) - heightVersion (i + 1) y) = y.crossing i
  rw [heightVersion_eq y g hnext, heightVersion_eq y g hi]
  have ht' : t y = y.1.2 (y.index i) := by simp only [t, indexVersion_eq y g hi]
  have h₁ := spine_dist (Coding.fourPoint y.1.1) (g.root_mem i hi) (y.root (i + 1))
  have hseg := mem_segment_iff.mp (g.root_mem (i + 1) hnext)
  have hprod : Metric.gromovProduct (y.1.point 0) y.extra (y.root (i + 1)) =
      rootHeight y (i + 1) := by
    rw [Metric.gromovProduct_eq, dist_comm y.extra (y.root (i + 1))]
    unfold rootHeight
    linarith
  have hle : rootHeight y i ≤ rootHeight y (i + 1) := (g.height_step i hi).2.1.le
  rw [hprod] at h₁
  change dist (y.root i) (y.root (i + 1)) =
    rootHeight y i + rootHeight y (i + 1) - 2 * min (rootHeight y i) (rootHeight y (i + 1)) at h₁
  rw [min_eq_left hle] at h₁
  have h₂ := root_dist y g hnext (t y)
  rw [ht', ← height_step y g hi, min_self] at h₂
  rw [ht', PointedTreeSample.crossing, dist_comm (y.1.point (y.index i)), h₁]
  change min _ _ = min _ (dist (y.root (i + 1)) (Coding.projection _ _))
  rw [h₂]
  congr 1 <;> ring

/-- The rescaled distances to a fresh coding time have a jointly measurable version. -/
theorem aemeasurable_rescaledDistances (i : ℕ) (hi : 1 ≤ i) :
    AEMeasurable (fun w : PointedTreeSample × unitInterval => w.1.rescaledDistances i w.2)
      (pointedSampleLaw.prod volume) := by
  refine (measurable_distances measurable_fst ((measurable_heightVersion i).comp measurable_fst)
    measurable_snd).aemeasurable.congr ?_
  exact (measurePreserving_fst (μ := pointedSampleLaw) (ν := vol)).quasiMeasurePreserving.ae
    ae_nestedGeometry |>.mono fun w g => by
      change distances w.1 (heightVersion i w.1) w.2 = _
      rw [heightVersion_eq w.1 g hi, distances_eq w.1 g hi]

/-- The rescaled distances to the first label in the subtree have a measurable version. -/
theorem aemeasurable_rescaledDistances_hit (i : ℕ) (hi : 1 ≤ i) :
    AEMeasurable (fun y => y.rescaledDistances i (y.1.2 (y.index i))) pointedSampleLaw := by
  have ht : Measurable (fun y : PointedTreeSample => y.1.2 (indexVersion i y)) :=
    measurable_at_index (fun n => by fun_prop) (measurable_indexVersion i)
  refine (measurable_distances measurable_id (measurable_heightVersion i) ht).aemeasurable.congr
    (ae_nestedGeometry.mono fun y g => ?_)
  change distances y (heightVersion i y) (y.1.2 (indexVersion i y)) = _
  rw [heightVersion_eq y g hi, distances_eq y g hi, indexVersion_eq y g hi]

private abbrev timeLaw : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ : ℕ => vol

private theorem lintegral_sample (f : PointedTreeSample → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂pointedSampleLaw =
      ∫⁻ v, ∫⁻ e, ∫⁻ u, f ((e, u), v) ∂timeLaw ∂VervaatBridge.law ∂vol := by
  rw [pointedSampleLaw, brownianSampleLaw, lintegral_prod_symm' _ hf]
  apply lintegral_congr
  intro v
  exact lintegral_prod _ (hf.comp (measurable_id.prodMk measurable_const)).aemeasurable

private theorem prefix_trial_map (k : ℕ) :
    timeLaw.map (fun u => ((Finset.range k).restrict u, u k)) =
      (timeLaw.map (Finset.range k).restrict).prod vol := by
  have hind : iIndepFun (fun (j : ℕ) (u : ℕ → unitInterval) => u j) timeLaw :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hdis : Disjoint (Finset.range k) ({k} : Finset ℕ) := by simp
  have hp := hind.indepFun_finset (Finset.range k) {k} hdis (fun j => measurable_pi_apply j)
  let k' : ({k} : Finset ℕ) := ⟨k, by simp⟩
  have hi := hp.comp measurable_id (measurable_pi_apply k')
  have hm := hi.map_prod_eq_prod_map_map (Finset.measurable_restrict _).aemeasurable
    (measurable_pi_apply k).aemeasurable
  change _ = (timeLaw.map (Finset.range k).restrict).prod
    (timeLaw.map (fun u => u k)) at hm
  rw [Measure.infinitePi_map_eval] at hm
  exact hm

/-- A trial coordinate has the uniform law independently of the preceding coordinates. -/
private theorem lintegral_trial (k : ℕ) (f : PointedTreeSample × unitInterval → ℝ≥0∞)
    (hf : Measurable f)
    (hprefix : ∀ (e : C(unitInterval, ℝ)) (u u' : ℕ → unitInterval) (v t : unitInterval),
      (∀ j < k, u j = u' j) → f (((e, u), v), t) = f (((e, u'), v), t)) :
    ∫⁻ y, f (y, y.1.2 k) ∂pointedSampleLaw =
      ∫⁻ y, ∫⁻ t, f (y, t) ∂vol ∂pointedSampleLaw := by
  have hleft : Measurable (fun y : PointedTreeSample => f (y, y.1.2 k)) :=
    hf.comp (measurable_id.prodMk (measurable_time k))
  rw [lintegral_sample _ hleft, lintegral_sample _ hf.lintegral_prod_right']
  apply lintegral_congr fun v => lintegral_congr fun e => ?_
  let pad (u : ↥(Finset.range k) → unitInterval) : ℕ → unitInterval :=
    Function.updateFinset (fun _ => 0) (Finset.range k) u
  have hp : Measurable pad := measurable_updateFinset
  let F (w : (↥(Finset.range k) → unitInterval) × unitInterval) :=
    f (((e, pad w.1), v), w.2)
  have hF : Measurable F := hf.comp
    (((measurable_const.prodMk (hp.comp measurable_fst)).prodMk measurable_const).prodMk
      measurable_snd)
  have he (u : ℕ → unitInterval) (t : unitInterval) :
      f (((e, u), v), t) = F ((Finset.range k).restrict u, t) := by
    apply hprefix
    intro j hj
    symm
    simp [pad, Function.updateFinset, Finset.mem_range.mpr hj]
  simp_rw [he]
  have hpair : Measurable (fun u : ℕ → unitInterval => ((Finset.range k).restrict u, u k)) :=
    (Finset.measurable_restrict _).prodMk (measurable_pi_apply k)
  rw [← lintegral_map hF hpair, prefix_trial_map, lintegral_prod _ hF.aemeasurable,
    lintegral_map hF.lintegral_prod_right' (Finset.measurable_restrict _)]

private theorem scan_prefix (e : C(unitInterval, ℝ)) (u u' : ℕ → unitInterval) (v : unitInterval)
    (n : ℕ) (h : ∀ j ≤ n, u j = u' j) : scan ((e, u), v) n = scan ((e, u'), v) n := by
  have h₀ := h 0 (Nat.zero_le n)
  have hh (t : unitInterval) : height ((e, u), v) t = height ((e, u'), v) t := by
    simpa only [height, Prod.fst, Prod.snd] using
      congrArg (fun s => (Coding.codingDist e s t + Coding.codingDist e s v -
        Coding.codingDist e t v) / 2) h₀
  have hc (a : ℝ) : cut ((e, u), v) a = cut ((e, u'), v) a := by
    ext t
    simp only [cut, mem_ofPred_eq, hh, radial, h₀]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan, scan, ih (fun j hj => h j (hj.trans (Nat.le_succ n)))]
    simp only [h (n + 1) le_rfl, hh, hc]

private abbrev Test := ℝ × ℝ × ℝ × ℝ → ℝ≥0∞

private def markTest (φ : Test) (y : PointedTreeSample) (a : ℝ) (t : unitInterval) :
    ℝ≥0∞ := φ (cutMass y a, distances y a t)

private theorem measurable_markTest (φ : Test) (hφ : Measurable φ)
    {α : Type*} [MeasurableSpace α] {y : α → PointedTreeSample} {a : α → ℝ}
    {t : α → unitInterval} (hy : Measurable y) (ha : Measurable a) (ht : Measurable t) :
    Measurable (fun x => markTest φ (y x) (a x) (t x)) :=
  hφ.comp ((measurable_cutMass hy ha).prodMk (measurable_distances hy ha ht))

private def average (φ : Test) (y : PointedTreeSample) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, markTest φ y a t ∂ProbabilityTheory.cond vol (cut y a)

private theorem measurable_average (φ : Test) (hφ : Measurable φ)
    {α : Type*} [MeasurableSpace α] {y : α → PointedTreeSample} {a : α → ℝ}
    (hy : Measurable y) (ha : Measurable a) :
    Measurable (fun x => average φ (y x) (a x)) := by
  have hc (x : α) : MeasurableSet (cut (y x) (a x)) :=
    measurableSet_cut measurable_const measurable_const measurable_id
  have hm : Measurable (fun w : α × unitInterval =>
      (cut (y w.1) (a w.1)).indicator (markTest φ (y w.1) (a w.1)) w.2) :=
    Measurable.ite (measurableSet_cut (hy.comp measurable_fst) (ha.comp measurable_fst) measurable_snd)
      (measurable_markTest φ hφ (hy.comp measurable_fst) (ha.comp measurable_fst) measurable_snd)
      measurable_const
  have he (x : α) : average φ (y x) (a x) = (vol (cut (y x) (a x)))⁻¹ *
      ∫⁻ t, (cut (y x) (a x)).indicator (markTest φ (y x) (a x)) t ∂vol := by
    rw [average, ProbabilityTheory.cond, lintegral_smul_measure, lintegral_indicator (hc x)]
    rfl
  simp only [he]
  exact ((measurable_cutVolume hy ha).inv).mul hm.lintegral_prod_right'

private theorem scalar_data_prefix (e : C(unitInterval, ℝ)) (u u' : ℕ → unitInterval)
    (v : unitInterval) (h : u 0 = u' 0) (a : ℝ) (t : unitInterval) :
    cut ((e, u), v) a = cut ((e, u'), v) a ∧
      cutMass ((e, u), v) a = cutMass ((e, u'), v) a ∧
      distances ((e, u), v) a t = distances ((e, u'), v) a t := by
  have hc : cut ((e, u), v) a = cut ((e, u'), v) a := by
    ext s
    simp only [cut, height, radial, mem_ofPred_eq, h]
  have hm : cutMass ((e, u), v) a = cutMass ((e, u'), v) a := by simp only [cutMass, hc]
  exact ⟨hc, hm, by simp only [distances, hm, height, radial, h]⟩

private def trialTest (i n : ℕ) (F : PointedTreeSample → ℝ → unitInterval → ℝ≥0∞)
    (w : PointedTreeSample × unitInterval) : ℝ≥0∞ :=
  let s := scan w.1 n
  if s.1 + 1 = i ∧ w.2 ∈ cut w.1 s.2 then F w.1 s.2 w.2 else 0

private theorem measurable_trialTest (i n : ℕ) {F : PointedTreeSample → ℝ → unitInterval → ℝ≥0∞}
    (hF : Measurable (fun w : PointedTreeSample × ℝ × unitInterval => F w.1 w.2.1 w.2.2)) :
    Measurable (trialTest i n F) := by
  have hs : Measurable (fun w : PointedTreeSample × unitInterval => scan w.1 n) :=
    (measurable_scan n).comp measurable_fst
  exact Measurable.ite
    ((measurableSet_eq_fun (hs.fst.add_const 1) measurable_const).inter
      (measurableSet_cut measurable_fst hs.snd measurable_snd))
    (hF.comp (measurable_fst.prodMk (hs.snd.prodMk measurable_snd))) measurable_const

private theorem trialTest_prefix (i n : ℕ) {F : PointedTreeSample → ℝ → unitInterval → ℝ≥0∞}
    (hF : ∀ (e : C(unitInterval, ℝ)) (u u' : ℕ → unitInterval) (v : unitInterval),
      u 0 = u' 0 → ∀ a t, F ((e, u), v) a t = F ((e, u'), v) a t)
    (e : C(unitInterval, ℝ)) (u u' : ℕ → unitInterval) (v t : unitInterval)
    (h : ∀ j < n + 1, u j = u' j) :
    trialTest i n F (((e, u), v), t) = trialTest i n F (((e, u'), v), t) := by
  have hh := h 0 (Nat.zero_lt_succ n)
  have hs := scan_prefix e u u' v n (fun j hj => h j (Nat.lt_succ_of_le hj))
  simp only [trialTest, hs, hF e u u' v hh, (scalar_data_prefix e u u' v hh _ t).1]

private theorem lintegral_trialTest_eq (i n : ℕ) (φ : Test) (hφ : Measurable φ) :
    ∫⁻ y, trialTest i n (markTest φ) (y, y.1.2 (n + 1)) ∂pointedSampleLaw =
      ∫⁻ y, trialTest i n (fun z a _ => average φ z a) (y, y.1.2 (n + 1))
        ∂pointedSampleLaw := by
  have hleft := measurable_trialTest i n
    (measurable_markTest φ hφ measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd))
  have hright := measurable_trialTest i n (F := fun z a _ => average φ z a)
    (measurable_average φ hφ measurable_fst (measurable_fst.comp measurable_snd))
  have htest (e : C(unitInterval, ℝ)) (u u' : ℕ → unitInterval) (v : unitInterval)
      (h : u 0 = u' 0) (a : ℝ) (t : unitInterval) :
      markTest φ ((e, u), v) a t = markTest φ ((e, u'), v) a t := by
    have hd := scalar_data_prefix e u u' v h a t
    simp only [markTest, hd.2.1, hd.2.2]
  have havg (e : C(unitInterval, ℝ)) (u u' : ℕ → unitInterval) (v : unitInterval)
      (h : u 0 = u' 0) (a : ℝ) (t : unitInterval) :
      (fun z a (_ : unitInterval) => average φ z a) ((e, u), v) a t =
        average φ ((e, u'), v) a := by
    simp only [average, (scalar_data_prefix e u u' v h a 0).1, htest e u u' v h a]
  -- Conditional on the preceding coordinates, integrating an accepted test is the
  -- same as multiplying the conditional average by the chance of acceptance.
  rw [lintegral_trial _ _ hleft (trialTest_prefix i n htest),
    lintegral_trial _ _ hright (trialTest_prefix i n havg)]
  apply lintegral_congr
  intro y
  let s := scan y n
  let A := cut y s.2
  have hA : MeasurableSet A := measurableSet_cut measurable_const measurable_const measurable_id
  by_cases h : s.1 + 1 = i
  · have hleft' : (fun t => trialTest i n (markTest φ) (y, t)) =
        A.indicator (markTest φ y s.2) := by
      funext t
      simp only [trialTest, h, true_and, indicator, A, s]
    have hright' : (fun t => trialTest i n (fun z a _ => average φ z a) (y, t)) =
        A.indicator (fun _ => average φ y s.2) := by
      funext t
      simp only [trialTest, h, true_and, indicator, A, s]
    rw [hleft', hright', lintegral_indicator hA, lintegral_indicator hA, setLIntegral_const]
    change (∫⁻ t in A, markTest φ y s.2 t ∂vol) = average φ y s.2 * vol A
    rw [mul_comm, average, ProbabilityTheory.cond, lintegral_smul_measure]
    by_cases hz : vol A = 0
    · rw [Measure.restrict_eq_zero.mpr hz, hz]
      simp
    · exact (ENNReal.mul_inv_cancel_left hz (measure_ne_top vol A)).symm
  · simp only [trialTest, h, false_and, ite_false, s]

private theorem tsum_trialTest (y : PointedTreeSample) (g : NestedGeometry y)
    (i : ℕ) (hi : 1 ≤ i) (F : PointedTreeSample → ℝ → unitInterval → ℝ≥0∞) :
    ∑' n, trialTest i n F (y, y.1.2 (n + 1)) =
      F y (rootHeight y i) (y.1.2 (y.index i)) := by
  have hp := geom_index_pos y g i hi
  let n₀ := y.index i - 1
  have hn : n₀ + 1 = y.index i := by omega
  have ht := (trial_iff y g hi).2 hn
  have hs := (scan_spec y g n₀).2.2
  rw [ht.1] at hs
  rw [tsum_eq_single n₀]
  · have ht' : (scan y n₀).1 + 1 = i ∧ y.1.2 (n₀ + 1) ∈ cut y (scan y n₀).2 := ht
    simp only [trialTest, ite_eq_left ht']
    rw [hs, hn]
  · intro n hne
    have hf : ¬ trial i n y := fun h => hne (by
      have hh := (trial_iff y g hi).mp h
      omega)
    have hf' : ¬ ((scan y n).1 + 1 = i ∧ y.1.2 (n + 1) ∈ cut y (scan y n).2) := hf
    simp only [trialTest, ite_eq_right hf']

/-- The first label in a subtree has the law of a fresh uniform time conditioned to code a point
in that subtree, in the integrated form used in Proposition 16. -/
theorem lintegral_first_hit (i : ℕ) (hi : 1 ≤ i) (φ : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ y, φ (y.subtreeMass i, y.rescaledDistances i (y.1.2 (y.index i))) ∂pointedSampleLaw =
      ∫⁻ y, ∫⁻ t, φ (y.subtreeMass i, y.rescaledDistances i t)
        ∂(ProbabilityTheory.cond volume {t | Coding.projection y.1.1 t ∈ y.subtree i})
          ∂pointedSampleLaw := by
  have hleft (n : ℕ) := (measurable_trialTest i n
    (measurable_markTest φ hφ measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd))).comp (measurable_id.prodMk (measurable_time (n + 1)))
  have hright (n : ℕ) := (measurable_trialTest i n (F := fun z a _ => average φ z a)
    (measurable_average φ hφ measurable_fst (measurable_fst.comp measurable_snd))).comp
      (measurable_id.prodMk (measurable_time (n + 1)))
  -- The trial identities hold on the full product law. Geometry identifies the unique
  -- successful term in both sums almost surely.
  calc
    _ = ∫⁻ y, ∑' n, trialTest i n (markTest φ) (y, y.1.2 (n + 1)) ∂pointedSampleLaw := by
      apply lintegral_congr_ae
      filter_upwards [ae_nestedGeometry] with y g
      rw [tsum_trialTest y g i hi, markTest, cutMass_eq y g hi, distances_eq y g hi]
    _ = ∑' n, ∫⁻ y, trialTest i n (markTest φ) (y, y.1.2 (n + 1)) ∂pointedSampleLaw :=
      lintegral_tsum (fun n => (hleft n).aemeasurable)
    _ = ∑' n, ∫⁻ y, trialTest i n (fun z a _ => average φ z a) (y, y.1.2 (n + 1))
          ∂pointedSampleLaw := tsum_congr fun n => lintegral_trialTest_eq i n φ hφ
    _ = ∫⁻ y, ∑' n, trialTest i n (fun z a _ => average φ z a) (y, y.1.2 (n + 1))
          ∂pointedSampleLaw := (lintegral_tsum (fun n => (hright n).aemeasurable)).symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_nestedGeometry] with y g
      rw [tsum_trialTest y g i hi, average, cut_eq y g hi]
      apply lintegral_congr
      intro t
      rw [markTest, cutMass_eq y g hi, distances_eq y g hi]

end

end PreferentialAttachmentSeed
