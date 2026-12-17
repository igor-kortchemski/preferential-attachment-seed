/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.LooptreeDefs
public import BGW.ContinuumTrees.BrownianCRTGeometry
public import BGW.Looptrees.BrownianLooptreeAuxMeasurable

/-!
# Geometry of the nested subtrees

Almost surely the nested subtrees of the Brownian tree have the geometric properties needed for the
crossing bound (Proposition 17).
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


local notation "gp" => Metric.gromovProduct
local notation "seg" => BGW.ContinuumTrees.RealTree.segment

/-- The nested subtrees and crossings used in Proposition 17. -/
structure NestedGeometry (y : PointedTreeSample) : Prop where
  /-- Each root lies on the segment from the initial point to the extra mark. -/
  root_mem : ∀ i ≥ 1, y.root i ∈ seg (y.1.point 0) y.extra
  /-- The next root has the projection height of the first label in the current subtree. -/
  height_step : ∀ i ≥ 1,
    let o := y.1.point 0
    let a := fun j => dist o (y.root j)
    let H := fun x => (dist o x + dist o y.extra - dist x y.extra) / 2
    0 ≤ a i ∧ a i < a (i + 1) ∧ a (i + 1) = H (y.1.point (y.index i)) ∧
      H (y.1.point (y.index i)) < dist o y.extra
  /-- The subtree consists of the root and all points strictly above its projection height. -/
  subtree_eq : ∀ i ≥ 1,
    let o := y.1.point 0
    y.subtree i = insert (y.root i)
      {x | dist o (y.root i) < (dist o x + dist o y.extra - dist x y.extra) / 2}
  /-- The first positive label belongs to the initial subtree. -/
  index_one : y.index 1 = 1
  /-- The first-hit indices strictly increase. -/
  index_lt : ∀ i ≥ 1, y.index i < y.index (i + 1)
  /-- The first-hit index labels a point in the subtree. -/
  point_mem : ∀ i ≥ 1, y.1.point (y.index i) ∈ y.subtree i
  /-- Each subtree has positive mass. -/
  mass_pos : ∀ i ≥ 1, 0 < y.subtreeMass i
  /-- Each subtree is Borel measurable. -/
  measurableSet_subtree : ∀ i ≥ 1, MeasurableSet (y.subtree i)
  /-- Both arms defining the crossing have positive length. -/
  crossing_pos : ∀ i ≥ 1, 0 < y.crossing i

section Tree

variable {X : Type*} [MetricSpace X]

private theorem span_pair (a b : X) : span ![a, b] = seg a b := by
  ext x
  simp only [span, mem_iUnion]
  constructor
  · rintro ⟨i, j, h⟩
    fin_cases i <;> fin_cases j <;> simp at h
    · have he : x = a := by
        rw [mem_segment_iff, dist_self, dist_comm x a, add_self_eq_zero, dist_eq_zero] at h
        exact h.symm
      simp [he]
    · exact h
    · rwa [segment_comm] at h
    · have he : x = b := by
        rw [mem_segment_iff, dist_self, dist_comm x b, add_self_eq_zero, dist_eq_zero] at h
        exact h.symm
      simp [he]
  · exact fun h => ⟨0, 1, h⟩

private theorem product_eq_min_of_ne (h4 : FourPoint X) {o Y x q : X}
    (h : gp o Y x < gp o Y q) : gp o x q = gp o Y x := by
  have h₁ := gromovProduct_ge_min h4 o x q Y
  rw [Metric.gromovProduct_comm o x Y, min_eq_left h.le] at h₁
  refine le_antisymm ?_ h₁
  by_contra! h₂
  have h₃ := gromovProduct_ge_min h4 o Y x q
  rw [Metric.gromovProduct_comm o q x] at h₃
  exact (not_lt_of_ge h₃) (lt_min h h₂)

private theorem dist_spine (h4 : FourPoint X) {o Y p : X}
    (hp : p ∈ seg o Y) (x : X) :
    dist p x = dist o p + dist o x - 2 * min (dist o p) (gp o Y x) := by
  have hprod : gp o Y p = dist o p := by
    rw [Metric.gromovProduct_eq, dist_comm Y p]
    linarith [mem_segment_iff.mp hp]
  have hmin : gp o p x = min (dist o p) (gp o Y x) := by
    by_cases h : gp o Y x < dist o p
    · rw [min_eq_right h.le, Metric.gromovProduct_comm o p x]
      exact product_eq_min_of_ne h4 (hprod.symm ▸ h)
    · have hl := gromovProduct_ge_min h4 o p x Y
      rw [Metric.gromovProduct_comm o p Y, hprod, min_eq_left (le_of_not_gt h)] at hl
      rw [min_eq_left (le_of_not_gt h)]
      exact le_antisymm (Metric.gromovProduct_le_dist_left o p x) hl
  rw [Metric.gromovProduct_eq] at hmin
  linarith

private theorem product_spine (h4 : FourPoint X) {o Y p : X}
    (hp : p ∈ seg o Y) (x : X) :
    gp p Y x = max (gp o Y x - dist o p) 0 := by
  have hd := dist_spine h4 hp x
  have hh := Metric.gromovProduct_eq o Y x
  rw [Metric.gromovProduct_eq]
  rcases le_total (gp o Y x) (dist o p) with h | h
  · rw [min_eq_right h] at hd
    rw [max_eq_right (sub_nonpos.mpr h)]
    linarith [mem_segment_iff.mp hp, dist_comm Y x]
  · rw [min_eq_left h] at hd
    rw [max_eq_left (sub_nonneg.mpr h)]
    linarith [mem_segment_iff.mp hp, dist_comm Y x]

private theorem across_cut (h4 : FourPoint X) {o Y p x q : X}
    (hp : p ∈ seg o Y) (hx : gp o Y x ≤ dist o p) (hq : dist o p < gp o Y q) :
    dist x q = dist x p + dist p q := by
  have hx' : gp p Y x = 0 := by rw [product_spine h4 hp, max_eq_right (sub_nonpos.mpr hx)]
  have hq' : 0 < gp p Y q := by rw [product_spine h4 hp]; exact lt_max_of_lt_left (sub_pos.mpr hq)
  symm
  rw [← mem_segment_iff, mem_segment_iff_gromovProduct_eq_zero]
  by_contra hne
  have hh := gromovProduct_ge_min h4 p Y x q
  rw [hx', Metric.gromovProduct_comm p q x] at hh
  exact (not_lt_of_ge hh) (lt_min hq' (lt_of_le_of_ne (Metric.gromovProduct_nonneg p x q) (Ne.symm hne)))

private theorem below_cut_segment (h4 : FourPoint X) {o Y p x z w : X}
    (hp : p ∈ seg o Y) (hx : gp o Y x ≤ dist o p) (hz : gp o Y z ≤ dist o p)
    (hw : w ∈ seg x z) : gp o Y w ≤ dist o p := by
  by_contra! h
  have hwp : w ≠ p := by
    intro he
    rw [he] at h
    exact (not_lt_of_ge (Metric.gromovProduct_le_dist_right o Y p)) h
  linarith [across_cut h4 hp hx h, across_cut h4 hp hz h, mem_segment_iff.mp hw,
    dist_triangle x p z, dist_comm z w, dist_comm z p, dist_comm w p, dist_pos.mpr hwp]

private theorem component_above (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    {b Y : X} {T : Set X} (hY : Y ≠ b)
    (hT : {x | 0 < gp b Y x} ⊆ T) :
    connectedComponentIn (T \ {b}) Y = {x | 0 < gp b Y x} := by
  let U := {x | 0 < gp b Y x}
  let V := {x | x ≠ b ∧ gp b Y x = 0}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_gromovProduct b Y)
  have hV : IsOpen V := isOpen_gromovProduct_eq_zero h4 b Y
  have hYU : Y ∈ U := by
    simpa [U, Metric.gromovProduct_self] using (dist_pos.mpr hY.symm)
  have hYT : Y ∈ T \ {b} := ⟨hT hYU, hY⟩
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV
    · exact disjoint_left.2 fun x (hx : 0 < gp b Y x) (hv : x ∈ V) => hx.ne' hv.2
    · intro x hx
      rcases eq_or_lt_of_le (Metric.gromovProduct_nonneg b Y x) with h | h
      · exact Or.inr ⟨(connectedComponentIn_subset _ _ hx).2, h.symm⟩
      · exact Or.inl h
    · exact ⟨Y, mem_connectedComponentIn hYT, hYU⟩
  · intro x hx
    have hpos : 0 < gp b Y x := hx
    obtain ⟨γ, hγ⟩ := hseg Y x
    have hpre : IsPreconnected (seg Y x) := by
      rw [segment_eq_image h4 hγ]
      exact isPreconnected_Icc.image γ hγ.continuousOn
    apply hpre.subset_connectedComponentIn (left_mem_segment Y x) _ (right_mem_segment Y x)
    intro w hw
    have hwpos : 0 < gp b Y w := by
      by_contra! hn
      have hw0 := le_antisymm hn (Metric.gromovProduct_nonneg b Y w)
      have hmin := gromovProduct_ge_min h4 b Y w x
      rw [hw0] at hmin
      have hwx : gp b x w = 0 := le_antisymm
        (le_of_not_gt fun h => (not_lt_of_ge hmin) (lt_min hpos h))
        (Metric.gromovProduct_nonneg b x w)
      rw [Metric.gromovProduct_eq] at hw0 hwx hpos
      linarith [mem_segment_iff.mp hw, dist_comm x w, dist_nonneg (x := b) (y := w)]
    refine ⟨hT hwpos, ?_⟩
    intro he
    change w = b at he
    rw [he, Metric.gromovProduct_eq, dist_self, dist_comm Y b] at hwpos
    linarith

end Tree

section Nested

variable (y : PointedTreeSample)

local notation "o" => TreeSample.point (Prod.fst y) 0
local notation "Y" => PointedTreeSample.extra y
local notation "H" => gp o Y
local notation "a" => (fun i => dist o (PointedTreeSample.root y i))
local notation "four" => Coding.fourPoint (Prod.fst (Prod.fst y))

private structure GoodSample : Prop where
  injective : Function.Injective y.1.point
  leaf : ∀ j, IsLeaf (y.1.point j)
  extra_leaf : IsLeaf Y
  extra_ne : ∀ j, y.1.point j ≠ Y
  dense : DenseRange (fun j => y.1.point (j + 1))

private structure Stage (i : ℕ) : Prop where
  root_mem : y.root i ∈ seg o Y
  root_lt : a i < dist o Y
  cut : y.subtree i = insert (y.root i) {x | a i < H x}

private theorem firstIndex_spec {T : Set (Coding.Space y.1.1)}
    (h : ∃ j, 1 ≤ j ∧ y.1.point j ∈ T) :
    1 ≤ y.firstIndex T ∧ y.1.point (y.firstIndex T) ∈ T :=
  Nat.sInf_mem h

private theorem firstIndex_le {T : Set (Coding.Space y.1.1)} {j : ℕ}
    (hj : 1 ≤ j) (hm : y.1.point j ∈ T) : y.firstIndex T ≤ j :=
  Nat.sInf_le (show j ∈ {k | 1 ≤ k ∧ y.1.point k ∈ T} from ⟨hj, hm⟩)

private theorem open_above (r : ℝ) : IsOpen {x | r < H x} :=
  isOpen_lt continuous_const (continuous_gromovProduct o Y)

private theorem extra_above {r : ℝ} (hr : r < dist o Y) : r < H Y := by
  rwa [Metric.gromovProduct_self]

private theorem label_height (g : GoodSample y) (j : ℕ) : H (y.1.point j) < dist o Y := by
  refine lt_of_le_of_ne (Metric.gromovProduct_le_dist_left _ _ _) ?_
  intro h
  have hm : Y ∈ seg o (y.1.point j) := by
    rw [mem_segment_iff]
    rw [Metric.gromovProduct_eq] at h
    linarith
  exact (g.extra_leaf _ _ hm).elim (g.extra_ne 0).symm (g.extra_ne j).symm

private theorem label_ne_root (g : GoodSample y) {i j : ℕ} (hj : 1 ≤ j) (s : Stage y i) :
    y.1.point j ≠ y.root i := by
  intro he
  have hm := s.root_mem
  rw [← he] at hm
  rcases g.leaf j _ _ hm with h | h
  · have := g.injective h
    omega
  · exact g.extra_ne j h

private theorem hit_spec (g : GoodSample y) {i : ℕ} (s : Stage y i) :
    1 ≤ y.index i ∧ y.1.point (y.index i) ∈ y.subtree i ∧ a i < H (y.1.point (y.index i)) := by
  obtain ⟨j, hj⟩ := g.dense.exists_mem_open (open_above y _) ⟨Y, extra_above y s.root_lt⟩
  have hk := firstIndex_spec y (T := y.subtree i)
    ⟨j + 1, by omega, s.cut.symm ▸ mem_insert_of_mem _ hj⟩
  change 1 ≤ y.index i ∧ y.1.point (y.index i) ∈ y.subtree i at hk
  refine ⟨hk.1, hk.2, ?_⟩
  rw [s.cut, mem_insert_iff] at hk
  exact hk.2.resolve_left (label_ne_root y g hk.1 s)

private theorem stage_one (g : GoodSample y) : Stage y 1 := by
  refine ⟨left_mem_segment _ _, ?_, ?_⟩
  · change dist o o < dist o Y
    simpa using dist_pos.mpr (g.extra_ne 0)
  change univ = insert o {x | dist o o < H x}
  symm
  apply eq_univ_iff_forall.2
  intro x
  by_cases hx : x = o
  · exact mem_insert_iff.mpr (Or.inl hx)
  · apply mem_insert_of_mem
    change dist o o < H x
    rw [dist_self]
    refine lt_of_le_of_ne (Metric.gromovProduct_nonneg _ _ _) ?_
    intro h
    have hm := mem_segment_iff_gromovProduct_eq_zero.mpr h.symm
    exact (g.leaf 0 _ _ hm).elim (g.extra_ne 0) (Ne.symm hx)

private theorem next_stage (g : GoodSample y) {i : ℕ} (hi : 1 ≤ i) (s : Stage y i) :
    Stage y (i + 1) ∧ a (i + 1) = H (y.1.point (y.index i)) := by
  let p := y.root i
  let q := y.1.point (y.index i)
  have hlo : dist o p < H q := (hit_spec y g s).2.2
  have hhi : H q < dist o Y := label_height y g _
  obtain ⟨γ, hγ⟩ := y.1.segments o Y
  let b := γ (H q)
  have ht : H q ∈ Icc 0 (dist o Y) := ⟨Metric.gromovProduct_nonneg _ _ _, hhi.le⟩
  have hp : p ∈ seg o Y := s.root_mem
  have hb : b ∈ seg o Y := by
    rw [segment_eq_image four hγ]
    exact ⟨H q, ht, rfl⟩
  have ha : dist o b = H q := hγ.dist_left ht
  have hbY := hγ.dist_right ht
  change dist b Y = _ at hbY
  have hpY := mem_segment_iff.mp hp
  have hbp := dist_spine four hp b
  have hprod : H b = dist o b := by
    rw [Metric.gromovProduct_eq, dist_comm Y b]
    linarith
  rw [hprod, min_eq_left (ha ▸ hlo.le)] at hbp
  have hbq := dist_spine four hb q
  rw [ha, min_self] at hbq
  have hpq := dist_spine four hp q
  rw [min_eq_left hlo.le] at hpq
  have hbmem : b ∈ seg p q := mem_segment_iff.mpr (by linarith)
  have hproj : b = y.branching p q := by
    unfold PointedTreeSample.branching
    apply eq_spanProjection four y.1.segments _ Y b
    · rwa [span_pair]
    · intro w hw
      rw [span_pair, mem_segment_iff] at hw
      linarith [dist_triangle Y w p, dist_triangle Y w q, dist_comm w p, dist_comm Y p,
        dist_comm Y q, dist_comm Y b, Metric.gromovProduct_eq o Y q]
  have hnext : y.nested i = (b, insert b (connectedComponentIn (y.subtree i \ {b}) Y)) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega]
    change (y.branching p q, insert (y.branching p q)
      (connectedComponentIn (y.subtree i \ {y.branching p q}) Y)) = _
    rw [← hproj]
  have hroot : y.root (i + 1) = b := by
    unfold PointedTreeSample.root
    rw [Nat.add_sub_cancel, hnext]
  have hcompSet : {x | 0 < gp b Y x} = {x | dist o b < H x} := by
    ext x
    simp [product_spine four hb, lt_max_iff, sub_pos]
  have hT : {x | 0 < gp b Y x} ⊆ y.subtree i := by
    rw [hcompSet, s.cut]
    intro x (hx : dist o b < H x)
    exact mem_insert_of_mem _ (lt_trans (ha.symm ▸ hlo) hx)
  have hne : Y ≠ b := (dist_pos.mp (show 0 < dist b Y by linarith)).symm
  have hcomp := component_above four y.1.segments hne hT
  rw [hcompSet] at hcomp
  have hsub : y.subtree (i + 1) = insert b {x | dist o b < H x} := by
    unfold PointedTreeSample.subtree
    rw [Nat.add_sub_cancel, hnext, hcomp]
  exact ⟨⟨hroot.symm ▸ hb, by simpa [hroot, ha] using hhi, by simpa [hroot] using hsub⟩,
    by simpa [hroot] using ha⟩

private theorem stages (g : GoodSample y) (i : ℕ) (hi : 1 ≤ i) : Stage y i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : i = 0
    · subst i
      exact stage_one y g
    · exact (next_stage y g (by omega) (ih (by omega))).1

private theorem interval_open_pos {U : Set unitInterval} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (volume : Measure unitInterval) U := by
  rw [unitInterval.volume_apply]
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
  obtain ⟨t, ht⟩ := hne
  change (t : ℝ) ∈ V at ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV t ht
  let l := max 0 ((t : ℝ) - ε / 2)
  let r := min 1 ((t : ℝ) + ε / 2)
  have hlr : l < r := by
    dsimp only [l, r]
    apply max_lt <;> apply lt_min <;> linarith [t.property.1, t.property.2]
  have hsub : Ioo l r ⊆ V ∩ (unitInterval : Set ℝ) := by
    intro x hx
    have hxl := (le_max_right 0 ((t : ℝ) - ε / 2)).trans_lt hx.1
    have hxr := hx.2.trans_le (min_le_right 1 ((t : ℝ) + ε / 2))
    refine ⟨hball ?_, ⟨(le_max_left 0 _).trans hx.1.le, hx.2.le.trans (min_le_left 1 _)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact (show 0 < volume (Ioo l r) by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr hlr).trans_le (measure_mono hsub)

private theorem geometry_of_good (g : GoodSample y) : NestedGeometry y := by
  have hs := stages y g
  have hstep := fun i hi => (next_stage y g hi (hs i hi)).2
  have hhit := fun i hi => hit_spec y g (hs i hi)
  have hmeas : ∀ i ≥ 1, MeasurableSet (y.subtree i) := by
    intro i hi
    rw [(hs i hi).cut]
    exact (open_above y _).measurableSet.insert _
  refine ⟨fun i hi => (hs i hi).root_mem, ?_, ?_, ?_, ?_, fun i hi => (hhit i hi).2.1,
    ?_, hmeas, ?_⟩
  · intro i hi
    simpa only [Metric.gromovProduct_eq, dist_comm Y, add_comm (dist o Y)] using
      (show 0 ≤ a i ∧ a i < a (i + 1) ∧ a (i + 1) = H (y.1.point (y.index i)) ∧
        H (y.1.point (y.index i)) < dist o Y from
        ⟨dist_nonneg, (hstep i hi).symm ▸ (hhit i hi).2.2, hstep i hi, label_height y g _⟩)
  · intro i hi
    simpa only [Metric.gromovProduct_eq, dist_comm Y, add_comm (dist o Y)] using (hs i hi).cut
  · exact le_antisymm (firstIndex_le y le_rfl (mem_univ _)) (hhit 1 le_rfl).1
  · intro i hi
    have hi' : 1 ≤ i + 1 := by omega
    have hm : y.1.point (y.index (i + 1)) ∈ y.subtree i := by
      rw [(hs i hi).cut]
      exact mem_insert_of_mem _ (((hhit i hi).2.2.trans_eq (hstep i hi).symm).trans
        (hhit (i + 1) hi').2.2)
    have hle := firstIndex_le y (hhit (i + 1) hi').1 hm
    apply lt_of_le_of_ne hle
    intro he
    have hh := (hhit (i + 1) hi').2.2
    rw [← he, hstep i hi] at hh
    exact (lt_irrefl _) hh
  · intro i hi
    let U := {x | a i < H x}
    have hu : 0 < (Coding.mass y.1.1 : Measure (Coding.Space y.1.1)) U := by
      rw [Coding.mass_apply _ (open_above y _).measurableSet]
      obtain ⟨t, ht⟩ := Coding.projection_surjective y.1.1 Y
      apply interval_open_pos ((open_above y _).preimage (Coding.continuous_projection _))
      exact ⟨t, show a i < H (Coding.projection y.1.1 t) from
        ht.symm ▸ extra_above y (hs i hi).root_lt⟩
    apply (ENNReal.toReal_pos ?_ (measure_ne_top _ _))
    apply ne_of_gt (hu.trans_le (measure_mono ?_))
    rw [(hs i hi).cut]
    exact subset_insert _ _
  · intro i hi
    unfold PointedTreeSample.crossing
    apply lt_min
    · apply dist_pos.mpr
      intro he
      have hh := (hhit i hi).2.2
      rw [← hstep i hi] at hh
      change dist o (y.root i) < dist o (y.root (i + 1)) at hh
      rw [he] at hh
      exact (lt_irrefl _) hh
    · exact dist_pos.mpr (label_ne_root y g (hhit i hi).1 (hs (i + 1) (by omega)))

end Nested

private theorem ae_goodSample : ∀ᵐ y ∂pointedSampleLaw, GoodSample y := by
  let μ : Measure C(unitInterval, ℝ) := VervaatBridge.law
  let vol : Measure unitInterval := volume
  let P := Measure.infinitePi fun _ : ℕ => vol
  have hfst : MeasurePreserving (Prod.fst : PointedTreeSample → TreeSample)
      pointedSampleLaw brownianSampleLaw := measurePreserving_fst
  have hlabels := hfst.quasiMeasurePreserving.ae ae_brownianSample_gluSeparated
  have htailMeas : Measurable (fun u : ℕ → unitInterval => fun j : ℕ => u (j + 1)) := by
    fun_prop
  have htailLaw : P.map (fun u j => u (j + 1)) = P :=
    Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective
  have htail : ∀ᵐ u ∂P, DenseRange (fun j => u (j + 1)) :=
    ae_of_ae_map htailMeas.aemeasurable (htailLaw.symm ▸
      BrownianLooptreeGluing.ae_denseCodingTimes P ae_denseRange_iidMassSamples)
  have hdense : ∀ᵐ z ∂brownianSampleLaw, DenseRange (fun j => z.2 (j + 1)) := by
    change ∀ᵐ z ∂μ.prod P, DenseRange (fun j => z.2 (j + 1))
    exact (Measure.ae_prod_iff_ae_ae
      ((htailMeas.comp measurable_snd) BrownianLooptreeGluing.measurableSet_denseCodingTimes)).2
      (ae_of_all _ fun _ => htail)
  have htime (j : ℕ) : ∀ᵐ y ∂pointedSampleLaw, y.1.2 j ≠ y.2 := by
    unfold pointedSampleLaw
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun ((measurable_pi_apply j).comp
        (measurable_snd.comp measurable_fst)) measurable_snd).compl).2 ?_
    exact ae_of_all _ fun z => ((volume : Measure unitInterval).ae_ne (z.2 j)).mono
      fun _ h => h.symm
  have hextraMap : MeasurePreserving (fun y : PointedTreeSample => (y.1.1, y.2))
      pointedSampleLaw (μ.prod vol) := by
    change MeasurePreserving _ ((μ.prod P).prod vol) _
    exact (measurePreserving_fst (μ := μ) (ν := P)).prod (MeasurePreserving.id vol)
  have hextra := hextraMap.quasiMeasurePreserving.ae
    Coding.ae_degree_one_and_singleton_fibre_vervaatBridge
  filter_upwards [hlabels, hfst.quasiMeasurePreserving.ae hdense, ae_all_iff.2 htime, hextra]
    with y hy hd ht he
  have hinj : Function.Injective y.1.point := hy.1
  have : Nontrivial (Coding.Space y.1.1) :=
    ⟨⟨y.1.point 0, y.1.point 1, fun h => Nat.zero_ne_one (hinj h)⟩⟩
  refine ⟨hinj, fun j => (isLeaf_iff_degree_eq_one (Coding.fourPoint y.1.1)
    y.1.segments _).mpr (hy.2.1 j), (isLeaf_iff_degree_eq_one (Coding.fourPoint y.1.1)
    y.1.segments _).mpr he.1, fun j h => ht j (he.2 _ h), ?_⟩
  exact (Coding.projection_surjective y.1.1).denseRange.comp hd
    (Coding.continuous_projection y.1.1)

/-- Almost surely the nested subtrees have the geometric properties used in Proposition 17. -/
theorem ae_nestedGeometry : ∀ᵐ y ∂pointedSampleLaw, NestedGeometry y :=
  ae_goodSample.mono geometry_of_good

section Gluing

variable (y : PointedTreeSample)

local notation "o" => TreeSample.point (Prod.fst y) 0
local notation "Y" => PointedTreeSample.extra y
local notation "H" => gp o Y
local notation "four" => Coding.fourPoint (Prod.fst (Prod.fst y))

private noncomputable def prefixLabels (n : ℕ) (j : Fin (n + 1)) : Coding.Space y.1.1 := y.1.point j

private theorem point_mem_prefix {n j : ℕ} (hj : j ≤ n) :
    y.1.point j ∈ span (prefixLabels y n) :=
  sample_mem_span (prefixLabels y n) ⟨j, by omega⟩

private theorem separation (g : GoodSample y) (i : ℕ) (hi : 2 ≤ i)
    (x : Coding.Space y.1.1) (hx : x ∉ y.subtree i) :
    y.crossing i ≤ dist (y.1.proj x) (y.1.proj Y) := by
  let p := y.root i
  let k := y.index i
  let q := y.1.point k
  let a := dist o p
  let P := spanProjection four y.1.segments ![p, q]
  let F : Coding.Space y.1.1 → ℝ := fun z => min (dist (P z) p) (dist (P z) q)
  have hgeom := geometry_of_good y g
  have hi₁ : 1 ≤ i := by omega
  have s := stages y g i hi₁
  have hk : 1 ≤ k := (hit_spec y g s).1
  have hq : a < H q := (hit_spec y g s).2.2
  have hbelow {z : Coding.Space y.1.1} (hz : H z ≤ a) : P z = p := by
    symm
    apply eq_spanProjection four y.1.segments ![p, q] z p
    · rw [span_pair]
      exact left_mem_segment _ _
    · intro w hw
      rw [span_pair, mem_segment_iff] at hw
      linarith [across_cut four s.root_mem hz hq, dist_triangle z w q,
        dist_nonneg (x := p) (y := w)]
  have hearlier {n : ℕ} (hn : n < k) : ∀ z ∈ span (prefixLabels y n), H z ≤ a := by
    have hlabel (j : Fin (n + 1)) : H (prefixLabels y n j) ≤ a := by
      by_cases hj : (j : ℕ) = 0
      · change H (y.1.point j) ≤ a
        simp [hj, a, dist_nonneg]
      · apply le_of_not_gt
        intro h
        have hm : y.1.point j ∈ y.subtree i := s.cut.symm ▸ mem_insert_of_mem _ h
        have hl := firstIndex_le y (by omega) hm
        have hjn := j.isLt
        change k ≤ (j : ℕ) at hl
        omega
    intro z hz
    simp only [span, mem_iUnion] at hz
    obtain ⟨j, l, hz⟩ := hz
    exact below_cut_segment four s.root_mem (hlabel j) (hlabel l) hz
  have hroot {n : ℕ} (hn : k - 1 ≤ n) : p ∈ span (prefixLabels y n) := by
    have hi' : 1 ≤ i - 1 := by omega
    have his : i - 1 + 1 = i := by omega
    have hr := hgeom.index_lt (i - 1) hi'
    rw [his] at hr
    let j := y.index (i - 1)
    have hj : j ≤ n := by change y.index (i - 1) ≤ n; omega
    have ha := (next_stage y g hi' (stages y g _ hi')).2
    rw [his] at ha
    change dist o p = H (y.1.point j) at ha
    have hm : p ∈ seg o (y.1.point j) := by
      rw [mem_segment_iff]
      have hd := dist_spine four s.root_mem (y.1.point j)
      change dist p (y.1.point j) = dist o p + dist o (y.1.point j) -
        2 * min (dist o p) (H (y.1.point j)) at hd
      rw [ha, min_self] at hd
      linarith
    exact segment_subset_span four y.1.segments _ (point_mem_prefix y (Nat.zero_le n))
      (point_mem_prefix y hj) hm
  have hprojY : P Y = y.root (i + 1) := by
    have hh : i = (i - 1) + 1 := by omega
    unfold PointedTreeSample.root
    rw [Nat.add_sub_cancel]
    conv_rhs => rw [hh]
    rfl
  have hF : LipschitzWith 1 F := by
    have hP : LipschitzWith 1 P := lipschitzWith_spanProjection four y.1.segments _
    simpa [F, Function.comp_def] using
      ((LipschitzWith.dist_left p).comp hP).min ((LipschitzWith.dist_left q).comp hP)
  have hcompat (n : ℕ) : F (y.1.point (n + 1)) = F (y.1.attachment n) := by
    rcases lt_trichotomy (n + 1) k with h | h | h
    · have hleft := hearlier h _ (point_mem_prefix y (n := n + 1) le_rfl)
      have hright := hearlier (show n < k by omega) _
        (spanProjection_mem four y.1.segments (prefixLabels y n) (y.1.point (n + 1)))
      change H (y.1.attachment n) ≤ a at hright
      change min (dist (P _) p) (dist (P _) q) = min (dist (P _) p) (dist (P _) q)
      rw [hbelow hleft, hbelow hright]
    · have ha' : y.1.attachment n = p := by
        symm
        change p = spanProjection four y.1.segments (prefixLabels y n) (y.1.point (n + 1))
        rw [h]
        apply eq_spanProjection four y.1.segments _ q p (hroot (by omega))
        intro w hw
        have hd := across_cut four s.root_mem (hearlier (show n < k by omega) w hw) hq
        linarith [dist_comm w q, dist_comm q p, dist_nonneg (x := w) (y := p)]
      have hpfix : P p = p :=
        spanProjection_of_mem four y.1.segments ![p, q] p (sample_mem_span ![p, q] 0)
      have hqfix : P q = q :=
        spanProjection_of_mem four y.1.segments ![p, q] q (sample_mem_span ![p, q] 1)
      change F (y.1.point (n + 1)) = _
      rw [h, ha']
      change min (dist (P q) p) (dist (P q) q) = min (dist (P p) p) (dist (P p) q)
      rw [hqfix, hpfix, dist_self, dist_self, min_eq_right dist_nonneg, min_eq_left dist_nonneg]
    · have hsub : span ![p, q] ⊆ span (prefixLabels y n) := by
        rw [span_pair]
        exact segment_subset_span four y.1.segments _ (hroot (by omega))
          (point_mem_prefix y (show k ≤ n by omega))
      have hc := spanProjection_spanProjection_of_subset four y.1.segments ![p, q]
        (prefixLabels y n) hsub (y.1.point (n + 1))
      change P (y.1.attachment n) = P (y.1.point (n + 1)) at hc
      exact congrArg (fun z => min (dist z p) (dist z q)) hc.symm
  have hFx : F x = 0 := by
    have hh : H x ≤ a := le_of_not_gt fun h => hx (s.cut.symm ▸ mem_insert_of_mem _ h)
    change min (dist (P x) p) (dist (P x) q) = 0
    rw [hbelow hh, dist_self, min_eq_left dist_nonneg]
  have hFY : F Y = y.crossing i := by
    change min (dist (P Y) p) (dist (P Y) q) = _
    rw [hprojY]
    exact congrArg₂ min (dist_comm _ _) (dist_comm _ _)
  have hle := IdentificationQuotient.le_dist_proj (gluLeft y.1.point ⊤)
    (gluRight four y.1.segments y.1.point ⊤) F hF
    (fun j => dist_eq_zero.mpr (hcompat j.1)) x Y
  rw [hFx, hFY, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hgeom.crossing_pos i hi₁).le] at hle
  exact hle

end Gluing

/-- Almost surely the crossing bounds the quotient distance from the extra mark to every
point outside the corresponding subtree, as in Proposition 17. -/
theorem proposition17_proof :
    ∀ᵐ y ∂pointedSampleLaw, ∀ i, 2 ≤ i → ∀ x ∉ y.subtree i,
      y.crossing i ≤ dist (y.1.proj x) (y.1.proj y.extra) :=
  ae_goodSample.mono separation

end PreferentialAttachmentSeed
