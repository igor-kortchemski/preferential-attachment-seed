/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Seed.Defs
public import PreferentialAttachmentSeed.Proofs.Corners.Graft

/-!
# Looptrees grown in the corners of a seed

The looptree of the plane tree obtained by growing trees in the corners of a seed is obtained from
the labelled trees of the corners by the seed identifications.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff BGW.StableTrees
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

set_option autoImplicit false

namespace PreferentialAttachmentSeed

private theorem corner_ext {t : PlaneTree} {c d : PlaneCorner t}
    (hu : c.1.1 = d.1.1) (hj : (c.2 : ℕ) = d.2) : c = d := by
  have hv : c.1 = d.1 := Subtype.ext hu
  obtain ⟨v, j⟩ := c
  obtain ⟨w, k⟩ := d
  change v = w at hv
  subst w
  exact congrArg (Sigma.mk v) (Fin.ext hj)

private theorem eligible {t : PlaneTree} (c : PlaneCorner t) :
    (c.1.1 ≠ [] ∨ (c.2 : ℕ) < childCount t c.1.1) ↔
      c ≠ ⟨⟨[], PlaneTree.isVertex_nil t⟩, ⟨childCount t [], Nat.lt_succ_self _⟩⟩ := by
  constructor
  · intro h e
    subst c
    simp at h
  · intro h
    by_cases hu : c.1.1 = []
    · right
      by_contra hn
      have hj := c.2.isLt
      have he := congrArg (childCount t) hu
      exact h (corner_ext hu (by change (c.2 : ℕ) = childCount t []; omega))
    · exact Or.inl hu

private def mkCorner {t : PlaneTree} (u : t.Vertex) (j : ℕ)
    (hj : j ≤ childCount t u.1) (he : u.1 ≠ [] ∨ j < childCount t u.1) :
    LpamCorner t :=
  ⟨⟨u, ⟨j, Nat.lt_succ_of_le hj⟩⟩, (eligible _).mp he⟩

private theorem corner_eligible {t : PlaneTree} (c : LpamCorner t) :
    c.1.1.1 ≠ [] ∨ (c.1.2 : ℕ) < childCount t c.1.1.1 :=
  (eligible c.1).mpr c.2

private theorem vertex_child_iff {t : PlaneTree} (u : t.Vertex) (j : ℕ) :
    t.IsVertex (u.1 ++ [j]) ↔ j < childCount t u.1 := by
  obtain ⟨r, hr⟩ := u.2
  simpa only [childCount, hr, Option.map_some, Option.getD_some] using
    PlaneTree.isVertex_append_singleton_iff hr j

private theorem right_vertex {t : PlaneTree} (c : LpamCorner t) :
    t.IsVertex (rightEdge t c) ∧ rightEdge t c ≠ [] := by
  have hj := c.1.2.isLt
  have he := corner_eligible c
  unfold rightEdge
  split
  · exact ⟨c.1.1.2, he.resolve_right (by omega)⟩
  · exact ⟨(vertex_child_iff c.1.1 _).mpr (by omega), by simp⟩

private theorem left_vertex {t : PlaneTree} (c : LpamCorner t) :
    t.IsVertex (leftEdge t c) ∧ leftEdge t c ≠ [] := by
  have hj := c.1.2.isLt
  have he := corner_eligible c
  unfold leftEdge
  split
  · split
    · rename_i h
      have hd := he.resolve_left (by simpa using h)
      have hdEq := congrArg (childCount t) h
      exact ⟨(vertex_child_iff ⟨[], PlaneTree.isVertex_nil t⟩ _).mpr (by
        change childCount t [] - 1 < childCount t []; omega), by simp⟩
    · exact ⟨c.1.1.2, by assumption⟩
  · exact ⟨(vertex_child_iff c.1.1 _).mpr (by omega), by simp⟩

private theorem exists_left_vertex {t : PlaneTree} (u : t.Vertex) (hu : u.1 ≠ []) :
    ∃ c : LpamCorner t, leftEdge t c = u.1 :=
  ⟨mkCorner u 0 (Nat.zero_le _) (Or.inl hu), by simp [mkCorner, leftEdge, hu]⟩

private theorem loop_addr_injective (t : PlaneTree) :
    Function.Injective (fun x : LoopPoint t => x.val.1) :=
  fun _ _ h => LoopPoint.ext (Subtype.ext h)

private theorem loop_adj_corners (t : PlaneTree) (u v : LoopPoint t) :
    (loopGraph t).Adj u v ↔
      u ≠ v ∧ ∃ c : LpamCorner t, s(u.val.1, v.val.1) = s(leftEdge t c, rightEdge t c) := by
  let R (x y : LoopPoint t) : Prop :=
    (∃ p a, x.val.1 = p ++ [a] ∧ y.val.1 = p ++ [a + 1]) ∨
      (x.val.1 ≠ [] ∧ (y.val.1 = x.val.1 ++ [0] ∨
        (0 < childCount t x.val.1 ∧ y.val.1 = x.val.1 ++ [childCount t x.val.1 - 1]))) ∨
      (0 < childCount t [] ∧ x.val.1 = [0] ∧ y.val.1 = [childCount t [] - 1])
  have direct (x y : LoopPoint t) (h : R x y) :
      ∃ c : LpamCorner t, s(x.val.1, y.val.1) = s(leftEdge t c, rightEdge t c) := by
    rcases h with ⟨p, a, hx, hy⟩ | ⟨hx, hfirst | ⟨hd, hlast⟩⟩ | ⟨hd, hx, hy⟩
    · let w : t.Vertex := ⟨p, (hy ▸ y.val.2).prefix⟩
      have ha := (vertex_child_iff w (a + 1)).mp (hy ▸ y.val.2)
      refine ⟨mkCorner w (a + 1) ha.le (Or.inr ha), ?_⟩
      simp [mkCorner, leftEdge, rightEdge, w, hx, hy, ne_of_lt ha]
    · have hd := (vertex_child_iff x.val 0).mp (hfirst ▸ y.val.2)
      refine ⟨mkCorner x.val 0 hd.le (Or.inl hx), ?_⟩
      simp [mkCorner, leftEdge, rightEdge, hx, hfirst, ne_of_lt hd]
    · refine ⟨mkCorner x.val (childCount t x.val.1) le_rfl (Or.inl hx), ?_⟩
      simp only [mkCorner, leftEdge, rightEdge, hd.ne', ↓reduceIte, hlast]
      exact Sym2.eq_swap
    · refine ⟨mkCorner ⟨[], PlaneTree.isVertex_nil t⟩ 0 hd.le (Or.inr hd), ?_⟩
      have hd0 : 0 ≠ childCount t [] := ne_of_lt hd
      simp only [mkCorner, leftEdge, rightEdge, hx, hy, hd0, ↓reduceIte, List.nil_append]
      exact Sym2.eq_swap
  rw [loopGraph, SimpleGraph.fromRel_adj]
  change u ≠ v ∧ (R u v ∨ R v u) ↔ _
  constructor
  · rintro ⟨hne, huv | hvu⟩
    · exact ⟨hne, direct u v huv⟩
    · obtain ⟨c, hc⟩ := direct v u hvu
      exact ⟨hne, c, Sym2.eq_swap.trans hc⟩
  · rintro ⟨hne, c, hc⟩
    refine ⟨hne, ?_⟩
    have same (x y : LoopPoint t) (hxy : x ≠ y)
        (hx : x.val.1 = leftEdge t c) (hy : y.val.1 = rightEdge t c) : R x y ∨ R y x := by
      have hj := c.1.2.isLt
      have he := corner_eligible c
      by_cases hj0 : (c.1.2 : ℕ) = 0
      · by_cases hw : c.1.1.1 = []
        · have hd := he.resolve_left (by simpa using hw)
          have hdd := congrArg (childCount t) hw
          have hd0 : 0 < childCount t [] := by omega
          right
          exact Or.inr (Or.inr ⟨hd0,
            by simpa [rightEdge, hw, hj0, ne_of_lt hd0] using hy,
            by simpa [leftEdge, hj0, hw] using hx⟩)
        · by_cases hd : (c.1.2 : ℕ) = childCount t c.1.1.1
          · exact (hxy (loop_addr_injective t
              ((by simpa [leftEdge, hj0, hw] using hx : x.val.1 = c.1.1.1).trans
                (by simpa [rightEdge, hd] using hy : y.val.1 = c.1.1.1).symm))).elim
          · have hxx : x.val.1 = c.1.1.1 := by simpa [leftEdge, hj0, hw] using hx
            have hd0 : 0 ≠ childCount t c.1.1.1 := by omega
            exact Or.inl (Or.inr (Or.inl ⟨hxx ▸ hw,
              Or.inl (by simpa [rightEdge, hj0, hd0, hxx] using hy)⟩))
      · by_cases hd : (c.1.2 : ℕ) = childCount t c.1.1.1
        · have hw := he.resolve_right (by omega)
          have hyy : y.val.1 = c.1.1.1 := by simpa [rightEdge, hd] using hy
          have hd0 : childCount t c.1.1.1 ≠ 0 := by omega
          exact Or.inr (Or.inr (Or.inl ⟨hyy ▸ hw, Or.inr ⟨by rw [hyy]; omega,
            by simpa [leftEdge, hd, hd0, hyy] using hx⟩⟩))
        · exact Or.inl (Or.inl ⟨c.1.1.1, (c.1.2 : ℕ) - 1,
            by simpa [leftEdge, hj0] using hx,
            by simpa [rightEdge, hd, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] using hy⟩)
    rcases Sym2.eq_iff.mp hc with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact same u v hne hu hv
    · exact (same v u hne.symm hv hu).symm

private abbrev VertexPartition (S : PlaneTree) (P : LpamCorner S → PlaneTree) :=
  S.Vertex ⊕ (Σ c : LpamCorner S, {v : (P c).Vertex // v.1 ≠ []})

private def seedEnd (S : PlaneTree) (c : LpamCorner S) (b : Bool) : S.Vertex :=
  if b then ⟨rightEdge S c, (right_vertex c).1⟩
  else ⟨leftEdge S c, (left_vertex c).1⟩

private theorem seedEnd_ne (S : PlaneTree) (c : LpamCorner S) (b : Bool) :
    (seedEnd S c b).1 ≠ [] := by
  cases b
  · exact (left_vertex c).2
  · exact (right_vertex c).2

private def cutClass {S : PlaneTree} {P : LpamCorner S → PlaneTree} (c : LpamCorner S) :
    CutPoint (P c) → VertexPartition S P
  | .inl b => .inl (seedEnd S c b)
  | .inr v => .inr ⟨c, v⟩

private def projectCut {S : PlaneTree} {P : LpamCorner S → PlaneTree}
    (e : VertexPartition S P ≃ (glueCorners S P).Vertex)
    (he : ∀ c q, (e (cutClass c q)).1 ≠ []) (c : LpamCorner S) (q : CutPoint (P c)) :
    LoopPoint (glueCorners S P) :=
  ⟨e (cutClass c q), Or.inl (he c q)⟩

private theorem projectCut_surjective {S : PlaneTree} {P : LpamCorner S → PlaneTree}
    (h : 2 ≤ (glueCorners S P).size)
    (e : VertexPartition S P ≃ (glueCorners S P).Vertex)
    (hs : ∀ u : S.Vertex, (e (.inl u)).1 = seedAddress S P u.1)
    (he : ∀ c q, (e (cutClass c q)).1 ≠ []) :
    Function.Surjective (fun a : Σ c, CutPoint (P c) => projectCut e he a.1 a.2) := by
  intro u
  obtain ⟨w, hw⟩ := e.surjective u.val
  cases w with
  | inl v =>
    have hv : v.1 ≠ [] := by
      intro hn
      have hu : u.val.1 = [] := by rw [← hw, hs, hn, seedAddress_nil]
      have hsize := u.ok.resolve_left (by simpa using hu)
      omega
    obtain ⟨c, hc⟩ := exists_left_vertex v hv
    have hc' : seedEnd S c false = v := Subtype.ext hc
    exact ⟨⟨c, .inl false⟩, LoopPoint.ext (by
      change e (.inl (seedEnd S c false)) = u.val
      rwa [hc'])⟩
  | inr w =>
    exact ⟨⟨w.1, .inr w.2⟩, LoopPoint.ext hw⟩

private theorem cut_eqv_lift {S : PlaneTree} {n : LpamCorner S → ℕ}
    (T : ∀ c, Marchal.LTree (n c + 1)) (c : LpamCorner S) {x y : Fin (T c).m}
    (h : Relation.EqvGen (cutRel (T c)) x y) :
    Relation.EqvGen (seedRel S T) ⟨c, x⟩ ⟨c, y⟩ := by
  induction h with
  | rel x y h => exact .rel _ _ (Or.inl ⟨c, x, y, Or.inl h, rfl, rfl⟩)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ hxy hyz => exact .trans _ _ _ hxy hyz

private theorem cutClass_kernel {S : PlaneTree} {P : LpamCorner S → PlaneTree}
    {n : LpamCorner S → ℕ} (T : ∀ c, Marchal.LTree (n c + 1))
    (g : ∀ c, Fin (T c).m → CutPoint (P c))
    (hg : ∀ c x y, g c x = g c y ↔ Relation.EqvGen (cutRel (T c)) x y)
    (h0 : ∀ c, g c ((T c).labels 0) = .inl false)
    (h1 : ∀ c, g c ((T c).labels 1) = .inl true)
    (a b : Σ c, Fin (T c).m) :
    cutClass a.1 (g a.1 a.2) = cutClass b.1 (g b.1 b.2) ↔
      Relation.EqvGen (seedRel S T) a b := by
  let F (a : Σ c, Fin (T c).m) := cutClass a.1 (g a.1 a.2)
  change F a = F b ↔ _
  have internal c x y (h : g c x = g c y) :
      Relation.EqvGen (seedRel S T) ⟨c, x⟩ ⟨c, y⟩ :=
    cut_eqv_lift T c ((hg c x y).mp h)
  let label (c : LpamCorner S) (i : Bool) : Fin (T c).m :=
    if i then (T c).labels 1 else (T c).labels 0
  have end_image c i : g c (label c i) = .inl i := by
    cases i
    · exact h0 c
    · exact h1 c
  have end_rel c i : IsSeedEnd S T (seedEnd S c i).1 ⟨c, label c i⟩ := by
    cases i
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have end_class e (z : Σ c, Fin (T c).m) (hz : IsSeedEnd S T e z) :
      ∃ v : S.Vertex, F z = .inl v ∧ v.1 = e := by
    obtain ⟨c, x⟩ := z
    rcases hz with ⟨hx, h⟩ | ⟨hx, h⟩
    · refine ⟨seedEnd S c false, ?_, h⟩
      change cutClass c (g c x) = _
      change x = (T c).labels 0 at hx
      rw [hx, h0]
      rfl
    · refine ⟨seedEnd S c true, ?_, h⟩
      change cutClass c (g c x) = _
      change x = (T c).labels 1 at hx
      rw [hx, h1]
      rfl
  constructor
  · obtain ⟨c, x⟩ := a
    obtain ⟨d, y⟩ := b
    change cutClass c (g c x) = cutClass d (g d y) → _
    intro h
    cases hx : g c x with
    | inl i =>
      cases hy : g d y with
      | inl j =>
        rw [hx, hy] at h
        have hv : seedEnd S c i = seedEnd S d j := Sum.inl.inj h
        have hmid : Relation.EqvGen (seedRel S T) ⟨c, label c i⟩ ⟨d, label d j⟩ :=
          .rel _ _ (Or.inr ⟨_, end_rel c i, hv ▸ end_rel d j⟩)
        exact .trans _ _ _ (internal c x _ (hx.trans (end_image c i).symm))
          (.trans _ _ _ hmid (internal d _ y ((end_image d j).trans hy.symm)))
      | inr v => rw [hx, hy] at h; cases h
    | inr v =>
      cases hy : g d y with
      | inl j => rw [hx, hy] at h; cases h
      | inr w =>
        rw [hx, hy] at h
        have hw : (⟨c, v⟩ : Σ c, {v : (P c).Vertex // v.1 ≠ []}) = ⟨d, w⟩ := Sum.inr.inj h
        cases hw
        exact internal c x y (hx.trans hy.symm)
  · intro h
    induction h with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hxy hyz => exact hxy.trans hyz
    | rel a b h =>
      rcases h with ⟨c, x, y, hxy, rfl, rfl⟩ | ⟨e, ha, hb⟩
      · change cutClass c (g c x) = cutClass c (g c y)
        apply congrArg (cutClass c)
        apply (hg c x y).mpr
        rcases hxy with hxy | hyx
        · exact .rel _ _ hxy
        · exact .symm _ _ (.rel _ _ hyx)
      · obtain ⟨u, hu, hue⟩ := end_class e a ha
        obtain ⟨v, hv, hve⟩ := end_class e b hb
        rw [hu, hv, show u = v from Subtype.ext (hue.trans hve.symm)]

open scoped Classical in
private noncomputable def slotTree (S : PlaneTree) (P : LpamCorner S → PlaneTree)
    (u : List ℕ) (j : ℕ) : PlaneTree :=
  if h : ∃ c : LpamCorner S, c.1.1.1 = u ∧ (c.1.2 : ℕ) = j then P h.choose
  else PlaneTree.leaf

private theorem slotTree_corner (S : PlaneTree) (P : LpamCorner S → PlaneTree)
    (c : LpamCorner S) : slotTree S P c.1.1.1 c.1.2 = P c := by
  unfold slotTree
  split
  · rename_i h
    congr 1
    exact Subtype.ext (corner_ext h.choose_spec.1 h.choose_spec.2)
  · rename_i h
    exact (h ⟨c, rfl, rfl⟩).elim

private theorem slotTree_last_root (S : PlaneTree) (P : LpamCorner S → PlaneTree) :
    slotTree S P [] (childCount S []) = PlaneTree.leaf := by
  unfold slotTree
  split
  · rename_i h
    obtain ⟨c, hu, hj⟩ := h
    exact (c.2 (corner_ext hu hj)).elim
  · rfl

private theorem slot_succ (S : PlaneTree) (P : LpamCorner S → PlaneTree) (u : List ℕ) (j : ℕ) :
    slotStart S P u (j + 1) = slotStart S P u j + (slotTree S P u j).rootDegree + 1 := by
  rw [slotStart_succ, slotTree]
  split <;> rfl

private theorem childCount_seed (S : PlaneTree) (P : LpamCorner S → PlaneTree) (u : S.Vertex) :
    childCount (glueCorners S P) (seedAddress S P u.1) =
      slotStart S P u.1 (childCount S u.1) +
        (slotTree S P u.1 (childCount S u.1)).rootDegree := by
  obtain ⟨r, hr⟩ := u.2
  obtain ⟨t, ht, hchildren⟩ := glueCorners_child_list S P hr
  have hsum (d : ℕ) :
      ((List.finRange d).map
        (fun i : Fin d => (slotTree S P u.1 i).rootDegree + 1)).sum = slotStart S P u.1 d := by
    induction d with
    | zero => simp [slotStart_zero]
    | succ d ih =>
      rw [List.finRange_succ_last, List.map_append, List.map_map, List.sum_append, slot_succ]
      change ((List.finRange d).map
        (fun i : Fin d => (slotTree S P u.1 i).rootDegree + 1)).sum +
          ((slotTree S P u.1 d).rootDegree + 1 + 0) = _
      rw [ih]
      omega
  simp only [childCount, ht, hr, Option.map_some, Option.getD_some]
  conv_lhs => rw [PlaneTree.rootDegree, hchildren, List.length_append, List.length_flatMap]
  simp only [List.length_append, List.length_singleton]
  exact congrArg (· + (slotTree S P u.1 r.rootDegree).rootDegree) (hsum r.rootDegree)

private theorem seed_child_address (S : PlaneTree) (P : LpamCorner S → PlaneTree)
    (u : S.Vertex) (i : ℕ) (hi : i < childCount S u.1) :
    seedAddress S P (u.1 ++ [i]) =
      seedAddress S P u.1 ++ [slotStart S P u.1 (i + 1) - 1] := by
  let c := mkCorner u i hi.le (Or.inr hi)
  have hc := seedAddress_append S P c
  have hs := slotTree_corner S P c
  change slotTree S P u.1 i = P c at hs
  change seedAddress S P (u.1 ++ [i]) =
    seedAddress S P u.1 ++ [slotStart S P u.1 i + (P c).rootDegree] at hc
  rw [hc, slot_succ, hs, Nat.add_sub_cancel]

private theorem seed_child_index (S : PlaneTree) (P : LpamCorner S → PlaneTree)
    (c : LpamCorner S) (hj : (c.1.2 : ℕ) < childCount S c.1.1.1) :
    slotStart S P c.1.1.1 c.1.2 + (P c).rootDegree <
      childCount (glueCorners S P) (seedAddress S P c.1.1.1) := by
  obtain ⟨r, hr⟩ := c.1.1.2
  obtain ⟨t, ht, _⟩ := glueCorners_child_list S P hr
  have hv := (vertex_child_iff c.1.1 _).mpr hj
  obtain ⟨v, hv⟩ := hv
  obtain ⟨w, hw, _⟩ := glueCorners_child_list S P hv
  rw [seedAddress_append S P c] at hw
  have hlt := (PlaneTree.isVertex_append_singleton_iff ht _).mp ⟨w, hw⟩
  simpa only [childCount, ht, Option.map_some, Option.getD_some] using hlt

private theorem seedAddress_ne {S : PlaneTree} {P : LpamCorner S → PlaneTree}
    (e : VertexPartition S P ≃ (glueCorners S P).Vertex)
    (hs : ∀ u : S.Vertex, (e (.inl u)).1 = seedAddress S P u.1)
    (u : S.Vertex) (hu : u.1 ≠ []) : seedAddress S P u.1 ≠ [] := by
  intro h
  let r : S.Vertex := ⟨[], PlaneTree.isVertex_nil S⟩
  have hr : (e (.inl r)).1 = [] := (hs r).trans (seedAddress_nil S P)
  have huv : e (.inl u) = e (.inl r) := Subtype.ext ((hs u).trans (h.trans hr.symm))
  exact hu (congrArg Subtype.val (Sum.inl.inj (e.injective huv)))

private theorem seed_left_boundary (S : PlaneTree) (P : LpamCorner S → PlaneTree)
    (c : LpamCorner S)
    (hn : seedAddress S P c.1.1.1 = [] ↔ c.1.1.1 = []) :
    let u := c.1.1.1
    let j : ℕ := c.1.2
    let w := seedAddress S P u
    let k := slotStart S P u j
    seedAddress S P (leftEdge S c) =
      if k = 0 then if w = [] then [childCount (glueCorners S P) [] - 1] else w
      else w ++ [k - 1] := by
  dsimp only
  by_cases hj : (c.1.2 : ℕ) = 0
  · rw [leftEdge, ite_eq_left hj]
    have hk : slotStart S P c.1.1.1 c.1.2 = 0 := by rw [hj, slotStart_zero]
    rw [ite_eq_left hk]
    by_cases hu : c.1.1.1 = []
    · have hlt := (corner_eligible c).resolve_left (fun h => h hu)
      have hd : childCount S c.1.1.1 - 1 < childCount S c.1.1.1 := by omega
      have hnext : childCount S c.1.1.1 - 1 + 1 = childCount S c.1.1.1 := by omega
      have he := seed_child_address S P c.1.1 (childCount S c.1.1.1 - 1) hd
      have hdegree := childCount_seed S P c.1.1
      have hroot := hn.mpr hu
      have ht : slotTree S P c.1.1.1 (childCount S c.1.1.1) = PlaneTree.leaf := by
        simpa [hu] using slotTree_last_root S P
      have hdegree' : childCount (glueCorners S P) [] =
          slotStart S P c.1.1.1 (childCount S c.1.1.1) :=
        (congrArg (childCount (glueCorners S P)) hroot).symm.trans (by
          simpa only [ht, show PlaneTree.leaf.rootDegree = 0 from rfl, Nat.add_zero] using hdegree)
      have hleft : seedAddress S P [childCount S [] - 1] =
          seedAddress S P (c.1.1.1 ++ [childCount S c.1.1.1 - 1]) :=
        congrArg (fun u => seedAddress S P (u ++ [childCount S u - 1])) hu.symm
      have hlast : seedAddress S P [childCount S [] - 1] = [childCount (glueCorners S P) [] - 1] :=
        hleft.trans (he.trans (by rw [hnext, ← hdegree', hroot, List.nil_append]))
      simpa only [hu, seedAddress_nil, ↓reduceIte] using hlast
    · rw [ite_eq_right hu, ite_eq_right (hn.not.mpr hu)]
  · have hjlt : (c.1.2 : ℕ) - 1 < childCount S c.1.1.1 := by
      have := c.1.2.isLt
      omega
    have hnext : (c.1.2 : ℕ) - 1 + 1 = c.1.2 := by omega
    have hk : slotStart S P c.1.1.1 c.1.2 ≠ 0 := by
      have hh := slot_succ S P c.1.1.1 ((c.1.2 : ℕ) - 1)
      rw [hnext] at hh
      omega
    rw [leftEdge, ite_eq_right hj, ite_eq_right hk]
    simpa only [hnext] using seed_child_address S P c.1.1 ((c.1.2 : ℕ) - 1) hjlt

private theorem seed_right_boundary (S : PlaneTree) (P : LpamCorner S → PlaneTree)
    (c : LpamCorner S) :
    let u := c.1.1.1
    let w := seedAddress S P u
    let k := slotStart S P u c.1.2 + (P c).rootDegree
    k ≤ childCount (glueCorners S P) w ∧
      seedAddress S P (rightEdge S c) =
        if k = childCount (glueCorners S P) w then w else w ++ [k] := by
  dsimp only
  by_cases hj : (c.1.2 : ℕ) = childCount S c.1.1.1
  · have hslot := slotTree_corner S P c
    have hdegree := childCount_seed S P c.1.1
    rw [← hj, hslot] at hdegree
    exact ⟨hdegree.ge, by rw [rightEdge, ite_eq_left hj, ite_eq_left hdegree.symm]⟩
  · have hlt : (c.1.2 : ℕ) < childCount S c.1.1.1 := by
      have := c.1.2.isLt
      omega
    have hindex := seed_child_index S P c hlt
    exact ⟨hindex.le, by rw [rightEdge, ite_eq_right hj, ite_eq_right hindex.ne, seedAddress_append]⟩

private noncomputable def cutAddress (S : PlaneTree) (P : LpamCorner S → PlaneTree)
    (c : LpamCorner S) (b : Bool) : List ℕ → List ℕ
  | [] => seedAddress S P (seedEnd S c b).1
  | i :: v => seedAddress S P c.1.1.1 ++ (slotStart S P c.1.1.1 c.1.2 + i) :: v

private theorem next_cycleVertex (u : List ℕ) {j d : ℕ} (hj : j ≤ d) :
    cycleVertex u ((j + 1) % (d + 1)) = if j = d then u else u ++ [j] := by
  by_cases h : j = d
  · subst j
    simp [cycleVertex]
  · have hm : (j + 1) % (d + 1) = j + 1 := Nat.mod_eq_of_lt (by omega)
    simp [cycleVertex, hm, h]

private theorem corner_addresses (S : PlaneTree) (P : LpamCorner S → PlaneTree)
    (c : LpamCorner S) (v : List ℕ) (j : ℕ) (hv : (P c).IsVertex v)
    (hjv : j ≤ childCount (P c) v) (d : LpamCorner (glueCorners S P))
    (hne : seedAddress S P c.1.1.1 = [] ↔ c.1.1.1 = [])
    (hr : v = [] →
      d.1.1.1 = seedAddress S P c.1.1.1 ∧ (d.1.2 : ℕ) = slotStart S P c.1.1.1 c.1.2 + j)
    (hi : ∀ i w, v = i :: w →
      d.1.1.1 = seedAddress S P c.1.1.1 ++ (slotStart S P c.1.1.1 c.1.2 + i) :: w ∧
        (d.1.2 : ℕ) = j) :
    cutAddress S P c false (cycleVertex v j) = leftEdge (glueCorners S P) d ∧
    cutAddress S P c true (cycleVertex v ((j + 1) % (childCount (P c) v + 1))) =
      rightEdge (glueCorners S P) d := by
  rw [next_cycleVertex _ hjv]
  cases v with
  | nil =>
    obtain ⟨hu, hj⟩ := hr rfl
    have hc : childCount (P c) [] = (P c).rootDegree := by simp [childCount]
    have hdegree := congrArg (childCount (glueCorners S P)) hu
    obtain ⟨hbound, hright⟩ := seed_right_boundary S P c
    constructor
    · by_cases ha : j = 0
      · simpa only [cycleVertex, ha, ↓reduceIte, leftEdge, hu, hj, Nat.add_zero, cutAddress,
          seedEnd, Bool.false_eq_true] using seed_left_boundary S P c hne
      · have hk : slotStart S P c.1.1.1 c.1.2 + j ≠ 0 := by omega
        have hadd : slotStart S P c.1.1.1 c.1.2 + (j - 1) =
            slotStart S P c.1.1.1 c.1.2 + j - 1 := by omega
        simp only [cycleVertex, ha, ↓reduceIte, List.nil_append, cutAddress,
          leftEdge, hu, hj, hk, hadd]
    · by_cases ha : j = (P c).rootDegree
      · simpa only [hc, ha, ↓reduceIte, cutAddress, seedEnd, rightEdge, hu, hj, hdegree] using hright
      · have hk : slotStart S P c.1.1.1 c.1.2 + j ≠
            childCount (glueCorners S P) (seedAddress S P c.1.1.1) := by
          omega
        simp only [hc, ha, ↓reduceIte, List.nil_append, cutAddress, rightEdge, hu, hj, hk]
  | cons i w =>
    obtain ⟨hu, hj⟩ := hi i w rfl
    have hfr := glueCorners_fringe S P c hv
    have hdegree : childCount (glueCorners S P)
        (seedAddress S P c.1.1.1 ++ (slotStart S P c.1.1.1 c.1.2 + i) :: w) =
        childCount (P c) (i :: w) :=
      congrArg (fun f => (f.map PlaneTree.rootDegree).getD 0) hfr
    constructor
    · by_cases ha : j = 0 <;>
        simp [cycleVertex, ha, cutAddress, leftEdge, hj, hu, List.append_assoc]
    · by_cases ha : j = childCount (P c) (i :: w) <;>
        simp [ha, cutAddress, rightEdge, hj, hdegree, hu, List.append_assoc]

private theorem projectCut_address {S : PlaneTree} {P : LpamCorner S → PlaneTree}
    (e : VertexPartition S P ≃ (glueCorners S P).Vertex)
    (hs : ∀ u : S.Vertex, (e (.inl u)).1 = seedAddress S P u.1)
    (hi : ∀ (c : LpamCorner S) (v : (P c).Vertex) (hv : v.1 ≠ []) (i : ℕ) (w : List ℕ),
      v.1 = i :: w → (e (.inr ⟨c, ⟨v, hv⟩⟩)).1 = cutAddress S P c false (i :: w))
    (he : ∀ c q, (e (cutClass c q)).1 ≠ [])
    (c : LpamCorner S) (b : Bool) (v : (P c).Vertex) :
    (projectCut e he c (if h : v.1 = [] then .inl b else .inr ⟨v, h⟩)).val.1 =
      cutAddress S P c b v.1 := by
  split
  · rename_i h
    change (e (.inl (seedEnd S c b))).1 = _
    rw [hs, h]
    rfl
  · rename_i h
    cases hv : v.1 with
    | nil => exact (h hv).elim
    | cons i w => exact hi c v h i w hv

/-- The looptree of the plane tree grown in the corners of a seed is obtained from the labelled trees
of the corners by the identifications `seedRel`. -/
theorem exists_seed_projection (S : PlaneTree) (hS : 2 ≤ S.size) (P : LpamCorner S → PlaneTree)
    {n : LpamCorner S → ℕ} (T : ∀ c, Marchal.LTree (n c + 1)) (hT : ∀ c, IsCut (P c) (T c)) :
    ∃ f : (Σ c, Fin (T c).m) → LoopPoint (glueCorners S P), Function.Surjective f ∧
      (∀ a b, f a = f b ↔ Relation.EqvGen (seedRel S T) a b) ∧
      ∀ u v, (loopGraph (glueCorners S P)).Adj u v ↔
        u ≠ v ∧ ∃ c x y, (T c).G.Adj x y ∧ f ⟨c, x⟩ = u ∧ f ⟨c, y⟩ = v := by
  choose g ψ hgs hg h0 h1 hedge using hT
  obtain ⟨e, hs, hi⟩ := glueCorners_vertex_partition S P
  obtain ⟨Φ, hΦr, hΦi, _⟩ := exists_cornerEquiv S hS P
  have he (c : LpamCorner S) (q : CutPoint (P c)) : (e (cutClass c q)).1 ≠ [] := by
    cases q with
    | inl b =>
      change (e (.inl (seedEnd S c b))).1 ≠ []
      rw [hs]
      exact seedAddress_ne e hs _ (seedEnd_ne S c b)
    | inr v =>
      cases hv : v.1.1 with
      | nil => exact (v.2 hv).elim
      | cons i w =>
        change (e (.inr ⟨c, v⟩)).1 ≠ []
        rw [hi c v.1 v.2 i w hv]
        simp
  let f (a : Σ c, Fin (T c).m) := projectCut e he a.1 (g a.1 a.2)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro u
    have hsize : 2 ≤ (glueCorners S P).size := by
      rw [size_glueCorners S hS P]
      exact hS.trans (Nat.le_add_right _ _)
    obtain ⟨⟨c, q⟩, hq⟩ := projectCut_surjective hsize e hs he u
    obtain ⟨x, hx⟩ := hgs c q
    exact ⟨⟨c, x⟩, (congrArg (projectCut e he c) hx).trans hq⟩
  · intro a b
    have h : f a = f b ↔ cutClass a.1 (g a.1 a.2) = cutClass b.1 (g b.1 b.2) :=
      ⟨fun h => e.injective (congrArg LoopPoint.val h),
        fun h => LoopPoint.ext (congrArg e h)⟩
    exact h.trans (cutClass_kernel T g hg h0 h1 a b)
  · let addr (u : LoopPoint (glueCorners S P)) := u.val.1
    have corner_image (c : LpamCorner S) (q : PlaneCorner (P c)) :
        s(addr (projectCut e he c (cutBefore (P c) q)),
          addr (projectCut e he c (cutAfter (P c) q))) =
        s(leftEdge (glueCorners S P) (Φ ⟨c, q⟩), rightEdge (glueCorners S P) (Φ ⟨c, q⟩)) := by
      have hn : seedAddress S P c.1.1.1 = [] ↔ c.1.1.1 = [] :=
        ⟨fun h => Classical.not_not.mp (fun hne => seedAddress_ne e hs c.1.1 hne h),
          fun h => (congrArg (seedAddress S P) h).trans (seedAddress_nil S P)⟩
      obtain ⟨hl, hr⟩ := corner_addresses S P c q.1.1 q.2 q.1.2
        (Nat.le_of_lt_succ q.2.isLt) (Φ ⟨c, q⟩) hn (hΦr c q) (hΦi c q)
      have hBefore : addr (projectCut e he c (cutBefore (P c) q)) = _ :=
        (projectCut_address e hs hi he c false
          ⟨cycleVertex q.1.1 q.2, isVertex_cycleVertex q.1 q.2⟩).trans hl
      have hAfter : addr (projectCut e he c (cutAfter (P c) q)) = _ :=
        (projectCut_address e hs hi he c true
          ⟨cycleVertex q.1.1 ((q.2 + 1) % (childCount (P c) q.1.1 + 1)),
            isVertex_cycleVertex q.1 ⟨_, Nat.mod_lt _ (Nat.succ_pos _)⟩⟩).trans hr
      exact congrArg₂ (fun l r => s(l, r)) hBefore hAfter
    have edge_image c (E : (T c).G.edgeSet) :
        Sym2.map (fun x => addr (f ⟨c, x⟩)) E.1 =
          s(leftEdge (glueCorners S P) (Φ ⟨c, ψ c E⟩),
            rightEdge (glueCorners S P) (Φ ⟨c, ψ c E⟩)) := by
      change Sym2.map ((addr ∘ projectCut e he c) ∘ g c) E.1 = _
      rw [← Sym2.map_map, hedge c E, Sym2.map_mk]
      exact corner_image c (ψ c E)
    intro u v
    rw [loop_adj_corners]
    refine and_congr_right (fun _ => ?_)
    change (∃ d : LpamCorner (glueCorners S P),
      s(addr u, addr v) = s(leftEdge _ d, rightEdge _ d)) ↔ _
    constructor
    · rintro ⟨d, hd⟩
      obtain ⟨⟨c, q⟩, hq⟩ := Φ.surjective d
      obtain ⟨E, hE⟩ := (ψ c).surjective q
      have heq := edge_image c E
      rw [hE, hq, ← hd] at heq
      obtain ⟨⟨x, y⟩, hxy⟩ := Sym2.mk_surjective E.1
      change s(x, y) = E.1 at hxy
      have hadj : (T c).G.Adj x y := ((T c).G.mem_edgeSet).mp (by rw [hxy]; exact E.2)
      rw [← hxy, Sym2.map_mk] at heq
      rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨c, x, y, hadj, loop_addr_injective _ hx, loop_addr_injective _ hy⟩
      · exact ⟨c, y, x, hadj.symm, loop_addr_injective _ hy, loop_addr_injective _ hx⟩
    · rintro ⟨c, x, y, hxy, hx, hy⟩
      let E : (T c).G.edgeSet := ⟨s(x, y), ((T c).G.mem_edgeSet).mpr hxy⟩
      refine ⟨Φ ⟨c, ψ c E⟩, ?_⟩
      simpa only [E, Sym2.map_mk, hx, hy] using edge_image c E

end PreferentialAttachmentSeed
