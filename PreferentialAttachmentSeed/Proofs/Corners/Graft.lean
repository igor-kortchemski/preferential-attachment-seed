/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.LooptreeDefs

/-!
# Grafting plane trees in the corners of a seed

Addresses, children and vertex counts of the plane tree obtained by gluing a plane tree into each
corner of a seed.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner BigOperators Classical

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.graphIsoClassMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSpace

namespace PreferentialAttachmentSeed

private abbrev Family := List ℕ → ℕ → PlaneTree

private noncomputable def pieces (S : PlaneTree) (P : LpamCorner S → PlaneTree) : Family :=
  fun u j => if h : ∃ c : LpamCorner S, c.1.1.1 = u ∧ (c.1.2 : ℕ) = j then
    P h.choose else PlaneTree.leaf

private theorem glue_eq_aux (S : PlaneTree) (P : LpamCorner S → PlaneTree) :
    glueCorners S P = glueCornersAux S (pieces S P) := rfl

private theorem planeCorner_ext {t : PlaneTree} {c d : PlaneCorner t}
    (hu : c.1.1 = d.1.1) (hj : (c.2 : ℕ) = d.2) : c = d := by
  have huv : c.1 = d.1 := Subtype.ext hu
  cases c with
  | mk v a =>
    cases d with
    | mk w b =>
      change v = w at huv
      subst w
      exact congrArg (Sigma.mk v) (Fin.ext hj)

private theorem lpamCorner_ext {t : PlaneTree} {c d : LpamCorner t}
    (hu : c.1.1.1 = d.1.1.1) (hj : (c.1.2 : ℕ) = d.1.2) : c = d :=
  Subtype.ext (planeCorner_ext hu hj)

private theorem lpam_iff {t : PlaneTree} (c : PlaneCorner t) :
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
      apply h (planeCorner_ext hu ?_)
      change (c.2 : ℕ) = childCount t []
      omega
    · exact Or.inl hu

private theorem pieces_corner {S : PlaneTree} (P : LpamCorner S → PlaneTree)
    (c : LpamCorner S) : pieces S P c.1.1.1 c.1.2 = P c := by
  unfold pieces
  split
  · rename_i h
    rw [lpamCorner_ext h.choose_spec.1 h.choose_spec.2]
  · rename_i h
    exact (h ⟨c, rfl, rfl⟩).elim

private theorem pieces_leaf {S : PlaneTree} (P : LpamCorner S → PlaneTree)
    {u : List ℕ} {j : ℕ} (h : ¬ ∃ c : LpamCorner S, c.1.1.1 = u ∧ (c.1.2 : ℕ) = j) :
    pieces S P u j = PlaneTree.leaf := by
  simp [pieces, h]

private abbrev Blocks := ℕ → List PlaneTree

private def start (B : Blocks) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (B 0).length + 1 + start (fun k => B (k + 1)) j

private theorem start_succ (B : Blocks) (j : ℕ) :
    start B (j + 1) = start B j + (B j).length + 1 := by
  induction j generalizing B with
  | zero => simp [start]
  | succ j ih =>
    change (B 0).length + 1 + start (fun k => B (k + 1)) (j + 1) = _
    rw [ih]
    rw [show start B (j + 1) = (B 0).length + 1 + start (fun k => B (k + 1)) j from rfl]
    omega

private theorem offset_before (B : Blocks) {j k a : ℕ}
    (hj : j < k) (ha : a ≤ (B j).length) : start B j + a < start B k := by
  have mono : StrictMono (start B) := strictMono_nat_of_lt_succ fun i => by
    rw [start_succ]
    omega
  have h := mono.monotone (show j + 1 ≤ k by omega)
  rw [start_succ] at h
  omega

private theorem start_interval {B : Blocks} {j k a b : ℕ}
    (ha : a ≤ (B j).length) (hb : b ≤ (B k).length)
    (h : start B j + a = start B k + b) : j = k ∧ a = b := by
  have hjk : j = k := by
    rcases lt_trichotomy j k with hlt | he | hgt
    · have := offset_before B hlt ha
      omega
    · exact he
    · have := offset_before B hgt hb
      omega
  subst k
  exact ⟨rfl, by omega⟩

private def weave (B : Blocks) : List PlaneTree → List PlaneTree
  | [] => B 0
  | t :: ts => B 0 ++ t :: weave (fun k => B (k + 1)) ts

private theorem weave_ofFn (n : ℕ) (B : Blocks) (f : Fin n → PlaneTree) :
    weave B (List.ofFn f) =
      (List.finRange n).flatMap (fun i : Fin n => B i.1 ++ [f i]) ++ B n := by
  induction n generalizing B with
  | zero => simp [weave]
  | succ n ih =>
    simp [List.ofFn_succ, List.finRange_succ, weave, ih,
      List.flatMap_map, List.append_assoc, Fin.val_succ]

private theorem glue_children (t : PlaneTree) (Q : Family) :
    (glueCornersAux t Q).children =
      weave (fun j => (Q [] j).children)
        (List.ofFn fun i : Fin t.children.length =>
          glueCornersAux t.children[i] (fun u j => Q (i.1 :: u) j)) := by
  induction t using WType.rec with
  | mk n f ih =>
    rw [glueCornersAux, PlaneTree.children_node]
    change _ = weave _ (List.ofFn fun i : Fin (List.ofFn f).length =>
      glueCornersAux (List.ofFn f)[i] (fun u j => Q (i.1 :: u) j))
    simp only [weave_ofFn, List.length_ofFn]
    congr 1
    apply congrArg (fun g : Fin n → List PlaneTree => (List.finRange n).flatMap g)
    funext i
    change (Q [] i.1).children ++ [glueCornersAux (f i) (fun u j => Q (i.1 :: u) j)] =
      (Q [] i.1).children ++ [glueCornersAux (List.ofFn f)[i.1] (fun u j => Q (i.1 :: u) j)]
    simp only [List.getElem_ofFn, Fin.eta]

private def auxStart (Q : Family) (u : List ℕ) : ℕ → ℕ :=
  start (fun j => (Q u j).children)

private def shift (Q : Family) (i : ℕ) : Family :=
  fun u j => Q (i :: u) j

private def address (Q : Family) : List ℕ → List ℕ
  | [] => []
  | i :: u => (auxStart Q [] i + (Q [] i).rootDegree) :: address (shift Q i) u

/-- Position, among the children of the image of `u`, of the first child coming from the slot `j`. -/
@[no_expose] noncomputable def slotStart (S : PlaneTree) (P : LpamCorner S → PlaneTree) (u : List ℕ)
    (j : ℕ) : ℕ :=
  auxStart (pieces S P) u j

/-- Address, in the glued tree, of the vertex `u` of the seed. -/
@[no_expose] noncomputable def seedAddress (S : PlaneTree) (P : LpamCorner S → PlaneTree) (u : List ℕ) :
    List ℕ :=
  address (pieces S P) u

/-- The seed root keeps its address in the glued tree. -/
theorem seedAddress_nil (S : PlaneTree) (P : LpamCorner S → PlaneTree) :
    seedAddress S P [] = [] := by
  unfold seedAddress
  rfl

private theorem address_snoc (Q : Family) (u : List ℕ) (j : ℕ) :
    address Q (u ++ [j]) = address Q u ++ [auxStart Q u j + (Q u j).rootDegree] := by
  induction u generalizing Q with
  | nil => rfl
  | cons i u ih =>
    simp only [List.cons_append, address]
    rw [ih]
    rfl

/-- A seed child follows the block in its slot. -/
theorem seedAddress_append (S : PlaneTree) (P : LpamCorner S → PlaneTree)
    (c : LpamCorner S) :
    seedAddress S P (c.1.1.1 ++ [(c.1.2 : ℕ)]) =
      seedAddress S P c.1.1.1 ++ [slotStart S P c.1.1.1 c.1.2 + (P c).rootDegree] := by
  unfold seedAddress slotStart
  rw [address_snoc, pieces_corner]

/-- The first slot starts at the beginning of the child list. -/
theorem slotStart_zero (S : PlaneTree) (P : LpamCorner S → PlaneTree) (u : List ℕ) :
    slotStart S P u 0 = 0 := by
  unfold slotStart
  rfl

/-- The slot offset advances past the planted children and one seed child. -/
theorem slotStart_succ (S : PlaneTree) (P : LpamCorner S → PlaneTree) (u : List ℕ) (j : ℕ) :
    slotStart S P u (j + 1) = slotStart S P u j +
      (if h : ∃ c : LpamCorner S, c.1.1.1 = u ∧ (c.1.2 : ℕ) = j then
        (P h.choose).rootDegree else 0) + 1 := by
  have hr : (pieces S P u j).children.length =
      (if h : ∃ c : LpamCorner S, c.1.1.1 = u ∧ (c.1.2 : ℕ) = j then
        (P h.choose).rootDegree else 0) := by
    unfold pieces
    split <;> simp_all [PlaneTree.rootDegree]
  unfold slotStart auxStart
  rw [start_succ, hr]

private theorem weave_length (B : Blocks) (ts : List PlaneTree) :
    (weave B ts).length = start B ts.length + (B ts.length).length := by
  induction ts generalizing B with
  | nil => simp [weave, start]
  | cons t ts ih =>
    simp only [weave, List.length_append, List.length_cons, start, ih]
    omega

private theorem weave_cover (B : Blocks) (ts : List PlaneTree) (k : ℕ)
    (hk : k ≤ (weave B ts).length) :
    ∃ j ≤ ts.length, ∃ a ≤ (B j).length, k = start B j + a := by
  induction ts generalizing B k with
  | nil => exact ⟨0, Nat.le_refl _, k, hk, by simp [start]⟩
  | cons t ts ih =>
    by_cases h : k ≤ (B 0).length
    · exact ⟨0, Nat.zero_le _, k, h, by simp [start]⟩
    · let m := (B 0).length + 1
      have hm : m ≤ k := by omega
      have hk' : k - m ≤ (weave (fun i => B (i + 1)) ts).length := by
        simp only [weave, List.length_append, List.length_cons] at hk
        omega
      obtain ⟨j, hj, a, ha, he⟩ := ih _ _ hk'
      refine ⟨j + 1, Nat.succ_le_succ hj, a, ha, ?_⟩
      rw [start]
      omega

private theorem weave_block (B : Blocks) (ts : List PlaneTree) {j a : ℕ}
    (hj : j ≤ ts.length) (ha : a < (B j).length) :
    (weave B ts)[start B j + a]? = (B j)[a]? := by
  induction j generalizing B ts with
  | zero =>
    cases ts with
    | nil => simp [weave, start]
    | cons t ts => simp [weave, start, List.getElem?_append_left ha]
  | succ j ih =>
    cases ts with
    | nil => simp at hj
    | cons t ts =>
      simp only [weave, start]
      rw [List.getElem?_append_right (by omega)]
      rw [show (B 0).length + 1 + start (fun k => B (k + 1)) j + a - (B 0).length =
        (start (fun k => B (k + 1)) j + a) + 1 by omega]
      exact ih _ _ (by simpa using hj) ha

private theorem weave_seed (B : Blocks) (ts : List PlaneTree) {j : ℕ}
    (hj : j < ts.length) :
    (weave B ts)[start B j + (B j).length]? = ts[j]? := by
  induction j generalizing B ts with
  | zero =>
    cases ts with
    | nil => simp at hj
    | cons t ts => simp [weave, start]
  | succ j ih =>
    cases ts with
    | nil => simp at hj
    | cons t ts =>
      simp only [weave, start]
      rw [List.getElem?_append_right (by omega)]
      rw [show (B 0).length + 1 + start (fun k => B (k + 1)) j + (B (j + 1)).length -
        (B 0).length = (start (fun k => B (k + 1)) j + (B (j + 1)).length) + 1 by omega]
      exact ih _ _ (by simpa using hj)

private abbrev seedChildren (t : PlaneTree) (Q : Family) : List PlaneTree :=
  List.ofFn fun i : Fin t.children.length => glueCornersAux t.children[i] (shift Q i)

private theorem child_seed {t r : PlaneTree} (Q : Family) {i : ℕ}
    (hi : t.children[i]? = some r) :
    (glueCornersAux t Q).children[auxStart Q [] i + (Q [] i).rootDegree]? =
      some (glueCornersAux r (shift Q i)) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  rw [glue_children]
  unfold auxStart PlaneTree.rootDegree
  rw [weave_seed _ _ (by simpa using hlt)]
  change (seedChildren t Q)[i]? = _
  rw [List.getElem?_eq_getElem (by simpa using hlt), List.getElem_ofFn]
  rfl

private theorem child_block (t : PlaneTree) (Q : Family) {j i : ℕ}
    (hj : j ≤ t.rootDegree) (hi : i < (Q [] j).rootDegree) :
    (glueCornersAux t Q).children[auxStart Q [] j + i]? = (Q [] j).children[i]? := by
  rw [glue_children]
  exact weave_block _ _ (by simpa [PlaneTree.rootDegree] using hj) hi

private theorem degree_aux (t : PlaneTree) (Q : Family) :
    (glueCornersAux t Q).rootDegree = auxStart Q [] t.rootDegree + (Q [] t.rootDegree).rootDegree := by
  unfold PlaneTree.rootDegree
  rw [glue_children, weave_length, List.length_ofFn]
  rfl

private def atPrefix (Q : Family) (u : List ℕ) : Family :=
  fun v j => Q (u ++ v) j

private theorem fringe_seed {t r : PlaneTree} (Q : Family) {u : List ℕ}
    (hu : t.fringe? u = some r) :
    (glueCornersAux t Q).fringe? (address Q u) = some (glueCornersAux r (atPrefix Q u)) := by
  induction u generalizing t Q with
  | nil =>
    simp only [PlaneTree.fringe?_nil, Option.some.injEq] at hu
    subst r
    rfl
  | cons i u ih =>
    simp only [PlaneTree.fringe?_cons] at hu
    cases hc : t.children[i]? with
    | none => simp [hc] at hu
    | some s =>
      simp only [hc, Option.bind_some] at hu
      simp only [address, PlaneTree.fringe?_cons, child_seed Q hc, Option.bind_some]
      exact ih (shift Q i) hu

private def plantedAddress (Q : Family) (u : List ℕ) (j : ℕ) (v : List ℕ) : List ℕ :=
  match v with
  | [] => address Q u
  | i :: w => address Q u ++ (auxStart Q u j + i) :: w

private theorem fringe_planted {t r : PlaneTree} (Q : Family) {u v : List ℕ} {j : ℕ}
    (hu : t.fringe? u = some r) (hj : j ≤ r.rootDegree) (hv : v ≠ [])
    (hv' : (Q u j).IsVertex v) :
    (glueCornersAux t Q).fringe? (plantedAddress Q u j v) = (Q u j).fringe? v := by
  cases v with
  | nil => exact (hv rfl).elim
  | cons i w =>
    have hi : i < (Q u j).rootDegree := by
      obtain ⟨s, hs⟩ := (PlaneTree.isVertex_append_iff _ [i] w).mp hv'
      exact (PlaneTree.isVertex_singleton_iff _ _).mp ⟨s, hs.1⟩
    simp only [plantedAddress, PlaneTree.fringe?_append, fringe_seed Q hu, Option.bind_some,
      PlaneTree.fringe?_cons]
    rw [show auxStart Q u j = auxStart (atPrefix Q u) [] j by simp [auxStart, atPrefix]]
    rw [child_block r (atPrefix Q u) hj (by simpa [atPrefix] using hi)]
    simp [atPrefix]

private theorem corner_slot_le {t : PlaneTree} (c : PlaneCorner t) {r : PlaneTree}
    (hr : t.fringe? c.1.1 = some r) : (c.2 : ℕ) ≤ r.rootDegree := by
  have hc := c.2.isLt
  simp [childCount, hr] at hc
  omega

/-- At the image of a seed vertex the children are the interleaved lists. -/
theorem glueCorners_child_list (S : PlaneTree) (P : LpamCorner S → PlaneTree)
    {u : List ℕ} {r : PlaneTree} (hu : S.fringe? u = some r) :
    let Q : List ℕ → ℕ → PlaneTree := fun v k =>
      if h : ∃ c : LpamCorner S, c.1.1.1 = v ∧ (c.1.2 : ℕ) = k then P h.choose
      else PlaneTree.leaf
    ∃ t, (glueCorners S P).fringe? (seedAddress S P u) = some t ∧
      t.children =
        (List.finRange r.rootDegree).flatMap (fun j : Fin r.rootDegree =>
          (Q u j.1).children ++ [glueCornersAux r.children[j] (fun v k => Q (u ++ j.1 :: v) k)]) ++
          (Q u r.rootDegree).children := by
  let Q := pieces S P
  change ∃ t, (glueCorners S P).fringe? (seedAddress S P u) = some t ∧
    t.children =
      (List.finRange r.rootDegree).flatMap (fun j : Fin r.rootDegree =>
        (Q u j.1).children ++ [glueCornersAux r.children[j] (fun v k => Q (u ++ j.1 :: v) k)]) ++
        (Q u r.rootDegree).children
  unfold seedAddress
  rw [glue_eq_aux, fringe_seed _ hu]
  refine ⟨_, rfl, ?_⟩
  rw [glue_children, weave_ofFn]
  simp [Q, atPrefix, PlaneTree.rootDegree]

/-- At an inserted nonroot vertex the fringe tree is preserved. -/
theorem glueCorners_fringe (S : PlaneTree) (P : LpamCorner S → PlaneTree)
    (c : LpamCorner S) {i : ℕ} {v : List ℕ} (hv : (P c).IsVertex (i :: v)) :
    (glueCorners S P).fringe? (seedAddress S P c.1.1.1 ++
      (slotStart S P c.1.1.1 c.1.2 + i) :: v) = (P c).fringe? (i :: v) := by
  obtain ⟨r, hr⟩ := c.1.1.2
  unfold seedAddress slotStart
  rw [glue_eq_aux, ← pieces_corner P c] at ⊢
  exact fringe_planted (pieces S P) hr (corner_slot_le c.1 hr) (List.cons_ne_nil _ _)
    (by rwa [pieces_corner])

private theorem le_start (B : Blocks) (k : ℕ) : k ≤ start B k := by
  induction k with
  | zero => simp [start]
  | succ k ih => rw [start_succ]; omega

private theorem slot_exists (B : Blocks) (k : ℕ) :
    ∃ j, ∃ a ≤ (B j).length, k = start B j + a := by
  have hk : k ≤ (weave B (List.replicate k PlaneTree.leaf)).length := by
    rw [weave_length, List.length_replicate]
    exact (le_start B k).trans (Nat.le_add_right _ _)
  obtain ⟨j, _, a, ha, he⟩ := weave_cover _ _ _ hk
  exact ⟨j, a, ha, he⟩

private noncomputable def locate (B : Blocks) (k : ℕ) : ℕ × ℕ :=
  ⟨(slot_exists B k).choose, (slot_exists B k).choose_spec.choose⟩

private theorem locate_eq {B : Blocks} {j a : ℕ} (ha : a ≤ (B j).length) :
    locate B (start B j + a) = (j, a) := by
  obtain ⟨hb, he⟩ := (slot_exists B (start B j + a)).choose_spec.choose_spec
  exact Prod.ext (start_interval hb ha he.symm).1 (start_interval hb ha he.symm).2

private abbrev Chart := List ℕ ⊕ (List ℕ × ℕ × List ℕ)

private def prefixChart (i : ℕ) : Chart → Chart
  | .inl u => .inl (i :: u)
  | .inr (u, j, v) => .inr (i :: u, j, v)

private noncomputable def decode (Q : Family) : List ℕ → Chart
  | [] => .inl []
  | k :: w =>
    let (j, a) := locate (fun j => (Q [] j).children) k
    if a = (Q [] j).rootDegree then prefixChart j (decode (shift Q j) w)
    else .inr ([], j, a :: w)

private theorem decode_seed (Q : Family) (u : List ℕ) :
    decode Q (address Q u) = .inl u := by
  induction u generalizing Q with
  | nil => rfl
  | cons i u ih =>
    simp only [address, decode]
    rw [show (Q [] i).rootDegree = (Q [] i).children.length from rfl, auxStart,
      locate_eq (Nat.le_refl _)]
    simp [PlaneTree.rootDegree, ih, prefixChart]

private theorem decode_planted (Q : Family) (u : List ℕ) (j i : ℕ) (v : List ℕ)
    (hi : i < (Q u j).rootDegree) :
    decode Q (plantedAddress Q u j (i :: v)) = .inr (u, j, i :: v) := by
  induction u generalizing Q with
  | nil =>
    have hloc := locate_eq (B := fun k => (Q [] k).children) (j := j)
      (a := i) (Nat.le_of_lt hi)
    simp only [plantedAddress, address, List.nil_append, decode, auxStart, hloc,
      ite_eq_right (Nat.ne_of_lt hi)]
  | cons a u ih =>
    simp only [plantedAddress, address, List.cons_append, decode]
    rw [show (Q [] a).rootDegree = (Q [] a).children.length from rfl, auxStart,
      locate_eq (Nat.le_refl _)]
    simp only [PlaneTree.rootDegree, ↓reduceIte]
    change prefixChart a (decode (shift Q a) (plantedAddress (shift Q a) u j (i :: v))) = _
    rw [ih (shift Q a) hi]
    rfl

private theorem first_lt_degree {t : PlaneTree} {i : ℕ} {v : List ℕ}
    (h : t.IsVertex (i :: v)) : i < t.rootDegree := by
  exact (PlaneTree.isVertex_singleton_iff _ _).mp
    (PlaneTree.IsVertex.prefix (u := [i]) (v := v) h)

private theorem cover_vertices {t : PlaneTree} (Q : Family) {w : List ℕ}
    (hw : (glueCornersAux t Q).IsVertex w) :
    (∃ u, t.IsVertex u ∧ address Q u = w) ∨
      ∃ u j r i v, t.fringe? u = some r ∧ j ≤ r.rootDegree ∧
        (Q u j).IsVertex (i :: v) ∧ plantedAddress Q u j (i :: v) = w := by
  induction w generalizing t Q with
  | nil => exact Or.inl ⟨[], PlaneTree.isVertex_nil _, rfl⟩
  | cons k w ih =>
    have hk := first_lt_degree hw
    have hk' : k ≤ (weave (fun j => (Q [] j).children) (seedChildren t Q)).length := by
      exact Nat.le_of_lt (by
        rw [PlaneTree.rootDegree, glue_children] at hk
        exact hk)
    obtain ⟨j, hj, a, ha, he⟩ := weave_cover _ _ _ hk'
    have hj' : j ≤ t.rootDegree := by simpa [seedChildren, PlaneTree.rootDegree] using hj
    change a ≤ (Q [] j).rootDegree at ha
    change k = auxStart Q [] j + a at he
    subst k
    rcases Nat.lt_or_eq_of_le ha with hlt | rfl
    · refine Or.inr ⟨[], j, t, a, w, rfl, hj', ?_, rfl⟩
      simpa only [PlaneTree.IsVertex, PlaneTree.fringe?_cons, child_block t Q hj' hlt] using hw
    · have hlt : j < t.children.length := by
        change j ≤ t.children.length at hj'
        by_contra hn
        have hje : j = t.rootDegree := by
          unfold PlaneTree.rootDegree
          omega
        rw [hje, degree_aux] at hk
        omega
      have hh := List.getElem?_eq_getElem (l := t.children) hlt
      have hw' : (glueCornersAux t.children[j] (shift Q j)).IsVertex w := by
        simpa only [PlaneTree.IsVertex, PlaneTree.fringe?_cons, child_seed Q hh,
          Option.bind_some] using hw
      rcases ih (shift Q j) hw' with ⟨u, hu, he⟩ | ⟨u, l, r, i, v, hu, hl, hv, he⟩
      · refine Or.inl ⟨j :: u, ?_, ?_⟩
        · simpa only [PlaneTree.IsVertex, PlaneTree.fringe?_cons, hh, Option.bind_some] using hu
        · simp only [address, he]
      · refine Or.inr ⟨j :: u, l, r, i, v, ?_, hl, hv, ?_⟩
        · simpa only [PlaneTree.fringe?_cons, hh, Option.bind_some] using hu
        · change _ :: plantedAddress (shift Q j) u l (i :: v) = _
          rw [he]

private theorem eligible_or_leaf (S : PlaneTree) (P : LpamCorner S → PlaneTree)
    (u : List ℕ) (j : ℕ) :
    (∃ c : LpamCorner S, c.1.1.1 = u ∧ (c.1.2 : ℕ) = j) ∨
      pieces S P u j = PlaneTree.leaf := by
  by_cases h : ∃ c : LpamCorner S, c.1.1.1 = u ∧ (c.1.2 : ℕ) = j
  · exact Or.inl h
  · exact Or.inr (pieces_leaf P h)

/-- The seed vertices and the nonroot vertices of the pieces give the vertex partition. -/
theorem glueCorners_vertex_partition (S : PlaneTree) (P : LpamCorner S → PlaneTree) :
    ∃ e : (S.Vertex ⊕ (Σ c : LpamCorner S, {v : (P c).Vertex // v.1 ≠ []})) ≃
        (glueCorners S P).Vertex,
      (∀ u : S.Vertex, (e (.inl u)).1 = seedAddress S P u.1) ∧
      ∀ (c : LpamCorner S) (v : (P c).Vertex) (hv : v.1 ≠ []) (i : ℕ) (w : List ℕ),
        v.1 = i :: w →
        (e (.inr ⟨c, ⟨v, hv⟩⟩)).1 = seedAddress S P c.1.1.1 ++
          (slotStart S P c.1.1.1 c.1.2 + i) :: w := by
  let D := S.Vertex ⊕ (Σ c : LpamCorner S, {v : (P c).Vertex // v.1 ≠ []})
  let Q := pieces S P
  let chart : D → Chart
    | .inl u => .inl u.1
    | .inr ⟨c, v⟩ => .inr (c.1.1.1, c.1.2, v.1.1)
  have hc : Function.Injective chart := by
    intro x y he
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he))
      | inr y => cases he
    | inr x =>
      cases y with
      | inl y => cases he
      | inr y =>
        obtain ⟨c, v⟩ := x
        obtain ⟨d, w⟩ := y
        have h := Sum.inr.inj he
        have e : c = d := lpamCorner_ext (congrArg Prod.fst h)
          (congrArg (fun p : List ℕ × ℕ × List ℕ => p.2.1) h)
        subst d
        have ev : v = w := Subtype.ext (Subtype.ext (congrArg
          (fun p : List ℕ × ℕ × List ℕ => p.2.2) h))
        subst w
        rfl
  let f : D → (glueCorners S P).Vertex := fun x => match x with
    | .inl u => ⟨address Q u.1, by
      obtain ⟨r, hr⟩ := u.2
      rw [glue_eq_aux]
      exact ⟨_, fringe_seed Q hr⟩⟩
    | .inr ⟨c, v⟩ => ⟨plantedAddress Q c.1.1.1 c.1.2 v.1.1, by
      obtain ⟨r, hr⟩ := c.1.1.2
      rw [glue_eq_aux]
      have hp : (Q c.1.1.1 c.1.2).IsVertex v.1.1 := by
        simpa only [Q, pieces_corner] using v.1.2
      obtain ⟨s, hs⟩ := hp
      exact ⟨s, (fringe_planted Q hr (corner_slot_le c.1 hr) v.2 ⟨s, hs⟩).trans hs⟩⟩
  have hdecode (x : D) : decode Q (f x).1 = chart x := by
    cases x with
    | inl u => exact decode_seed Q u.1
    | inr x =>
      obtain ⟨c, v, hv⟩ := x
      obtain ⟨w, hw⟩ := v
      cases w with
      | nil => exact (hv rfl).elim
      | cons i w =>
        apply decode_planted
        simpa only [Q, pieces_corner] using first_lt_degree hw
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => hc ((hdecode x).symm.trans ((congrArg
      (fun z : (glueCorners S P).Vertex => decode Q z.1) h).trans (hdecode y))), ?_⟩
    intro w
    have hw : (glueCornersAux S Q).IsVertex w.1 := by
      rw [← glue_eq_aux]
      exact w.2
    rcases cover_vertices Q hw with ⟨u, hu, he⟩ | ⟨u, j, r, i, v, hu, hj, hv, he⟩
    · exact ⟨.inl ⟨u, hu⟩, Subtype.ext he⟩
    · rcases eligible_or_leaf S P u j with ⟨c, hc, hcs⟩ | hl
      · have hp : (c.1.1.1, (c.1.2 : ℕ)) = (u, j) := Prod.ext hc hcs
        have hp' := congrArg (fun p : List ℕ × ℕ => pieces S P p.1 p.2) hp
        change pieces S P c.1.1.1 c.1.2 = pieces S P u j at hp'
        have hv' : (P c).IsVertex (i :: v) := by
          rw [pieces_corner] at hp'
          rwa [hp']
        refine ⟨.inr ⟨c, ⟨⟨i :: v, hv'⟩, List.cons_ne_nil _ _⟩⟩, Subtype.ext ?_⟩
        change plantedAddress Q c.1.1.1 c.1.2 (i :: v) = _
        exact (congrArg (fun p : List ℕ × ℕ => plantedAddress Q p.1 p.2 (i :: v)) hp).trans he
      · have hb := first_lt_degree hv
        change i < (pieces S P u j).rootDegree at hb
        simp [hl, PlaneTree.rootDegree] at hb
  refine ⟨Equiv.ofBijective f hf, fun _ => rfl, ?_⟩
  intro c v hv i w he
  change plantedAddress Q c.1.1.1 c.1.2 v.1 = _
  rw [he]
  rfl

private theorem card_nonroot (t : PlaneTree) :
    Fintype.card {v : t.Vertex // v.1 ≠ []} = t.size - 1 := by
  let root : t.Vertex := ⟨[], PlaneTree.isVertex_nil t⟩
  have he (v : t.Vertex) : v.1 = [] ↔ v = root :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hcard := Fintype.card_congr (Equiv.subtypeEquivRight (fun v => not_congr (he v)))
  rw [hcard, Fintype.card_subtype_compl, Fintype.card_subtype_eq, FiniteTree.card_vertex]

set_option linter.unusedVariables false in
/-- The glued tree has the vertices of the seed and the nonroot vertices of the pieces. The
hypothesis `2 ≤ S.size` is not used. -/
theorem size_glueCorners (S : PlaneTree) (hS : 2 ≤ S.size) (P : LpamCorner S → PlaneTree) :
    (glueCorners S P).size = S.size + ∑ c, ((P c).size - 1) := by
  obtain ⟨e, _, _⟩ := glueCorners_vertex_partition S P
  have h := (Fintype.card_congr e).symm
  simpa only [Fintype.card_sum, Fintype.card_sigma, FiniteTree.card_vertex, card_nonroot] using h

private theorem glue_aux_leaf (t : PlaneTree) :
    glueCornersAux t (fun _ _ => PlaneTree.leaf) = t := by
  induction t using WType.rec with
  | mk n f ih =>
    rw [glueCornersAux]
    apply PlaneTree.ext
    change (PlaneTree.node _).children = List.ofFn f
    simp only [PlaneTree.children_node, PlaneTree.children_leaf, List.nil_append, List.append_nil, ih]
    exact (List.map_eq_flatMap (f := (f : Fin n → PlaneTree))).symm.trans List.ofFn_eq_map.symm

/-- Substituting only leaves recovers the seed. -/
theorem glueCorners_leaf (S : PlaneTree) : glueCorners S (fun _ => PlaneTree.leaf) = S := by
  rw [glue_eq_aux, show pieces S (fun _ => PlaneTree.leaf) = fun _ _ => PlaneTree.leaf by
    funext u j
    unfold pieces
    split <;> rfl]
  exact glue_aux_leaf S

private def rawIndex (Q : Family) (u : List ℕ) (j : ℕ) (v : List ℕ) (a : ℕ) : ℕ :=
  match v with
  | [] => auxStart Q u j + a
  | _ :: _ => a

private theorem rawCorner_valid {S : PlaneTree} (P : LpamCorner S → PlaneTree)
    (c : LpamCorner S) (v : List ℕ) (a : ℕ) (hv : (P c).IsVertex v)
    (ha : a ≤ childCount (P c) v) :
    let Q := pieces S P
    let u := c.1.1.1
    let j : ℕ := c.1.2
    let w := plantedAddress Q u j v
    let b := rawIndex Q u j v a
    (glueCorners S P).IsVertex w ∧ b ≤ childCount (glueCorners S P) w ∧
      (w ≠ [] ∨ b < childCount (glueCorners S P) w) := by
  dsimp only
  let Q := pieces S P
  let u := c.1.1.1
  let j : ℕ := c.1.2
  obtain ⟨r, hr⟩ := c.1.1.2
  have hj : j ≤ r.rootDegree := corner_slot_le c.1 hr
  have hc : u ≠ [] ∨ j < r.rootDegree := by
    have := (lpam_iff c.1).mpr c.2
    simpa only [u, j, childCount, hr, Option.map_some, Option.getD_some] using this
  cases v with
  | nil =>
    have hp : a ≤ (Q u j).rootDegree := by
      simpa [Q, u, j, pieces_corner, childCount] using ha
    have hfr : (glueCornersAux S Q).fringe? (address Q u) =
        some (glueCornersAux r (atPrefix Q u)) := fringe_seed Q hr
    have hd : childCount (glueCorners S P) (address Q u) =
        start (fun k => (Q u k).children) r.rootDegree + (Q u r.rootDegree).rootDegree := by
      rw [glue_eq_aux]
      change childCount (glueCornersAux S Q) (address Q u) = _
      simp only [childCount, hfr, Option.map_some, Option.getD_some, degree_aux,
        auxStart, atPrefix, List.append_nil]
    have hbefore (hlt : j < r.rootDegree) :
        auxStart Q u j + a < childCount (glueCorners S P) (address Q u) := by
      rw [hd]
      exact (offset_before (fun k => (Q u k).children) hlt hp).trans_le (Nat.le_add_right _ _)
    refine ⟨⟨_, (glue_eq_aux S P).symm ▸ hfr⟩, ?_, ?_⟩
    · change auxStart Q u j + a ≤ childCount (glueCorners S P) (address Q u)
      rcases Nat.lt_or_eq_of_le hj with hj' | hj'
      · exact (hbefore hj').le
      · rw [hd, hj'] at ⊢
        rw [hj'] at hp
        exact Nat.add_le_add_left hp _
    · change address Q u ≠ [] ∨
        auxStart Q u j + a < childCount (glueCorners S P) (address Q u)
      refine hc.imp ?_ hbefore
      have hne (w : List ℕ) : w ≠ [] → address Q w ≠ [] := by
        cases w with
        | nil => simp
        | cons i w => simp [address]
      exact hne u
  | cons i v =>
    have hp : (Q u j).IsVertex (i :: v) := by
      simpa only [Q, u, j, pieces_corner] using hv
    have hfr := fringe_planted Q hr hj (List.cons_ne_nil _ _) hp
    have he : (glueCorners S P).fringe? (plantedAddress Q u j (i :: v)) =
        (P c).fringe? (i :: v) := by
      rw [glue_eq_aux, hfr]
      simp only [Q, j, pieces_corner]
    refine ⟨?_, ?_, Or.inl (by simp [plantedAddress])⟩
    · obtain ⟨s, hs⟩ := hv
      exact ⟨s, he.trans hs⟩
    · change a ≤ childCount (glueCorners S P) (plantedAddress Q u j (i :: v))
      unfold childCount
      rw [he]
      exact ha

private noncomputable def cornerMap {S : PlaneTree} (P : LpamCorner S → PlaneTree)
    (x : Σ c : LpamCorner S, PlaneCorner (P c)) : LpamCorner (glueCorners S P) :=
  let Q := pieces S P
  let w := plantedAddress Q x.1.1.1.1 x.1.1.2 x.2.1.1
  let a := rawIndex Q x.1.1.1.1 x.1.1.2 x.2.1.1 x.2.2
  let h := rawCorner_valid P x.1 x.2.1.1 x.2.2 x.2.1.2 (Nat.le_of_lt_succ x.2.2.isLt)
  let q : PlaneCorner (glueCorners S P) := ⟨⟨w, h.1⟩, ⟨a, Nat.lt_succ_of_le h.2.1⟩⟩
  ⟨q, (lpam_iff q).mp h.2.2⟩

private theorem cornerMap_inj {S : PlaneTree} (P : LpamCorner S → PlaneTree) :
    Function.Injective (cornerMap P) := by
  rintro ⟨c, q⟩ ⟨d, r⟩ h
  let Q := pieces S P
  have hw : plantedAddress Q c.1.1.1 c.1.2 q.1.1 =
      plantedAddress Q d.1.1.1 d.1.2 r.1.1 :=
    congrArg (fun x : LpamCorner (glueCorners S P) => x.1.1.1) h
  have ha : rawIndex Q c.1.1.1 c.1.2 q.1.1 q.2 =
      rawIndex Q d.1.1.1 d.1.2 r.1.1 r.2 :=
    congrArg (fun x : LpamCorner (glueCorners S P) => (x.1.2 : ℕ)) h
  have e := congrArg (decode Q) hw
  have qlt (i : ℕ) (v : List ℕ) (hv : q.1.1 = i :: v) :
      i < (Q c.1.1.1 c.1.2).rootDegree := by
    have hq := q.1.2
    rw [hv] at hq
    simpa only [Q, pieces_corner] using first_lt_degree hq
  have rlt (i : ℕ) (v : List ℕ) (hv : r.1.1 = i :: v) :
      i < (Q d.1.1.1 d.1.2).rootDegree := by
    have hr := r.1.2
    rw [hv] at hr
    simpa only [Q, pieces_corner] using first_lt_degree hr
  cases hq : q.1.1 with
  | nil =>
    cases hr : r.1.1 with
    | nil =>
      simp only [hq, hr, plantedAddress, decode_seed, Sum.inl.injEq] at e
      have hqle : (q.2 : ℕ) ≤ (Q c.1.1.1 c.1.2).children.length := by
        have h := q.2.isLt
        simp [childCount, hq] at h
        simpa only [Q, pieces_corner, PlaneTree.rootDegree] using h
      have hrle : (r.2 : ℕ) ≤ (Q d.1.1.1 d.1.2).children.length := by
        have h := r.2.isLt
        simp [childCount, hr] at h
        simpa only [Q, pieces_corner, PlaneTree.rootDegree] using h
      let B : Blocks := fun j => (Q c.1.1.1 j).children
      have heB : (fun j => (Q d.1.1.1 j).children) = B := congrArg
        (fun u : List ℕ => fun j => (Q u j).children) e.symm
      simp only [hq, hr, rawIndex, auxStart, heB] at ha
      have hrle' : (r.2 : ℕ) ≤ (B d.1.2).length := by
        rw [← heB]
        exact hrle
      have hqle' : (q.2 : ℕ) ≤ (B c.1.2).length := hqle
      have ⟨hs, hi⟩ := start_interval hqle' hrle' ha
      have hc := lpamCorner_ext e hs
      subst d
      have hqr := planeCorner_ext (hq.trans hr.symm) hi
      subst r
      rfl
    | cons i v =>
      rw [hq, hr] at e
      change decode Q (address Q c.1.1.1) = _ at e
      rw [decode_seed, decode_planted Q _ _ _ _ (rlt i v hr)] at e
      cases e
  | cons i v =>
    have edq : decode Q (plantedAddress Q c.1.1.1 c.1.2 q.1.1) =
        .inr (c.1.1.1, (c.1.2 : ℕ), i :: v) := by
      rw [hq]
      exact decode_planted Q _ _ _ _ (qlt i v hq)
    cases hr : r.1.1 with
    | nil =>
      rw [edq, hr] at e
      change _ = decode Q (address Q d.1.1.1) at e
      rw [decode_seed] at e
      cases e
    | cons k w =>
      have edr : decode Q (plantedAddress Q d.1.1.1 d.1.2 r.1.1) =
          .inr (d.1.1.1, (d.1.2 : ℕ), k :: w) := by
        rw [hr]
        exact decode_planted Q _ _ _ _ (rlt k w hr)
      rw [edq, edr] at e
      have ep := Sum.inr.inj e
      have hc : c = d := lpamCorner_ext (congrArg Prod.fst ep)
        (congrArg (fun p : List ℕ × ℕ × List ℕ => p.2.1) ep)
      subst d
      simp only [hq, hr, rawIndex] at ha
      have hqr := planeCorner_ext (hq.trans ((congrArg
        (fun p : List ℕ × ℕ × List ℕ => p.2.2) ep).trans hr.symm)) ha
      subst r
      rfl

private theorem cornerMap_bij {S : PlaneTree} (hS : 2 ≤ S.size)
    (P : LpamCorner S → PlaneTree) : Function.Bijective (cornerMap P) := by
  refine ⟨cornerMap_inj P, ?_⟩
  by_contra hns
  have h := Fintype.card_lt_of_injective_not_surjective _ (cornerMap_inj P) hns
  have hf (c : LpamCorner S) : Fintype.card (PlaneCorner (P c)) =
      2 * ((P c).size - 1) + 1 := by
    rw [card_planeCorner]
    have := (P c).size_pos
    omega
  rw [Fintype.card_sigma, card_lpamCorner, size_glueCorners S hS] at h
  simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_id, mul_one, card_lpamCorner] at h
  omega

private theorem insert_prefix (L R : List PlaneTree) (a : ℕ) :
    (L ++ R).insertIdx (L.length + a) PlaneTree.leaf =
      L ++ R.insertIdx a PlaneTree.leaf := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.length_cons, show L.length + 1 + a = (L.length + a) + 1 by omega]
    simp [ih]

private theorem insert_suffix (B R : List PlaneTree) (a : ℕ) (ha : a ≤ B.length) :
    (B ++ R).insertIdx a PlaneTree.leaf = B.insertIdx a PlaneTree.leaf ++ R := by
  induction B generalizing a with
  | nil =>
    have : a = 0 := by simpa using ha
    subst a
    simp
  | cons t B ih =>
    cases a with
    | zero => rfl
    | succ a => simp [ih a (by simpa using ha)]

private theorem modify_prefix (L R : List PlaneTree) (a : ℕ) (f : PlaneTree → PlaneTree) :
    (L ++ R).modify (L.length + a) f = L ++ R.modify a f := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.length_cons, show L.length + 1 + a = (L.length + a) + 1 by omega]
    simp [ih]

private theorem modify_suffix (B R : List PlaneTree) (a : ℕ) (f : PlaneTree → PlaneTree)
    (ha : a < B.length) :
    (B ++ R).modify a f = B.modify a f ++ R := by
  induction B generalizing a with
  | nil => simp at ha
  | cons t B ih =>
    cases a with
    | zero => rfl
    | succ a => simp [ih a (by simpa using ha)]

private theorem weave_context (B : Blocks) (ts : List PlaneTree) (j : ℕ)
    (hj : j ≤ ts.length) :
    ∃ L R : List PlaneTree, L.length = start B j ∧
      ∀ b, weave (Function.update B j b) ts = L ++ b ++ R := by
  induction j generalizing B ts with
  | zero =>
    cases ts with
    | nil => exact ⟨[], [], rfl, fun b => by simp [weave]⟩
    | cons t ts =>
      refine ⟨[], t :: weave (fun k => B (k + 1)) ts, rfl, ?_⟩
      intro b
      simp [weave]
  | succ j ih =>
    cases ts with
    | nil => simp at hj
    | cons t ts =>
      obtain ⟨L, R, hL, h⟩ := ih (fun k => B (k + 1)) ts (by simpa using hj)
      refine ⟨B 0 ++ t :: L, R, by simp only [List.length_append, List.length_cons, hL, start]; omega, ?_⟩
      intro b
      have hb : (fun k : ℕ => Function.update B (j + 1) b (k + 1)) =
          Function.update (fun k => B (k + 1)) j b := by
        funext k
        simp [Function.update_apply]
      simp only [weave, Function.update_of_ne ((show 0 ≠ j + 1 from by omega)), hb, h,
        List.append_assoc, List.cons_append]

private theorem weave_modify_seed (B : Blocks) (ts : List PlaneTree) (j : ℕ)
    (f : PlaneTree → PlaneTree) (hj : j < ts.length) :
    (weave B ts).modify (start B j + (B j).length) f = weave B (ts.modify j f) := by
  induction j generalizing B ts with
  | zero =>
    cases ts with
    | nil => simp at hj
    | cons t ts =>
      simp only [weave, start, Nat.zero_add, List.modify_zero_cons]
      rw [← Nat.add_zero (B 0).length, modify_prefix]
      rfl
  | succ j ih =>
    cases ts with
    | nil => simp at hj
    | cons t ts =>
      simp only [weave, start, List.modify_succ_cons]
      rw [show (B 0).length + 1 + start (fun k => B (k + 1)) j + (B (j + 1)).length =
        (B 0).length + (start (fun k => B (k + 1)) j + (B (j + 1)).length + 1) by omega]
      rw [modify_prefix, List.modify_succ_cons, ih _ _ (by simpa using hj)]

private def sprout (t : PlaneTree) : List ℕ → ℕ → PlaneTree
  | [], a => PlaneTree.node (t.children.insertIdx a PlaneTree.leaf)
  | i :: v, a => PlaneTree.node (t.children.modify i (fun r => sprout r v a))

private theorem modify_at {l : List PlaneTree} {i : ℕ} {s : PlaneTree}
    (hi : l[i]? = some s) {f g : PlaneTree → PlaneTree} (he : f s = g s) :
    l.modify i f = l.modify i g := by
  apply List.ext_getElem?
  intro k
  by_cases hk : i = k
  · subst k
    simp [hi, he]
  · simp [List.getElem?_modify_ne _ _ hk]

private theorem sprout_eq_graft {t r : PlaneTree} {v : List ℕ}
    (h : t.fringe? v = some r) (a : ℕ) :
    sprout t v a = t.graft v (PlaneTree.node (r.children.insertIdx a PlaneTree.leaf)) := by
  induction v generalizing t with
  | nil =>
    simp only [PlaneTree.fringe?_nil, Option.some.injEq] at h
    subst r
    rfl
  | cons i v ih =>
    simp only [PlaneTree.fringe?_cons] at h
    cases hi : t.children[i]? with
    | none => simp [hi] at h
    | some s =>
      simp only [hi, Option.bind_some] at h
      simp only [sprout, PlaneTree.graft_cons, PlaneTree.node_inj]
      exact modify_at hi (ih h)

private theorem planeGraft_eq_sprout (t : PlaneTree) (q : PlaneCorner t) :
    planeGraft t q = sprout t q.1.1 q.2 := by
  unfold planeGraft
  exact (sprout_eq_graft (Option.some_get _).symm _).symm

private def alter (Q : Family) (u : List ℕ) (j : ℕ) (r : PlaneTree) : Family :=
  fun v k => if (v, k) = (u, j) then r else Q v k

private theorem shift_alter_same (Q : Family) (i : ℕ) (u : List ℕ) (j : ℕ) (r : PlaneTree) :
    shift (alter Q (i :: u) j r) i = alter (shift Q i) u j r := by
  funext v k
  simp [shift, alter]

private theorem shift_alter_other (Q : Family) (i : ℕ) (u : List ℕ) (j : ℕ) (r : PlaneTree)
    (h : ∀ v, i :: v ≠ u) : shift (alter Q u j r) i = shift Q i := by
  funext v k
  simp [shift, alter, h v]

private theorem aux_graft_root (t : PlaneTree) (Q : Family) {j : ℕ}
    (hj : j ≤ t.rootDegree) (v : List ℕ) (a : ℕ) (hv : (Q [] j).IsVertex v)
    (ha : a ≤ childCount (Q [] j) v) :
    sprout (glueCornersAux t Q) (plantedAddress Q [] j v) (rawIndex Q [] j v a) =
      glueCornersAux t (alter Q [] j (sprout (Q [] j) v a)) := by
  let B : Blocks := fun k => (Q [] k).children
  let ts := seedChildren t Q
  obtain ⟨L, R, hL, h⟩ := weave_context B ts j (by simpa [ts, PlaneTree.rootDegree] using hj)
  have he : (glueCornersAux t Q).children = L ++ B j ++ R := by
    rw [← h (B j), Function.update_eq_self]
    exact glue_children t Q
  have he' : (glueCornersAux t (alter Q [] j (sprout (Q [] j) v a))).children =
      L ++ (sprout (Q [] j) v a).children ++ R := by
    rw [glue_children, ← h]
    congr 1
    · funext k
      by_cases hk : k = j <;> simp [B, alter, hk]
  apply PlaneTree.ext
  rw [he']
  cases v with
  | nil =>
    have ha' : a ≤ (B j).length := by
      simpa [childCount, PlaneTree.rootDegree, B] using ha
    simp only [plantedAddress, address, rawIndex, sprout, PlaneTree.children_node]
    rw [he, List.append_assoc, show auxStart Q [] j = L.length from hL.symm,
      insert_prefix, insert_suffix _ _ _ ha', List.append_assoc]
  | cons i v =>
    have hi : i < (B j).length := first_lt_degree hv
    simp only [plantedAddress, address, List.nil_append, rawIndex, sprout, PlaneTree.children_node]
    rw [he, List.append_assoc, show auxStart Q [] j = L.length from hL.symm,
      modify_prefix, modify_suffix _ _ _ _ hi, List.append_assoc]

private theorem aux_graft {t r : PlaneTree} (Q : Family) {u : List ℕ}
    (hu : t.fringe? u = some r) {j : ℕ} (hj : j ≤ r.rootDegree)
    (v : List ℕ) (a : ℕ) (hv : (Q u j).IsVertex v) (ha : a ≤ childCount (Q u j) v) :
    sprout (glueCornersAux t Q) (plantedAddress Q u j v) (rawIndex Q u j v a) =
      glueCornersAux t (alter Q u j (sprout (Q u j) v a)) := by
  induction u generalizing t Q with
  | nil =>
    simp only [PlaneTree.fringe?_nil, Option.some.injEq] at hu
    subst r
    exact aux_graft_root t Q hj v a hv ha
  | cons i u ih =>
    simp only [PlaneTree.fringe?_cons] at hu
    cases hs : t.children[i]? with
    | none => simp [hs] at hu
    | some s =>
      simp only [hs, Option.bind_some] at hu
      let g := fun t => sprout t (plantedAddress (shift Q i) u j v) (rawIndex Q (i :: u) j v a)
      let Q' := alter Q (i :: u) j (sprout (Q (i :: u) j) v a)
      let B : Blocks := fun k => (Q [] k).children
      have haddr : plantedAddress Q (i :: u) j v =
          (auxStart Q [] i + (Q [] i).rootDegree) :: plantedAddress (shift Q i) u j v := by
        cases v <;> rfl
      obtain ⟨hi, hsi⟩ := List.getElem?_eq_some_iff.mp hs
      apply PlaneTree.ext
      rw [haddr]
      change (PlaneTree.node ((glueCornersAux t Q).children.modify
        (auxStart Q [] i + (Q [] i).rootDegree) g)).children = (glueCornersAux t Q').children
      rw [PlaneTree.children_node, glue_children t Q]
      change (weave B (seedChildren t Q)).modify (start B i + (B i).length) g =
        (glueCornersAux t Q').children
      rw [weave_modify_seed B _ _ g (by simpa [seedChildren] using hi), glue_children t Q']
      have hB : (fun k => (Q' [] k).children) = B := by
        funext k
        simp [Q', B, alter]
      rw [hB]
      congr 1
      change (seedChildren t Q).modify i g = seedChildren t Q'
      apply List.ext_getElem
      · simp [seedChildren]
      · intro k hkl hkr
        have hk : k < t.children.length := by simpa [seedChildren] using hkr
        rw [List.getElem_modify]
        change (if i = k then g ((seedChildren t Q)[k]'(by simp [seedChildren, hk]))
          else (seedChildren t Q)[k]'(by simp [seedChildren, hk])) =
            (seedChildren t Q')[k]'(by simp [seedChildren, hk])
        simp only [seedChildren, List.getElem_ofFn]
        change (if i = k then g (glueCornersAux t.children[k] (shift Q k))
          else glueCornersAux t.children[k] (shift Q k)) =
            glueCornersAux t.children[k] (shift Q' k)
        by_cases hki : i = k
        · subst k
          rw [ite_eq_left rfl, show shift Q' i = _ from shift_alter_same Q i u j _]
          rw [hsi]
          exact ih (shift Q i) hu hv ha
        · rw [ite_eq_right hki, show shift Q' k = shift Q k from
            shift_alter_other Q k _ _ _ (by simpa using Ne.symm hki)]

private theorem pieces_update {S : PlaneTree} (P : LpamCorner S → PlaneTree)
    (c : LpamCorner S) (r : PlaneTree) :
    pieces S (Function.update P c r) = alter (pieces S P) c.1.1.1 c.1.2 r := by
  funext u j
  unfold pieces alter
  split
  · rename_i h
    have he : (u, j) = (c.1.1.1, (c.1.2 : ℕ)) ↔ h.choose = c := by
      have hp : (h.choose.1.1.1, (h.choose.1.2 : ℕ)) = (u, j) :=
        Prod.ext h.choose_spec.1 h.choose_spec.2
      constructor
      · intro e
        have hpc := hp.trans e
        exact lpamCorner_ext (congrArg Prod.fst hpc) (congrArg Prod.snd hpc)
      · intro e
        exact hp.symm.trans (congrArg (fun x : LpamCorner S => (x.1.1.1, (x.1.2 : ℕ))) e)
    simp only [dite_eq_left h, Function.update_apply, he]
  · rename_i h
    have hn : (u, j) ≠ (c.1.1.1, (c.1.2 : ℕ)) := fun e =>
      h ⟨c, congrArg Prod.fst e.symm, congrArg Prod.snd e.symm⟩
    simp [h, hn]

private theorem cornerMap_graft {S : PlaneTree} (P : LpamCorner S → PlaneTree)
    (c : LpamCorner S) (q : PlaneCorner (P c)) :
    planeGraft (glueCorners S P) (cornerMap P ⟨c, q⟩).1 =
      glueCorners S (Function.update P c (planeGraft (P c) q)) := by
  obtain ⟨r, hr⟩ := c.1.1.2
  rw [planeGraft_eq_sprout]
  change sprout (glueCorners S P) (plantedAddress (pieces S P) c.1.1.1 c.1.2 q.1.1)
    (rawIndex (pieces S P) c.1.1.1 c.1.2 q.1.1 q.2) = _
  rw [glue_eq_aux, glue_eq_aux, pieces_update, planeGraft_eq_sprout]
  have hv : (pieces S P c.1.1.1 c.1.2).IsVertex q.1.1 := by
    simpa only [pieces_corner] using q.1.2
  have ha : (q.2 : ℕ) ≤ childCount (pieces S P c.1.1.1 c.1.2) q.1.1 := by
    simpa only [pieces_corner] using Nat.le_of_lt_succ q.2.isLt
  simpa only [pieces_corner] using
    aux_graft (pieces S P) hr (corner_slot_le c.1 hr) q.1.1 q.2 hv ha

/-- Corners of the glued tree are the corners of the pieces, and grafts commute with the gluing. -/
theorem exists_cornerEquiv (S : PlaneTree) (hS : 2 ≤ S.size) (P : LpamCorner S → PlaneTree) :
    ∃ Φ : (Σ c : LpamCorner S, PlaneCorner (P c)) ≃ LpamCorner (glueCorners S P),
      (∀ c (q : PlaneCorner (P c)), q.1.1 = [] →
        (Φ ⟨c, q⟩).1.1.1 = seedAddress S P c.1.1.1 ∧
        ((Φ ⟨c, q⟩).1.2 : ℕ) = slotStart S P c.1.1.1 c.1.2 + q.2) ∧
      (∀ c (q : PlaneCorner (P c)) (i : ℕ) (v : List ℕ), q.1.1 = i :: v →
        (Φ ⟨c, q⟩).1.1.1 = seedAddress S P c.1.1.1 ++ (slotStart S P c.1.1.1 c.1.2 + i) :: v ∧
        ((Φ ⟨c, q⟩).1.2 : ℕ) = q.2) ∧
      ∀ c (q : PlaneCorner (P c)), planeGraft (glueCorners S P) (Φ ⟨c, q⟩).1 =
        glueCorners S (Function.update P c (planeGraft (P c) q)) := by
  refine ⟨Equiv.ofBijective (cornerMap P) (cornerMap_bij hS P), ?_, ?_, cornerMap_graft P⟩
  · intro c q hq
    change plantedAddress (pieces S P) c.1.1.1 c.1.2 q.1.1 = seedAddress S P c.1.1.1 ∧
      rawIndex (pieces S P) c.1.1.1 c.1.2 q.1.1 q.2 = slotStart S P c.1.1.1 c.1.2 + q.2
    have ha (v : List ℕ) (a : ℕ) (h : v = []) :
        rawIndex (pieces S P) c.1.1.1 c.1.2 v a = slotStart S P c.1.1.1 c.1.2 + a := by
      subst v
      unfold slotStart
      rfl
    exact ⟨by rw [hq]; unfold seedAddress; rfl, ha q.1.1 q.2 hq⟩
  · intro c q i v hq
    change plantedAddress (pieces S P) c.1.1.1 c.1.2 q.1.1 =
      seedAddress S P c.1.1.1 ++ (slotStart S P c.1.1.1 c.1.2 + i) :: v ∧
      rawIndex (pieces S P) c.1.1.1 c.1.2 q.1.1 q.2 = (q.2 : ℕ)
    have ha (w : List ℕ) (a : ℕ) (h : w = i :: v) :
        rawIndex (pieces S P) c.1.1.1 c.1.2 w a = a := by subst w; rfl
    exact ⟨by rw [hq]; unfold seedAddress slotStart; rfl, ha q.1.1 q.2 hq⟩

end PreferentialAttachmentSeed
