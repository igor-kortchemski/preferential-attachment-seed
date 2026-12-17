/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.LooptreeDefs
public import PreferentialAttachmentSeed.Proofs.Remy.Defs
public import BGW.RandomGrowth.RemyLoopGlu

/-!
# Looptrees cut at the root: definitions

The looptree of a planted plane tree is cut at its root, which is replaced by a left end and a right
end. It is also obtained from Rémy's tree by the identifications of the gluing, except the first one:
the two ends are then the labels `0` and `1`.
-/

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees
open scoped BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

namespace PreferentialAttachmentSeed

/-- The vertices of the cut looptree of a planted plane tree: the left end `false`, the right end
`true`, and the vertices of the tree other than the root. -/
abbrev CutPoint (t : PlaneTree) : Type := Bool ⊕ {v : t.Vertex // v.1 ≠ []}

/-- The vertex of the cut looptree just before a corner. -/
def cutBefore (t : PlaneTree) (c : PlaneCorner t) : CutPoint t :=
  if h : cycleVertex c.1.1 c.2 = [] then .inl false
  else .inr ⟨⟨cycleVertex c.1.1 c.2, isVertex_cycleVertex c.1 c.2⟩, h⟩

/-- The vertex of the cut looptree just after a corner. -/
def cutAfter (t : PlaneTree) (c : PlaneCorner t) : CutPoint t :=
  if h : cycleVertex c.1.1 ((c.2 + 1) % (childCount t c.1.1 + 1)) = [] then .inl true
  else .inr ⟨⟨cycleVertex c.1.1 ((c.2 + 1) % (childCount t c.1.1 + 1)),
    isVertex_cycleVertex c.1 ⟨_, Nat.mod_lt _ (Nat.succ_pos _)⟩⟩, h⟩

/-- The identifications of the gluing of a labelled tree, except the first one: the label `i + 1` and
its projection to the subtree spanned by the previous labels, for `i ≥ 1`. -/
def cutRel {n : ℕ} (T : Marchal.LTree n) (x y : Fin T.m) : Prop :=
  ∃ i : Fin n, 1 ≤ (i : ℕ) ∧ x = T.labels i.succ ∧ y = remyProjection T i

/-- The labelled tree `T`, with the identifications `cutRel`, is the cut looptree of the planted plane
tree `t`: the edges are those given by the corners of `t`, and the labels `0` and `1` are the left
end and the right end. -/
def IsCut (t : PlaneTree) {n : ℕ} (T : Marchal.LTree (n + 1)) : Prop :=
  ∃ (g : Fin T.m → CutPoint t) (ψ : T.G.edgeSet ≃ PlaneCorner t), Function.Surjective g ∧
    (∀ x y, g x = g y ↔ Relation.EqvGen (cutRel T) x y) ∧
    g (T.labels 0) = .inl false ∧ g (T.labels 1) = .inl true ∧
    ∀ e : T.G.edgeSet, Sym2.map g e.1 = s(cutBefore t (ψ e), cutAfter t (ψ e))

/-- The vertex `a` of the tree of the corner `c` is the end on the edge `e` of that corner. -/
def IsSeedEnd (S : PlaneTree) {n : LpamCorner S → ℕ} (T : ∀ c, Marchal.LTree (n c + 1)) (e : List ℕ)
    (a : Σ c, Fin (T c).m) : Prop :=
  (a.2 = (T a.1).labels 0 ∧ leftEdge S a.1 = e) ∨ (a.2 = (T a.1).labels 1 ∧ rightEdge S a.1 = e)

/-- The identifications in a family of labelled trees, one for each corner of `S`: those of each
tree, and those of the ends of corners on a common edge of `S`. -/
def seedRel (S : PlaneTree) {n : LpamCorner S → ℕ} (T : ∀ c, Marchal.LTree (n c + 1))
    (a b : Σ c, Fin (T c).m) : Prop :=
  (∃ c x y, (cutRel (T c) x y ∨ cutRel (T c) y x) ∧ a = ⟨c, x⟩ ∧ b = ⟨c, y⟩) ∨
    ∃ e, IsSeedEnd S T e a ∧ IsSeedEnd S T e b

end PreferentialAttachmentSeed
