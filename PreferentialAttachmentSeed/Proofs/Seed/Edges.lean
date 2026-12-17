/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.LooptreeDefs

/-!
# Edges and corners of a plane tree

The corners of a plane tree and the edges on their left and right, and the fact that the corners of
a plane tree with at least one edge link all its edges.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

namespace PreferentialAttachmentSeed

private def edgeRel (S : PlaneTree) (e e' : List ℕ) : Prop :=
  ∃ c : LpamCorner S, e = leftEdge S c ∧ e' = rightEdge S c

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

private def nonrootCorner (S : PlaneTree) (u : S.Vertex) (hu : u.1 ≠ [])
    (j : Fin (childCount S u.1 + 1)) : LpamCorner S :=
  ⟨⟨u, j⟩, by
    intro h
    apply hu
    have hh := congrArg (fun c : PlaneCorner S => c.1.1) h
    simpa using hh⟩

private def rootCorner (S : PlaneTree) (j : Fin (childCount S [])) : LpamCorner S :=
  ⟨⟨⟨[], PlaneTree.isVertex_nil S⟩, ⟨j.1, by change j.1 < childCount S [] + 1; omega⟩⟩, by
    intro h
    have hh := congrArg (fun c : PlaneCorner S => (c.2 : ℕ)) h
    change (j : ℕ) = childCount S [] at hh
    omega⟩

private def firstRootCorner (S : PlaneTree) (hd : 0 < childCount S []) : LpamCorner S :=
  rootCorner S ⟨0, hd⟩

@[simp] private theorem leftEdge_nonrootCorner (S : PlaneTree) (u : S.Vertex)
    (hu : u.1 ≠ []) (j : Fin (childCount S u.1 + 1)) :
    leftEdge S (nonrootCorner S u hu j) =
      if (j : ℕ) = 0 then u.1 else u.1 ++ [(j : ℕ) - 1] := by
  simp [leftEdge, nonrootCorner, hu]

@[simp] private theorem rightEdge_nonrootCorner (S : PlaneTree) (u : S.Vertex)
    (hu : u.1 ≠ []) (j : Fin (childCount S u.1 + 1)) :
    rightEdge S (nonrootCorner S u hu j) =
      if (j : ℕ) = childCount S u.1 then u.1 else u.1 ++ [(j : ℕ)] := by
  simp only [rightEdge, nonrootCorner]
  rfl

@[simp] private theorem leftEdge_rootCorner (S : PlaneTree)
    (j : Fin (childCount S [])) :
    leftEdge S (rootCorner S j) =
      if (j : ℕ) = 0 then [childCount S [] - 1] else [(j : ℕ) - 1] := by
  simp [leftEdge, rootCorner]

@[simp] private theorem rightEdge_rootCorner (S : PlaneTree)
    (j : Fin (childCount S [])) :
    rightEdge S (rootCorner S j) = [(j : ℕ)] := by
  simp [rightEdge, rootCorner, ne_of_lt j.isLt]

private theorem nonroot_leftEdge_eqv (S : PlaneTree) (u : S.Vertex) (hu : u.1 ≠ [])
    (j : Fin (childCount S u.1 + 1)) :
    Relation.EqvGen (edgeRel S) (leftEdge S (nonrootCorner S u hu j)) u.1 := by
  induction j using Fin.induction with
  | zero =>
      simp only [leftEdge_nonrootCorner, Fin.val_zero, ↓reduceIte]
      exact Relation.EqvGen.refl _
  | succ j ih =>
      have heq : leftEdge S (nonrootCorner S u hu j.succ) =
          rightEdge S (nonrootCorner S u hu j.castSucc) := by
        simp [ne_of_lt j.isLt]
      have hstep : Relation.EqvGen (edgeRel S)
          (rightEdge S (nonrootCorner S u hu j.castSucc))
          (leftEdge S (nonrootCorner S u hu j.castSucc)) :=
        Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
          ⟨nonrootCorner S u hu j.castSucc, rfl, rfl⟩)
      rw [heq]
      exact Relation.EqvGen.trans _ _ _ hstep ih


private theorem root_leftEdge_eqv (S : PlaneTree) (hd : 0 < childCount S [])
    (j : Fin (childCount S [])) :
    Relation.EqvGen (edgeRel S) (leftEdge S (rootCorner S j))
      (leftEdge S (firstRootCorner S hd)) := by
  have H : ∀ n (hn : n < childCount S []),
      Relation.EqvGen (edgeRel S) (leftEdge S (rootCorner S ⟨n, hn⟩))
        (leftEdge S (firstRootCorner S hd)) := by
    intro n
    induction n with
    | zero =>
        intro hn
        exact Relation.EqvGen.refl _
    | succ n ih =>
        intro hn
        have hn0 : n < childCount S [] := by omega
        have heq : leftEdge S (rootCorner S ⟨n + 1, hn⟩) =
            rightEdge S (rootCorner S ⟨n, hn0⟩) := by simp
        have hstep : Relation.EqvGen (edgeRel S)
            (rightEdge S (rootCorner S ⟨n, hn0⟩))
            (leftEdge S (rootCorner S ⟨n, hn0⟩)) :=
          Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
            ⟨rootCorner S ⟨n, hn0⟩, rfl, rfl⟩)
        rw [heq]
        exact Relation.EqvGen.trans _ _ _ hstep (ih hn0)
  exact H j.1 j.isLt

private theorem lt_childCount {S : PlaneTree} {u : List ℕ} {i : ℕ}
    (h : S.IsVertex (u ++ [i])) : i < childCount S u := by
  obtain ⟨s, hs, _⟩ := (PlaneTree.isVertex_append_iff S u [i]).mp h
  have hi := (PlaneTree.isVertex_append_singleton_iff hs i).mp h
  simpa [childCount, hs] using hi

private theorem nonroot_eqv_root (S : PlaneTree) (u : List ℕ) (hu : S.IsVertex u)
    (hu0 : u ≠ []) :
    ∃ r : LpamCorner S, r.1.1.1 = [] ∧ Relation.EqvGen (edgeRel S) u (leftEdge S r) := by
  induction u using List.reverseRecOn with
  | nil => exact (hu0 rfl).elim
  | append_singleton v i ih =>
      have hv : S.IsVertex v := hu.prefix
      by_cases hv0 : v = []
      · subst v
        have hi : i < childCount S [] := lt_childCount hu
        by_cases hi1 : i + 1 < childCount S []
        · let j : Fin (childCount S []) := ⟨i + 1, hi1⟩
          refine ⟨rootCorner S j, rfl, ?_⟩
          simpa [j] using (Relation.EqvGen.refl (r := edgeRel S) [i])
        · have hd : 0 < childCount S [] := by omega
          let j : Fin (childCount S []) := ⟨0, hd⟩
          have hid : i = childCount S [] - 1 := by omega
          refine ⟨rootCorner S j, rfl, ?_⟩
          simpa [j, hid] using (Relation.EqvGen.refl (r := edgeRel S) [i])
      · let p : S.Vertex := ⟨v, hv⟩
        have hi : i < childCount S v := lt_childCount hu
        let j : Fin (childCount S v + 1) := ⟨i + 1, by omega⟩
        have hlocal := nonroot_leftEdge_eqv S p hv0 j
        have heq : leftEdge S (nonrootCorner S p hv0 j) = v ++ [i] := by
          rw [leftEdge_nonrootCorner]
          simp [j, p]
        rw [heq] at hlocal
        have hvi : Relation.EqvGen (edgeRel S) (v ++ [i]) v := by
          simpa only [p] using hlocal
        obtain ⟨r, hr, hlink⟩ := ih hv hv0
        exact ⟨r, hr, Relation.EqvGen.trans _ _ _ hvi hlink⟩

private theorem root_childCount_pos (S : PlaneTree) (hS : 2 ≤ S.size) :
    0 < childCount S [] := by
  have hv : S.IsVertex [0] := isVertex_zero_of_size_ne_one (by omega)
  have hi : 0 < childCount S [] := lt_childCount (u := []) (i := 0) (by simpa using hv)
  exact hi

private theorem root_index_lt (S : PlaneTree) (c : LpamCorner S) (hc : c.1.1.1 = []) :
    (c.1.2 : ℕ) < childCount S [] := by
  have hlt := c.1.2.isLt
  have hd : childCount S c.1.1.1 = childCount S [] := congrArg (childCount S) hc
  by_contra hn
  have heq : (c.1.2 : ℕ) = childCount S [] := by omega
  exact c.property (planeCorner_ext hc heq)

private theorem leftEdge_eqv_first (S : PlaneTree) (hd : 0 < childCount S [])
    (c : LpamCorner S) :
    Relation.EqvGen (edgeRel S) (leftEdge S c) (leftEdge S (firstRootCorner S hd)) := by
  by_cases hc : c.1.1.1 = []
  · let j : Fin (childCount S []) := ⟨c.1.2, root_index_lt S c hc⟩
    have hcj : rootCorner S j = c := by
      apply Subtype.ext
      apply planeCorner_ext
      · exact hc.symm
      · rfl
    have hlink := root_leftEdge_eqv S hd j
    rwa [hcj] at hlink
  · have heq : nonrootCorner S c.1.1 hc c.1.2 = c := by
      apply Subtype.ext
      apply planeCorner_ext <;> rfl
    have hlocal : Relation.EqvGen (edgeRel S) (leftEdge S c) c.1.1.1 := by
      rw [← heq]
      exact nonroot_leftEdge_eqv S c.1.1 hc c.1.2
    obtain ⟨r, hr, hparent⟩ := nonroot_eqv_root S c.1.1.1 c.1.1.2 hc
    let j : Fin (childCount S []) := ⟨r.1.2, root_index_lt S r hr⟩
    have hrj : rootCorner S j = r := by
      apply Subtype.ext
      apply planeCorner_ext
      · exact hr.symm
      · rfl
    have hroot := root_leftEdge_eqv S hd j
    rw [hrj] at hroot
    exact Relation.EqvGen.trans _ _ _ hlocal
      (Relation.EqvGen.trans _ _ _ hparent hroot)

/-- The corners of a plane tree with at least one edge link all its edges. -/
theorem eqvGen_leftEdge (S : PlaneTree) (hS : 2 ≤ S.size) (c c' : LpamCorner S) :
    Relation.EqvGen (fun e e' => ∃ c : LpamCorner S, e = leftEdge S c ∧ e' = rightEdge S c)
      (leftEdge S c) (leftEdge S c') := by
  change Relation.EqvGen (edgeRel S) (leftEdge S c) (leftEdge S c')
  exact Relation.EqvGen.trans _ _ _ (leftEdge_eqv_first S (root_childCount_pos S hS) c)
    (Relation.EqvGen.symm _ _ (leftEdge_eqv_first S (root_childCount_pos S hS) c'))

end PreferentialAttachmentSeed
