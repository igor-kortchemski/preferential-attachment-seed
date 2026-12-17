/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Remy.Defs
public import BGW.Tree.VertexGraphTree

/-!
# Labelled trees with an added leaf

Adding a leaf below the root of a full binary plane tree, with preservation of distances between the original leaves.
-/

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.ContinuumTrees.FiniteTree BGW.ContinuumTrees.LeafMeasure BGW.RandomGrowth
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BGW.RandomGrowth

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.remyStateMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSingletonClass
  BGW.RandomGrowth.remyStateFinite

namespace PreferentialAttachmentSeed.Remy

open PlaneTree (fringe? rootDegree)

@[local simp] private theorem stem_adj_some_some (t : PlaneTree) (u v : t.Vertex) :
    (stemGraph t).Adj (some u) (some v) ↔ t.vertexGraph.Adj u v := by
  simp only [stemGraph, SimpleGraph.fromRel_adj, Option.some.injEq, reduceCtorEq, false_and,
    or_false]
  constructor
  · rintro ⟨_, ⟨a, b, rfl, rfl, h⟩ | ⟨a, b, rfl, rfl, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨fun he => h.ne (Option.some.inj he), Or.inl ⟨u, v, rfl, rfl, h⟩⟩

@[local simp] private theorem stem_adj_none_some (t : PlaneTree) (u : t.Vertex) :
    (stemGraph t).Adj none (some u) ↔ u = root t := by
  simp [stemGraph, SimpleGraph.fromRel_adj]

@[local simp] private theorem stem_adj_some_none (t : PlaneTree) (u : t.Vertex) :
    (stemGraph t).Adj (some u) none ↔ u = root t := by
  rw [SimpleGraph.adj_comm, stem_adj_none_some]

private theorem stem_fringe_cons (t : PlaneTree) (i : ℕ) (u : List ℕ) :
    (PlaneTree.node [t]).fringe? (i :: u) = if i = 0 then t.fringe? u else none := by
  cases i <;> simp

private def stemAddress (t : PlaneTree) : Option t.Vertex → (PlaneTree.node [t]).Vertex
  | none => root _
  | some u => ⟨0 :: u.val, by
      simpa only [PlaneTree.IsVertex, stem_fringe_cons, eq_self, ite_true] using u.property⟩

private theorem stemAddress_injective (t : PlaneTree) : Function.Injective (stemAddress t) := by
  intro x y h
  have hv := congrArg Subtype.val h
  cases x <;> cases y
  · rfl
  · simp [stemAddress, root] at hv
  · simp [stemAddress, root] at hv
  · exact congrArg some (Subtype.ext (List.cons.inj hv).2)

private theorem stemAddress_adj_root (t : PlaneTree) (u : t.Vertex) :
    (PlaneTree.node [t]).vertexGraph.Adj (stemAddress t none) (stemAddress t (some u)) ↔
      u = root t := by
  rw [PlaneTree.vertexGraph_adj_iff]
  simp only [ne_eq, (stemAddress_injective t).eq_iff, reduceCtorEq, not_false_eq_true,
    true_and]
  change ((∃ i : ℕ, 0 :: u.val = [] ++ [i]) ∨ ∃ i : ℕ, [] = (0 :: u.val) ++ [i]) ↔
    u = root t
  have hr : u.val = [] ↔ u = root t :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  simpa using hr

private noncomputable def stemAddressIso (t : PlaneTree) :
    stemGraph t ≃g (PlaneTree.node [t]).vertexGraph where
  toEquiv := Equiv.ofBijective (stemAddress t) ⟨stemAddress_injective t, by
    rintro ⟨u, hu⟩
    cases u with
    | nil => exact ⟨none, rfl⟩
    | cons i u =>
      simp only [PlaneTree.IsVertex, stem_fringe_cons] at hu
      split at hu
      · next hi => subst i; exact ⟨some ⟨u, hu⟩, rfl⟩
      · simp at hu⟩
  map_rel_iff' := by
    intro x y
    change (PlaneTree.node [t]).vertexGraph.Adj (stemAddress t x) (stemAddress t y) ↔ _
    cases x with
    | none =>
      cases y with
      | none => simp
      | some v => rw [stem_adj_none_some, stemAddress_adj_root]
    | some u =>
      cases y with
      | none =>
        rw [SimpleGraph.adj_comm (G := (PlaneTree.node [t]).vertexGraph), stem_adj_some_none,
          stemAddress_adj_root]
      | some v =>
        rw [stem_adj_some_some, PlaneTree.vertexGraph_adj_iff, PlaneTree.vertexGraph_adj_iff]
        simp only [ne_eq, (stemAddress_injective t).eq_iff, Option.some.injEq]
        simp [stemAddress]

private theorem stem_isTree (t : PlaneTree) : (stemGraph t).IsTree :=
  (stemAddressIso t).isTree_iff.mpr (PlaneTree.vertexGraph_isTree _)

private theorem dist_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) (hH : H.Connected) (u v : V) :
    H.dist (e u) (e v) = G.dist u v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  obtain ⟨q, hq⟩ := hH.exists_walk_length_eq_dist (e u) (e v)
  apply le_antisymm
  · have h := SimpleGraph.dist_le (p.map e.toHom)
    change H.dist (e u) (e v) ≤ (p.map e.toHom).length at h
    simpa only [SimpleGraph.Walk.length_map, hp] using h
  · have h := SimpleGraph.dist_le (q.map e.symm.toHom)
    change G.dist (e.symm (e u)) (e.symm (e v)) ≤ (q.map e.symm.toHom).length at h
    simpa only [SimpleGraph.Walk.length_map, hq, e.symm_apply_apply] using h

private theorem stem_dist_some (t : PlaneTree) (u v : t.Vertex) :
    (stemGraph t).dist (some u) (some v) = t.vertexGraph.dist u v := by
  rw [← dist_eq_of_iso (stemAddressIso t) (stem_isTree t).connected
    (PlaneTree.vertexGraph_connected _), PlaneTree.vertexGraph_dist, PlaneTree.vertexGraph_dist]
  change PlaneTree.graphDist (0 :: u.val) (0 :: v.val) = PlaneTree.graphDist u.val v.val
  simp only [PlaneTree.graphDist, PlaneTree.lca, eq_self, ite_true, List.length_cons]
  omega

private theorem fringe_fullBinary {t s : PlaneTree} (ht : FullBinary t)
    {u : List ℕ} (h : t.fringe? u = some s) : FullBinary s := by
  induction ht generalizing u with
  | leaf =>
    cases u with
    | nil =>
      have he : PlaneTree.leaf = s := by simpa using h
      exact he ▸ FullBinary.leaf
    | cons i u => simp [PlaneTree.leaf] at h
  | @node l r hl hr ihl ihr =>
    cases u with
    | nil =>
      have he : PlaneTree.node [l, r] = s := by simpa using h
      exact he ▸ FullBinary.node hl hr
    | cons i u =>
      cases i with
      | zero => exact ihl (by simpa using h)
      | succ i =>
        cases i with
        | zero => exact ihr (by simpa using h)
        | succ i => simp at h

private theorem rootDegree_fullBinary {t : PlaneTree} (ht : FullBinary t) :
    t.rootDegree = 0 ∨ t.rootDegree = 2 := by
  cases ht <;> simp [rootDegree]

private def stemParent (t : PlaneTree) (u : t.Vertex) : Option t.Vertex :=
  if u.val = [] then none else some ⟨u.val.dropLast, PlaneTree.isVertex_dropLast u.property⟩

private theorem stem_adj_parent (t : PlaneTree) (u : t.Vertex) :
    (stemGraph t).Adj (some u) (stemParent t u) := by
  by_cases hu : u.val = []
  · rw [stemParent, ite_eq_left hu, stem_adj_some_none]
    exact Subtype.ext hu
  · rw [stemParent, ite_eq_right hu]
    let p : t.Vertex := ⟨u.val.dropLast, PlaneTree.isVertex_dropLast u.property⟩
    change (stemGraph t).Adj (some u) (some p)
    rw [stem_adj_some_some, PlaneTree.vertexGraph_adj_iff]
    refine ⟨?_, Or.inr ⟨u.val.getLast hu, (List.dropLast_append_getLast hu).symm⟩⟩
    intro he
    have hl := congrArg (fun z : t.Vertex => z.val.length) he
    simp only [p, List.length_dropLast] at hl
    have := List.length_pos_of_ne_nil hu
    omega

private theorem stem_not_child_parent (t : PlaneTree) (u v : t.Vertex) (i : ℕ)
    (hv : v.val = u.val ++ [i]) : some v ≠ stemParent t u := by
  by_cases hu : u.val = []
  · simp [stemParent, hu]
  · rw [stemParent, ite_eq_right hu]
    intro he
    have hl := congrArg (fun z : t.Vertex => z.val.length) (Option.some.inj he)
    simp only [hv, List.length_append, List.length_singleton, List.length_dropLast] at hl
    omega

private theorem stem_degree_some {t s : PlaneTree} (u : t.Vertex)
    (hs : t.fringe? u.val = some s) : (stemGraph t).degree (some u) = s.rootDegree + 1 := by
  let child (i : Fin s.rootDegree) : t.Vertex :=
    ⟨u.val ++ [i.val], (PlaneTree.isVertex_append_singleton_iff hs i).mpr i.isLt⟩
  let f : Option (Fin s.rootDegree) → (stemGraph t).neighborSet (some u)
    | none => ⟨stemParent t u, stem_adj_parent t u⟩
    | some i => ⟨some (child i), by
        rw [SimpleGraph.mem_neighborSet, stem_adj_some_some, PlaneTree.vertexGraph_adj_iff]
        refine ⟨?_, Or.inl ⟨i, rfl⟩⟩
        intro he
        have hl := congrArg (fun z : t.Vertex => z.val.length) he
        simp [child] at hl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have he := congrArg Subtype.val hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some j => exact (stem_not_child_parent t u (child j) j rfl he.symm).elim
      | some i =>
        cases b with
        | none => exact (stem_not_child_parent t u (child i) i rfl he).elim
        | some j =>
          have hv : u.val ++ [(i : ℕ)] = u.val ++ [(j : ℕ)] :=
            congrArg Subtype.val (Option.some.inj he)
          exact congrArg some (Fin.ext (by simpa using hv))
    · rintro ⟨_ | v, hv⟩
      · have hu : u = root t := (stem_adj_some_none t u).mp hv
        exact ⟨none, Subtype.ext (by simp [f, stemParent, hu, root])⟩
      · have ha := (PlaneTree.vertexGraph_adj_iff t u v).mp ((stem_adj_some_some t u v).mp hv)
        rcases ha.2 with ⟨i, hi⟩ | ⟨i, hi⟩
        · have hb := (PlaneTree.isVertex_append_singleton_iff hs i).mp (hi ▸ v.property)
          exact ⟨some ⟨i, hb⟩, Subtype.ext (congrArg some (Subtype.ext hi.symm))⟩
        · have hu : u.val ≠ [] := by simp [hi]
          refine ⟨none, Subtype.ext ?_⟩
          change stemParent t u = some v
          rw [stemParent, ite_eq_right hu]
          exact congrArg some (Subtype.ext (by simp [hi]))
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    ← Fintype.card_congr (Equiv.ofBijective f hf)]
  simp

private theorem stem_degree_none (t : PlaneTree) : (stemGraph t).degree none = 1 := by
  apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨some (root t), by simp, ?_⟩
  rintro (_ | u) h
  · exact ((stemGraph t).loopless.irrefl _ h).elim
  · exact congrArg some ((stem_adj_none_some t u).mp h)

private theorem stem_degree_one_or_three {t : PlaneTree} (ht : FullBinary t)
    (v : Option t.Vertex) : (stemGraph t).degree v = 1 ∨ (stemGraph t).degree v = 3 := by
  cases v with
  | none => exact Or.inl (stem_degree_none t)
  | some u =>
    obtain ⟨s, hs⟩ := u.property
    rw [stem_degree_some u hs]
    rcases rootDegree_fullBinary (fringe_fullBinary ht hs) with h | h <;> simp [h]

private theorem stem_degree_one_iff (t : PlaneTree) (u : t.Vertex) :
    (stemGraph t).degree (some u) = 1 ↔ IsLeafAddr t u.val := by
  obtain ⟨s, hs⟩ := u.property
  rw [stem_degree_some u hs, IsLeafAddr, PlaneTree.isVertex_append_singleton_iff hs]
  omega

@[local simp] private theorem stemLabel_castSucc (k : ℕ) (t : PlaneTree)
    (σ : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1)) :
    stemLabel k t σ i.castSucc = some (leafVertex t (σ i)) := by
  simp [stemLabel]

@[local simp] private theorem stemLabel_last (k : ℕ) (t : PlaneTree)
    (σ : Equiv.Perm (Fin (k + 1))) : stemLabel k t σ (Fin.last (k + 1)) = none := by
  simp [stemLabel]

private theorem stemLabel_injective {k : ℕ} {t : PlaneTree} (hk : numLeaves t = k + 1)
    (σ : Equiv.Perm (Fin (k + 1))) : Function.Injective (stemLabel k t σ) := by
  intro i j
  induction i using Fin.lastCases with
  | last => induction j using Fin.lastCases <;> simp
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      simp only [stemLabel_castSucc, Option.some.injEq, Fin.castSucc_inj]
      intro h
      apply σ.injective
      apply Fin.ext
      have hv := congrArg Subtype.val h
      have hi : (σ i).val < numLeaves t := hk.symm ▸ (σ i).isLt
      have hj : (σ j).val < numLeaves t := hk.symm ▸ (σ j).isLt
      rw [leafVertex_val t hi, leafVertex_val t hj] at hv
      have hd : (leafAddrs t).Nodup := (PlaneTree.nodup_vertices t).filter _
      exact hd.getElem_inj_iff.mp hv

private theorem stem_leaf_iff {k : ℕ} {t : PlaneTree} (hk : numLeaves t = k + 1)
    (σ : Equiv.Perm (Fin (k + 1))) (v : Option t.Vertex) :
    (stemGraph t).degree v = 1 ↔ v ∈ Set.range (stemLabel k t σ) := by
  cases v with
  | none =>
    exact ⟨fun _ => ⟨Fin.last (k + 1), stemLabel_last k t σ⟩, fun _ => stem_degree_none t⟩
  | some u =>
    rw [stem_degree_one_iff]
    constructor
    · intro hu
      have hm : u.val ∈ leafAddrs t := by
        rw [leafAddrs, List.mem_filter]
        exact ⟨(PlaneTree.mem_vertices_iff t _).mpr u.property, decide_eq_true hu⟩
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
      have hi' : i < numLeaves t := hi
      let j : Fin (k + 1) := ⟨i, hk ▸ hi'⟩
      refine ⟨(σ.symm j).castSucc, ?_⟩
      rw [stemLabel_castSucc, σ.apply_symm_apply]
      exact congrArg some (Subtype.ext ((leafVertex_val t hi).trans he))
    · rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => simp at hi
      | cast j =>
        rw [stemLabel_castSucc, Option.some.injEq] at hi
        rw [← hi]
        exact leafVertex_isLeaf t (by simpa only [hk] using (σ j).isLt)

/-- The leaf labels and the added leaf give a labelled tree. -/
theorem exists_isStem {k : ℕ} {t : PlaneTree} (ht : FullBinary t) (hk : numLeaves t = k + 1)
    (σ : Equiv.Perm (Fin (k + 1))) : ∃ T : Marchal.LTree (k + 1), IsStem T t σ := by
  let f := (Fintype.equivFin (Option t.Vertex)).symm
  let e := SimpleGraph.Iso.comap f (stemGraph t)
  let T : Marchal.LTree (k + 1) :=
    { m := Fintype.card (Option t.Vertex)
      G := (stemGraph t).comap f
      tree := e.isTree_iff.mpr (stem_isTree t)
      labels := (⟨stemLabel k t σ, stemLabel_injective hk σ⟩ : _ ↪ _).trans f.symm.toEmbedding
      leaf := by
        intro v
        rw [← (SimpleGraph.Iso.comap f (stemGraph t)).degree_eq,
          SimpleGraph.Iso.comap_apply, stem_leaf_iff hk σ]
        change (∃ i, stemLabel k t σ i = f v) ↔ ∃ i, f.symm (stemLabel k t σ i) = v
        simp only [f.symm_apply_eq]
      branch := by
        intro v hv
        rw [← (SimpleGraph.Iso.comap f (stemGraph t)).degree_eq] at hv ⊢
        exact ((stem_degree_one_or_three ht (e v)).resolve_left hv).ge }
  exact ⟨T, e, fun i => f.apply_symm_apply _⟩

/-- All labelled presentations of the tree with the added leaf give the same state. -/
theorem stemState_eq_mk {k : ℕ} {t : PlaneTree} {σ : Equiv.Perm (Fin (k + 1))}
    {T : Marchal.LTree (k + 1)} (h : IsStem T t σ) : stemState k t σ = ⟦T⟧ := by
  have hex : ∃ S : Marchal.LTree (k + 1), IsStem S t σ := ⟨T, h⟩
  unfold stemState
  rw [dite_eq_left hex]
  obtain ⟨e, he⟩ := hex.choose_spec
  obtain ⟨f, hf⟩ := h
  apply Quotient.sound
  exact ⟨⟨e.trans f.symm, fun i => by simp [he i, ← hf i]⟩⟩

/-- The state with the added leaf is binary. -/
theorem isBinary_stemState {k : ℕ} {t : PlaneTree} (ht : FullBinary t)
    (hk : numLeaves t = k + 1) (σ : Equiv.Perm (Fin (k + 1))) :
    (stemState k t σ).IsBinary := by
  obtain ⟨T, h⟩ := exists_isStem ht hk σ
  rw [stemState_eq_mk h]
  obtain ⟨e, _⟩ := h
  change ∀ v, T.G.degree v = 1 ∨ T.G.degree v = 3
  intro v
  rw [← e.degree_eq v]
  exact stem_degree_one_or_three ht (e v)

private theorem stateDist_mk {n : ℕ} (T : Marchal.LTree n) (i j : ℕ) :
    stateDist ⟦T⟧ i j = treeDist T i j := by
  let S := remyRep (⟦T⟧ : Marchal.State n)
  have heq : S ≈ T := Quotient.exact (Quotient.out_eq (⟦T⟧ : Marchal.State n))
  obtain ⟨⟨e, he⟩⟩ := heq
  have hl (a : ℕ) : e (remyLabels S a) = remyLabels T a := by
    by_cases ha : a < n + 1 <;> simp [remyLabels, ha, he]
  change S.G.dist (remyLabels S i) (remyLabels S j) = T.G.dist (remyLabels T i) (remyLabels T j)
  rw [← hl i, ← hl j, dist_eq_of_iso e S.tree.connected T.tree.connected]

/-- Adding the stem preserves distances between the original labels. -/
theorem stateDist_stemState {k : ℕ} {t : PlaneTree} (ht : FullBinary t)
    (hk : numLeaves t = k + 1) (σ : Equiv.Perm (Fin (k + 1))) (i j : Fin (k + 1)) :
    stateDist (stemState k t σ) i j =
      (PlaneTree.vertexGraph t).dist (leafVertex t (σ i)) (leafVertex t (σ j)) := by
  obtain ⟨T, h⟩ := exists_isStem ht hk σ
  rw [stemState_eq_mk h, stateDist_mk]
  obtain ⟨e, he⟩ := h
  have hl (a : Fin (k + 1)) : remyLabels T a = T.labels a.castSucc := by
    unfold remyLabels
    rw [dite_eq_left (a.isLt.trans (Nat.lt_succ_self _))]
    rfl
  rw [treeDist, hl i, hl j, ← dist_eq_of_iso e T.tree.connected (stem_isTree t).connected,
    he, he, stemLabel_castSucc, stemLabel_castSucc, stem_dist_some]

end PreferentialAttachmentSeed.Remy
