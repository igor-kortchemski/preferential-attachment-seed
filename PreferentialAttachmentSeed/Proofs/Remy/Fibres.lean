/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Remy.Stem
public import PreferentialAttachmentSeed.Proofs.Remy.PlaneTrees
public import BGW.StableTrees.MarchalLaw
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Option

/-!
# Fibres of the stem construction

Counting the labelled plane presentations of a binary state, and transferring to labelled trees
the bound on the distance from a vertex to the nearest leaf.
-/

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.ContinuumTrees.FiniteTree BGW.ContinuumTrees.LeafMeasure BGW.RandomGrowth
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BGW.RandomGrowth BigOperators
attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.remyStateMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSingletonClass
  BGW.RandomGrowth.remyStateFinite

namespace PreferentialAttachmentSeed.Remy

private inductive LB (α : Type) where
  | leaf : α → LB α
  | node : LB α → LB α → LB α

private def LB.shape {α : Type} : LB α → PlaneTree
  | .leaf _ => PlaneTree.leaf
  | .node l r => PlaneTree.node [l.shape, r.shape]

private def LB.nodes {α : Type} : LB α → ℕ
  | .leaf _ => 0
  | .node l r => l.nodes + r.nodes + 1

private def LB.labelAt {α : Type} : LB α → List ℕ → Option α
  | .leaf a, [] => some a
  | .node l _, 0 :: u => l.labelAt u
  | .node _ r, 1 :: u => r.labelAt u
  | _, _ => none

private def encode {α : Type} : PlaneTree → (List ℕ → α) → LB α :=
  PlaneTree.fold fun ts f =>
    match ts with
    | [l, r] => .node (l (fun u => f (0 :: u))) (r (fun u => f (1 :: u)))
    | _ => .leaf (f [])

@[local simp] private theorem encode_leaf {α : Type} (f : List ℕ → α) :
    encode PlaneTree.leaf f = .leaf (f []) := by
  simp [encode, PlaneTree.leaf]

@[local simp] private theorem encode_node {α : Type} (l r : PlaneTree) (f : List ℕ → α) :
    encode (PlaneTree.node [l, r]) f =
      .node (encode l (fun u => f (0 :: u))) (encode r (fun u => f (1 :: u))) := by
  simp [encode]

private theorem encode_shape {α : Type} {t : PlaneTree} (ht : FullBinary t)
    (f : List ℕ → α) : (encode t f).shape = t := by
  induction ht generalizing f with
  | leaf => simp [LB.shape]
  | node hl hr ihl ihr => simp [LB.shape, ihl, ihr]

private theorem encode_nodes {α : Type} {t : PlaneTree} (ht : FullBinary t)
    (f : List ℕ → α) : (encode t f).nodes + 1 = numLeaves t := by
  induction ht generalizing f with
  | leaf => simp [LB.nodes, numLeaves_leaf]
  | node hl hr ihl ihr =>
    simp only [encode_node, LB.nodes, numLeaves_node_pair]
    rw [← ihl (fun u => f (0 :: u)), ← ihr (fun u => f (1 :: u))]
    omega

private theorem encode_labelAt {α : Type} {t : PlaneTree} (ht : FullBinary t)
    (f : List ℕ → α) {u : List ℕ} (hu : t.IsVertex u) (hleaf : IsLeafAddr t u) :
    (encode t f).labelAt u = some (f u) := by
  induction ht generalizing f u with
  | leaf =>
    cases u with
    | nil => simp [LB.labelAt]
    | cons i u => simp [PlaneTree.IsVertex, PlaneTree.leaf] at hu
  | @node l r hl hr ihl ihr =>
    cases u with
    | nil => simp [IsLeafAddr, PlaneTree.IsVertex] at hleaf
    | cons i u =>
      rcases i with _ | _ | i
      · rw [encode_node]
        exact ihl _ (by simpa [PlaneTree.IsVertex] using hu)
          (by simpa [IsLeafAddr, PlaneTree.IsVertex] using hleaf)
      · rw [encode_node]
        exact ihr _ (by simpa [PlaneTree.IsVertex] using hu)
          (by simpa [IsLeafAddr, PlaneTree.IsVertex] using hleaf)
      · simp [PlaneTree.IsVertex] at hu

private theorem encode_congr {α : Type} {t : PlaneTree} (ht : FullBinary t)
    (f g : List ℕ → α) (h : ∀ u, t.IsVertex u → IsLeafAddr t u → f u = g u) :
    encode t f = encode t g := by
  induction ht generalizing f g with
  | leaf =>
    rw [encode_leaf, encode_leaf, h [] (PlaneTree.isVertex_nil _) (by
      simp [IsLeafAddr, PlaneTree.IsVertex, PlaneTree.leaf])]
  | node hl hr ihl ihr =>
    rw [encode_node, encode_node]
    congr 1
    · exact ihl _ _ fun u hu he => h (0 :: u) (by simpa [PlaneTree.IsVertex] using hu)
        (by simpa [IsLeafAddr, PlaneTree.IsVertex] using he)
    · exact ihr _ _ fun u hu he => h (1 :: u) (by simpa [PlaneTree.IsVertex] using hu)
        (by simpa [IsLeafAddr, PlaneTree.IsVertex] using he)

private def join {α : Type} (s t : Set (LB α)) : Set (LB α) :=
  (fun p : LB α × LB α => LB.node p.1 p.2) '' (s ×ˢ t)

private def LB.orbit {α : Type} : LB α → Set (LB α)
  | .leaf a => { .leaf a }
  | .node l r => join l.orbit r.orbit ∪ join r.orbit l.orbit

private theorem orbit_bound {α : Type} (b : LB α) :
    b.orbit.Finite ∧ b.orbit.ncard ≤ 2 ^ b.nodes := by
  induction b with
  | leaf a => simp [LB.orbit, LB.nodes]
  | node l r ihl ihr =>
    have bound (s t : Set (LB α)) (hs : s.Finite) (ht : t.Finite) :
        (join s t).Finite ∧ (join s t).ncard ≤ s.ncard * t.ncard := by
      exact ⟨(hs.prod ht).image _, (Set.ncard_image_le (hs.prod ht)).trans_eq Set.ncard_prod⟩
    obtain ⟨hl, hll⟩ := bound l.orbit r.orbit ihl.1 ihr.1
    obtain ⟨hr, hrr⟩ := bound r.orbit l.orbit ihr.1 ihl.1
    refine ⟨hl.union hr, (Set.ncard_union_le _ _).trans ?_⟩
    simp only [LB.nodes, pow_succ, pow_add]
    rw [Nat.mul_comm r.orbit.ncard l.orbit.ncard] at hrr
    rw [mul_two]
    exact Nat.add_le_add (hll.trans (Nat.mul_le_mul ihl.2 ihr.2))
      (hrr.trans (Nat.mul_le_mul ihl.2 ihr.2))

private def children (t : PlaneTree) (u : List ℕ) : Set (List ℕ) :=
  {v | t.IsVertex v ∧ ∃ i, v = u ++ [i]}

private theorem children_leaf : children PlaneTree.leaf [] = ∅ := by
  ext v
  constructor
  · rintro ⟨hv, i, rfl⟩
    simp [PlaneTree.IsVertex, PlaneTree.leaf] at hv
  · simp

private theorem children_node (l r : PlaneTree) :
    children (PlaneTree.node [l, r]) [] = { [0], [1] } := by
  ext v
  constructor
  · rintro ⟨hv, i, rfl⟩
    rcases i with _ | _ | i
    · simp
    · simp
    · simp [PlaneTree.IsVertex] at hv
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨by simp [PlaneTree.IsVertex], 0, rfl⟩
    · exact ⟨by simp [PlaneTree.IsVertex], 1, rfl⟩

private theorem children_cons (l r : PlaneTree) (i : ℕ) (u : List ℕ)
    (t : PlaneTree) (h : ∀ v, (PlaneTree.node [l, r]).IsVertex (i :: v) ↔ t.IsVertex v) :
    children (PlaneTree.node [l, r]) (i :: u) = (List.cons i) '' children t u := by
  ext v
  constructor
  · rintro ⟨hv, j, rfl⟩
    exact ⟨u ++ [j], ⟨(h _).mp hv, j, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨hw, j, rfl⟩, rfl⟩
    exact ⟨(h _).mpr hw, j, rfl⟩

private def HasChildren {V : Type} (C : V → Set V) (t : PlaneTree) (f : List ℕ → V) : Prop :=
  ∀ u, t.IsVertex u → C (f u) = f '' children t u

private theorem HasChildren.left {V : Type} {C : V → Set V} {l r : PlaneTree}
    {f : List ℕ → V} (h : HasChildren C (PlaneTree.node [l, r]) f) :
    HasChildren C l (fun u => f (0 :: u)) := by
  intro u hu
  rw [h _ (by simpa [PlaneTree.IsVertex] using hu),
    children_cons l r 0 u l (by simp [PlaneTree.IsVertex]), Set.image_image]

private theorem HasChildren.right {V : Type} {C : V → Set V} {l r : PlaneTree}
    {f : List ℕ → V} (h : HasChildren C (PlaneTree.node [l, r]) f) :
    HasChildren C r (fun u => f (1 :: u)) := by
  intro u hu
  rw [h _ (by simpa [PlaneTree.IsVertex] using hu),
    children_cons l r 1 u r (by simp [PlaneTree.IsVertex]), Set.image_image]

private theorem encode_mem_orbit {α V : Type} (C : V → Set V) (L : V → α)
    {t s : PlaneTree} (ht : FullBinary t) (hs : FullBinary s)
    (f g : List ℕ → V) (hf : HasChildren C t f) (hg : HasChildren C s g)
    (hroot : f [] = g []) : encode s (L ∘ g) ∈ (encode t (L ∘ f)).orbit := by
  induction ht generalizing s f g with
  | leaf =>
    have he := (hf [] (PlaneTree.isVertex_nil _)).symm.trans
      (hroot ▸ hg [] (PlaneTree.isVertex_nil _))
    cases hs with
    | leaf => simp [LB.orbit, hroot]
    | node =>
      simp [children_leaf, children_node] at he
      exact (show g [0] ∈ (∅ : Set V) from he.symm ▸ Set.mem_insert _ _).elim
  | @node l r hl hr ihl ihr =>
    have he := (hf [] (PlaneTree.isVertex_nil _)).symm.trans
      (hroot ▸ hg [] (PlaneTree.isVertex_nil _))
    cases hs with
    | leaf =>
      simp [children_leaf, children_node] at he
      exact (show f [0] ∈ (∅ : Set V) from he ▸ Set.mem_insert _ _).elim
    | @node a b ha hb =>
      simp only [children_node, Set.image_insert_eq, Set.image_singleton] at he
      simp only [encode_node, LB.orbit, Set.mem_union]
      have hmatch : (f [0] = g [0] ∧ f [1] = g [1]) ∨
          (f [0] = g [1] ∧ f [1] = g [0]) := by
        have h₀ : f [0] = g [0] ∨ f [0] = g [1] := by
          have hm : f [0] ∈ ({g [0], g [1]} : Set V) := he ▸ Set.mem_insert _ _
          simpa using hm
        have h₁ : f [1] = g [0] ∨ f [1] = g [1] := by
          have hm : f [1] ∈ ({g [0], g [1]} : Set V) := he ▸ by simp
          simpa using hm
        have h₂ : g [0] = f [0] ∨ g [0] = f [1] := by
          have hm : g [0] ∈ ({f [0], f [1]} : Set V) := he.symm ▸ Set.mem_insert _ _
          simpa using hm
        have h₃ : g [1] = f [0] ∨ g [1] = f [1] := by
          have hm : g [1] ∈ ({f [0], f [1]} : Set V) := he.symm ▸ by simp
          simpa using hm
        grind
      rcases hmatch with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · exact Or.inl ⟨⟨encode a (fun u => L (g (0 :: u))), encode b (fun u => L (g (1 :: u)))⟩,
        ⟨ihl ha _ _ hf.left hg.left h₀,
          ihr hb _ _ hf.right hg.right h₁⟩, rfl⟩
      · exact Or.inr ⟨⟨encode a (fun u => L (g (0 :: u))), encode b (fun u => L (g (1 :: u)))⟩,
        ⟨ihr ha _ _ hf.right hg.left h₁,
          ihl hb _ _ hf.left hg.right h₀⟩, rfl⟩

@[local simp] private theorem stem_some (t : PlaneTree) (u v : t.Vertex) :
    (stemGraph t).Adj (some u) (some v) ↔ t.vertexGraph.Adj u v := by
  simp only [stemGraph, SimpleGraph.fromRel_adj, Option.some.injEq, reduceCtorEq, false_and,
    or_false]
  constructor
  · rintro ⟨_, ⟨a, b, rfl, rfl, h⟩ | ⟨a, b, rfl, rfl, h⟩⟩
    · exact h
    · exact h.symm
  · exact fun h => ⟨fun he => h.ne (Option.some.inj he), Or.inl ⟨u, v, rfl, rfl, h⟩⟩

@[local simp] private theorem stem_none (t : PlaneTree) (u : t.Vertex) :
    (stemGraph t).Adj none (some u) ↔ u = root t := by
  simp [stemGraph, SimpleGraph.fromRel_adj]

private theorem iso_dist {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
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

private theorem removeStem_some {t s : PlaneTree} (e : stemGraph t ≃g stemGraph s)
    (he : e none = none) (v : t.Vertex) :
    some (e.toEquiv.removeNone v) = e (some v) := by
  apply Equiv.removeNone_some
  cases h : e (some v) with
  | none => exact (Option.some_ne_none v (e.injective (h.trans he.symm))).elim
  | some w => exact ⟨w, rfl⟩

private def removeStem {t s : PlaneTree} (e : stemGraph t ≃g stemGraph s)
    (he : e none = none) : t.vertexGraph ≃g s.vertexGraph where
  toEquiv := e.toEquiv.removeNone
  map_rel_iff' := by
    intro u v
    rw [← stem_some, removeStem_some e he, removeStem_some e he, e.map_adj_iff, stem_some]

private theorem removeStem_root {t s : PlaneTree} (e : stemGraph t ≃g stemGraph s)
    (he : e none = none) : removeStem e he (root t) = root s := by
  have h : (stemGraph t).Adj none (some (root t)) := (stem_none _ _).mpr rfl
  have h' := e.map_adj_iff.mpr h
  rw [he, ← removeStem_some e he, stem_none] at h'
  exact h'

private noncomputable def addressVertex (t : PlaneTree) (u : List ℕ) : t.Vertex :=
  if h : t.IsVertex u then ⟨u, h⟩ else root t

private theorem addressVertex_of_valid {t : PlaneTree} {u : List ℕ} (h : t.IsVertex u) :
    addressVertex t u = ⟨u, h⟩ := dite_eq_left h

private theorem addressVertex_val {t : PlaneTree} (v : t.Vertex) :
    addressVertex t v.val = v := addressVertex_of_valid v.property

private def graphChildren (t : PlaneTree) (v : t.Vertex) : Set t.Vertex :=
  {w | t.vertexGraph.Adj v w ∧ v.val.length + 1 = w.val.length}

private theorem mem_graphChildren {t : PlaneTree} {u v : t.Vertex} :
    v ∈ graphChildren t u ↔ ∃ i, v.val = u.val ++ [i] := by
  change t.vertexGraph.Adj u v ∧ u.val.length + 1 = v.val.length ↔ _
  rw [PlaneTree.vertexGraph_adj_iff]
  constructor
  · rintro ⟨⟨_, h | ⟨i, hi⟩⟩, hlen⟩
    · exact h
    · simp [hi] at hlen
      omega
  · rintro ⟨i, hi⟩
    refine ⟨⟨?_, Or.inl ⟨i, hi⟩⟩, by simp [hi]⟩
    intro he
    have hh := congrArg (fun w : t.Vertex => w.val.length) he
    simp [hi] at hh

private theorem iso_hasChildren {t s : PlaneTree} (e : t.vertexGraph ≃g s.vertexGraph)
    (he : e (root t) = root s) : HasChildren (graphChildren s) t (e ∘ addressVertex t) := by
  have hlength (v : t.Vertex) : (e v).val.length = v.val.length := by
    have hd := iso_dist e (PlaneTree.vertexGraph_connected t)
      (PlaneTree.vertexGraph_connected s) (root t) v
    rw [he, PlaneTree.vertexGraph_dist, PlaneTree.vertexGraph_dist] at hd
    exact (PlaneTree.graphDist_root _).symm.trans (hd.trans (PlaneTree.graphDist_root _))
  intro u hu
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  have hm : e v ∈ graphChildren s (e (addressVertex t u)) ↔
      v ∈ graphChildren t (addressVertex t u) := by
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [e.map_adj_iff, hlength, hlength]
  change e v ∈ graphChildren s (e (addressVertex t u)) ↔
    e v ∈ (e ∘ addressVertex t) '' children t u
  rw [hm, mem_graphChildren, addressVertex_of_valid hu]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨v.val, ⟨v.property, i, hi⟩, congrArg e (addressVertex_val v)⟩
  · rintro ⟨a, ⟨ha, i, hi⟩, hv⟩
    have hv' : addressVertex t a = v := e.injective hv
    rw [addressVertex_of_valid ha] at hv'
    exact ⟨i, (congrArg Subtype.val hv').symm.trans hi⟩

private theorem exists_stem_iso {k : ℕ} {t s : PlaneTree}
    {σ τ : Equiv.Perm (Fin (k + 1))}
    (ht : FullBinary t ∧ numLeaves t = k + 1) (hs : FullBinary s ∧ numLeaves s = k + 1)
    (h : stemState k t σ = stemState k s τ) :
    ∃ e : stemGraph t ≃g stemGraph s, ∀ i, e (stemLabel k t σ i) = stemLabel k s τ i := by
  obtain ⟨T, hT⟩ := exists_isStem ht.1 ht.2 σ
  obtain ⟨S, hS⟩ := exists_isStem hs.1 hs.2 τ
  rw [stemState_eq_mk hT, stemState_eq_mk hS] at h
  have hTS : T ≈ S := Quotient.exact h
  obtain ⟨⟨g, hg⟩⟩ := hTS
  obtain ⟨e, he⟩ := hT
  obtain ⟨f, hf⟩ := hS
  refine ⟨(e.symm.trans g).trans f, fun i => ?_⟩
  simp [← he i, hg i, hf i]

private noncomputable def addrLabel {k : ℕ} (t : PlaneTree)
    (σ : Equiv.Perm (Fin (k + 1))) : List ℕ → Fin (k + 1) :=
  Function.invFun (fun i : Fin (k + 1) => (leafVertex t (σ i)).val)

private theorem leafVertex_injective_on_fin {k : ℕ} {t : PlaneTree}
    (hk : numLeaves t = k + 1) :
    Function.Injective (fun i : Fin (k + 1) => (leafVertex t i).val) := by
  intro i j h
  apply Fin.ext
  have hi : i.val < numLeaves t := hk.symm ▸ i.isLt
  have hj : j.val < numLeaves t := hk.symm ▸ j.isLt
  change (leafVertex t i).val = (leafVertex t j).val at h
  rw [leafVertex_val t hi, leafVertex_val t hj] at h
  exact ((PlaneTree.nodup_vertices t).filter _).getElem_inj_iff.mp h

private theorem addrLabel_leaf {k : ℕ} {t : PlaneTree} (hk : numLeaves t = k + 1)
    (σ : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1)) :
    addrLabel t σ (leafVertex t (σ i)).val = i :=
  Function.leftInverse_invFun ((leafVertex_injective_on_fin hk).comp σ.injective) i

private theorem exists_leafIndex {k : ℕ} {t : PlaneTree} (hk : numLeaves t = k + 1)
    (σ : Equiv.Perm (Fin (k + 1))) {u : List ℕ} (hu : t.IsVertex u) (hl : IsLeafAddr t u) :
    ∃ i : Fin (k + 1), (leafVertex t (σ i)).val = u := by
  have hm : u ∈ leafAddrs t := by
    rw [leafAddrs, List.mem_filter]
    exact ⟨(PlaneTree.mem_vertices_iff t _).mpr hu, decide_eq_true hl⟩
  obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem hm
  let i : Fin (k + 1) := ⟨j, hk ▸ hj⟩
  refine ⟨σ.symm i, ?_⟩
  rw [σ.apply_symm_apply, leafVertex_val t hj]
  exact hj'

private noncomputable def encodePair {k : ℕ} (p : PlaneTree × Equiv.Perm (Fin (k + 1))) :
    LB (Fin (k + 1)) := encode p.1 (addrLabel p.1 p.2)

private theorem encodePair_inj {k : ℕ} {p q : PlaneTree × Equiv.Perm (Fin (k + 1))}
    (hp : FullBinary p.1 ∧ numLeaves p.1 = k + 1)
    (hq : FullBinary q.1 ∧ numLeaves q.1 = k + 1)
    (he : encodePair p = encodePair q) : p = q := by
  rcases p with ⟨t, σ⟩
  rcases q with ⟨s, τ⟩
  have hshape := congrArg LB.shape he
  change (encode t (addrLabel t σ)).shape = (encode s (addrLabel s τ)).shape at hshape
  rw [encode_shape hp.1, encode_shape hq.1] at hshape
  change t = s at hshape
  subst s
  suffices σ = τ by subst τ; rfl
  apply Equiv.ext
  intro i
  let v := leafVertex t (σ i)
  have hv : IsLeafAddr t v.val := leafVertex_isLeaf t (hp.2.symm ▸ (σ i).isLt)
  have hl := congrArg (fun b => LB.labelAt b v.val) he
  change (encode t (addrLabel t σ)).labelAt v.val =
    (encode t (addrLabel t τ)).labelAt v.val at hl
  rw [encode_labelAt hp.1 _ v.property hv, encode_labelAt hp.1 _ v.property hv,
    Option.some.injEq, addrLabel_leaf hp.2] at hl
  obtain ⟨j, hj⟩ := exists_leafIndex hp.2 τ v.property hv
  rw [← hj, addrLabel_leaf hp.2] at hl
  subst j
  exact leafVertex_injective_on_fin hp.2 hj.symm

private theorem encodePair_mem_orbit {k : ℕ} {p q : PlaneTree × Equiv.Perm (Fin (k + 1))}
    (hp : FullBinary p.1 ∧ numLeaves p.1 = k + 1)
    (hq : FullBinary q.1 ∧ numLeaves q.1 = k + 1)
    (h : stemState k p.1 p.2 = stemState k q.1 q.2) :
    encodePair q ∈ (encodePair p).orbit := by
  obtain ⟨e, he⟩ := exists_stem_iso hp hq h
  have hn : e none = none := by simpa [stemLabel] using he (Fin.last (k + 1))
  let E := removeStem e hn
  let L : q.1.Vertex → Fin (k + 1) := fun v => addrLabel q.1 q.2 v.val
  let f := E ∘ addressVertex p.1
  let g := (SimpleGraph.Iso.refl : q.1.vertexGraph ≃g q.1.vertexGraph) ∘ addressVertex q.1
  have hf : HasChildren (graphChildren q.1) p.1 f :=
    iso_hasChildren E (removeStem_root e hn)
  have hg : HasChildren (graphChildren q.1) q.1 g := iso_hasChildren _ rfl
  have hr : f [] = g [] := by
    change E (addressVertex p.1 []) = addressVertex q.1 []
    rw [addressVertex_of_valid (PlaneTree.isVertex_nil p.1),
      addressVertex_of_valid (PlaneTree.isVertex_nil q.1)]
    exact removeStem_root e hn
  have hp' : encode p.1 (L ∘ f) = encodePair p := by
    apply encode_congr hp.1
    intro u hu hl
    obtain ⟨i, rfl⟩ := exists_leafIndex hp.2 p.2 hu hl
    have hi := he i.castSucc
    simp only [stemLabel, Fin.lastCases_castSucc] at hi
    rw [← removeStem_some e hn, Option.some.injEq] at hi
    change addrLabel q.1 q.2 (E (addressVertex p.1 (leafVertex p.1 (p.2 i)).val)).val = _
    rw [addressVertex_val]
    change addrLabel q.1 q.2 (e.toEquiv.removeNone (leafVertex p.1 (p.2 i))).val = _
    rw [hi, addrLabel_leaf hq.2, addrLabel_leaf hp.2]
  have hq' : encode q.1 (L ∘ g) = encodePair q := by
    apply encode_congr hq.1
    intro u hu _
    change addrLabel q.1 q.2 (addressVertex q.1 u).val = _
    rw [addressVertex_of_valid hu]
  simpa only [hp', hq'] using encode_mem_orbit _ L hp.1 hq.1 f g hf hg hr

private def pairs (k : ℕ) : Set (PlaneTree × Equiv.Perm (Fin (k + 1))) :=
  {p | FullBinary p.1 ∧ numLeaves p.1 = k + 1}

private def fibre (k : ℕ) (s : Marchal.State (k + 1)) :
    Set (PlaneTree × Equiv.Perm (Fin (k + 1))) :=
  {p | p ∈ pairs k ∧ stemState k p.1 p.2 = s}

private theorem ncard_fibre_le (k : ℕ) (s : Marchal.State (k + 1)) :
    (fibre k s).ncard ≤ 2 ^ k := by
  by_cases hn : (fibre k s).Nonempty
  · obtain ⟨p, hp, he⟩ := hn
    obtain ⟨hfin, hbound⟩ := orbit_bound (encodePair p)
    have hnodes : (encodePair p).nodes = k :=
      Nat.add_right_cancel ((encode_nodes hp.1 _).trans hp.2)
    refine (Set.ncard_le_ncard_of_injOn encodePair ?_ ?_ hfin).trans
      (hbound.trans_eq (congrArg (fun n => (2 : ℕ) ^ n) hnodes))
    · rintro q ⟨hq, hq'⟩
      exact encodePair_mem_orbit hp hq (he.trans hq'.symm)
    · exact fun _ hp' _ hq' => encodePair_inj hp'.1 hq'.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.ncard_empty]
    exact Nat.zero_le _

private theorem catalan_mul_factorial (k : ℕ) :
    catalan k * (k + 1).factorial = 2 ^ k * (2 * (k + 1) - 3).doubleFactorial := by
  cases k with
  | zero => simp [catalan_zero, Nat.doubleFactorial]
  | succ k =>
    have hfac := Nat.choose_mul_factorial_mul_factorial
      (show k + 1 ≤ 2 * (k + 1) by omega)
    rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega,
      ← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom] at hfac
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (k + 1))
    calc
      catalan (k + 1) * (k + 1 + 1).factorial * (k + 1).factorial =
          (2 * (k + 1)).factorial := by
        rw [Nat.factorial_succ (k + 1), ← hfac]
        ac_rfl
      _ = (2 ^ (k + 1) * (2 * (k + 1 + 1) - 3).doubleFactorial) * (k + 1).factorial := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
          Nat.factorial_eq_mul_doubleFactorial,
          show 2 * (k + 1 + 1) - 3 = 2 * k + 1 by omega,
          show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.doubleFactorial_two_mul]
        ac_rfl

private theorem ncard_pairs (k : ℕ) :
    (pairs k).ncard = 2 ^ k * (2 * (k + 1) - 3).doubleFactorial := by
  have he : pairs k = {t : PlaneTree | FullBinary t ∧ numLeaves t = k + 1} ×ˢ
      (Set.univ : Set (Equiv.Perm (Fin (k + 1)))) := by
    ext p
    simp [pairs]
  rw [he, Set.ncard_prod, ncard_fullBinary, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin, catalan_mul_factorial]

/-- Every binary state with `k + 2` labels has `2 ^ k` labelled plane presentations. -/
theorem ncard_stemState_fibre (k : ℕ) (s : Marchal.State (k + 1)) (hs : s.IsBinary) :
    {p : PlaneTree × Equiv.Perm (Fin (k + 1)) | (FullBinary p.1 ∧ numLeaves p.1 = k + 1) ∧
      stemState k p.1 p.2 = s}.ncard = 2 ^ k := by
  change (fibre k s).ncard = 2 ^ k
  let S : Set (Marchal.State (k + 1)) := {a | a.IsBinary}
  have hP : (pairs k).Finite := Set.finite_of_ncard_ne_zero (by
    rw [ncard_pairs]
    exact (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.doubleFactorial_pos _)).ne')
  have hS : S.Finite := Set.toFinite _
  let P := hP.toFinset
  let B := hS.toFinset
  let f (p : PlaneTree × Equiv.Perm (Fin (k + 1))) := stemState k p.1 p.2
  have hmap : Set.MapsTo f (↑P) (↑B) := by
    intro p hp
    have hp' : p ∈ pairs k := hP.mem_toFinset.mp hp
    exact hS.mem_toFinset.mpr (isBinary_stemState hp'.1 hp'.2 p.2)
  have hc (a : Marchal.State (k + 1)) :
      (P.filter fun p => f p = a).card = (fibre k a).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [P, f, fibre]
  have hsum : ∑ a ∈ B, (fibre k a).ncard = ∑ _a ∈ B, 2 ^ k := by
    calc
      _ = P.card := by
        simp_rw [← hc]
        exact (Finset.card_eq_sum_card_fiberwise hmap).symm
      _ = 2 ^ k * B.card := by
        rw [← Set.ncard_eq_toFinset_card _ hP, ← Set.ncard_eq_toFinset_card _ hS,
          ncard_pairs, Marchal.ncard_binary_states]
      _ = _ := by simp [Nat.mul_comm]
  apply le_antisymm (ncard_fibre_le k s)
  by_contra! hlt
  exact (Finset.sum_lt_sum (fun a _ => ncard_fibre_le k a)
    ⟨s, hS.mem_toFinset.mpr hs, hlt⟩).ne hsum

/-- Each vertex has a leaf label at logarithmic distance. -/
theorem exists_label_near {k : ℕ} (T : Marchal.LTree (k + 1))
    (hT : ∀ v, T.G.degree v = 1 ∨ T.G.degree v = 3) (v : Fin T.m) :
    ∃ i ≤ k + 1, 2 ^ T.G.dist v (remyLabels T i) ≤ k + 1 := by
  have hc : (fibre k (⟦T⟧ : Marchal.State (k + 1))).ncard = 2 ^ k :=
    ncard_stemState_fibre k _ hT
  have hne : (fibre k (⟦T⟧ : Marchal.State (k + 1))).Nonempty := by
    by_contra! h
    rw [h, Set.ncard_empty] at hc
    exact (Nat.pow_pos (by decide : 0 < 2)).ne' hc.symm
  obtain ⟨⟨t, σ⟩, ⟨ht, hk⟩, he⟩ := hne
  obtain ⟨S, hS⟩ := exists_isStem ht hk σ
  rw [stemState_eq_mk hS] at he
  have hST : S ≈ T := Quotient.exact he
  obtain ⟨⟨e, he⟩⟩ := hST
  obtain ⟨f, hf⟩ := hS
  let g : T.G ≃g stemGraph t := e.symm.trans f
  have hl (i : Fin (k + 2)) : g (remyLabels T i) = stemLabel k t σ i := by
    have hi : remyLabels T i = T.labels i := by
      unfold remyLabels
      rw [dite_eq_left i.isLt]
    rw [hi]
    simp [g, ← he i, hf i]
  cases hv : g v with
  | none =>
    have hh := hl (Fin.last (k + 1))
    simp only [stemLabel, Fin.lastCases_last, Fin.val_last] at hh
    have hv' : v = remyLabels T (k + 1) := g.injective (hv.trans hh.symm)
    exact ⟨k + 1, le_rfl, by rw [← hv', SimpleGraph.dist_self, pow_zero]; omega⟩
  | some u =>
    obtain ⟨j, hj, hd⟩ := ht.exists_leaf_near u
    let a : Fin (k + 1) := ⟨j, hk ▸ hj⟩
    let i := σ.symm a
    have hh : g (remyLabels T i) = some (leafVertex t j) := by
      simpa [stemLabel, i, a] using hl i.castSucc
    let inc : t.vertexGraph →g stemGraph t :=
      ⟨some, fun h => (stem_some _ _ _).mpr h⟩
    obtain ⟨p, hp⟩ := (PlaneTree.vertexGraph_connected t).exists_walk_length_eq_dist u (leafVertex t j)
    have hdist := SimpleGraph.dist_le ((p.map inc).map g.symm.toHom)
    change T.G.dist (g.symm (some u)) (g.symm (some (leafVertex t j))) ≤ _ at hdist
    rw [← hv, ← hh, g.symm_apply_apply, g.symm_apply_apply,
      SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_map, hp] at hdist
    exact ⟨i, i.isLt.le, (pow_le_pow_right' (by decide : (1 : ℕ) ≤ 2) hdist).trans (hk ▸ hd)⟩

end PreferentialAttachmentSeed.Remy
