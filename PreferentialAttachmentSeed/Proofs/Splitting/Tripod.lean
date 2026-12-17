/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Splitting.Defs
public import PreferentialAttachmentSeed.Proofs.Splitting.Trajectory
public import PreferentialAttachmentSeed.Proofs.Remy.Distance
public import BGW.StableTrees.MarchalLawTransport
public import BGW.StableTrees.MarchalLawRigidity

/-!
# Rémy growth at a branching point

The three branch embeddings determine a labelled tree and partition its edges. A graft extends
the embedding of the selected branch, and the colour law makes every edge equally likely.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff BGW.StableTrees
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner
open scoped Classical BigOperators

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.remyStateMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSingletonClass
  BGW.RandomGrowth.remyStateFinite

namespace PreferentialAttachmentSeed.Splitting

open Marchal

private theorem count_succ_eq (δ : ℕ → Fin 3) (k : ℕ) (c : Fin 3) :
    colourCount δ (k + 1) c = colourCount δ k c + if δ k = c then 1 else 0 := by
  unfold colourCount
  rw [Nat.count_succ]
  split <;> simp_all

private theorem count_congr_prefix (δ ε : ℕ → Fin 3) (k : ℕ)
    (h : ∀ j < k, δ j = ε j) (c : Fin 3) :
    colourCount δ k c = colourCount ε k c := by
  unfold colourCount
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right (fun hj => by rw [h j hj])

private theorem rank_lt (δ : ℕ → Fin 3) {k a : ℕ} (ha : a < k + 3) :
    rankOf δ a < colourCount δ k (branchOf δ a) + 2 := by
  by_cases h : a < 3
  · simp [rankOf, h]
  · have hj : a - 3 < k := by omega
    rw [rankOf, ite_eq_right h, branchOf, dite_eq_right h]
    have hh : colourCount δ (a - 3) (δ (a - 3)) <
        colourCount δ k (δ (a - 3)) :=
      by
        unfold colourCount
        exact @Nat.count_strict_mono (fun j => δ j = δ (a - 3))
          (fun _ => Classical.propDecidable _) _ _ rfl hj
    omega

private theorem branch_last (δ : ℕ → Fin 3) (k : ℕ) :
    branchOf δ (k + 3) = δ k := by
  simp [branchOf, show ¬k + 3 < 3 by omega]

private theorem rank_last (δ : ℕ → Fin 3) (k : ℕ) :
    rankOf δ (k + 3) = colourCount δ k (δ k) + 2 := by
  simp [rankOf, show ¬k + 3 < 3 by omega, Nat.add_comm]

/-- Three trees meeting at the common image of their distinguished vertices. -/
private structure Tripod {V : Type} {W : Fin 3 → Type}
    (T : SimpleGraph V) (B : (c : Fin 3) → SimpleGraph (W c)) (root : ∀ c, W c) where
  center : V
  branch : ∀ c, B c ↪g T
  center_eq : ∀ c, branch c (root c) = center
  meet : ∀ ⦃c d⦄, c ≠ d → ∀ ⦃x : W c⦄ ⦃y : W d⦄, branch c x = branch d y →
    branch c x = center
  cover : ∀ x : V, ∃ c y, branch c y = x

private theorem path_length_eq_dist {V : Type} {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} (p : T.Walk x y) (hp : p.IsPath) :
    p.length = T.dist x y := by
  obtain ⟨q, hq, hl⟩ := hT.connected.exists_path_of_dist x y
  rwa [hT.existsUnique_path x y |>.unique hp hq]

private theorem Tripod.dist_same {V : Type} {W : Fin 3 → Type}
    {T : SimpleGraph V} {B : (c : Fin 3) → SimpleGraph (W c)} {root : ∀ c, W c}
    (p : Tripod T B root) (hT : T.IsTree) {c : Fin 3} (hB : (B c).Connected) (x y : W c) :
    T.dist (p.branch c x) (p.branch c y) = (B c).dist x y := by
  obtain ⟨q, hq, hl⟩ := hB.exists_path_of_dist x y
  have hh := path_length_eq_dist hT (q.map (p.branch c).toHom)
    (hq.map (p.branch c).injective)
  rw [SimpleGraph.Walk.length_map, hl] at hh
  exact hh.symm

private theorem Tripod.dist_across {V : Type} {W : Fin 3 → Type}
    {T : SimpleGraph V} {B : (c : Fin 3) → SimpleGraph (W c)} {root : ∀ c, W c}
    (p : Tripod T B root) (hT : T.IsTree) {c d : Fin 3} (hcd : c ≠ d)
    (hc : (B c).Connected) (hd : (B d).Connected) (x : W c) (y : W d) :
    T.dist (p.branch c x) (p.branch d y) =
      (B c).dist x (root c) + (B d).dist y (root d) := by
  obtain ⟨q, hq, hql⟩ := hc.exists_path_of_dist x (root c)
  obtain ⟨r, hr, hrl⟩ := hd.exists_path_of_dist (root d) y
  let q' : T.Walk (p.branch c x) p.center :=
    (q.map (p.branch c).toHom).copy rfl (p.center_eq c)
  let r' : T.Walk p.center (p.branch d y) :=
    (r.map (p.branch d).toHom).copy (p.center_eq d) rfl
  have hq' : q'.IsPath := by simpa [q'] using hq.map (p.branch c).injective
  have hr' : r'.IsPath := by simpa [r'] using hr.map (p.branch d).injective
  have hnodup : (q'.append r').IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
    apply hq'.support_nodup.append (hr'.support_nodup.tail)
    intro z hqz hrz
    have hz : z ≠ p.center := by
      have hh := hr'.support_nodup
      rw [← r'.cons_tail_support] at hh
      exact fun he => (List.nodup_cons.mp hh).1 (he ▸ hrz)
    have hqrange : z ∈ Set.range (p.branch c) := by
      simp only [q', SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map,
        List.mem_map] at hqz
      obtain ⟨u, _, hu⟩ := hqz
      exact ⟨u, hu⟩
    have hrrange : z ∈ Set.range (p.branch d) := by
      have hz' := List.mem_of_mem_tail hrz
      simp only [r', SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map,
        List.mem_map] at hz'
      obtain ⟨v, _, hv⟩ := hz'
      exact ⟨v, hv⟩
    obtain ⟨u, hu⟩ := hqrange
    obtain ⟨v, hv⟩ := hrrange
    exact hz (hu ▸ p.meet hcd (hu.trans hv.symm))
  rw [← path_length_eq_dist hT _ hnodup, SimpleGraph.Walk.length_append]
  simp only [q', r', SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, hql, hrl]
  rw [SimpleGraph.dist_comm (u := root d)]


private theorem Tripod.edge_surjective {V : Type} {W : Fin 3 → Type}
    {T : SimpleGraph V} {B : (c : Fin 3) → SimpleGraph (W c)} {root : ∀ c, W c}
    (p : Tripod T B root) (hT : T.IsTree) (hB : ∀ c, (B c).Connected) (e : T.edgeSet) :
    ∃ c f, (p.branch c).mapEdgeSet f = e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨c, a, rfl⟩ := p.cover x
    obtain ⟨d, b, hb⟩ := p.cover y
    subst y
    have H (j : Fin 3) (u v : W j) (hadj : T.Adj (p.branch j u) (p.branch j v)) :
        ∃ f, (p.branch j).mapEdgeSet f =
          (⟨s(p.branch j u, p.branch j v), hadj⟩ : T.edgeSet) :=
      ⟨⟨s(u, v), (p.branch j).map_rel_iff.mp hadj⟩, rfl⟩
    by_cases hcd : c = d
    · subst d
      exact ⟨c, H c a b he⟩
    · have hsum := p.dist_across hT hcd (hB c) (hB d) a b
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr he] at hsum
      rcases (show (B c).dist a (root c) = 0 ∨ (B d).dist b (root d) = 0 by omega)
        with ha | hb
      · have hh : p.branch c a = p.branch d (root d) := by
          rw [(hB c).dist_eq_zero_iff.mp ha, p.center_eq, p.center_eq]
        obtain ⟨f, hf⟩ := H d (root d) b (hh ▸ he)
        refine ⟨d, f, hf.trans (Subtype.ext ?_)⟩
        exact congrArg (fun z => s(z, p.branch d b)) hh.symm
      · have hh : p.branch d b = p.branch c (root c) := by
          rw [(hB d).dist_eq_zero_iff.mp hb, p.center_eq, p.center_eq]
        obtain ⟨f, hf⟩ := H c a (root c) (hh ▸ he)
        refine ⟨c, f, hf.trans (Subtype.ext ?_)⟩
        exact congrArg (fun z => s(p.branch c a, z)) hh.symm

private theorem Tripod.edge_disjoint {V : Type} {W : Fin 3 → Type}
    {T : SimpleGraph V} {B : (c : Fin 3) → SimpleGraph (W c)} {root : ∀ c, W c}
    (p : Tripod T B root) {c d : Fin 3} (hcd : c ≠ d)
    (e : (B c).edgeSet) (f : (B d).edgeSet) :
    (p.branch c).mapEdgeSet e ≠ (p.branch d).mapEdgeSet f := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro h
    have heq : s(p.branch c x, p.branch c y) = Sym2.map (p.branch d) f.val :=
      congrArg Subtype.val h
    have hcenter (z : W c) (hz : z ∈ s(x, y)) : p.branch c z = p.center := by
      have hm : p.branch c z ∈ Sym2.map (p.branch d) f.val := by
        rw [← heq]
        exact Sym2.mem_map.mpr ⟨z, hz, rfl⟩
      obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hm
      exact p.meet hcd hv.symm
    exact (show (B c).Adj x y from he).ne ((p.branch c).injective
      ((hcenter x (Sym2.mem_mk_left _ _)).trans (hcenter y (Sym2.mem_mk_right _ _)).symm))

private theorem remyLabels_fin {n : ℕ} (T : LTree n) (i : Fin (n + 1)) :
    remyLabels T i = T.labels i := by
  simp [remyLabels, i.isLt]

private def IsTripod (δ : ℕ → Fin 3) (k : ℕ) (T : LTree (k + 2))
    {N : Fin 3 → ℕ} (B : (c : Fin 3) → LTree (N c)) : Prop :=
  ∃ p : Tripod T.G (fun c => (B c).G) (fun c => (B c).labels 0),
    ∀ a : Fin (k + 3),
      p.branch (branchOf δ a) (remyLabels (B (branchOf δ a)) (rankOf δ a)) = T.labels a

private theorem IsTripod.distance {δ : ℕ → Fin 3} {k : ℕ} {T : LTree (k + 2)}
    {N : Fin 3 → ℕ} {B : (c : Fin 3) → LTree (N c)}
    (h : IsTripod δ k T B) (a b : ℕ) (ha : a ≤ k + 2) (hb : b ≤ k + 2) :
    Remy.treeDist T a b = joinMatrix δ (fun c => Remy.treeDist (B c)) a b := by
  obtain ⟨p, hp⟩ := h
  have ha' : a < k + 3 := by omega
  have hb' : b < k + 3 := by omega
  have hl (i : ℕ) (hi : i < k + 3) :
      p.branch (branchOf δ i) (remyLabels (B (branchOf δ i)) (rankOf δ i)) =
        remyLabels T i := by
    rw [remyLabels_fin T ⟨i, hi⟩]
    exact hp ⟨i, hi⟩
  simp only [Remy.treeDist, joinMatrix]
  rw [← hl a ha', ← hl b hb']
  by_cases hab : branchOf δ a = branchOf δ b
  · rw [ite_eq_left hab, ← hab]
    exact p.dist_same T.tree (B _).tree.connected _ _
  · rw [ite_eq_right hab]
    simp only [remyLabels, Nat.zero_lt_succ, dite_eq_left]
    exact p.dist_across T.tree hab (B _).tree.connected (B _).tree.connected _ _

private def Tripod.vertexEquiv {V : Type} {W : Fin 3 → Type}
    {T : SimpleGraph V} {B : (c : Fin 3) → SimpleGraph (W c)} {root : ∀ c, W c}
    (p : Tripod T B root) : Option (Σ c, {x : W c // x ≠ root c}) ≃ V :=
  Equiv.ofBijective (fun z => z.elim p.center fun x => p.branch x.1 x.2.val) (by
    constructor
    · intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some b =>
          exact (b.2.property ((p.branch b.1).injective
            (hab.symm.trans (p.center_eq b.1).symm))).elim
      | some a =>
        cases b with
        | none =>
          exact (a.2.property ((p.branch a.1).injective
            (hab.trans (p.center_eq a.1).symm))).elim
        | some b =>
          obtain ⟨c, a⟩ := a
          obtain ⟨d, b⟩ := b
          change p.branch c a.val = p.branch d b.val at hab
          by_cases hcd : c = d
          · subst d
            have hh : a = b := Subtype.ext ((p.branch c).injective hab)
            subst b
            rfl
          · exact (a.property ((p.branch c).injective
              ((p.meet hcd hab).trans (p.center_eq c).symm))).elim
    · intro x
      obtain ⟨c, a, rfl⟩ := p.cover x
      by_cases ha : a = root c
      · exact ⟨none, ha ▸ (p.center_eq c).symm⟩
      · exact ⟨some ⟨c, a, ha⟩, rfl⟩)

private theorem Tripod.vertexEquiv_branch {V V' : Type} {W : Fin 3 → Type}
    {T : SimpleGraph V} {T' : SimpleGraph V'}
    {B : (c : Fin 3) → SimpleGraph (W c)} {root : ∀ c, W c}
    (p : Tripod T B root) (q : Tripod T' B root) (c : Fin 3) (x : W c) :
    (p.vertexEquiv.symm.trans q.vertexEquiv) (p.branch c x) = q.branch c x := by
  by_cases hx : x = root c
  · subst x
    rw [p.center_eq, q.center_eq]
    change q.vertexEquiv (p.vertexEquiv.symm (p.vertexEquiv none)) = q.vertexEquiv none
    rw [Equiv.symm_apply_apply]
  · let z : Option (Σ d, {y : W d // y ≠ root d}) := some ⟨c, x, hx⟩
    change q.vertexEquiv (p.vertexEquiv.symm (p.vertexEquiv z)) = q.vertexEquiv z
    rw [Equiv.symm_apply_apply]

private def Tripod.iso {V V' : Type} {W : Fin 3 → Type}
    {T : SimpleGraph V} {T' : SimpleGraph V'}
    {B : (c : Fin 3) → SimpleGraph (W c)} {root : ∀ c, W c}
    (p : Tripod T B root) (q : Tripod T' B root)
    (hT : T.IsTree) (hT' : T'.IsTree) (hB : ∀ c, (B c).Connected) : T ≃g T' where
  toEquiv := p.vertexEquiv.symm.trans q.vertexEquiv
  map_rel_iff' := by
    intro x y
    obtain ⟨c, a, rfl⟩ := p.cover x
    obtain ⟨d, b, rfl⟩ := p.cover y
    rw [p.vertexEquiv_branch q, p.vertexEquiv_branch q]
    by_cases hcd : c = d
    · subst d
      rw [(q.branch c).map_rel_iff, (p.branch c).map_rel_iff]
    · rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj,
        q.dist_across hT' hcd (hB c) (hB d), p.dist_across hT hcd (hB c) (hB d)]

private theorem IsTripod.unique {δ : ℕ → Fin 3} {k : ℕ} {T T' : LTree (k + 2)}
    {N : Fin 3 → ℕ} {B : (c : Fin 3) → LTree (N c)}
    (h : IsTripod δ k T B) (h' : IsTripod δ k T' B) : (⟦T⟧ : State (k + 2)) = ⟦T'⟧ := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  apply Quotient.sound
  refine ⟨⟨p.iso q T.tree T'.tree (fun c => (B c).tree.connected), fun i => ?_⟩⟩
  rw [← hp i, ← hq i]
  exact p.vertexEquiv_branch q _ _

private theorem edge_vertex_cases {m : ℕ} (x : Fin (m + 2)) :
    x = edgeNewLeaf m ∨ x = edgeMidpoint m ∨ ∃ u, x = edgeOld u := by
  refine Fin.lastCases (Or.inl rfl) (fun u => ?_) x
  exact Fin.lastCases (Or.inr (Or.inl rfl)) (fun v => Or.inr (Or.inr ⟨v, rfl⟩)) u

private theorem edge_old_injective {m : ℕ} : Function.Injective (edgeOld (m := m)) :=
  fun _ _ h => Fin.ext (congrArg (fun z : Fin (m + 2) => z.val) h)

private theorem edge_old_ne_mid {m : ℕ} (x : Fin m) : edgeOld x ≠ edgeMidpoint m := by
  intro h
  have hh : x.val = m := congrArg Fin.val h
  omega

private theorem edge_old_ne_new {m : ℕ} (x : Fin m) : edgeOld x ≠ edgeNewLeaf m := by
  intro h
  have hh : x.val = m + 1 := congrArg Fin.val h
  omega

private theorem edge_mid_ne_new {m : ℕ} : edgeMidpoint m ≠ edgeNewLeaf m := by
  intro h
  have hh : m = m + 1 := congrArg Fin.val h
  omega

private def extendBranch {m n : ℕ} (f : Fin m → Fin n) : Fin (m + 2) → Fin (n + 2) :=
  Fin.lastCases (edgeNewLeaf n) <|
    Fin.lastCases (edgeMidpoint n) (fun x => edgeOld (f x))

@[simp] private theorem extendBranch_old {m n : ℕ} (f : Fin m → Fin n) (x : Fin m) :
    extendBranch f (edgeOld x) = edgeOld (f x) := by
  change extendBranch f x.castSucc.castSucc = _
  simp [extendBranch]

@[simp] private theorem extendBranch_mid {m n : ℕ} (f : Fin m → Fin n) :
    extendBranch f (edgeMidpoint m) = edgeMidpoint n := by
  change extendBranch f (Fin.last m).castSucc = _
  simp [extendBranch]

@[simp] private theorem extendBranch_new {m n : ℕ} (f : Fin m → Fin n) :
    extendBranch f (edgeNewLeaf m) = edgeNewLeaf n := by
  change extendBranch f (Fin.last (m + 1)) = _
  simp [extendBranch]

private def extendGraftEmbedding {m n : ℕ} {B : SimpleGraph (Fin m)} {T : SimpleGraph (Fin n)}
    (f : B ↪g T) (e : B.edgeSet) :
    graftGraph B (.inl e) ↪g graftGraph T (.inl (f.mapEdgeSet e)) where
  toFun := extendBranch f
  inj' := by
    intro x y
    rcases edge_vertex_cases x with rfl | rfl | ⟨a, rfl⟩ <;>
      rcases edge_vertex_cases y with rfl | rfl | ⟨b, rfl⟩ <;>
      simp [edge_old_injective.eq_iff, f.injective.eq_iff, edge_old_ne_new,
        edge_old_ne_mid, edge_mid_ne_new, Ne.symm]
  map_rel_iff' := by
    intro x y
    change (graftGraph T (.inl (f.mapEdgeSet e))).Adj (extendBranch f x) (extendBranch f y) ↔ _
    rcases edge_vertex_cases x with rfl | rfl | ⟨a, rfl⟩ <;>
      rcases edge_vertex_cases y with rfl | rfl | ⟨b, rfl⟩ <;>
      simp [SimpleGraph.adj_comm (u := edgeNewLeaf m), SimpleGraph.adj_comm (u := edgeNewLeaf n),
        f.map_rel_iff, Sym2.mem_map, f.injective.eq_iff]
    intro _
    change s(f a, f b) ≠ Sym2.map f e.val ↔ _
    rw [← Sym2.map_mk, (Sym2.map.injective f.injective).ne_iff]

private def retainGraftEmbedding {m n : ℕ} {B : SimpleGraph (Fin m)} {T : SimpleGraph (Fin n)}
    (f : B ↪g T) (e : T.edgeSet) (h : ∀ b : B.edgeSet, f.mapEdgeSet b ≠ e) :
    B ↪g graftGraph T (.inl e) where
  toFun x := edgeOld (f x)
  inj' := edge_old_injective.comp f.injective
  map_rel_iff' := by
    intro a b
    change (graftGraph T (.inl e)).Adj (edgeOld (f a)) (edgeOld (f b)) ↔ _
    rw [graftGraph_inl_adj_old_old, f.map_rel_iff]
    refine ⟨And.left, fun hab => ⟨hab, fun he => ?_⟩⟩
    exact h ⟨s(a, b), hab⟩ (Subtype.ext he)

private theorem step_singleton_binary {k : ℕ} (T : LTree (k + 1))
    (hT : ∀ v, T.G.degree v = 1 ∨ T.G.degree v = 3)
    (h : (i : Finset.Iic k) → State (i.val + 1)) (hlast : h ⟨k, by simp⟩ = ⟦T⟧)
    (s : State (k + 2)) :
    remyStepKernel k h {s} =
      if ∃ e : T.G.edgeSet, (⟦graft T (.inl e)⟧ : State (k + 2)) = s
      then ((2 * k + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [remyStepKernel_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    hlast, step_two_binary k T hT]
  split
  · rename_i hs
    obtain ⟨e, he⟩ := hs
    have hh : {f : T.G.edgeSet | (⟦graft T (.inl f)⟧ : State (k + 2)) = s} = {e} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun hf => Sum.inl.inj (graft_state_injective T (hf.trans he.symm)), fun hfe => ?_⟩
      rwa [hfe]
    simp [hh]
  · rename_i hs
    have hh : {f : T.G.edgeSet | (⟦graft T (.inl f)⟧ : State (k + 2)) = s} = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr (fun f hf => hs ⟨f, hf⟩)
    simp [hh]

private theorem labelled_iso_of_heq {n n' : ℕ} (T : LTree n) (U : LTree n')
    (hn : n = n') (h : HEq (⟦T⟧ : State n) (⟦U⟧ : State n')) :
    ∃ e : T.G ≃g U.G, ∀ j, e (remyLabels T j) = remyLabels U j := by
  subst n'
  obtain ⟨⟨e, he⟩⟩ := Quotient.exact (eq_of_heq h)
  refine ⟨e, fun j => ?_⟩
  by_cases hj : j < n + 1
  · simpa only [remyLabels, hj, dite_eq_left] using he ⟨j, hj⟩
  · unfold remyLabels
    rw [dite_eq_right hj, dite_eq_right hj]
    exact he 0

private theorem remyLabels_graft_old {n : ℕ} (T : LTree n) (e : T.G.edgeSet)
    {i : ℕ} (hi : i < n + 1) :
    remyLabels (graft T (.inl e)) i = edgeOld (remyLabels T i) := by
  change remyLabels (graft T (.inl e)) ((⟨i, hi⟩ : Fin (n + 1)).castSucc) =
    edgeOld (remyLabels T (⟨i, hi⟩ : Fin (n + 1)))
  rw [remyLabels_fin, remyLabels_fin, graft_labels_old]

private theorem remyLabels_graft_last {n : ℕ} (T : LTree n) (e : T.G.edgeSet) :
    remyLabels (graft T (.inl e)) (n + 1) = edgeNewLeaf T.m := by
  simp only [remyLabels, Nat.lt_succ_self, dite_eq_left]
  exact graft_labels_last T (.inl e)

private theorem remyLabels_zero {n : ℕ} (T : LTree n) : remyLabels T 0 = T.labels 0 := by
  simp [remyLabels]

private theorem isTripod_graft {δ : ℕ → Fin 3} {k : ℕ} {T : LTree (k + 2)}
    {N : Fin 3 → ℕ} {B : (c : Fin 3) → LTree (N c + 1)}
    {B' : (c : Fin 3) → LTree (colourCount δ (k + 1) c + 1)}
    (p : Tripod T.G (fun c => (B c).G) (fun c => (B c).labels 0))
    (hp : ∀ a : Fin (k + 3),
      p.branch (branchOf δ a) (remyLabels (B (branchOf δ a)) (rankOf δ a)) = T.labels a)
    (hN : ∀ c, N c = colourCount δ k c)
    (e : (B (δ k)).G.edgeSet)
    (hstep : HEq (⟦graft (B (δ k)) (.inl e)⟧ : State (N (δ k) + 1 + 1))
      (⟦B' (δ k)⟧ : State (colourCount δ (k + 1) (δ k) + 1)))
    (hkeep : ∀ d, d ≠ δ k → HEq (⟦B d⟧ : State (N d + 1))
      (⟦B' d⟧ : State (colourCount δ (k + 1) d + 1))) :
    IsTripod δ (k + 1) (graft T (.inl ((p.branch (δ k)).mapEdgeSet e))) B' := by
  let E := (p.branch (δ k)).mapEdgeSet e
  have hdata (d : Fin 3) : ∃ f : (B' d).G ↪g (graft T (.inl E)).G,
      (∀ a < N d + 2,
        f (remyLabels (B' d) a) = edgeOld (p.branch d (remyLabels (B d) a))) ∧
      (∀ v, edgeOld v ∈ Set.range f ↔ v ∈ Set.range (p.branch d)) ∧
      (edgeMidpoint T.m ∈ Set.range f ↔ d = δ k) ∧
      (edgeNewLeaf T.m ∈ Set.range f ↔ d = δ k) ∧
      (d = δ k → f (remyLabels (B' d) (N d + 2)) = edgeNewLeaf T.m) := by
    by_cases hd : d = δ k
    · subst d
      have hn : colourCount δ (k + 1) (δ k) + 1 = N (δ k) + 1 + 1 := by
        simp [count_succ_eq, hN]
      obtain ⟨i, hi⟩ := labelled_iso_of_heq (B' (δ k)) _ hn hstep.symm
      let g := extendGraftEmbedding (p.branch (δ k)) e
      refine ⟨i.toEmbedding.trans g, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha
        change g (i (remyLabels (B' (δ k)) a)) = _
        rw [hi, remyLabels_graft_old _ _ ha]
        exact extendBranch_old _ _
      · intro v
        constructor
        · rintro ⟨x, hx⟩
          change extendBranch (p.branch (δ k)) (i x) = edgeOld v at hx
          rcases edge_vertex_cases (i x) with h | h | ⟨u, h⟩
          · rw [h, extendBranch_new] at hx
            exact (edge_old_ne_new v hx.symm).elim
          · rw [h, extendBranch_mid] at hx
            exact (edge_old_ne_mid v hx.symm).elim
          · rw [h, extendBranch_old] at hx
            exact ⟨u, edge_old_injective hx⟩
        · rintro ⟨u, rfl⟩
          refine ⟨i.symm (edgeOld u), ?_⟩
          change extendBranch (p.branch (δ k)) (i (i.symm (edgeOld u))) = _
          exact (congrArg (extendBranch (p.branch (δ k)))
            (i.apply_symm_apply (edgeOld u))).trans (extendBranch_old _ _)
      · refine iff_of_true ⟨i.symm (edgeMidpoint (B (δ k)).m), ?_⟩ rfl
        change extendBranch (p.branch (δ k)) (i (i.symm (edgeMidpoint _))) = _
        exact (congrArg (extendBranch (p.branch (δ k)))
          (i.apply_symm_apply (edgeMidpoint (B (δ k)).m))).trans (extendBranch_mid _)
      · refine iff_of_true ⟨i.symm (edgeNewLeaf (B (δ k)).m), ?_⟩ rfl
        change extendBranch (p.branch (δ k)) (i (i.symm (edgeNewLeaf _))) = _
        exact (congrArg (extendBranch (p.branch (δ k)))
          (i.apply_symm_apply (edgeNewLeaf (B (δ k)).m))).trans (extendBranch_new _)
      · intro _
        change g (i (remyLabels (B' (δ k)) (N (δ k) + 1 + 1))) = _
        rw [hi, remyLabels_graft_last]
        exact extendBranch_new _
    · have hn : colourCount δ (k + 1) d + 1 = N d + 1 := by
        simp [count_succ_eq, Ne.symm hd, hN]
      obtain ⟨i, hi⟩ := labelled_iso_of_heq (B' d) (B d) hn (hkeep d hd).symm
      let g := retainGraftEmbedding (p.branch d) E (fun f => p.edge_disjoint hd f e)
      refine ⟨i.toEmbedding.trans g, ?_, ?_, ?_, ?_, fun h => (hd h).elim⟩
      · intro a _
        change edgeOld (p.branch d (i (remyLabels (B' d) a))) = _
        rw [hi]
      · intro v
        constructor
        · rintro ⟨x, hx⟩
          exact ⟨i x, edge_old_injective hx⟩
        · rintro ⟨x, hx⟩
          refine ⟨i.symm x, ?_⟩
          change edgeOld (p.branch d (i (i.symm x))) = _
          rw [i.apply_symm_apply, hx]
      · refine iff_of_false ?_ hd
        rintro ⟨x, hx⟩
        exact edge_old_ne_mid (p.branch d (i x)) hx
      · refine iff_of_false ?_ hd
        rintro ⟨x, hx⟩
        exact edge_old_ne_new (p.branch d (i x)) hx
  choose f hlabels hold hmid hnew hlast using hdata
  refine ⟨⟨edgeOld p.center, f, ?_, ?_, ?_⟩, ?_⟩
  · intro d
    simpa only [remyLabels_zero, p.center_eq] using hlabels d 0 (by omega)
  · intro c d hcd x y hxy
    rcases edge_vertex_cases (f c x) with h | h | ⟨u, h⟩
    · exact (hcd (((hnew c).mp ⟨x, h⟩).trans ((hnew d).mp ⟨y, hxy.symm.trans h⟩).symm)).elim
    · exact (hcd (((hmid c).mp ⟨x, h⟩).trans ((hmid d).mp ⟨y, hxy.symm.trans h⟩).symm)).elim
    · obtain ⟨a, ha⟩ := (hold c u).mp ⟨x, h⟩
      obtain ⟨b, hb⟩ := (hold d u).mp ⟨y, hxy.symm.trans h⟩
      exact h.trans (congrArg edgeOld (ha.symm.trans (p.meet hcd (ha.trans hb.symm))))
  · intro z
    rcases edge_vertex_cases z with rfl | rfl | ⟨u, rfl⟩
    · exact ⟨δ k, (hnew _).mpr rfl⟩
    · exact ⟨δ k, (hmid _).mpr rfl⟩
    · obtain ⟨d, a, rfl⟩ := p.cover u
      exact ⟨d, (hold _ _).mpr ⟨a, rfl⟩⟩
  · intro a
    refine Fin.lastCases ?_ (fun u => ?_) a
    · change f (branchOf δ (k + 3)) (remyLabels (B' (branchOf δ (k + 3))) (rankOf δ (k + 3))) =
        (graft T (.inl E)).labels (Fin.last (k + 3))
      rw [branch_last, rank_last, ← hN, hlast _ rfl, graft_labels_last]
    · have hh := hlabels (branchOf δ u) (rankOf δ u) (by rw [hN]; exact rank_lt δ u.isLt)
      rw [hp u] at hh
      simpa only [Fin.val_castSucc, graft_labels_old] using hh


@[reducible] private def seedEdge : LTree 1 where
  m := 2
  G := ⊤
  tree := by
    have h := SimpleGraph.isTree_pathGraph_add_one 1
    rw [show (⊤ : SimpleGraph (Fin 2)) = SimpleGraph.pathGraph 2 by
      ext u v
      fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph]]
    exact h
  labels := Function.Embedding.refl _
  leaf := by
    intro v
    fin_cases v <;> simp [SimpleGraph.degree, SimpleGraph.neighborFinset, Finset.card_compl]
  branch := by
    intro v hv
    fin_cases v <;>
      simp [SimpleGraph.degree, SimpleGraph.neighborFinset, Finset.card_compl] at hv ⊢

private theorem seedEdge_state : (⟦seedEdge⟧ : State 1) = startState := rfl

private def seedPosition : seedEdge.G.edgeSet := ⟨s(0, 1), by
  change (0 : Fin 2) ≠ 1
  decide⟩

@[reducible] private def seedTripod : LTree 2 := graft seedEdge (.inl seedPosition)

private theorem seedPosition_eq (e : seedEdge.G.edgeSet) : e = seedPosition := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h : x ≠ y := (show seedEdge.G.Adj x y from he).ne
    apply Subtype.ext
    change s(x, y) = s((0 : Fin 2), 1)
    fin_cases x <;> fin_cases y <;> first | exact (h rfl).elim | rfl | exact Sym2.eq_swap

private theorem seed_label_last : seedTripod.labels 2 = edgeNewLeaf 2 :=
  graft_labels_last seedEdge (.inl seedPosition)

private theorem seed_label_old (u : Fin 2) : seedTripod.labels u.castSucc = edgeOld u :=
  graft_labels_old seedEdge (.inl seedPosition) u

private theorem seed_label_ne_center (c : Fin 3) : seedTripod.labels c ≠ edgeMidpoint 2 := by
  refine Fin.lastCases ?_ (fun u => ?_) c
  · rw [show Fin.last 2 = (2 : Fin 3) from rfl, seed_label_last]
    exact edge_mid_ne_new.symm
  · rw [seed_label_old]
    exact edge_old_ne_mid u

private theorem seed_center_adj (c : Fin 3) : seedTripod.G.Adj (edgeMidpoint 2) (seedTripod.labels c) := by
  refine Fin.lastCases ?_ (fun u => ?_) c
  · rw [show Fin.last 2 = (2 : Fin 3) from rfl, seed_label_last]
    exact graftGraph_inl_adj_mid_new _ _
  · rw [seed_label_old]
    apply (graftGraph_inl_adj_mid_old seedEdge.G seedPosition u).mpr
    change u ∈ s((0 : Fin 2), 1)
    fin_cases u
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _

private theorem zero_count (δ : ℕ → Fin 3) (c : Fin 3) : colourCount δ 0 c = 0 := by
  simp [colourCount]

private theorem isTripod_zero (δ : ℕ → Fin 3)
    (B : (c : Fin 3) → LTree (colourCount δ 0 c + 1)) :
    IsTripod δ 0 seedTripod B := by
  have he (c : Fin 3) : ∃ e : (B c).G ≃g seedEdge.G,
      ∀ a, e (remyLabels (B c) a) = remyLabels seedEdge a := by
    have hn : colourCount δ 0 c + 1 = 1 := by simp [zero_count]
    have haux {n : ℕ} (T : LTree n) (h : n = 1) :
        HEq (⟦T⟧ : State n) (⟦seedEdge⟧ : State 1) := by
      subst n
      exact heq_of_eq ((state_one_eq_start _).trans seedEdge_state.symm)
    exact labelled_iso_of_heq (B c) seedEdge hn (haux (B c) hn)
  choose i hi using he
  let f (c : Fin 3) : seedEdge.G ↪g seedTripod.G :=
    { toFun := fun x => if x = 0 then edgeMidpoint 2 else seedTripod.labels c
      inj' := by
        intro x y h
        have hn := seed_label_ne_center c
        fin_cases x <;> fin_cases y <;> simp_all [Fin.ext_iff]
      map_rel_iff' := by
        intro x y
        change seedTripod.G.Adj (if x = 0 then edgeMidpoint 2 else seedTripod.labels c)
          (if y = 0 then edgeMidpoint 2 else seedTripod.labels c) ↔ x ≠ y
        have ha := seed_center_adj c
        fin_cases x <;> fin_cases y <;> simp_all [Fin.ext_iff, ha.symm]
        exact seedTripod.G.irrefl }
  refine ⟨⟨edgeMidpoint 2, fun c => (i c).toEmbedding.trans (f c), ?_, ?_, ?_⟩, ?_⟩
  · intro c
    change f c (i c ((B c).labels 0)) = _
    rw [← remyLabels_zero, hi, remyLabels_zero]
    rfl
  · intro c d hcd x y hxy
    change (if i c x = 0 then edgeMidpoint 2 else seedTripod.labels c) =
      (if i d y = 0 then edgeMidpoint 2 else seedTripod.labels d) at hxy
    change (if i c x = 0 then edgeMidpoint 2 else seedTripod.labels c) = edgeMidpoint 2
    by_cases hx : i c x = 0
    · simp [hx]
    · by_cases hy : i d y = 0
      · simpa [hy] using hxy
      · have hh : seedTripod.labels c = seedTripod.labels d :=
          (ite_eq_right hx).symm.trans (hxy.trans (ite_eq_right hy))
        exact (hcd (seedTripod.labels.injective hh)).elim
  · intro x
    have at_leaf (c : Fin 3) : f c (i c ((i c).symm 1)) = seedTripod.labels c := by
      rw [(i c).apply_symm_apply]
      rfl
    rcases edge_vertex_cases x with rfl | rfl | ⟨u, rfl⟩
    · exact ⟨2, (i 2).symm 1, (at_leaf 2).trans seed_label_last⟩
    · refine ⟨0, (i 0).symm 0, ?_⟩
      change f 0 (i 0 ((i 0).symm 0)) = _
      rw [(i 0).apply_symm_apply]
      rfl
    · exact ⟨u.castSucc, (i u.castSucc).symm 1, (at_leaf u.castSucc).trans (seed_label_old u)⟩
  · intro a
    have ha : a.val < 3 := a.isLt
    have hbranch : branchOf δ a = a := by simp [branchOf, ha]
    have hrank : rankOf δ a = 1 := by simp [rankOf, ha]
    change f (branchOf δ a) (i (branchOf δ a) (remyLabels (B _) (rankOf δ a))) = _
    rw [hbranch, hrank, hi]
    rfl

private theorem IsTripod.representatives {δ : ℕ → Fin 3} {k : ℕ} {T : LTree (k + 2)}
    {N N' : Fin 3 → ℕ} {B : (c : Fin 3) → LTree (N c)} {B' : (c : Fin 3) → LTree (N' c)}
    (h : IsTripod δ k T B) (hN : ∀ c, N c = N' c)
    (hB : ∀ c, HEq (⟦B c⟧ : State (N c)) (⟦B' c⟧ : State (N' c))) :
    IsTripod δ k T B' := by
  obtain ⟨p, hp⟩ := h
  have he (c : Fin 3) := labelled_iso_of_heq (B' c) (B c) (hN c).symm (hB c).symm
  choose i hi using he
  refine ⟨⟨p.center, fun c => (i c).toEmbedding.trans (p.branch c), ?_, ?_, ?_⟩, ?_⟩
  · intro c
    change p.branch c (i c ((B' c).labels 0)) = _
    rw [← remyLabels_zero, hi, remyLabels_zero, p.center_eq]
  · intro c d hcd x y hxy
    exact p.meet hcd (x := i c x) (y := i d y) hxy
  · intro v
    obtain ⟨c, x, rfl⟩ := p.cover v
    refine ⟨c, (i c).symm x, ?_⟩
    change p.branch c (i c ((i c).symm x)) = _
    rw [(i c).apply_symm_apply]
  · intro a
    change p.branch (branchOf δ a) (i (branchOf δ a) (remyLabels (B' _) (rankOf δ a))) = _
    rw [hi, hp]

private theorem branch_rank_prefix {δ ε : ℕ → Fin 3} {k : ℕ}
    (h : ∀ j < k, δ j = ε j) (a : Fin (k + 3)) :
    branchOf δ a = branchOf ε a ∧ rankOf δ a = rankOf ε a := by
  constructor
  · unfold branchOf
    split
    · rfl
    · exact h _ (by have := a.isLt; omega)
  · unfold rankOf
    split
    · rfl
    · have hlt : a.val - 3 < k := by have := a.isLt; omega
      rw [h _ hlt, count_congr_prefix δ ε _ (fun j hj => h j (hj.trans hlt))]

private theorem isTripod_prefix {δ ε : ℕ → Fin 3} {k : ℕ} {T : LTree (k + 2)}
    {N : Fin 3 → ℕ} {B : (c : Fin 3) → LTree (N c)}
    (h : ∀ j < k, δ j = ε j) (hT : IsTripod δ k T B) : IsTripod ε k T B := by
  obtain ⟨p, hp⟩ := hT
  refine ⟨p, fun a => ?_⟩
  obtain ⟨hb, hr⟩ := branch_rank_prefix h a
  rw [← hb, ← hr, hp]

private abbrev Trajectory := (n : ℕ) → State (n + 1)
private abbrev Inputs := (ℕ → Fin 3) × (Fin 3 → Trajectory)

private def defaultState (n : ℕ) : State (n + 1) :=
  (Marchal.law (α := 2) one_lt_two le_rfl n).support_nonempty.some

private def branches (w : Inputs) (k : ℕ) (c : Fin 3) : LTree (colourCount w.1 k c + 1) :=
  remyRep (w.2 c (colourCount w.1 k c))

private theorem branches_state (w : Inputs) (k : ℕ) (c : Fin 3) :
    (⟦branches w k c⟧ : State (colourCount w.1 k c + 1)) = w.2 c (colourCount w.1 k c) :=
  Quotient.out_eq _

private def assemble (w : Inputs) (k : ℕ) : State (k + 2) :=
  if h : ∃ T : LTree (k + 2), IsTripod w.1 k T (branches w k) then ⟦h.choose⟧
  else defaultState (k + 1)

private theorem assemble_eq {w : Inputs} {k : ℕ} {T : LTree (k + 2)}
    (h : IsTripod w.1 k T (branches w k)) : assemble w k = ⟦T⟧ := by
  have hex : ∃ T, IsTripod w.1 k T (branches w k) := ⟨T, h⟩
  unfold assemble
  rw [dite_eq_left hex]
  exact IsTripod.unique hex.choose_spec h

private theorem count_mono (δ : ℕ → Fin 3) (c : Fin 3) :
    Monotone (fun k => colourCount δ k c) := by
  unfold colourCount
  exact @Nat.count_monotone (fun j => δ j = c) (fun _ => Classical.propDecidable _)

private theorem count_le (δ : ℕ → Fin 3) (c : Fin 3) (k : ℕ) :
    colourCount δ k c ≤ k := by
  unfold colourCount
  exact @Nat.count_le (fun j => δ j = c) (fun _ => Classical.propDecidable _) k

private abbrev Enriched (n : ℕ) :=
  (Fin (n - 1) → Fin 3) × (Fin 3 → (i : Fin n) → State (i.val + 1))

private def history (n : ℕ) (w : Inputs) : Enriched n :=
  (fun j => w.1 j, fun c i =>
    if i.val ≤ colourCount w.1 (n - 1) c then w.2 c i else defaultState i)

private theorem history_eq {n : ℕ} {w v : Inputs} :
    history n w = history n v ↔
      (∀ j < n - 1, w.1 j = v.1 j) ∧
        ∀ c i, i < n → i ≤ colourCount v.1 (n - 1) c → w.2 c i = v.2 c i := by
  constructor
  · intro h
    have hc (j : ℕ) (hj : j < n - 1) : w.1 j = v.1 j :=
      congrFun (congrArg Prod.fst h) ⟨j, hj⟩
    refine ⟨hc, fun c i hi hic => ?_⟩
    have he := congrFun (congrFun (congrArg Prod.snd h) c) (⟨i, hi⟩ : Fin n)
    simpa only [history, count_congr_prefix _ _ _ hc, hic, ite_eq_left] using he
  · rintro ⟨hc, hh⟩
    refine Prod.ext (funext fun j => hc j j.isLt) (funext fun c => funext fun i => ?_)
    change (if i.val ≤ colourCount w.1 (n - 1) c then w.2 c i else defaultState i) = _
    rw [count_congr_prefix _ _ _ hc]
    by_cases h : i.val ≤ colourCount v.1 (n - 1) c
    · simpa only [history, h, ite_eq_left] using hh c i i.isLt h
    · simp [history, h]

private theorem history_mono {i n : ℕ} (hin : i ≤ n) {w v : Inputs}
    (h : history n w = history n v) : history i w = history i v := by
  obtain ⟨hc, hh⟩ := history_eq.mp h
  have hin' : i - 1 ≤ n - 1 := Nat.sub_le_sub_right hin 1
  exact history_eq.mpr ⟨fun j hj => hc j (hj.trans_le hin'), fun c j hj hjc =>
    hh c j (hj.trans_le hin) (hjc.trans (count_mono _ _ hin'))⟩

private theorem history_measurable (n : ℕ) : Measurable (history n) := by
  have hprefix : Measurable (fun w : Inputs => (fun j : Fin (n - 1) => w.1 j)) :=
    measurable_pi_iff.mpr (fun j => (measurable_pi_apply j.val).comp measurable_fst)
  refine hprefix.prodMk (measurable_pi_iff.mpr fun c => measurable_pi_iff.mpr fun i => ?_)
  let test : Set (Fin (n - 1) → Fin 3) :=
    {d | i.val ≤ colourCount (fun j => if hj : j < n - 1 then d ⟨j, hj⟩ else 0) (n - 1) c}
  let S := (fun w : Inputs => (fun j : Fin (n - 1) => w.1 j)) ⁻¹' test
  have hs : MeasurableSet S := hprefix ((Set.to_countable test).measurableSet)
  have he (w : Inputs) : w ∈ S ↔ i.val ≤ colourCount w.1 (n - 1) c := by
    change i.val ≤ colourCount _ _ c ↔ _
    rw [count_congr_prefix _ w.1 _]
    intro j hj
    simp [hj]
  have heq : (fun w : Inputs => (history n w).2 c i) =
      S.piecewise (fun w => w.2 c i) (fun _ => defaultState i) := by
    funext w
    simp [Set.piecewise, he, history]
  change Measurable (fun w : Inputs => (history n w).2 c i)
  rw [heq]
  exact Measurable.piecewise hs ((measurable_pi_apply i.val).comp
    ((measurable_pi_apply c).comp measurable_snd)) measurable_const

private theorem dependent_apply_heq {A : Type} {B : A → Type} (f : ∀ a, B a)
    {a b : A} (h : a = b) : HEq (f a) (f b) := by
  subst b
  rfl

private theorem assemble_congr {k : ℕ} {w v : Inputs}
    (h : history (k + 1) w = history (k + 1) v) : assemble w k = assemble v k := by
  have haux {x y : Inputs} (h : history (k + 1) x = history (k + 1) y)
      (T : LTree (k + 2)) (hT : IsTripod x.1 k T (branches x k)) :
      IsTripod y.1 k T (branches y k) := by
    obtain ⟨hc, hh⟩ := history_eq.mp h
    simp only [Nat.add_sub_cancel] at hc hh
    apply (isTripod_prefix hc hT).representatives
    · intro c
      rw [count_congr_prefix _ _ _ hc]
    · intro c
      rw [branches_state, branches_state]
      have hN := count_congr_prefix _ _ _ hc c
      have htraj : x.2 c (colourCount y.1 k c) = y.2 c (colourCount y.1 k c) :=
        hh c _ (Nat.lt_succ_of_le (count_le _ _ _)) le_rfl
      exact (dependent_apply_heq (x.2 c) hN).trans (heq_of_eq htraj)
  by_cases hw : ∃ T, IsTripod w.1 k T (branches w k)
  · obtain ⟨T, hT⟩ := hw
    rw [assemble_eq hT, assemble_eq (haux h T hT)]
  · have hv : ¬∃ T, IsTripod v.1 k T (branches v k) :=
      fun ⟨T, hT⟩ => hw ⟨T, haux h.symm T hT⟩
    simp [assemble, hw, hv]

private def output (n : ℕ) (w : Inputs) : State (n + 1) :=
  match n with
  | 0 => startState
  | k + 1 => assemble w k

private theorem output_congr {n : ℕ} {w v : Inputs} (h : history n w = history n v) :
    output n w = output n v := by
  cases n
  · rfl
  · exact assemble_congr h

private theorem output_measurable (n : ℕ) : Measurable (output n) := by
  let f (z : Enriched n) : State (n + 1) :=
    if h : ∃ w, history n w = z then output n h.choose else defaultState n
  have he (w : Inputs) : f (history n w) = output n w := by
    have hex : ∃ v, history n v = history n w := ⟨w, rfl⟩
    unfold f
    rw [dite_eq_left hex]
    exact output_congr hex.choose_spec
  simpa only [Function.comp_def, he] using (measurable_of_countable f).comp (history_measurable n)

private def ValidTrajectory (ω : Trajectory) : Prop :=
  (∀ n, (ω n).IsBinary) ∧
  ∀ n, ∃ e : (remyRep (ω n)).G.edgeSet, (⟦graft (remyRep (ω n)) (.inl e)⟧ : State (n + 2)) =
    ω (n + 1)

private theorem ae_valid_trajectory : ∀ᵐ ω ∂remyProcessLaw, ValidTrajectory ω := by
  have ha (n : ℕ) (z : (i : Fin (n + 2)) → State (i.val + 1))
      (hz : remyHistoryLaw (n + 1) z = 0) :
      ∀ᵐ ω ∂remyProcessLaw, remyHistory (n + 1) ω ≠ z := by
    change ∀ᵐ ω ∂remyProcessLaw, ω ∉ remyHistory (n + 1) ⁻¹' {z}
    apply ae_iff.mpr
    simp only [not_not]
    change remyProcessLaw (remyHistory (n + 1) ⁻¹' {z}) = 0
    rw [← Measure.map_apply (measurable_remyHistory _) (measurableSet_singleton _),
      remyProcessLaw_map_history, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hz]
  have hall : ∀ᵐ ω ∂remyProcessLaw,
      ∀ n z, remyHistoryLaw (n + 1) z = 0 → remyHistory (n + 1) ω ≠ z := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro z
    by_cases hz : remyHistoryLaw (n + 1) z = 0
    · exact (ha n z hz).mono (fun _ h _ => h)
    · exact ae_of_all _ (fun _ h => (hz h).elim)
  filter_upwards [Remy.ae_isBinary, hall] with ω hb hpos
  refine ⟨hb, fun n => ?_⟩
  let T := remyRep (ω n)
  have heq : (⟦T⟧ : State (n + 1)) = ω n := Quotient.out_eq _
  have hb' : State.IsBinary (⟦T⟧ : State (n + 1)) := heq ▸ hb n
  by_contra hn
  have hstep : step (α := 2) one_lt_two le_rfl n (ω n) (ω (n + 1)) = 0 := by
    rw [← heq, step_two_binary n T hb']
    have hset : {e : T.G.edgeSet | (⟦graft T (.inl e)⟧ : State (n + 2)) = ω (n + 1)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun e he => hn ⟨e, he⟩)
    simp [hset]
  have hz : remyHistoryLaw (n + 1) (remyHistory (n + 1) ω) = 0 := by
    rw [remyHistoryLaw_succ_apply]
    change remyHistoryLaw n (Fin.init (remyHistory (n + 1) ω)) *
      step (α := 2) one_lt_two le_rfl n (ω n) (ω (n + 1)) = 0
    rw [hstep, mul_zero]
  exact hpos n _ hz rfl

private abbrev inputLaw (Q : Measure (ℕ → Fin 3)) : Measure Inputs :=
  Q.prod (Measure.pi fun _ : Fin 3 => remyProcessLaw)

private theorem ae_valid_inputs (Q : Measure (ℕ → Fin 3)) :
    ∀ᵐ w ∂inputLaw Q, ∀ c, ValidTrajectory (w.2 c) := by
  apply ae_all_iff.mpr
  intro c
  exact Measure.quasiMeasurePreserving_snd.ae
    (Measure.tendsto_eval_ae_ae (i := c) (μ := fun _ : Fin 3 => remyProcessLaw)
      ae_valid_trajectory)

private theorem tripod_at_next {w : Inputs} {k : ℕ} {T : LTree (k + 2)}
    (p : Tripod T.G (fun c => (branches w k c).G) (fun c => (branches w k c).labels 0))
    (hp : ∀ a : Fin (k + 3),
      p.branch (branchOf w.1 a) (remyLabels (branches w k (branchOf w.1 a)) (rankOf w.1 a)) =
        T.labels a)
    (e : (branches w k (w.1 k)).G.edgeSet)
    (he : (⟦graft (branches w k (w.1 k)) (.inl e)⟧ :
        State (colourCount w.1 k (w.1 k) + 1 + 1)) =
      w.2 (w.1 k) (colourCount w.1 k (w.1 k) + 1)) :
    IsTripod w.1 (k + 1) (graft T (.inl ((p.branch (w.1 k)).mapEdgeSet e))) (branches w (k + 1)) := by
  apply isTripod_graft p hp (fun _ => rfl) e
  · rw [he, branches_state]
    exact dependent_apply_heq (w.2 (w.1 k)) (by simp [count_succ_eq])
  · intro d hd
    rw [branches_state, branches_state]
    exact dependent_apply_heq (w.2 d) (by simp [count_succ_eq, Ne.symm hd])

private theorem exists_tripod_at {w : Inputs} (hw : ∀ c, ValidTrajectory (w.2 c)) (k : ℕ) :
    ∃ T : LTree (k + 2), IsTripod w.1 k T (branches w k) ∧ State.IsBinary (⟦T⟧ : State (k + 2)) := by
  induction k with
  | zero =>
    exact ⟨seedTripod, isTripod_zero _ _, graft_inl_binary seedEdge seedPosition startState_binary⟩
  | succ k ih =>
    obtain ⟨T, ⟨p, hp⟩, hT⟩ := ih
    obtain ⟨e, he⟩ := (hw (w.1 k)).2 (colourCount w.1 k (w.1 k))
    exact ⟨_, tripod_at_next p hp e he, graft_inl_binary T _ hT⟩

private theorem assemble_distances {w : Inputs} (hw : ∀ c, ValidTrajectory (w.2 c))
    (k a b : ℕ) (ha : a ≤ k + 2) (hb : b ≤ k + 2) :
    Remy.stateDist (output (k + 1) w) a b =
      joinMatrix w.1 (fun c => Remy.stateDist (w.2 c (colourCount w.1 k c))) a b := by
  obtain ⟨T, hT, _⟩ := exists_tripod_at hw k
  change Remy.stateDist (assemble w k) a b = _
  rw [assemble_eq hT, Remy.stateDist_mk, hT.distance a b ha hb]
  congr 1

private theorem history_eq_succ {k : ℕ} {w v : Inputs} :
    history (k + 1) v = history (k + 1) w ↔
      (∀ j < k, v.1 j = w.1 j) ∧
        ∀ c i, i ≤ colourCount w.1 k c → v.2 c i = w.2 c i := by
  rw [history_eq]
  simp only [Nat.add_sub_cancel]
  exact and_congr_right (fun _ => ⟨fun h c i hi =>
    h c i (Nat.lt_succ_of_le (hi.trans (count_le _ _ _))) hi, fun h c i _ hi => h c i hi⟩)

private theorem output_graft {w v : Inputs} {k : ℕ} {T : LTree (k + 2)}
    (p : Tripod T.G (fun c => (branches w k c).G) (fun c => (branches w k c).labels 0))
    (hp : ∀ a : Fin (k + 3),
      p.branch (branchOf w.1 a) (remyLabels (branches w k (branchOf w.1 a)) (rankOf w.1 a)) =
        T.labels a)
    (h : history (k + 1) v = history (k + 1) w)
    (e : (branches w k (v.1 k)).G.edgeSet)
    (he : (⟦graft (branches w k (v.1 k)) (.inl e)⟧ :
        State (colourCount w.1 k (v.1 k) + 1 + 1)) =
      v.2 (v.1 k) (colourCount w.1 k (v.1 k) + 1)) :
    output (k + 2) v = ⟦graft T (.inl ((p.branch (v.1 k)).mapEdgeSet e))⟧ := by
  obtain ⟨hc, hh⟩ := history_eq_succ.mp h
  have hN (d : Fin 3) := count_congr_prefix _ _ _ hc d
  have hpred : IsTripod v.1 (k + 1) (graft T (.inl ((p.branch (v.1 k)).mapEdgeSet e)))
      (branches v (k + 1)) := by
    have hlabels (a : Fin (k + 3)) :
        p.branch (branchOf v.1 a) (remyLabels (branches w k (branchOf v.1 a)) (rankOf v.1 a)) =
          T.labels a := by
      obtain ⟨hb, hr⟩ := branch_rank_prefix hc a
      rw [hb, hr, hp]
    apply isTripod_graft p hlabels (fun c => (hN c).symm) e
    · rw [he, branches_state]
      exact dependent_apply_heq (v.2 (v.1 k)) (by simp [count_succ_eq, hN])
    · intro d hd
      rw [branches_state, branches_state, ← hh d _ le_rfl]
      exact dependent_apply_heq (v.2 d) (by simp [count_succ_eq, hN, Ne.symm hd])
  exact assemble_eq hpred

private theorem graft_target_transfer {m n : ℕ} {T : LTree m} {U : LTree n}
    {s : State (m + 1)} {t : State (n + 1)}
    (hmn : m = n) (h : HEq (⟦T⟧ : State m) (⟦U⟧ : State n)) (hst : HEq s t)
    (hs : ∃ e : T.G.edgeSet, (⟦graft T (.inl e)⟧ : State (m + 1)) = s) :
    ∃ e : U.G.edgeSet, (⟦graft U (.inl e)⟧ : State (n + 1)) = t := by
  subst n
  obtain ⟨⟨i, hi⟩⟩ := Quotient.exact (eq_of_heq h)
  obtain ⟨e, he⟩ := hs
  exact ⟨i.mapEdgeSet e, (graft_congr i hi (.inl e)).symm.trans (he.trans (eq_of_heq hst))⟩

private theorem output_some_graft {w v : Inputs} {k : ℕ} {T : LTree (k + 2)}
    (p : Tripod T.G (fun c => (branches w k c).G) (fun c => (branches w k c).labels 0))
    (hp : ∀ a : Fin (k + 3),
      p.branch (branchOf w.1 a) (remyLabels (branches w k (branchOf w.1 a)) (rankOf w.1 a)) =
        T.labels a)
    (h : history (k + 1) v = history (k + 1) w)
    (hv : ValidTrajectory (v.2 (v.1 k))) :
    ∃ e : (branches w k (v.1 k)).G.edgeSet,
      (⟦graft (branches w k (v.1 k)) (.inl e)⟧ :
        State (colourCount w.1 k (v.1 k) + 1 + 1)) =
          v.2 (v.1 k) (colourCount w.1 k (v.1 k) + 1) ∧
      output (k + 2) v = ⟦graft T (.inl ((p.branch (v.1 k)).mapEdgeSet e))⟧ := by
  obtain ⟨hc, hh⟩ := history_eq_succ.mp h
  let c := v.1 k
  have hN := count_congr_prefix _ _ _ hc c
  have hT : HEq (⟦branches v k c⟧ : State (colourCount v.1 k c + 1))
      (⟦branches w k c⟧ : State (colourCount w.1 k c + 1)) := by
    rw [branches_state, branches_state, ← hh c _ le_rfl]
    exact dependent_apply_heq (v.2 c) hN
  obtain ⟨e, he⟩ := graft_target_transfer (congrArg (· + 1) hN) hT
    (dependent_apply_heq (v.2 c) (congrArg (· + 1) hN)) (hv.2 (colourCount v.1 k c))
  exact ⟨e, he, output_graft p hp h e he⟩

private theorem seed_step (h : (i : Finset.Iic 0) → State (i.val + 1))
    (s : State 2) :
    remyStepKernel 0 h {s} = if s = ⟦seedTripod⟧ then 1 else 0 := by
  have h0 : h ⟨0, by simp⟩ = ⟦seedEdge⟧ := (state_one_eq_start _).trans seedEdge_state.symm
  rw [step_singleton_binary seedEdge startState_binary h h0]
  have hseed : (∃ e : seedEdge.G.edgeSet, (⟦graft seedEdge (.inl e)⟧ : State 2) = s) ↔
        s = ⟦seedTripod⟧ := by
    constructor
    · rintro ⟨e, he⟩
      rw [seedPosition_eq e] at he
      exact he.symm
    · intro hs
      exact ⟨seedPosition, hs.symm⟩
  simp [hseed]

private def UrnTransitions (Q : Measure (ℕ → Fin 3)) : Prop :=
  ∀ (k : ℕ) (d : ℕ → Fin 3) (c : Fin 3), Q {δ | (∀ j < k, δ j = d j) ∧ δ k = c} =
    Q {δ | ∀ j < k, δ j = d j} *
      (((2 * colourCount d k c + 1 : ℕ) : ℝ≥0∞) / ((2 * k + 3 : ℕ) : ℝ≥0∞))

private theorem history_atom_mass (Q : Measure (ℕ → Fin 3)) (k : ℕ) (w : Inputs) :
    inputLaw Q {v | history (k + 1) v = history (k + 1) w} =
      Q {δ | ∀ j < k, δ j = w.1 j} *
        ∏ c : Fin 3, remyProcessLaw {ω | ∀ i ≤ colourCount w.1 k c, ω i = w.2 c i} := by
  have heq : {v | history (k + 1) v = history (k + 1) w} =
      {δ | ∀ j < k, δ j = w.1 j} ×ˢ
        Set.pi Set.univ (fun c : Fin 3 => {ω : Trajectory | ∀ i ≤ colourCount w.1 k c,
          ω i = w.2 c i}) := by
    ext v
    simp [history_eq_succ]
  rw [heq, Measure.prod_prod, Measure.pi_pi]

private theorem clock_atom_graft (Q : Measure (ℕ → Fin 3)) [IsProbabilityMeasure Q]
    (hQ : UrnTransitions Q) (k : ℕ) (w : Inputs) (c : Fin 3)
    (hw : ValidTrajectory (w.2 c)) (e : (branches w k c).G.edgeSet) :
    inputLaw Q {v | history (k + 1) v = history (k + 1) w ∧ v.1 k = c ∧
        v.2 c (colourCount w.1 k c + 1) =
          (⟦graft (branches w k c) (.inl e)⟧ : State (colourCount w.1 k c + 1 + 1))} =
      inputLaw Q {v | history (k + 1) v = history (k + 1) w} *
        ((2 * k + 3 : ℕ) : ℝ≥0∞)⁻¹ := by
  let N := colourCount w.1 k c
  let B := branches w k c
  let t : State (N + 1 + 1) := ⟦graft B (.inl e)⟧
  have hclock := @clock_step (Fin 3) _ (fun x y => Classical.propDecidable (x = y)) _ _
    (fun _ n => State (n + 1)) _ _ _ (fun _ => remyStepKernel) _
    (fun _ => startState) Q _ k w.1 w.2 c t
  change inputLaw Q {v | ((∀ j < k, v.1 j = w.1 j) ∧
      ∀ d i, i ≤ colourCount w.1 k d → v.2 d i = w.2 d i) ∧
      v.1 k = c ∧ v.2 c (N + 1) = t} =
      Q {δ | (∀ j < k, δ j = w.1 j) ∧ δ k = c} *
        (∏ d : Fin 3, remyProcessLaw {ω | ∀ i ≤ colourCount w.1 k d, ω i = w.2 d i}) *
        remyStepKernel N (fun i => w.2 c i) {t} at hclock
  have hB : State.IsBinary (⟦B⟧ : State (N + 1)) :=
    (branches_state w k c).symm ▸ hw.1 N
  have hlast : (fun i : Finset.Iic N => w.2 c i) ⟨N, by simp⟩ = ⟦B⟧ :=
    (branches_state w k c).symm
  have hstep : remyStepKernel N (fun i => w.2 c i) {t} = ((2 * N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [step_singleton_binary B hB _ hlast, ite_eq_left ⟨e, rfl⟩]
  have hset : {v : Inputs | history (k + 1) v = history (k + 1) w ∧
        v.1 k = c ∧ v.2 c (N + 1) = t} =
      {v | ((∀ j < k, v.1 j = w.1 j) ∧
        ∀ d i, i ≤ colourCount w.1 k d → v.2 d i = w.2 d i) ∧
        v.1 k = c ∧ v.2 c (N + 1) = t} := by
    ext v
    simp only [Set.mem_ofPred_eq, history_eq_succ]
  rw [hset, hclock, hQ, hstep, history_atom_mass]
  let D : ℝ≥0∞ := ((2 * N + 1 : ℕ) : ℝ≥0∞)
  let M : ℝ≥0∞ := ((2 * k + 3 : ℕ) : ℝ≥0∞)
  have hc : (D / M) * D⁻¹ = M⁻¹ := by
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel, one_mul]
    · change ((2 * N + 1 : ℕ) : ℝ≥0∞) ≠ 0
      positivity
    · exact ENNReal.natCast_ne_top _
  let A := Q {δ | ∀ j < k, δ j = w.1 j}
  let L := ∏ d : Fin 3, remyProcessLaw {ω | ∀ i ≤ colourCount w.1 k d, ω i = w.2 d i}
  change A * (D / M) * L * D⁻¹ = A * L * M⁻¹
  calc
    _ = A * L * ((D / M) * D⁻¹) := by ac_rfl
    _ = _ := by rw [hc]

private def observe (n : ℕ) (f : Enriched n) (i : Finset.Iic n) : State (i.val + 1) :=
  if h : ∃ w, history n w = f then output i h.choose else defaultState i

private theorem observe_history (n : ℕ) (w : Inputs) (i : Finset.Iic n) :
    observe n (history n w) i = output i w := by
  have h : ∃ v, history n v = history n w := ⟨w, rfl⟩
  rw [observe, dite_eq_left h]
  exact output_congr (history_mono (Finset.mem_Iic.mp i.property) h.choose_spec)

private theorem atom_transition (Q : Measure (ℕ → Fin 3)) [IsProbabilityMeasure Q]
    (hQ : UrnTransitions Q) (n : ℕ) (f : Enriched n) (t : State (n + 2)) :
    inputLaw Q {v | history n v = f ∧ output (n + 1) v = t} =
      inputLaw Q {v | history n v = f} * remyStepKernel n (observe n f) {t} := by
  by_cases hmass : inputLaw Q {v | history n v = f} = 0
  · have hle : inputLaw Q {v | history n v = f ∧ output (n + 1) v = t} ≤
        inputLaw Q {v | history n v = f} := measure_mono (fun _ h => h.1)
    rw [hmass, zero_mul]
    exact le_antisymm (hmass ▸ hle) bot_le
  obtain ⟨w, hw, hwvalid⟩ := ((frequently_ae_iff.mpr hmass).and_eventually (ae_valid_inputs Q)).exists
  subst f
  cases n with
  | zero =>
    rw [seed_step]
    have hseed (v : Inputs) : output 1 v = ⟦seedTripod⟧ :=
      assemble_eq (isTripod_zero _ _)
    simp_rw [hseed]
    by_cases ht : t = ⟦seedTripod⟧
    · subst t
      simp
    · simp [ht, Ne.symm ht]
  | succ k =>
    obtain ⟨T, hTrip, hT⟩ := exists_tripod_at hwvalid k
    have hlast : observe (k + 1) (history (k + 1) w) ⟨k + 1, by simp⟩ = ⟦T⟧ :=
      (observe_history _ _ _).trans (assemble_eq hTrip)
    rw [step_singleton_binary T hT _ hlast]
    obtain ⟨p, hp⟩ := hTrip
    by_cases htarget : ∃ E : T.G.edgeSet, (⟦graft T (.inl E)⟧ : State (k + 3)) = t
    · rw [ite_eq_left htarget]
      obtain ⟨E, hE⟩ := htarget
      obtain ⟨c, e, he⟩ := p.edge_surjective T.tree (fun d => (branches w k d).tree.connected) E
      have hEt : (⟦graft T (.inl ((p.branch c).mapEdgeSet e))⟧ : State (k + 3)) = t := by
        rw [he, hE]
      refine (measure_congr ?_).trans (clock_atom_graft Q hQ k w c (hwvalid c) e)
      filter_upwards [ae_valid_inputs Q] with v hv
      apply propext
      refine and_congr_right (fun h => ⟨?_, ?_⟩)
      · intro ht
        obtain ⟨e', he', ht'⟩ := output_some_graft p hp h (hv (v.1 k))
        have hedge : (p.branch (v.1 k)).mapEdgeSet e' = (p.branch c).mapEdgeSet e :=
          Sum.inl.inj (graft_state_injective T (ht'.symm.trans (ht.trans hEt.symm)))
        have hcolor : v.1 k = c := by
          by_contra hn
          exact p.edge_disjoint hn e' e hedge
        revert e' he' ht' hedge
        rw [hcolor]
        intro e' he' _ heq
        have hloc : e' = e := (p.branch c).mapEdgeSet.injective heq
        exact ⟨rfl, hloc ▸ he'.symm⟩
      · rintro ⟨hcolor, hloc⟩
        have haux (d : Fin 3) (hcd : v.1 k = d) (edge : (branches w k d).G.edgeSet)
            (hs : v.2 d (colourCount w.1 k d + 1) =
              (⟦graft (branches w k d) (.inl edge)⟧ : State (colourCount w.1 k d + 1 + 1))) :
            output (k + 2) v = ⟦graft T (.inl ((p.branch d).mapEdgeSet edge))⟧ := by
          subst d
          exact output_graft p hp h edge hs.symm
        exact (haux c hcolor e hloc).trans hEt
    · rw [ite_eq_right htarget, mul_zero]
      have hnull :
          {v | history (k + 1) v = history (k + 1) w ∧ output (k + 2) v = t} =ᵐ[inputLaw Q]
            (∅ : Set Inputs) := by
        filter_upwards [ae_valid_inputs Q] with v hv
        apply propext
        refine ⟨?_, fun h => h.elim⟩
        rintro ⟨h, ht⟩
        obtain ⟨e, _, he⟩ := output_some_graft p hp h (hv (v.1 k))
        exact htarget ⟨(p.branch (v.1 k)).mapEdgeSet e, he.symm.trans ht⟩
      rw [measure_congr hnull, measure_empty]

private theorem output_law (Q : Measure (ℕ → Fin 3)) [IsProbabilityMeasure Q]
    (hQ : UrnTransitions Q) : (inputLaw Q).map (fun w n => output n w) = remyProcessLaw := by
  apply map_eq_trajMeasure_of_enriched (E := fun n => State (n + 1)) (F := Enriched)
    remyStepKernel startState (inputLaw Q) output output_measurable history history_measurable observe
  · exact fun n => ae_of_all _ (observe_history n)
  · exact ae_of_all _ (fun _ => rfl)
  · exact atom_transition Q hQ

/-- Rémy's chain grown in the three branches at the first branching point: the branches are
independent copies of the chain, each one making a step when a new leaf falls in it. -/
theorem exists_tripod_coupling (Q : Measure (ℕ → Fin 3)) [IsProbabilityMeasure Q]
    (hQ : ∀ (k : ℕ) (d : ℕ → Fin 3) (c : Fin 3), Q {δ | (∀ j < k, δ j = d j) ∧ δ k = c} =
      Q {δ | ∀ j < k, δ j = d j} *
        (((2 * colourCount d k c + 1 : ℕ) : ℝ≥0∞) / ((2 * k + 3 : ℕ) : ℝ≥0∞))) :
    ∃ G : (ℕ → Fin 3) × (Fin 3 → (n : ℕ) → Marchal.State (n + 1)) →
        (n : ℕ) → Marchal.State (n + 1), Measurable G ∧
      (Q.prod (Measure.pi fun _ : Fin 3 => remyProcessLaw)).map G = remyProcessLaw ∧
      ∀ᵐ w ∂(Q.prod (Measure.pi fun _ : Fin 3 => remyProcessLaw)),
        ∀ k a b, a ≤ k + 2 → b ≤ k + 2 → Remy.stateDist (G w (k + 1)) a b =
          joinMatrix w.1 (fun c => Remy.stateDist (w.2 c (colourCount w.1 k c))) a b := by
  refine ⟨fun w n => output n w, measurable_pi_iff.mpr output_measurable, ?_, ?_⟩
  · exact output_law Q hQ
  · filter_upwards [ae_valid_inputs Q] with w hw
    exact assemble_distances hw

end PreferentialAttachmentSeed.Splitting
