/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Seed.Defs
public import BGW.RandomGrowth.RemyProcess

/-!
# Growth of the cut looptree

The two ends of the planted root stay distinct under the edge and corner growth coupling.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.remyStateMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSingletonClass
  BGW.RandomGrowth.remyStateFinite

namespace PreferentialAttachmentSeed

open BGW.StableTrees PlanePreferential

variable {n : ℕ}

private theorem edgeOld_injective {m : ℕ} :
    Function.Injective (Marchal.edgeOld (m := m)) :=
  fun _ _ h => Fin.ext (congrArg (fun v : Fin (m + 2) => v.val) h)

private theorem old_ne_mid {m : ℕ} (x : Fin m) :
    Marchal.edgeOld x ≠ Marchal.edgeMidpoint m := by
  intro h
  have hv : x.val = m := congrArg Fin.val h
  omega

private theorem old_ne_leaf {m : ℕ} (x : Fin m) :
    Marchal.edgeOld x ≠ Marchal.edgeNewLeaf m := by
  intro h
  have hv : x.val = m + 1 := congrArg Fin.val h
  omega

private def survivingEdge (T : Marchal.LTree n) (e : T.G.edgeSet)
    (d : {d : T.G.edgeSet // d ≠ e}) : (Marchal.graft T (.inl e)).G.edgeSet :=
  ⟨d.val.val.map Marchal.edgeOld, by
    obtain ⟨⟨d, hd⟩, hne⟩ := d
    induction d using Sym2.ind with
    | _ x y =>
      exact (Marchal.graftGraph_inl_adj_old_old T.G e x y).mpr
        ⟨hd, fun he => hne (Subtype.ext he)⟩⟩

private def splitEdge (T : Marchal.LTree n) (e : T.G.edgeSet) {x y : Fin T.m}
    (he : e.val = s(x, y)) : Option Bool → (Marchal.graft T (.inl e)).G.edgeSet
  | none => ⟨s(Marchal.edgeMidpoint T.m, Marchal.edgeNewLeaf T.m),
      Marchal.graftGraph_inl_adj_mid_new T.G e⟩
  | some false => ⟨s(Marchal.edgeOld x, Marchal.edgeMidpoint T.m),
      (Marchal.graftGraph_inl_adj_old_mid T.G e x).mpr (by rw [he]; exact Sym2.mem_mk_left x y)⟩
  | some true => ⟨s(Marchal.edgeMidpoint T.m, Marchal.edgeOld y),
      (Marchal.graftGraph_inl_adj_mid_old T.G e y).mpr
        (by rw [he]; exact Sym2.mem_mk_right x y)⟩

open scoped Classical in
private theorem card_edges (T : Marchal.LTree n) :
    Fintype.card T.G.edgeSet + 1 = T.m := by
  simpa only [SimpleGraph.edgeFinset_card, Fintype.card_fin] using
    T.tree.card_edgeFinset

private noncomputable def graftEdgeEquiv (T : Marchal.LTree n) (e : T.G.edgeSet) {x y : Fin T.m}
    (he : e.val = s(x, y)) :
    ({d : T.G.edgeSet // d ≠ e} ⊕ Option Bool) ≃ (Marchal.graft T (.inl e)).G.edgeSet := by
  classical
  let f := Sum.elim (survivingEdge T e) (splitEdge T e he)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · have hmem (d : {d : T.G.edgeSet // d ≠ e}) :
        Marchal.edgeMidpoint T.m ∉ (survivingEdge T e d).val := by
      change Marchal.edgeMidpoint T.m ∉ d.val.val.map Marchal.edgeOld
      induction d.val.val using Sym2.ind with
      | _ a b => simp [Sym2.mem_iff, Ne.symm, old_ne_mid]
    have hnew (b : Option Bool) : Marchal.edgeMidpoint T.m ∈ (splitEdge T e he b).val := by
      cases b with
      | none => exact Sym2.mem_mk_left _ _
      | some b => cases b
                  · exact Sym2.mem_mk_right _ _
                  · exact Sym2.mem_mk_left _ _
    have hne : x ≠ y := (T.G.mem_edgeSet.mp (he ▸ e.property)).ne
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have h := congrArg Subtype.val hab
        exact congrArg Sum.inl (Subtype.ext (Subtype.ext (Sym2.map.injective edgeOld_injective h)))
      | inr b =>
        have h : survivingEdge T e a = splitEdge T e he b := hab
        exact (hmem a (h ▸ hnew b)).elim
    | inr a =>
      cases b with
      | inl b =>
        have h : splitEdge T e he a = survivingEdge T e b := hab
        exact (hmem b (h ▸ hnew a)).elim
      | inr b =>
        have h : (splitEdge T e he a).val = (splitEdge T e he b).val :=
          congrArg Subtype.val hab
        let neighbor : Option Bool → Fin (T.m + 2)
          | none => Marchal.edgeNewLeaf T.m
          | some false => Marchal.edgeOld x
          | some true => Marchal.edgeOld y
        have heq (c : Option Bool) : (splitEdge T e he c).val =
            s(Marchal.edgeMidpoint T.m, neighbor c) := by
          rcases c with _ | (_ | _)
          · rfl
          · exact Sym2.eq_swap
          · rfl
        have hs := (heq a).symm.trans (h.trans (heq b))
        have hh : neighbor a = neighbor b := by
          rcases Sym2.eq_iff.mp hs with hab | hab
          · exact hab.2
          · exact hab.2.trans hab.1
        rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> first
        | rfl
        | exact (old_ne_leaf x hh).elim
        | exact (old_ne_leaf x hh.symm).elim
        | exact (old_ne_leaf y hh).elim
        | exact (old_ne_leaf y hh.symm).elim
        | exact (hne (edgeOld_injective hh)).elim
        | exact (hne (edgeOld_injective hh.symm)).elim
  · rw [Fintype.card_sum, Fintype.card_subtype_compl (fun d => d = e)]
    have h1 : Fintype.card {d : T.G.edgeSet // d = e} = 1 := by
      have edgeUnique : Unique {d : T.G.edgeSet // d = e} :=
        ⟨⟨e, rfl⟩, fun d => Subtype.ext d.property⟩
      exact Fintype.card_unique
    simp only [h1, Fintype.card_option, Fintype.card_bool]
    have hT := card_edges T
    have hS := card_edges (Marchal.graft T (.inl e))
    change Fintype.card (Marchal.graft T (.inl e)).G.edgeSet + 1 = T.m + 2 at hS
    have hn : 0 < Fintype.card T.G.edgeSet := Fintype.card_pos_iff.mpr ⟨e⟩
    omega

private theorem dist_map_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (e : G ≃g H) (u v : V) : H.dist (e u) (e v) ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist u v
  rw [← hp]
  simpa using SimpleGraph.dist_le (p.map e.toHom)

private theorem dist_iso_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (e : G ≃g H) (u v : V) : H.dist (e u) (e v) = G.dist u v := by
  have hH : H.IsTree := e.isTree_iff.mp hG
  apply le_antisymm (dist_map_le hG e u v)
  simpa using dist_map_le hH e.symm (e u) (e v)

private theorem remyProjection_congr {T T' : Marchal.LTree n} (e : T.G ≃g T'.G)
    (he : ∀ i, e (T.labels i) = T'.labels i) (i : Fin n) :
    e (remyProjection T i) = remyProjection T' i := by
  have hspan : ∀ x : Fin T.m, x ∈ remySpan T i → e x ∈ remySpan T' i := by
    intro x hx
    obtain ⟨j, k, hj, hk, hd⟩ := hx
    refine ⟨j, k, hj, hk, ?_⟩
    rw [← he j, ← he k, dist_iso_eq T.tree e, dist_iso_eq T.tree e,
      dist_iso_eq T.tree e]
    exact hd
  apply eq_remyProjection_of_forall_le (hspan _ (remyProjection_mem_remySpan T i))
  intro w hw
  let x := e.symm w
  have hx : x ∈ remySpan T i := by
    obtain ⟨j, k, hj, hk, hd⟩ := hw
    refine ⟨j, k, hj, hk, ?_⟩
    have hd' := hd
    rw [← he j, ← he k] at hd'
    have hd1 := dist_iso_eq T.tree e (T.labels j) x
    have hd2 := dist_iso_eq T.tree e x (T.labels k)
    have hd3 := dist_iso_eq T.tree e (T.labels j) (T.labels k)
    rw [e.apply_symm_apply] at hd1 hd2
    rw [← hd1, ← hd2, ← hd3]
    exact hd'
  calc
    T'.G.dist (e (remyProjection T i)) (T'.labels i.succ) =
        T.G.dist (remyProjection T i) (T.labels i.succ) := by
      rw [← he i.succ]
      exact dist_iso_eq T.tree e (remyProjection T i) (T.labels i.succ)
    _ ≤ T.G.dist x (T.labels i.succ) := dist_remyProjection_le T i hx
    _ = T'.G.dist w (T'.labels i.succ) := by
      rw [← dist_iso_eq T.tree e x (T.labels i.succ), he i.succ, e.apply_symm_apply]

private theorem corner_eq_of_address_index {t : PlaneTree} {c d : PlaneCorner t}
    (hv : c.1.1 = d.1.1) (hi : c.2.val = d.2.val) : c = d := by
  rcases c with ⟨v, i⟩
  rcases d with ⟨w, j⟩
  have h : v = w := Subtype.ext hv
  subst w
  exact congrArg (Sigma.mk v) (Fin.ext hi)

private theorem cycleVertex_shift_center (u : List ℕ) (j r : ℕ) :
    shiftAddress u j (cycleVertex u r) = cycleVertex u (if j < r then r + 1 else r) := by
  by_cases hr : r = 0
  · subst r
    simp [cycleVertex, shiftAddress_self]
  by_cases hj : j < r
  · have hle : j ≤ r - 1 := by omega
    simp [cycleVertex, hr, hj, shiftAddress_child, hle]
    omega
  · have hle : ¬j ≤ r - 1 := by omega
    simp [cycleVertex, hr, hj, shiftAddress_child, hle]

private theorem cycleVertex_shift_off_center {u v : List ℕ} (h : v ≠ u) (j r : ℕ) :
    shiftAddress u j (cycleVertex v r) = cycleVertex (shiftAddress u j v) r := by
  by_cases hr : r = 0 <;> simp [cycleVertex, hr, shiftAddress_append_child h]

private theorem next_cycle_index (d k : ℕ) (hk : k ≤ d) :
    (k + 1) % (d + 1) = if k = d then 0 else k + 1 := by
  by_cases he : k = d
  · simp [he]
  · simp [he, Nat.mod_eq_of_lt (show k + 1 < d + 1 by omega)]

private theorem next_cycle_index_survives {d j k : ℕ} (hj : j ≤ d) (hk : k ≤ d)
    (hne : k ≠ j) :
    ((if j < k then k + 1 else k) + 1) % (d + 2) =
      if j < (k + 1) % (d + 1) then (k + 1) % (d + 1) + 1 else (k + 1) % (d + 1) := by
  have hi : (if j < k then k + 1 else k) ≤ d + 1 := by split_ifs <;> omega
  rw [show d + 2 = (d + 1) + 1 from rfl, next_cycle_index _ _ hi, next_cycle_index _ _ hk]
  split_ifs <;> omega

private theorem next_cycle_index_second {d j : ℕ} (hj : j ≤ d) :
    (j + 1 + 1) % (d + 2) =
      if j < (j + 1) % (d + 1) then (j + 1) % (d + 1) + 1 else (j + 1) % (d + 1) := by
  rw [show d + 2 = (d + 1) + 1 from rfl, next_cycle_index _ _ (Nat.succ_le_succ hj),
    next_cycle_index _ _ hj]
  split_ifs <;> omega

private theorem cut_eqv_map {A B : Type} {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B) (hf : ∀ ⦃x y⦄, r x y → Relation.EqvGen s (f x) (f y))
    {x y : A} (h : Relation.EqvGen r x y) : Relation.EqvGen s (f x) (f y) := by
  induction h with
  | rel _ _ h => exact hf h
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

private theorem cutRel_congr {T T' : Marchal.LTree n} (f : T.G ≃g T'.G)
    (hf : ∀ i, f (T.labels i) = T'.labels i) {x y : Fin T.m} (h : cutRel T x y) :
    cutRel T' (f x) (f y) := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  exact ⟨i, hi, hf i.succ, remyProjection_congr f hf i⟩

private theorem isCut_congr {t : PlaneTree} {T T' : Marchal.LTree (n + 1)}
    (h : IsCut t T) (hT : T ≈ T') : IsCut t T' := by
  obtain ⟨g, ψ, hsurj, heq, hleft, hright, hends⟩ := h
  obtain ⟨⟨f, hf⟩⟩ := hT
  let ε : T.G.edgeSet ≃ T'.G.edgeSet :=
    { toFun := fun e => ⟨e.val.map f, f.map_mem_edgeSet_iff.mpr e.property⟩
      invFun := fun e => ⟨e.val.map f.symm, f.symm.map_mem_edgeSet_iff.mpr e.property⟩
      left_inv := by
        intro e
        apply Subtype.ext
        change (e.val.map f).map f.symm = e.val
        rw [Sym2.map_map, show (⇑f.symm) ∘ (⇑f) = id from funext f.symm_apply_apply,
          Sym2.map_id, id_eq]
      right_inv := by
        intro e
        apply Subtype.ext
        change (e.val.map f.symm).map f = e.val
        rw [Sym2.map_map, show (⇑f) ∘ (⇑f.symm) = id from funext f.apply_symm_apply,
          Sym2.map_id, id_eq] }
  have hf' (i) : f.symm (T'.labels i) = T.labels i := by rw [← hf, f.symm_apply_apply]
  refine ⟨g ∘ f.symm, ε.symm.trans ψ, hsurj.comp f.symm.surjective, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [Function.comp_apply, Function.comp_apply, heq]
    constructor
    · intro h
      simpa only [f.apply_symm_apply] using
        cut_eqv_map f (fun {_ _} h => .rel _ _ (cutRel_congr f hf h)) h
    · exact cut_eqv_map f.symm (fun {_ _} h => .rel _ _ (cutRel_congr f.symm hf' h))
  · simpa only [Function.comp_apply, hf'] using hleft
  · simpa only [Function.comp_apply, hf'] using hright
  · intro e
    obtain ⟨d, rfl⟩ := ε.surjective e
    change (d.val.map f).map (g ∘ f.symm) =
      s(cutBefore t (ψ (ε.symm (ε d))), cutAfter t (ψ (ε.symm (ε d))))
    rw [ε.symm_apply_apply, Sym2.map_map, ← hends]
    congr 1
    exact funext (fun x => congrArg g (f.symm_apply_apply x))

private theorem leaf_vertex_address (v : PlaneTree.leaf.Vertex) : v.1 = [] := by
  have hc : Fintype.card (LoopPrimePoint PlaneTree.leaf) = 1 := by simp [card_loopPrimePoint]
  have hs := Fintype.card_le_one_iff_subsingleton.mp hc.le
  exact congrArg (fun x : LoopPrimePoint PlaneTree.leaf => x.val.1)
    (hs.allEq ⟨v⟩ ⟨⟨[], PlaneTree.isVertex_nil _⟩⟩)

private theorem isCut_one (T : Marchal.LTree 1) : IsCut PlaneTree.leaf T := by
  classical
  have hm : T.m = 2 := by
    have hlo := Fintype.card_le_of_injective T.labels T.labels.injective
    have hhi := T.m_le_two_mul
    simp only [Fintype.card_fin] at hlo
    omega
  let labels : Fin 2 ≃ Fin T.m := Equiv.ofBijective T.labels
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨T.labels.injective, by simp [hm]⟩)
  have hcases (i : Fin 2) : i = 0 ∨ i = 1 := by
    have := i.isLt
    simp only [Fin.ext_iff]
    omega
  let g : Fin T.m → CutPoint PlaneTree.leaf := fun x => .inl (decide (labels.symm x = 1))
  have hg : Function.Injective g := by
    intro x y h
    apply labels.symm.injective
    have h' := Sum.inl.inj h
    change decide (labels.symm x = (1 : Fin 2)) =
      decide (labels.symm y = (1 : Fin 2)) at h'
    rcases hcases (labels.symm x) with hx | hx <;>
      rcases hcases (labels.symm y) with hy | hy <;>
      rw [hx, hy] at h' ⊢ <;> contradiction
  have hleft : g (T.labels 0) = .inl false := by
    change Sum.inl (decide (labels.symm (labels 0) = 1)) = _
    rw [labels.symm_apply_apply]
    rfl
  have hright : g (T.labels 1) = .inl true := by
    change Sum.inl (decide (labels.symm (labels 1) = 1)) = _
    rw [labels.symm_apply_apply]
    rfl
  have hψ : Fintype.card T.G.edgeSet = Fintype.card (PlaneCorner PlaneTree.leaf) := by
    have he := card_edges T
    have he := he.trans hm
    simp only [card_planeCorner, PlaneTree.size_leaf]
    omega
  let ψ := Fintype.equivOfCardEq hψ
  refine ⟨g, ψ, ?_, ?_, hleft, hright, ?_⟩
  · rintro (b | v)
    · cases b
      · exact ⟨T.labels 0, hleft⟩
      · exact ⟨T.labels 1, hright⟩
    · exact (v.property (leaf_vertex_address v.val)).elim
  · intro x y
    constructor
    · intro h
      rw [hg h]
      exact .refl _
    · intro h
      induction h with
      | rel _ _ h =>
        obtain ⟨i, hi, _, _⟩ := h
        have := i.isLt
        omega
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · intro e
    have hv := leaf_vertex_address (ψ e).1
    have hd : childCount PlaneTree.leaf (ψ e).1.1 = 0 :=
      (congrArg (childCount PlaneTree.leaf) hv).trans rfl
    have hi : (ψ e).2.val = 0 := by
      have := (ψ e).2.isLt
      omega
    have hb : cutBefore PlaneTree.leaf (ψ e) = .inl false := by
      simp [cutBefore, hv, hi, cycleVertex]
    have ha : cutAfter PlaneTree.leaf (ψ e) = .inl true := by
      have hd' : childCount PlaneTree.leaf [] = 0 := rfl
      simp [cutAfter, hv, hd', cycleVertex, Nat.mod_one]
    rw [hb, ha]
    obtain ⟨ed, he⟩ := e
    induction ed using Sym2.ind with
    | _ x y =>
      have hxy := (T.G.mem_edgeSet.mp he).ne
      obtain ⟨i, rfl⟩ := labels.surjective x
      obtain ⟨j, rfl⟩ := labels.surjective y
      have hij : i ≠ j := fun h => hxy (congrArg labels h)
      rw [Sym2.map_mk]
      change s(g (T.labels i), g (T.labels j)) = _
      rcases hcases i with rfl | rfl <;> rcases hcases j with rfl | rfl
      · exact (hij rfl).elim
      · exact congrArg₂ Sym2.mk hleft hright
      · exact (congrArg₂ Sym2.mk hright hleft).trans Sym2.eq_swap
      · exact (hij rfl).elim

/-- Encode each cut point by its address and a flag for the right end. -/
private def cutCode {t : PlaneTree} : CutPoint t → Bool × List ℕ
  | .inl b => (b, [])
  | .inr v => (false, v.val.val)

private theorem cutCode_injective (t : PlaneTree) : Function.Injective (@cutCode t) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (congrArg Prod.fst h)
  · exact (b.property (congrArg Prod.snd h).symm).elim
  · exact (a.property (congrArg Prod.snd h)).elim
  · exact congrArg Sum.inr (Subtype.ext (Subtype.ext (congrArg Prod.snd h)))

private def nextAt (t : PlaneTree) (c : PlaneCorner t) : ℕ :=
  (c.2.val + 1) % (childCount t c.1.1 + 1)

private theorem cutCode_before (t : PlaneTree) (c : PlaneCorner t) :
    cutCode (cutBefore t c) = (false, cycleVertex c.1.1 c.2) := by
  unfold cutBefore
  split_ifs with h
  · exact congrArg ((false, ·)) h.symm
  · rfl

private theorem cutCode_after (t : PlaneTree) (c : PlaneCorner t) :
    cutCode (cutAfter t c) =
      (decide (cycleVertex c.1.1 (nextAt t c) = []), cycleVertex c.1.1 (nextAt t c)) := by
  unfold cutAfter nextAt
  split_ifs with h <;> simp [cutCode, h]

private theorem shiftAddress_nil_iff (u : List ℕ) (j : ℕ) (v : List ℕ) :
    shiftAddress u j v = [] ↔ v = [] := by
  have hn : shiftAddress u j [] = [] := by simp [shiftAddress]
  exact ⟨fun h => shiftAddress_injective u j (h.trans hn.symm),
    fun h => h ▸ hn⟩

private def shiftCutPoint (t : PlaneTree) (c : PlaneCorner t) : CutPoint t → CutPoint (planeGraft t c)
  | .inl b => .inl b
  | .inr v => .inr ⟨⟨shiftAddress c.1.1 c.2 v.val.val,
      isVertex_planeGraft_shiftAddress t c v.val.property⟩,
      (shiftAddress_nil_iff _ _ _).not.mpr v.property⟩

private def newCutPoint (t : PlaneTree) (c : PlaneCorner t) : CutPoint (planeGraft t c) :=
  .inr ⟨⟨c.1.1 ++ [c.2.val], (isLeaf_planeGraft t c).isVertex⟩, by simp⟩

private theorem cutCode_shift (t : PlaneTree) (c : PlaneCorner t) (p : CutPoint t) :
    cutCode (shiftCutPoint t c p) =
      ((cutCode p).1, shiftAddress c.1.1 c.2 (cutCode p).2) := by
  cases p
  · simp [shiftCutPoint, cutCode, shiftAddress]
  · rfl

private theorem shiftCutPoint_injective (t : PlaneTree) (c : PlaneCorner t) :
    Function.Injective (shiftCutPoint t c) := by
  intro p q hpq
  have h := congrArg cutCode hpq
  rw [cutCode_shift, cutCode_shift, Prod.mk.injEq] at h
  exact cutCode_injective t (Prod.ext h.1 (shiftAddress_injective _ _ h.2))

private theorem shiftCutPoint_ne_new (t : PlaneTree) (c : PlaneCorner t) (p : CutPoint t) :
    shiftCutPoint t c p ≠ newCutPoint t c := by
  intro h
  have h' := congrArg cutCode h
  rw [cutCode_shift] at h'
  exact shiftAddress_ne_insert _ _ _ (congrArg Prod.snd h')

private theorem shift_or_new (t : PlaneTree) (c : PlaneCorner t)
    (p : CutPoint (planeGraft t c)) :
    (∃ q, shiftCutPoint t c q = p) ∨ newCutPoint t c = p := by
  rcases p with b | v
  · exact Or.inl ⟨.inl b, rfl⟩
  · obtain ⟨o, ho⟩ := (pointGraftEquiv t c).surjective ⟨v.val⟩
    have h := (pointGraftEquiv_address t c o).symm.trans
      (congrArg (fun x : LoopPrimePoint (planeGraft t c) => x.val.val) ho)
    cases o with
    | none => exact Or.inr (congrArg Sum.inr (Subtype.ext (Subtype.ext h)))
    | some q =>
      have hq : q.val.val ≠ [] := fun he => v.property (h.symm.trans ((shiftAddress_nil_iff _ _ _).mpr he))
      exact Or.inl ⟨.inr ⟨q.val, hq⟩, congrArg Sum.inr (Subtype.ext (Subtype.ext h))⟩

private theorem cutBefore_shift_of_address {t : PlaneTree} (c d : PlaneCorner t)
    (d' : PlaneCorner (planeGraft t c))
    (h : cycleVertex d'.1.1 d'.2 = shiftAddress c.1.1 c.2 (cycleVertex d.1.1 d.2)) :
    cutBefore (planeGraft t c) d' = shiftCutPoint t c (cutBefore t d) := by
  apply cutCode_injective
  rw [cutCode_shift, cutCode_before, cutCode_before, h]

private theorem cutAfter_shift_of_address {t : PlaneTree} (c d : PlaneCorner t)
    (d' : PlaneCorner (planeGraft t c))
    (h : cycleVertex d'.1.1 (nextAt _ d') =
      shiftAddress c.1.1 c.2 (cycleVertex d.1.1 (nextAt _ d))) :
    cutAfter (planeGraft t c) d' = shiftCutPoint t c (cutAfter t d) := by
  apply cutCode_injective
  simp only [cutCode_shift, cutCode_after, h, shiftAddress_nil_iff]

private theorem cutBefore_new_of_address {t : PlaneTree} (c : PlaneCorner t)
    (d : PlaneCorner (planeGraft t c))
    (h : cycleVertex d.1.1 d.2 = c.1.1 ++ [c.2.val]) :
    cutBefore (planeGraft t c) d = newCutPoint t c := by
  apply cutCode_injective
  rw [cutCode_before, h]
  rfl

private theorem cutAfter_new_of_address {t : PlaneTree} (c : PlaneCorner t)
    (d : PlaneCorner (planeGraft t c))
    (h : cycleVertex d.1.1 (nextAt _ d) = c.1.1 ++ [c.2.val]) :
    cutAfter (planeGraft t c) d = newCutPoint t c := by
  apply cutCode_injective
  rw [cutCode_after, h]
  simp [cutCode, newCutPoint]

private theorem cut_old_ends (t : PlaneTree) (c : PlaneCorner t)
    (d : {d : PlaneCorner t // d ≠ c}) :
    let d' := cornerGraftEquiv t c (.inl d)
    cutBefore (planeGraft t c) d' = shiftCutPoint t c (cutBefore t d.val) ∧
      cutAfter (planeGraft t c) d' = shiftCutPoint t c (cutAfter t d.val) := by
  classical
  intro d'
  have hv := congrArg Prod.fst (cornerGraftEquiv_old t c d)
  have hi := congrArg Prod.snd (cornerGraftEquiv_old t c d)
  change d'.1.1 = shiftAddress c.1.1 c.2 d.val.1.1 at hv
  change d'.2.val = (if d.val.1.1 = c.1.1 ∧ c.2.val < d.val.2.val
    then d.val.2.val + 1 else d.val.2.val) at hi
  refine ⟨cutBefore_shift_of_address c d.val d' ?_, cutAfter_shift_of_address c d.val d' ?_⟩
  · by_cases h : d.val.1.1 = c.1.1
    · simp only [h, true_and] at hi
      simp only [hv, hi, h, shiftAddress_self, cycleVertex_shift_center]
    · simp only [hv, hi, h, false_and, ite_false, cycleVertex_shift_off_center h]
  · unfold nextAt
    by_cases h : d.val.1.1 = c.1.1
    · have hj := Nat.le_of_lt_succ c.2.isLt
      have hk := Nat.le_of_lt_succ d.val.2.isLt
      have hne : d.val.2.val ≠ c.2.val :=
        fun he => d.property (corner_eq_of_address_index h he)
      simp only [h] at hk
      simp only [h, true_and] at hi
      simp only [hv, hi, h, shiftAddress_self, childCount_planeGraft_center,
        cycleVertex_shift_center]
      rw [next_cycle_index_survives hj hk hne]
    · simp only [hv, hi, h, false_and, ite_false, childCount_planeGraft_shift t c h,
        cycleVertex_shift_off_center h]

private theorem cut_leaf_ends (t : PlaneTree) (c : PlaneCorner t) :
    let d := cornerGraftEquiv t c (.inr none)
    cutBefore (planeGraft t c) d = newCutPoint t c ∧
      cutAfter (planeGraft t c) d = newCutPoint t c := by
  intro d
  have hv : d.1.1 = c.1.1 ++ [c.2.val] :=
    congrArg Prod.fst (cornerGraftEquiv_new_leaf t c)
  have hi : d.2.val = 0 := congrArg Prod.snd (cornerGraftEquiv_new_leaf t c)
  have hl := isLeaf_planeGraft t c
  change (planeGraft t c).fringe? (c.1.1 ++ [c.2.val]) = some PlaneTree.leaf at hl
  refine ⟨cutBefore_new_of_address c d ?_, cutAfter_new_of_address c d ?_⟩
  · simp [hv, hi, cycleVertex]
  · simp [nextAt, hv, hi, childCount, hl, PlaneTree.leaf, PlaneTree.rootDegree, cycleVertex]

private theorem cut_first_ends (t : PlaneTree) (c : PlaneCorner t) :
    let d := cornerGraftEquiv t c (.inr (some false))
    cutBefore (planeGraft t c) d = shiftCutPoint t c (cutBefore t c) ∧
      cutAfter (planeGraft t c) d = newCutPoint t c := by
  intro d
  have hv : d.1.1 = c.1.1 := congrArg Prod.fst (cornerGraftEquiv_new_first t c)
  have hi : d.2.val = c.2.val := congrArg Prod.snd (cornerGraftEquiv_new_first t c)
  refine ⟨cutBefore_shift_of_address c c d ?_, cutAfter_new_of_address c d ?_⟩
  · simp [hv, hi, cycleVertex_shift_center]
  · have hj := c.2.isLt
    unfold nextAt
    simp only [hv, hi, childCount_planeGraft_center]
    rw [Nat.mod_eq_of_lt (by omega)]
    simp [cycleVertex]

private theorem cut_second_ends (t : PlaneTree) (c : PlaneCorner t) :
    let d := cornerGraftEquiv t c (.inr (some true))
    cutBefore (planeGraft t c) d = newCutPoint t c ∧
      cutAfter (planeGraft t c) d = shiftCutPoint t c (cutAfter t c) := by
  intro d
  have hv : d.1.1 = c.1.1 := congrArg Prod.fst (cornerGraftEquiv_new_second t c)
  have hi : d.2.val = c.2.val + 1 := congrArg Prod.snd (cornerGraftEquiv_new_second t c)
  refine ⟨cutBefore_new_of_address c d ?_, cutAfter_shift_of_address c c d ?_⟩
  · simp [hv, hi, cycleVertex]
  · unfold nextAt
    simp only [hv, hi, childCount_planeGraft_center]
    rw [next_cycle_index_second (Nat.le_of_lt_succ c.2.isLt), cycleVertex_shift_center]

private theorem cutRel_graft_old {T : Marchal.LTree (n + 1)} (e : T.G.edgeSet)
    {x y : Fin T.m} (h : cutRel T x y) :
    cutRel (Marchal.graft T (.inl e)) (Marchal.edgeOld x) (Marchal.edgeOld y) := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  refine ⟨i.castSucc, hi, ?_, (remyProjection_graft_castSucc T e i).symm⟩
  change _ = (Marchal.graft T (.inl e)).labels i.succ.castSucc
  rw [Marchal.graft_labels_old]

private theorem cutRel_graft_leaf {T : Marchal.LTree (n + 1)} (e : T.G.edgeSet) :
    cutRel (Marchal.graft T (.inl e)) (Marchal.edgeNewLeaf T.m) (Marchal.edgeMidpoint T.m) := by
  refine ⟨Fin.last (n + 1), Nat.succ_pos _, ?_, (remyProjection_graft_last T e).symm⟩
  change _ = (Marchal.graft T (.inl e)).labels (Fin.last (n + 2))
  rw [Marchal.graft_labels_last]

private theorem cutRel_graft_cases {T : Marchal.LTree (n + 1)} (e : T.G.edgeSet)
    {x y : Fin (T.m + 2)} (h : cutRel (Marchal.graft T (.inl e)) x y) :
    (x = Marchal.edgeNewLeaf T.m ∧ y = Marchal.edgeMidpoint T.m) ∨
      ∃ a b, cutRel T a b ∧ x = Marchal.edgeOld a ∧ y = Marchal.edgeOld b := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  revert hi
  refine Fin.lastCases ?_ (fun j => ?_) i
  · intro _
    left
    change (Marchal.graft T (.inl e)).labels (Fin.last (n + 2)) = _ ∧ _
    rw [Marchal.graft_labels_last, remyProjection_graft_last]
    exact ⟨rfl, rfl⟩
  · intro hj
    right
    refine ⟨T.labels j.succ, remyProjection T j, ⟨j, hj, rfl, rfl⟩, ?_, ?_⟩
    · change (Marchal.graft T (.inl e)).labels j.succ.castSucc = _
      rw [Marchal.graft_labels_old]
    · exact remyProjection_graft_castSucc T e j

/-- Send the two new Rémy vertices to the inserted plane vertex and shift every old image. -/
private def graftCutMap {T : Marchal.LTree (n + 1)} {t : PlaneTree} (c : PlaneCorner t)
    (g : Fin T.m → CutPoint t) : Fin (T.m + 2) → CutPoint (planeGraft t c) :=
  Fin.lastCases (newCutPoint t c)
    (Fin.lastCases (newCutPoint t c) (shiftCutPoint t c ∘ g))

private theorem graftCutMap_old {T : Marchal.LTree (n + 1)} {t : PlaneTree} (c : PlaneCorner t)
    (g : Fin T.m → CutPoint t) (v : Fin T.m) :
    graftCutMap (T := T) c g (Marchal.edgeOld v) = shiftCutPoint t c (g v) := by
  change graftCutMap c g v.castSucc.castSucc = _
  simp [graftCutMap]

private theorem graftCutMap_mid {T : Marchal.LTree (n + 1)} {t : PlaneTree} (c : PlaneCorner t)
    (g : Fin T.m → CutPoint t) :
    graftCutMap (T := T) c g (Marchal.edgeMidpoint T.m) = newCutPoint t c := by
  change graftCutMap c g (Fin.last T.m).castSucc = _
  simp [graftCutMap]

private theorem graftCutMap_leaf {T : Marchal.LTree (n + 1)} {t : PlaneTree} (c : PlaneCorner t)
    (g : Fin T.m → CutPoint t) :
    graftCutMap (T := T) c g (Marchal.edgeNewLeaf T.m) = newCutPoint t c := by
  change graftCutMap c g (Fin.last (T.m + 1)) = _
  simp [graftCutMap]

private theorem graftCutMap_surj {T : Marchal.LTree (n + 1)} {t : PlaneTree} (c : PlaneCorner t)
    {g : Fin T.m → CutPoint t} (hg : Function.Surjective g) :
    Function.Surjective (graftCutMap (T := T) c g) := by
  intro p
  rcases shift_or_new t c p with ⟨q, hq⟩ | hp
  · obtain ⟨v, rfl⟩ := hg q
    exact ⟨Marchal.edgeOld v, (graftCutMap_old c g v).trans hq⟩
  · exact ⟨Marchal.edgeMidpoint T.m, (graftCutMap_mid c g).trans hp⟩

/-- The grafted map has exactly the fibres generated by the cut identifications. -/
private theorem graftCutMap_eq_iff {T : Marchal.LTree (n + 1)} {t : PlaneTree}
    (c : PlaneCorner t) (e : T.G.edgeSet) {g : Fin T.m → CutPoint t}
    (hg : ∀ x y, g x = g y ↔ Relation.EqvGen (cutRel T) x y)
    (x y : Fin (T.m + 2)) :
    graftCutMap (T := T) c g x = graftCutMap (T := T) c g y ↔
      Relation.EqvGen (cutRel (Marchal.graft T (.inl e))) x y := by
  have hn := Relation.EqvGen.rel _ _ (cutRel_graft_leaf e)
  constructor
  · refine Fin.lastCases ?_ (fun a => Fin.lastCases ?_ (fun u => ?_) a) x
    · refine Fin.lastCases (fun _ => .refl _) (fun b => Fin.lastCases (fun _ => hn) (fun v => ?_) b) y
      change graftCutMap c g (Marchal.edgeNewLeaf T.m) =
        graftCutMap c g (Marchal.edgeOld v) → _
      rw [graftCutMap_leaf, graftCutMap_old]
      exact fun h => (shiftCutPoint_ne_new t c (g v) h.symm).elim
    · refine Fin.lastCases (fun _ => .symm _ _ hn) (fun b => Fin.lastCases (fun _ => .refl _) (fun v => ?_) b) y
      change graftCutMap c g (Marchal.edgeMidpoint T.m) =
        graftCutMap c g (Marchal.edgeOld v) → _
      rw [graftCutMap_mid, graftCutMap_old]
      exact fun h => (shiftCutPoint_ne_new t c (g v) h.symm).elim
    · refine Fin.lastCases ?_ (fun b => Fin.lastCases ?_ (fun v => ?_) b) y
      · change graftCutMap c g (Marchal.edgeOld u) =
          graftCutMap c g (Marchal.edgeNewLeaf T.m) → _
        rw [graftCutMap_old, graftCutMap_leaf]
        exact fun h => (shiftCutPoint_ne_new t c (g u) h).elim
      · change graftCutMap c g (Marchal.edgeOld u) =
          graftCutMap c g (Marchal.edgeMidpoint T.m) → _
        rw [graftCutMap_old, graftCutMap_mid]
        exact fun h => (shiftCutPoint_ne_new t c (g u) h).elim
      · change graftCutMap c g (Marchal.edgeOld u) =
          graftCutMap c g (Marchal.edgeOld v) → _
        rw [graftCutMap_old, graftCutMap_old]
        exact fun h => cut_eqv_map Marchal.edgeOld (fun {_ _} h => .rel _ _ (cutRel_graft_old e h))
          ((hg u v).mp (shiftCutPoint_injective t c h))
  · intro h
    induction h with
    | rel _ _ h =>
      rcases cutRel_graft_cases e h with ⟨rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
      · rw [graftCutMap_leaf, graftCutMap_mid]
      · rw [graftCutMap_old, graftCutMap_old, (hg a b).mpr (.rel _ _ hab)]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Match the three new edges with the two split corners and the new leaf corner. -/
private theorem isCut_graft {T : Marchal.LTree (n + 1)} {t : PlaneTree}
    (g : Fin T.m → CutPoint t) (ψ : T.G.edgeSet ≃ PlaneCorner t)
    (hs : Function.Surjective g) (hq : ∀ x y, g x = g y ↔ Relation.EqvGen (cutRel T) x y)
    (hleft : g (T.labels 0) = .inl false) (hright : g (T.labels 1) = .inl true)
    (hends : ∀ d : T.G.edgeSet, Sym2.map g d.val = s(cutBefore t (ψ d), cutAfter t (ψ d)))
    (e : T.G.edgeSet) : IsCut (planeGraft t (ψ e)) (Marchal.graft T (.inl e)) := by
  classical
  let c := ψ e
  let S := Marchal.graft T (.inl e)
  let g' := graftCutMap (T := T) c g
  obtain ⟨x, y, he, hx, hy⟩ : ∃ x y, e.val = s(x, y) ∧
      g x = cutBefore t c ∧ g y = cutAfter t c := by
    let a := e.val.out.1
    let b := e.val.out.2
    have he : e.val = s(a, b) := (Sym2.mk_fst_out_snd_out _).symm
    have hh := hends e
    rw [he, Sym2.map_mk, Sym2.eq_iff] at hh
    rcases hh with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨a, b, he, ha, hb⟩
    · exact ⟨b, a, he.trans Sym2.eq_swap, hb, ha⟩
  let f := graftEdgeEquiv T e he
  let q := cornerGraftEquiv t c
  let ε : {d : T.G.edgeSet // d ≠ e} ≃ {d : PlaneCorner t // d ≠ c} :=
    { toFun := fun d => ⟨ψ d.val, ψ.injective.ne d.property⟩
      invFun := fun d => ⟨ψ.symm d.val, fun he => d.property (ψ.symm_apply_eq.mp he)⟩
      left_inv := fun d => Subtype.ext (ψ.symm_apply_apply d.val)
      right_inv := fun d => Subtype.ext (ψ.apply_symm_apply d.val) }
  let ψ' := f.symm.trans ((Equiv.sumCongr ε (Equiv.refl _)).trans q)
  have himage (d : {d : T.G.edgeSet // d ≠ e} ⊕ Option Bool) :
      ψ' (f d) = q (Equiv.sumCongr ε (Equiv.refl _) d) := by
    change q (Equiv.sumCongr ε (Equiv.refl _) (f.symm (f d))) = _
    rw [f.symm_apply_apply]
  refine ⟨g', ψ', graftCutMap_surj c hs, graftCutMap_eq_iff c e hq, ?_, ?_, ?_⟩
  · change g' (S.labels ((0 : Fin (n + 2)).castSucc)) = _
    rw [Marchal.graft_labels_old]
    change graftCutMap c g (Marchal.edgeOld (T.labels 0)) = _
    rw [graftCutMap_old, hleft]
    rfl
  · change g' (S.labels ((1 : Fin (n + 2)).castSucc)) = _
    rw [Marchal.graft_labels_old]
    change graftCutMap c g (Marchal.edgeOld (T.labels 1)) = _
    rw [graftCutMap_old, hright]
    rfl
  · intro d
    obtain ⟨d, rfl⟩ := f.surjective d
    rw [himage]
    rcases d with d | (_ | (_ | _))
    · have h := cut_old_ends t c (ε d)
      change (d.val.val.map Marchal.edgeOld).map g' = _
      change _ = s(cutBefore _ (q (.inl (ε d))), cutAfter _ (q (.inl (ε d))))
      rw [h.1, h.2, ← Sym2.map_mk, show (ε d).val = ψ d.val from rfl, ← hends d.val,
        Sym2.map_map, Sym2.map_map]
      congr 1
      exact funext (graftCutMap_old c g)
    · change s(graftCutMap c g (Marchal.edgeMidpoint T.m),
        graftCutMap c g (Marchal.edgeNewLeaf T.m)) =
        s(cutBefore _ (q (.inr none)), cutAfter _ (q (.inr none)))
      rw [graftCutMap_mid, graftCutMap_leaf, (cut_leaf_ends t c).1, (cut_leaf_ends t c).2]
    · change s(graftCutMap c g (Marchal.edgeOld x), graftCutMap c g (Marchal.edgeMidpoint T.m)) =
        s(cutBefore _ (q (.inr (some false))), cutAfter _ (q (.inr (some false))))
      rw [graftCutMap_old, graftCutMap_mid, hx, (cut_first_ends t c).1, (cut_first_ends t c).2]
    · change s(graftCutMap c g (Marchal.edgeMidpoint T.m), graftCutMap c g (Marchal.edgeOld y)) =
        s(cutBefore _ (q (.inr (some true))), cutAfter _ (q (.inr (some true))))
      rw [graftCutMap_mid, graftCutMap_old, hy, (cut_second_ends t c).1, (cut_second_ends t c).2]

open scoped Classical in
private theorem binary_of_vertex_count {T : Marchal.LTree n} (hm : T.m = 2 * n) :
    ∀ v, T.G.degree v = 1 ∨ T.G.degree v = 3 := by
  let L := {v : Fin T.m // T.G.degree v = 1}
  let I := {v : Fin T.m // T.G.degree v ≠ 1}
  let eL : Fin (n + 1) ≃ L :=
    Equiv.ofBijective (fun i => ⟨T.labels i, (T.leaf _).mpr ⟨i, rfl⟩⟩) (by
      constructor
      · intro i j h
        exact T.labels.injective (congrArg Subtype.val h)
      · intro v
        obtain ⟨i, hi⟩ := (T.leaf v.val).mp v.property
        exact ⟨i, Subtype.ext hi⟩)
  have hL : Fintype.card L = n + 1 := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr eL).symm
  have hV : Fintype.card L + Fintype.card I = T.m := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_id, Fintype.card_fin] using
      Fintype.sum_subtype_add_sum_subtype (fun v : Fin T.m => T.G.degree v = 1)
        (fun _ => (1 : ℕ))
  have hLeaf : (∑ v : L, T.G.degree v.val) = n + 1 := by
    calc
      _ = ∑ _v : L, (1 : ℕ) := Finset.sum_congr rfl (fun v _ => v.property)
      _ = _ := by simp [hL]
  have hSum := Fintype.sum_subtype_add_sum_subtype
    (fun v : Fin T.m => T.G.degree v = 1) (fun v => T.G.degree v)
  rw [T.G.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card] at hSum
  change (∑ v : L, T.G.degree v.val) + (∑ v : I, T.G.degree v.val) = _ at hSum
  rw [hLeaf] at hSum
  have hedges := card_edges T
  intro v
  by_cases hv : T.G.degree v = 1
  · exact Or.inl hv
  · refine Or.inr (le_antisymm ?_ (T.branch v hv))
    by_contra! h
    have hlt : (∑ _u : I, 3) < ∑ u : I, T.G.degree u.val :=
      Finset.sum_lt_sum (fun u _ => T.branch u.val u.property)
        ⟨⟨v, hv⟩, Finset.mem_univ _, h⟩
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hlt
    omega

private noncomputable def cornerChoice (t : PlaneTree) : PMF (PlaneCorner t) :=
  PMF.ofFintype (fun _ => (Fintype.card (PlaneCorner t) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

open scoped Classical in
private theorem remyStep_map_corner {k : ℕ} (T : Marchal.LTree (k + 1)) (t : PlaneTree)
    (ψ : T.G.edgeSet ≃ PlaneCorner t)
    (hb : ∀ v, T.G.degree v = 1 ∨ T.G.degree v = 3) (ht : t.size = k + 1) :
    (cornerChoice t).map (fun c => (⟦Marchal.graft T (.inl (ψ.symm c))⟧ :
      Marchal.State (k + 2))) =
      Marchal.step (α := 2) one_lt_two le_rfl k ⟦T⟧ := by
  classical
  have hcard : Fintype.card (PlaneCorner t) = 2 * k + 1 := by
    rw [card_planeCorner, ht]
    omega
  ext a : 1
  let good (e : T.G.edgeSet) : Prop := ⟦Marchal.graft T (.inl e)⟧ = a
  let w : ℝ≥0∞ := ((2 * k + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hcount : (Finset.univ.filter good).card = {e | good e}.ncard := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext e
    simp
  rw [Marchal.step_two_binary k T hb, PMF.map_apply, tsum_fintype]
  simp only [cornerChoice, PMF.ofFintype_apply, hcard, div_eq_mul_inv]
  calc
    _ = ∑ e : T.G.edgeSet, if good e then w else 0 := by
      apply Fintype.sum_equiv ψ.symm
      intro c
      by_cases h : ⟦Marchal.graft T (.inl (ψ.symm c))⟧ = a
      · simp only [good, h, ite_true]
        rfl
      · simp only [good, h, Ne.symm h, ite_false]
    _ = (∑ e : T.G.edgeSet, if good e then (1 : ℝ≥0∞) else 0) * w := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp
    _ = _ := by rw [Finset.sum_boole, hcount]

/-- The natural index equivalence between an initial interval and `Fin (k + 1)`. -/
private def iicFinEquiv (k : ℕ) : Finset.Iic k ≃ Fin (k + 1) where
  toFun i := ⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩
  invFun i := ⟨i, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindex an initial-segment history by `Fin (k + 1)`. -/
private def historyEquiv (X : ℕ → Type*) (k : ℕ) :
    (Π i : Finset.Iic k, X (i : ℕ)) ≃ ((i : Fin (k + 1)) → X (i : ℕ)) :=
  Equiv.piCongrLeft (fun i : Fin (k + 1) => X (i : ℕ)) (iicFinEquiv k)

private theorem measurable_historyEquiv {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (k : ℕ) : Measurable (historyEquiv X k) := by
  unfold historyEquiv
  apply measurable_piCongrLeft

private def singleHistory (X : ℕ → Type*) (x : X 0) : (i : Fin 1) → X (i : ℕ) :=
  Fin.cons (α := fun i : Fin 1 => X (i : ℕ)) x (fun i => i.elim0)

private theorem measurable_historyEquiv_symm {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] (k : ℕ) : Measurable (historyEquiv X k).symm := by
  exact (MeasurableEquiv.piCongrLeft (fun i : Fin (k + 1) => X (i : ℕ))
    (iicFinEquiv k)).symm.measurable

private def finHistory (X : ℕ → Type*) (k : ℕ) (ω : (n : ℕ) → X n) :
    (i : Fin (k + 1)) → X (i : ℕ) :=
  historyEquiv X k (Preorder.frestrictLe k ω)

private theorem measurable_finHistory {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (k : ℕ) : Measurable (finHistory X k) := by
  exact (measurable_historyEquiv k).comp (Preorder.measurable_frestrictLe k)

private noncomputable def qKernel {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSingletonClass (X n)] [∀ n, Countable (X n)]
    (q : (n : ℕ) → (Π i : Finset.Iic n, X (i : ℕ)) → PMF (X (n + 1))) (n : ℕ) :
    Kernel (Π i : Finset.Iic n, X (i : ℕ)) (X (n + 1)) :=
  Kernel.ofFunOfCountable fun h => (q n h).toMeasure

private instance qKernel_isMarkov {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSingletonClass (X n)] [∀ n, Countable (X n)]
    (q : (n : ℕ) → (Π i : Finset.Iic n, X (i : ℕ)) → PMF (X (n + 1))) (n : ℕ) :
    IsMarkovKernel (qKernel q n) where
  isProbabilityMeasure h := by
    change IsProbabilityMeasure (q n h).toMeasure
    infer_instance

private theorem map_finHistory_zero {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSingletonClass (X n)] [∀ n, Countable (X n)]
    (μ : Measure (X 0))
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X (i : ℕ)) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure μ κ).map (finHistory X 0) =
      μ.map (singleHistory X) := by
  rw [show finHistory X 0 = historyEquiv X 0 ∘ Preorder.frestrictLe 0 from rfl,
    ← Measure.map_map (measurable_historyEquiv 0) (Preorder.measurable_frestrictLe 0),
    Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_zero,
    Measure.map_comp _ _ (measurable_historyEquiv 0),
    Kernel.deterministic_map (Preorder.measurable_frestrictLe₂ _)
      (measurable_historyEquiv 0), Measure.deterministic_comp_eq_map,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x i
  have hi : i = 0 := by apply Fin.ext; exact Nat.lt_one_iff.mp i.isLt
  subst i
  simp [singleHistory, historyEquiv, Equiv.piCongrLeft_apply, iicFinEquiv,
    Preorder.frestrictLe₂, uniqueElim]

private theorem bind_pmf_toMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α] (p : PMF α) (f : α → PMF β) :
    p.toMeasure.bind (fun a => (f a).toMeasure) = (p.bind f).toMeasure := by
  ext s hs
  rw [Measure.bind_apply hs (measurable_of_countable _).aemeasurable,
    PMF.toMeasure_bind_apply p f s hs, lintegral_countable']
  apply tsum_congr
  intro a
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]

private theorem map_finHistory_succ {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSingletonClass (X n)] [∀ n, Countable (X n)]
    (μ : Measure (X 0)) [IsProbabilityMeasure μ]
    (q : (n : ℕ) → (Π i : Finset.Iic n, X (i : ℕ)) → PMF (X (n + 1))) (k : ℕ) :
    (Kernel.trajMeasure μ (qKernel q)).map (finHistory X (k + 1)) =
      ((Kernel.trajMeasure μ (qKernel q)).map (finHistory X k)).bind fun h =>
        (q k ((historyEquiv X k).symm h)).toMeasure.map (Fin.snoc h) := by
  let g : ((Π i : Finset.Iic k, X (i : ℕ)) × X (k + 1)) →
      ((i : Fin (k + 2)) → X (i : ℕ)) :=
    fun p => Fin.snoc (historyEquiv X k p.1) p.2
  have hg : Measurable g := measurable_of_countable _
  have hfun : finHistory X (k + 1) =
      g ∘ fun ω => (Preorder.frestrictLe k ω, ω (k + 1)) := by
    funext ω i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, g, Fin.snoc_last]
      simp [finHistory, historyEquiv, Equiv.piCongrLeft_apply, iicFinEquiv,
        Preorder.frestrictLe]
    · simp only [Function.comp_apply, g, Fin.snoc_castSucc]
      simp [finHistory, historyEquiv, Equiv.piCongrLeft_apply, iicFinEquiv,
        Preorder.frestrictLe]
  have hpair := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (μ₀ := μ) (κ := qKernel q) (a := k)
  calc
    (Kernel.trajMeasure μ (qKernel q)).map (finHistory X (k + 1)) =
        ((Kernel.trajMeasure μ (qKernel q)).map
          (fun ω => (Preorder.frestrictLe k ω, ω (k + 1)))).map g := by
      rw [hfun]
      exact (Measure.map_map hg (by fun_prop)).symm
    _ = (((Kernel.trajMeasure μ (qKernel q)).map (Preorder.frestrictLe k)) ⊗ₘ
        qKernel q k).map g := by rw [hpair]
    _ = ((Kernel.trajMeasure μ (qKernel q)).map (finHistory X k)).bind fun h =>
        (q k ((historyEquiv X k).symm h)).toMeasure.map (Fin.snoc h) := by
      ext s hs
      rw [Measure.map_apply hg hs, Measure.compProd_apply (hg hs),
        Measure.bind_apply hs (measurable_of_countable _).aemeasurable]
      change (∫⁻ u, (q k u).toMeasure (Prod.mk u ⁻¹' (g ⁻¹' s))
          ∂(Kernel.trajMeasure μ (qKernel q)).map (Preorder.frestrictLe k)) = _
      rw [show (Kernel.trajMeasure μ (qKernel q)).map (finHistory X k) =
        ((Kernel.trajMeasure μ (qKernel q)).map (Preorder.frestrictLe k)).map
          (historyEquiv X k) by
            exact (Measure.map_map (measurable_historyEquiv k)
              (Preorder.measurable_frestrictLe k)).symm]
      rw [lintegral_map (measurable_of_countable _) (measurable_historyEquiv k)]
      apply lintegral_congr
      intro u
      rw [Equiv.symm_apply_apply, Measure.map_apply (measurable_of_countable _) hs]
      rfl

/-- A pair of growing trees with the cut identification and the plane tree size as invariants. -/
private abbrev CutState (k : ℕ) :=
  {p : PlaneTree × Marchal.State (k + 1) //
    p.1.size = k + 1 ∧ IsCut p.1 (remyRep p.2)}

private noncomputable def cutSeed : CutState 0 :=
  ⟨(PlaneTree.leaf, Marchal.startState), PlaneTree.size_leaf, isCut_one _⟩

private noncomputable def cutGraft {k : ℕ} (p : CutState k)
    (c : PlaneCorner p.val.1) : CutState (k + 1) := by
  let T := remyRep p.val.2
  let g := p.property.2.choose
  let ψ := p.property.2.choose_spec.choose
  let e := ψ.symm c
  let S := Marchal.graft T (.inl e)
  refine ⟨(planeGraft p.val.1 c, ⟦S⟧), ?_, ?_⟩
  · rw [size_planeGraft, p.property.1]
  · obtain ⟨hs, hq, hl, hr, hends⟩ := p.property.2.choose_spec.choose_spec
    have h := isCut_graft g ψ hs hq hl hr hends e
    rw [show ψ e = c from ψ.apply_symm_apply c] at h
    exact isCut_congr h (Quotient.exact (Quotient.out_eq ⟦S⟧).symm)

private noncomputable def cutStep {k : ℕ} (p : CutState k) : PMF (CutState (k + 1)) :=
  (cornerChoice p.val.1).map (cutGraft p)

private theorem cutStep_map_plane {k : ℕ} (p : CutState k) :
    (cutStep p).map (fun q => q.val.1) = planeStep p.val.1 := by
  rw [cutStep, PMF.map_comp]
  rfl

private theorem cutStep_map_remy {k : ℕ} (p : CutState k) :
    (cutStep p).map (fun q => q.val.2) =
      Marchal.step (α := 2) one_lt_two le_rfl k p.val.2 := by
  classical
  let t := p.val.1
  let T := remyRep p.val.2
  let ψ := p.property.2.choose_spec.choose
  have he : Fintype.card T.G.edgeSet = Fintype.card (PlaneCorner p.val.1) :=
    Fintype.card_congr ψ
  rw [card_planeCorner, p.property.1] at he
  have hm := card_edges T
  have hb : ∀ v, T.G.degree v = 1 ∨ T.G.degree v = 3 :=
    binary_of_vertex_count (by omega)
  rw [cutStep, PMF.map_comp]
  exact (remyStep_map_corner T t ψ hb p.property.1).trans
    (congrArg (Marchal.step (α := 2) one_lt_two le_rfl k) (Quotient.out_eq p.val.2))

private noncomputable def jointHistory :
    (k : ℕ) → PMF ((i : Fin (k + 1)) → CutState (i : ℕ))
  | 0 => PMF.pure (singleHistory CutState cutSeed)
  | k + 1 => (jointHistory k).bind fun h =>
      (cutStep (h (Fin.last k))).map (Fin.snoc h)

private noncomputable def jointPMF (k : ℕ) (h : Π i : Finset.Iic k, CutState (i : ℕ)) :
    PMF (CutState (k + 1)) :=
  cutStep (h ⟨k, by simp⟩)

/-- The trajectory law of the matched pairs grown at uniform corners. -/
private noncomputable def cutTrajectory : Measure ((k : ℕ) → CutState k) :=
  Kernel.trajMeasure (Measure.dirac cutSeed) (qKernel jointPMF)

private instance cutTrajectory_isProbability : IsProbabilityMeasure cutTrajectory := by
  unfold cutTrajectory
  infer_instance

private theorem cutTrajectory_map_history (k : ℕ) :
    cutTrajectory.map (finHistory CutState k) = (jointHistory k).toMeasure := by
  induction k with
  | zero =>
    rw [cutTrajectory, map_finHistory_zero, Measure.map_dirac' (measurable_of_countable _),
      jointHistory, PMF.toMeasure_pure]
  | succ k ih =>
    unfold cutTrajectory at ih ⊢
    rw [map_finHistory_succ, ih, jointHistory, ← bind_pmf_toMeasure]
    congr 1
    funext h
    change Measure.map (Fin.snoc (α := fun i : Fin (k + 2) => CutState i) h)
      (cutStep (h (Fin.last k))).toMeasure = _
    rw [PMF.toMeasure_map _ _ (measurable_of_countable _)]

private theorem map_jointHistory_succ {Y : ℕ → Type} (f : ∀ k, CutState k → Y k)
    (step : ∀ k, Y k → PMF (Y (k + 1)))
    (hf : ∀ k (p : CutState k), (cutStep p).map (f (k + 1)) = step k (f k p))
    (k : ℕ) :
    (jointHistory (k + 1)).map (fun h (i : Fin (k + 2)) => f i (h i)) =
      ((jointHistory k).map (fun h (i : Fin (k + 1)) => f i (h i))).bind
        (fun h => (step k (h (Fin.last k))).map (Fin.snoc h)) := by
  rw [jointHistory, PMF.map_bind, PMF.bind_map]
  congr 1
  funext h
  change ((cutStep (h (Fin.last k))).map _).map _ =
    (step k (f k (h (Fin.last k)))).map _
  rw [← hf, PMF.map_comp, PMF.map_comp]
  congr 1
  funext p i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.snoc_last, Fin.val_last]
  · simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.val_castSucc]

private theorem jointHistory_map_plane (k : ℕ) :
    (jointHistory k).map (fun h (i : Fin (k + 1)) => (h i).val.1) = planeHistoryLaw k := by
  induction k with
  | zero =>
    rw [jointHistory, planeHistoryLaw, PMF.pure_map]
    congr 1
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  | succ k ih =>
    rw [map_jointHistory_succ (Y := fun _ => PlaneTree) (fun _ q => q.val.1)
      (fun _ => planeStep) (fun _ => cutStep_map_plane), ih, planeHistoryLaw]

private theorem jointHistory_map_remy (k : ℕ) :
    (jointHistory k).map (fun h (i : Fin (k + 1)) => (h i).val.2) = remyHistoryLaw k := by
  induction k with
  | zero =>
    rw [jointHistory, remyHistoryLaw, PMF.pure_map]
    congr 1
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  | succ k ih =>
    rw [map_jointHistory_succ (Y := fun n => Marchal.State (n + 1)) (fun _ q => q.val.2)
      (Marchal.step (α := 2) one_lt_two le_rfl) (fun _ => cutStep_map_remy),
      ih, remyHistoryLaw]

private theorem eq_of_finHistory_maps {Y : ℕ → Type} [∀ k, MeasurableSpace (Y k)]
    (μ ν : Measure ((k : ℕ) → Y k)) [IsFiniteMeasure ν]
    (h : ∀ k, μ.map (finHistory Y k) = ν.map (finHistory Y k)) : μ = ν := by
  let P (I : Finset ℕ) := ν.map (I.restrict (π := Y))
  have hν : IsProjectiveLimit ν P := fun _ => rfl
  have finiteHistoryMeasure (I : Finset ℕ) : IsFiniteMeasure (P I) := by
    dsimp [P]
    infer_instance
  have hP : IsProjectiveMeasureFamily P := by
    intro I J hJI
    dsimp [P]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  refine IsProjectiveLimit.unique ((isProjectiveLimit_nat_iff hP μ).mpr (fun k => ?_)) hν
  have he : Preorder.frestrictLe (π := Y) k = (historyEquiv Y k).symm ∘ finHistory Y k :=
    funext fun ω => ((historyEquiv Y k).symm_apply_apply _).symm
  change μ.map (Preorder.frestrictLe k) = ν.map (Preorder.frestrictLe k)
  rw [he, ← Measure.map_map (measurable_historyEquiv_symm k) (measurable_finHistory k),
    h k, Measure.map_map (measurable_historyEquiv_symm k) (measurable_finHistory k)]

private theorem cutTrajectory_map_marginal {Y : ℕ → Type} [∀ k, MeasurableSpace (Y k)]
    (f : ∀ k, CutState k → Y k) (ν : Measure ((k : ℕ) → Y k)) [IsFiniteMeasure ν]
    (h : ∀ k, ((jointHistory k).map (fun h (i : Fin (k + 1)) => f i (h i))).toMeasure =
      ν.map (finHistory Y k)) :
    cutTrajectory.map (fun ω k => f k (ω k)) = ν := by
  have hf : Measurable (fun (ω : (k : ℕ) → CutState k) k => f k (ω k)) :=
    measurable_pi_iff.mpr (fun k => (measurable_of_countable (f k)).comp (measurable_pi_apply k))
  apply eq_of_finHistory_maps
  intro k
  let F : ((i : Fin (k + 1)) → CutState i) → ((i : Fin (k + 1)) → Y i) :=
    fun z i => f i (z i)
  have hF : Measurable F := measurable_of_countable _
  rw [Measure.map_map (measurable_finHistory k) hf,
    show finHistory Y k ∘ (fun (ω : (k : ℕ) → CutState k) k => f k (ω k)) =
      F ∘ finHistory CutState k from rfl,
    ← Measure.map_map hF (measurable_finHistory k), cutTrajectory_map_history,
    PMF.toMeasure_map _ _ hF, h k]

/-- The planted preferential attachment trees and Rémy's chain can be coupled so that, at every step,
Rémy's tree gives the cut looptree of the planted tree. -/
theorem exists_cut_coupling :
    ∃ ν : Measure ((ℕ → PlaneTree) × ((n : ℕ) → Marchal.State (n + 1))),
      IsProbabilityMeasure ν ∧ ν.map Prod.fst = planeProcessLaw ∧
      ν.map Prod.snd = remyProcessLaw ∧ ∀ᵐ ω ∂ν, ∀ n, IsCut (ω.1 n) (remyRep (ω.2 n)) := by
  let F : ((k : ℕ) → CutState k) → (ℕ → PlaneTree) × ((k : ℕ) → Marchal.State (k + 1)) :=
    fun ω => (fun k => (ω k).val.1, fun k => (ω k).val.2)
  have hF : Measurable F := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun k => ?_) (measurable_pi_iff.mpr fun k => ?_)
    · exact (measurable_of_countable (fun p : CutState k => p.val.1)).comp (measurable_pi_apply k)
    · exact (measurable_of_countable (fun p : CutState k => p.val.2)).comp (measurable_pi_apply k)
  refine ⟨cutTrajectory.map F, inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hF]
    exact cutTrajectory_map_marginal (Y := fun _ => PlaneTree) (fun _ q => q.val.1)
      planeProcessLaw (fun k => by rw [jointHistory_map_plane]; exact (planeProcessLaw_map_history k).symm)
  · rw [Measure.map_map measurable_snd hF]
    exact cutTrajectory_map_marginal (Y := fun k => Marchal.State (k + 1)) (fun _ q => q.val.2)
      remyProcessLaw (fun k => by rw [jointHistory_map_remy]; exact (remyProcessLaw_map_history k).symm)
  · have hmeas : MeasurableSet
        {ω : (ℕ → PlaneTree) × ((k : ℕ) → Marchal.State (k + 1)) |
          ∀ k, IsCut (ω.1 k) (remyRep (ω.2 k))} := by
      rw [show {ω : (ℕ → PlaneTree) × ((k : ℕ) → Marchal.State (k + 1)) |
          ∀ k, IsCut (ω.1 k) (remyRep (ω.2 k))} =
        ⋂ k : ℕ, (fun (ω : (ℕ → PlaneTree) × ((i : ℕ) → Marchal.State (i + 1))) =>
          (ω.1 k, ω.2 k)) ⁻¹' {p | IsCut p.1 (remyRep p.2)} from by ext; simp]
      exact MeasurableSet.iInter fun k =>
        (MeasurableSet.of_discrete).preimage
          (((measurable_pi_apply k).comp measurable_fst).prodMk
            ((measurable_pi_apply k).comp measurable_snd))
    exact (ae_map_iff hF.aemeasurable hmeas).mpr (ae_of_all _ fun ω k => (ω k).property.2)

end PreferentialAttachmentSeed
