/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Remy.Defs
public import BGW.RandomGrowth.RemyProcess
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Distances between labels and one step of Rémy's chain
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

open BGW.StableTrees.Marchal

noncomputable local instance stateFintype (n : ℕ) : Fintype (Marchal.State n) := Fintype.ofFinite _

private theorem iso_dist {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : G.Connected) (hG' : G'.Connected) (e : G ≃g G') (v w : V) :
    G'.dist (e v) (e w) = G.dist v w := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v w
    rw [← hp]
    exact (SimpleGraph.dist_le (p.map e.toHom)).trans_eq (SimpleGraph.Walk.length_map _ _)
  · obtain ⟨p, hp⟩ := hG'.exists_walk_length_eq_dist (e v) (e w)
    rw [← hp]
    simpa using SimpleGraph.dist_le (p.map e.symm.toHom)

private theorem treeDist_congr {n : ℕ} {T T' : Marchal.LTree n}
    (e : T.G ≃g T'.G) (he : ∀ i, e (T.labels i) = T'.labels i) (i j : ℕ) :
    treeDist T i j = treeDist T' i j := by
  unfold treeDist remyLabels
  split_ifs <;> rw [← iso_dist T.tree.connected T'.tree.connected e] <;> simp [he]

/-- Reading a distance on a quotient representative returns the distance on the representative
used to form the quotient. -/
theorem stateDist_mk {n : ℕ} (T : Marchal.LTree n) (i j : ℕ) :
    stateDist (⟦T⟧ : Marchal.State n) i j = treeDist T i j := by
  obtain ⟨e, he⟩ := Quotient.exact (Quotient.out_eq (⟦T⟧ : Marchal.State n))
  exact treeDist_congr e he i j

/-- At every coordinate, the Rémy trajectory has Marchal's uniform binary-tree law. -/
theorem map_coordinate (n : ℕ) : remyProcessLaw.map (fun ω => ω n) =
    (Marchal.law (α := 2) one_lt_two le_rfl n).toMeasure := by
  calc
    remyProcessLaw.map (fun ω => ω n) =
        remyProcessLaw.map ((fun h => h (Fin.last n)) ∘ remyHistory n) := rfl
    _ = (remyProcessLaw.map (remyHistory n)).map (fun h => h (Fin.last n)) :=
      (Measure.map_map (measurable_of_countable _) (measurable_remyHistory n)).symm
    _ = (remyHistoryLaw n).toMeasure.map (fun h => h (Fin.last n)) := by
      rw [remyProcessLaw_map_history]
    _ = ((remyHistoryLaw n).map (fun h => h (Fin.last n))).toMeasure :=
      PMF.toMeasure_map _ _ (measurable_of_countable _)
    _ = _ := by rw [remyHistoryLaw_map_last]

/-- Almost surely, all coordinates of the Rémy trajectory are binary states. -/
theorem ae_isBinary : ∀ᵐ ω ∂remyProcessLaw, ∀ n, (ω n).IsBinary := by
  have hcoord (n : ℕ) : ∀ᵐ ω ∂remyProcessLaw, (ω n).IsBinary := by
    apply ae_of_ae_map (measurable_pi_apply n).aemeasurable
    rw [map_coordinate]
    exact (ae_iff_prob_eq_one (measurable_of_countable _)).mpr
      ((PMF.toMeasure_apply_eq_one_iff
          (p := Marchal.law (α := 2) one_lt_two le_rfl n)
          (s := {s | s.IsBinary}) MeasurableSet.of_discrete).mpr
        (Marchal.law_two_support_binary n))
  exact ae_all_iff.mpr hcoord


private noncomputable def distancePath {V : Type*} (G : SimpleGraph V) (hG : G.IsTree)
    (v w : V) : G.Walk v w :=
  (hG.connected.exists_path_of_dist v w).choose

private theorem distancePath_isPath {V : Type*} (G : SimpleGraph V) (hG : G.IsTree)
    (v w : V) : (distancePath G hG v w).IsPath :=
  (hG.connected.exists_path_of_dist v w).choose_spec.1

private theorem distancePath_length {V : Type*} (G : SimpleGraph V) (hG : G.IsTree)
    (v w : V) : (distancePath G hG v w).length = G.dist v w :=
  (hG.connected.exists_path_of_dist v w).choose_spec.2

private theorem edgeOld_injective {m : ℕ} : Function.Injective (edgeOld (m := m)) :=
  fun _ _ h => Fin.ext (congrArg (fun z : Fin (m + 2) => z.val) h)

private theorem edgeOld_ne_mid {m : ℕ} (x : Fin m) : edgeOld x ≠ edgeMidpoint m := by
  intro h
  have hv : x.val = m := congrArg Fin.val h
  omega

private theorem edgeOld_ne_new {m : ℕ} (x : Fin m) : edgeOld x ≠ edgeNewLeaf m := by
  intro h
  have hv : x.val = m + 1 := congrArg Fin.val h
  omega

private noncomputable def distanceExpand {m : ℕ} {G : SimpleGraph (Fin m)}
    (e : G.edgeSet) : {x y : Fin m} → G.Walk x y →
    (graftGraph G (.inl e)).Walk (edgeOld x) (edgeOld y)
  | _, _, .nil => .nil
  | a, _, .cons (v := b) h p =>
    if he : s(a, b) = e.val then
      .cons ((graftGraph_inl_adj_old_mid G e a).mpr (he ▸ Sym2.mem_mk_left a b))
        (.cons ((graftGraph_inl_adj_mid_old G e b).mpr (he ▸ Sym2.mem_mk_right a b))
          (distanceExpand e p))
    else .cons ((graftGraph_inl_adj_old_old G e a b).mpr ⟨h, he⟩) (distanceExpand e p)

private theorem distanceExpand_support {m : ℕ} {G : SimpleGraph (Fin m)}
    (e : G.edgeSet) {x y : Fin m} (p : G.Walk x y) :
    (∀ z, edgeOld z ∈ (distanceExpand e p).support ↔ z ∈ p.support) ∧
      (edgeMidpoint m ∈ (distanceExpand e p).support ↔ e.val ∈ p.edges) ∧
      edgeNewLeaf m ∉ (distanceExpand e p).support := by
  classical
  have hmid : edgeMidpoint m ≠ edgeNewLeaf m := by
    intro h
    have hv : m = m + 1 := congrArg Fin.val h
    omega
  induction p with
  | nil =>
    simp [distanceExpand, edgeOld_injective.eq_iff, Ne.symm, edgeOld_ne_mid, edgeOld_ne_new]
  | @cons a b _ h p ih =>
    by_cases he : s(a, b) = e.val
    · simp [distanceExpand, he, ih.1, ih.2.2, edgeOld_injective.eq_iff, edgeOld_ne_mid,
        Ne.symm, edgeOld_ne_new, hmid]
    · simp [distanceExpand, he, ih.1, ih.2.1, ih.2.2, edgeOld_injective.eq_iff,
        edgeOld_ne_mid, Ne.symm, edgeOld_ne_new]

private theorem distanceExpand_isPath {m : ℕ} {G : SimpleGraph (Fin m)}
    (e : G.edgeSet) {x y : Fin m} (p : G.Walk x y) (hp : p.IsPath) :
    (distanceExpand e p).IsPath := by
  classical
  induction p with
  | nil => simp [distanceExpand]
  | @cons a b _ h p ih =>
    obtain ⟨hpath, ha⟩ := (SimpleGraph.Walk.cons_isPath_iff h p).mp hp
    have hs := distanceExpand_support e p
    by_cases he : s(a, b) = e.val
    · have hm : edgeMidpoint m ∉ (distanceExpand e p).support := by
        rw [hs.2.1, ← he]
        exact (List.nodup_cons.mp hp.edges_nodup).1
      simp [distanceExpand, he, SimpleGraph.Walk.cons_isPath_iff, ih hpath,
        edgeOld_ne_mid, hs.1, hm, ha]
    · simp [distanceExpand, he, SimpleGraph.Walk.cons_isPath_iff, ih hpath, hs.1, ha]

private theorem distanceExpand_length {m : ℕ} {G : SimpleGraph (Fin m)}
    (e : G.edgeSet) {x y : Fin m} (p : G.Walk x y) (hp : p.IsPath) :
    (distanceExpand e p).length = p.length + if e.val ∈ p.edges then 1 else 0 := by
  classical
  induction p with
  | nil => simp [distanceExpand]
  | @cons a b _ h p ih =>
    obtain ⟨hpath, _⟩ := (SimpleGraph.Walk.cons_isPath_iff h p).mp hp
    by_cases he : s(a, b) = e.val
    · have hnot : e.val ∉ p.edges := by
        rw [← he]
        exact (List.nodup_cons.mp hp.edges_nodup).1
      simp [distanceExpand, he, ih hpath, hnot]
    · by_cases hmem : e.val ∈ p.edges <;>
        simp [distanceExpand, he, Ne.symm he, ih hpath, hmem, Nat.add_assoc]

private theorem distancePath_graft_old {n : ℕ} (T : LTree n) (e : T.G.edgeSet)
    (x y : Fin T.m) :
    distancePath (graft T (.inl e)).G (graft T (.inl e)).tree (edgeOld x) (edgeOld y) =
      distanceExpand e (distancePath T.G T.tree x y) :=
  ((graft T (.inl e)).tree.existsUnique_path _ _).unique
    (distancePath_isPath _ _ _ _) (distanceExpand_isPath _ _ (distancePath_isPath _ _ _ _))

private theorem dist_graft_old {n : ℕ} (T : LTree n) (e : T.G.edgeSet)
    (x y : Fin T.m) :
    (graft T (.inl e)).G.dist (edgeOld x) (edgeOld y) = T.G.dist x y +
      if e.val ∈ (distancePath T.G T.tree x y).edges then 1 else 0 := by
  rw [← distancePath_length (graft T (.inl e)).G (graft T (.inl e)).tree
      (edgeOld x) (edgeOld y),
    distancePath_graft_old]
  exact (distanceExpand_length e _ (distancePath_isPath _ _ _ _)).trans
    (congrArg (fun d => d + if e.val ∈ (distancePath T.G T.tree x y).edges then 1 else 0)
      (distancePath_length T.G T.tree x y))


private theorem treeDist_graft {k : ℕ} (T : LTree (k + 1)) (e : T.G.edgeSet)
    {i j : ℕ} (hi : i < k + 2) (hj : j < k + 2) :
    treeDist (graft T (.inl e)) i j = treeDist T i j +
      if e.val ∈ (distancePath T.G T.tree (T.labels ⟨i, hi⟩) (T.labels ⟨j, hj⟩)).edges
      then 1 else 0 := by
  have h_i : remyLabels (graft T (.inl e)) i = edgeOld (T.labels ⟨i, hi⟩) := by
    have hnew : i < k + 1 + 1 + 1 := Nat.lt_succ_of_lt hi
    have hf : (⟨i, hnew⟩ : Fin (k + 2 + 1)) = (⟨i, hi⟩ : Fin (k + 2)).castSucc := rfl
    simp only [remyLabels, hnew, dite_true]
    rw [hf, graft_labels_old]
  have h_j : remyLabels (graft T (.inl e)) j = edgeOld (T.labels ⟨j, hj⟩) := by
    have hnew : j < k + 1 + 1 + 1 := Nat.lt_succ_of_lt hj
    have hf : (⟨j, hnew⟩ : Fin (k + 2 + 1)) = (⟨j, hj⟩ : Fin (k + 2)).castSucc := rfl
    simp only [remyLabels, hnew, dite_true]
    rw [hf, graft_labels_old]
  unfold treeDist
  rw [h_i, h_j]
  simpa only [remyLabels, hi, hj, dite_true] using
    dist_graft_old T e (T.labels ⟨i, hi⟩) (T.labels ⟨j, hj⟩)


private theorem card_binary_edges {k : ℕ} (T : LTree (k + 1))
    (hb : ∀ v, T.G.degree v = 1 ∨ T.G.degree v = 3) :
    Fintype.card T.G.edgeSet = 2 * k + 1 := by
  let L := {v : Fin T.m // T.G.degree v = 1}
  let I := {v : Fin T.m // T.G.degree v ≠ 1}
  let eL : Fin (k + 2) ≃ L :=
    Equiv.ofBijective (fun i => ⟨T.labels i, (T.leaf _).mpr ⟨i, rfl⟩⟩) (by
      constructor
      · intro i j h
        exact T.labels.injective (congrArg Subtype.val h)
      · intro v
        obtain ⟨i, hi⟩ := (T.leaf v.val).mp v.property
        exact ⟨i, Subtype.ext hi⟩)
  have hL : Fintype.card L = k + 2 := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr eL).symm
  have hV : Fintype.card L + Fintype.card I = T.m := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_id, Fintype.card_fin] using
      Fintype.sum_subtype_add_sum_subtype (fun v : Fin T.m => T.G.degree v = 1)
        (fun _ => (1 : ℕ))
  have hE : Fintype.card T.G.edgeSet + 1 = T.m := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_fin] using T.tree.card_edgeFinset
  have hLeafSum : (∑ v : L, T.G.degree v.val) = k + 2 := by
    calc
      _ = ∑ _v : L, (1 : ℕ) := Finset.sum_congr rfl (fun v _ => v.property)
      _ = k + 2 := by simp [hL]
  have hInternalSum : (∑ v : I, T.G.degree v.val) = 3 * Fintype.card I := by
    calc
      _ = ∑ _v : I, (3 : ℕ) := Finset.sum_congr rfl fun v _ => (hb v.val).resolve_left v.property
      _ = _ := by simp [Nat.mul_comm]
  have hdegree := Fintype.sum_subtype_add_sum_subtype
    (fun v : Fin T.m => T.G.degree v = 1) (fun v => T.G.degree v)
  rw [T.G.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card] at hdegree
  change (∑ v : L, T.G.degree v.val) + (∑ v : I, T.G.degree v.val) = _ at hdegree
  rw [hLeafSum, hInternalSum] at hdegree
  omega

private theorem ncard_path_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (hp : p.IsPath) :
    {e : G.edgeSet | e.val ∈ p.edges}.ncard = p.length := by
  classical
  let f : {e : G.edgeSet // e.val ∈ p.edges} ≃ {e : Sym2 V // e ∈ p.edges.toFinset} :=
    { toFun := fun e => ⟨e.1.val, List.mem_toFinset.mpr e.2⟩
      invFun := fun e =>
        ⟨⟨e.1, p.edges_subset_edgeSet (List.mem_toFinset.mp e.2)⟩,
          List.mem_toFinset.mp e.2⟩
      left_inv := fun e => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun e => by apply Subtype.ext; rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  calc
    _ = Fintype.card {e : Sym2 V // e ∈ p.edges.toFinset} := Fintype.card_congr f
    _ = p.edges.toFinset.card := Fintype.card_coe _
    _ = p.edges.length := List.toFinset_card_of_nodup hp.edges_nodup
    _ = p.length := p.length_edges


private theorem sum_step_two {k : ℕ} (T : LTree (k + 1))
    (hb : ∀ v, T.G.degree v = 1 ∨ T.G.degree v = 3) (f : State (k + 2) → ℝ) :
    ∑ t, (step (α := 2) one_lt_two le_rfl k ⟦T⟧ t).toReal * f t =
      (((2 * k + 1 : ℕ) : ℝ))⁻¹ * ∑ e : T.G.edgeSet, f ⟦graft T (.inl e)⟧ := by
  classical
  have hcard (t : State (k + 2)) :
      ({e : T.G.edgeSet | ⟦graft T (.inl e)⟧ = t}.ncard : ℝ) =
        ∑ e : T.G.edgeSet, if ⟦graft T (.inl e)⟧ = t then (1 : ℝ) else 0 := by
    simp
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext e
    simp
  simp_rw [step_two_binary k T hb, ENNReal.toReal_div, ENNReal.toReal_natCast]
  calc
    _ = (((2 * k + 1 : ℕ) : ℝ))⁻¹ *
        ∑ t, ∑ e : T.G.edgeSet, if ⟦graft T (.inl e)⟧ = t then f t else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [hcard]
      calc
        _ = (((2 * k + 1 : ℕ) : ℝ))⁻¹ *
            ((∑ e : T.G.edgeSet, if ⟦graft T (.inl e)⟧ = t then (1 : ℝ) else 0) * f t) := by
          ring
        _ = _ := by
          congr 1
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro e _
          split_ifs <;> simp
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      simp

private theorem sum_step_distance {k : ℕ} (T : LTree (k + 1))
    (hb : ∀ v, T.G.degree v = 1 ∨ T.G.degree v = 3)
    {i j : ℕ} (hi : i < k + 2) (hj : j < k + 2) (g : ℕ → ℝ) :
    ∑ t, (step (α := 2) one_lt_two le_rfl k ⟦T⟧ t).toReal * g (stateDist t i j) =
      g (treeDist T i j) + (treeDist T i j : ℝ) / (2 * k + 1) *
        (g (treeDist T i j + 1) - g (treeDist T i j)) := by
  classical
  rw [sum_step_two T hb]
  let p := distancePath T.G T.tree (T.labels ⟨i, hi⟩) (T.labels ⟨j, hj⟩)
  have hpoint (e : T.G.edgeSet) :
      g (stateDist (⟦graft T (.inl e)⟧ : State (k + 2)) i j) = g (treeDist T i j) +
        (if e.val ∈ p.edges then (1 : ℝ) else 0) *
          (g (treeDist T i j + 1) - g (treeDist T i j)) := by
    rw [stateDist_mk, treeDist_graft T e hi hj]
    change g (treeDist T i j + if e.val ∈ p.edges then 1 else 0) = _
    by_cases he : e.val ∈ p.edges <;> simp [he]
  rw [Finset.sum_congr rfl (fun e _ => hpoint e), Finset.sum_add_distrib]
  have hpcount : {e : T.G.edgeSet | e.val ∈ p.edges}.ncard = treeDist T i j := by
    rw [ncard_path_edges p (distancePath_isPath _ _ _ _), distancePath_length]
    simp [treeDist, remyLabels, hi, hj]
  have hcount : (∑ e : T.G.edgeSet, if e.val ∈ p.edges then (1 : ℝ) else 0) =
      (treeDist T i j : ℝ) := by
    rw [← hpcount]
    simp
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext e
    simp
  rw [← Finset.sum_mul, hcount]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_binary_edges T hb]
  have hD : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hD]
  push_cast
  ring


private theorem history_next_integral {n i j : ℕ} (hi : i < n + 2) (hj : j < n + 2)
    (H : ((m : Fin (n + 1)) → Marchal.State ((m : ℕ) + 1)) → ℝ) (g : ℕ → ℝ) :
    ∫ h : ((m : Fin (n + 2)) → Marchal.State ((m : ℕ) + 1)),
        H (Fin.init h) * g (stateDist (h (Fin.last (n + 1))) i j) ∂(remyHistoryLaw (n + 1)).toMeasure =
      ∫ h : ((m : Fin (n + 1)) → Marchal.State ((m : ℕ) + 1)),
        H h * (g (stateDist (h (Fin.last n)) i j) + (stateDist (h (Fin.last n)) i j : ℝ) /
          (2 * n + 1) * (g (stateDist (h (Fin.last n)) i j + 1) -
            g (stateDist (h (Fin.last n)) i j))) ∂(remyHistoryLaw n).toMeasure := by
  classical
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp only [smul_eq_mul]
  let E := Fin.snocEquiv (fun m : Fin (n + 2) => Marchal.State ((m : ℕ) + 1))
  calc
    _ = ∑ q : Marchal.State (n + 2) ×
        ((m : Fin (n + 1)) → Marchal.State ((m : ℕ) + 1)),
        ((remyHistoryLaw (n + 1)) (Fin.snoc q.2 q.1)).toReal *
          (H q.2 * g (stateDist q.1 i j)) := by
      exact Fintype.sum_equiv E.symm _ _ (fun h => by simp [E])
    _ = ∑ h : ((m : Fin (n + 1)) → Marchal.State ((m : ℕ) + 1)),
        ∑ t : Marchal.State (n + 2),
          ((remyHistoryLaw n) h).toReal *
            ((step (α := 2) one_lt_two le_rfl n (h (Fin.last n)) t).toReal *
              (H h * g (stateDist t i j))) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro t _
      have hs := remyHistoryLaw_succ_apply n (Fin.snoc h t)
      simp only [Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc] at hs
      rw [hs, ENNReal.toReal_mul]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      by_cases hz : remyHistoryLaw n h = 0
      · simp [hz]
      · have hs : h (Fin.last n) ∈ (Marchal.law (α := 2) one_lt_two le_rfl n).support := by
          rw [← remyHistoryLaw_map_last n, PMF.mem_support_map_iff]
          exact ⟨h, hz, rfl⟩
        have hb := Marchal.law_two_support_binary n hs
        have hupdate :
            ∑ t : Marchal.State (n + 2),
              (step (α := 2) one_lt_two le_rfl n (h (Fin.last n)) t).toReal *
                g (stateDist t i j) =
              g (stateDist (h (Fin.last n)) i j) + (stateDist (h (Fin.last n)) i j : ℝ) /
                (2 * n + 1) * (g (stateDist (h (Fin.last n)) i j + 1) -
                  g (stateDist (h (Fin.last n)) i j)) := by
          let T : Marchal.LTree (n + 1) := remyRep (n := n + 1) (h (Fin.last n))
          have hquot : (⟦T⟧ : Marchal.State (n + 1)) = h (Fin.last n) := Quotient.out_eq _
          rw [← hquot] at hb ⊢
          rw [stateDist_mk T i j]
          exact sum_step_distance T hb hi hj g
        calc
          _ = ((remyHistoryLaw n) h).toReal *
              (H h * ∑ t : Marchal.State (n + 2),
                (step (α := 2) one_lt_two le_rfl n (h (Fin.last n)) t).toReal *
                  g (stateDist t i j)) := by
            simp_rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            ring
          _ = _ := by rw [hupdate]

/-- Conditional on the finite history, a distance between two old labels either stays fixed or
increases by one, with a transition weight proportional to the length of the path. -/
theorem integral_next (n i j : ℕ) (hi : i < n + 2) (hj : j < n + 2)
    (H : ((m : Fin (n + 1)) → Marchal.State ((m : ℕ) + 1)) → ℝ) (g : ℕ → ℝ) :
    ∫ ω, H (remyHistory n ω) * g (stateDist (ω (n + 1)) i j) ∂remyProcessLaw =
      ∫ ω, H (remyHistory n ω) * (g (stateDist (ω n) i j) +
        (stateDist (ω n) i j : ℝ) / (2 * n + 1) *
          (g (stateDist (ω n) i j + 1) - g (stateDist (ω n) i j))) ∂remyProcessLaw := by
  calc
    _ = ∫ h : ((m : Fin (n + 2)) → Marchal.State ((m : ℕ) + 1)),
        H (Fin.init h) * g (stateDist (h (Fin.last (n + 1))) i j) ∂
          (remyHistoryLaw (n + 1)).toMeasure := by
      rw [← remyProcessLaw_map_history (n + 1), integral_map
        (measurable_remyHistory (n + 1)).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
      rfl
    _ = _ := history_next_integral hi hj H g
    _ = _ := by
      rw [← remyProcessLaw_map_history n, integral_map
        (measurable_remyHistory n).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
      rfl

end PreferentialAttachmentSeed.Remy
