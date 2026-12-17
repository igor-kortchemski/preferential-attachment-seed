/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Defs
public import BGW.RandomGrowth.AttachmentMartingaleAuxLeaf
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Proofs for Theorem 1
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open BGW.RandomGrowth
open scoped ENNReal NNReal BGW.RandomGrowth

namespace PreferentialAttachmentSeed

private abbrev cls (S : FiniteGraph) : GraphClass := ⟦S⟧

private theorem seed_iso_size {S T : FiniteGraph} (e : S.graph ≃g T.graph) :
    S.size = T.size := by
  simpa using Fintype.card_congr e.toEquiv

private def attachIsoLeaf (S : FiniteGraph) (u : Fin S.size) :
    (AttachmentMartingaleAux.adjoinLeafGraph S.graph u) ≃g (S.attach u).graph where
  toEquiv := (finSuccEquiv' (Fin.last S.size)).symm
  map_rel_iff' := by
    intro x y
    change (S.attach u).graph.Adj
      ((finSuccEquiv' (Fin.last S.size)).symm x) ((finSuccEquiv' (Fin.last S.size)).symm y) ↔ _
    have hv (v : Fin S.size) : (finSuccEquiv' (Fin.last S.size)).symm (some v) = v.castSucc :=
      finSuccEquiv'_symm_some_below (Fin.castSucc_lt_last v)
    have hne (v : Fin S.size) : v.castSucc ≠ Fin.last S.size :=
      (Fin.castSucc_lt_last v).ne
    cases x <;> cases y <;>
      simp [FiniteGraph.attach, AttachmentMartingaleAux.adjoinLeafGraph,
        finSuccEquiv'_symm_none, hv, hne, Ne.symm (hne _), SimpleGraph.map_adj',
        SimpleGraph.edge_adj, eq_comm]

private theorem attach_congr {S T : FiniteGraph} (e : S.graph ≃g T.graph) (u : Fin S.size) :
    cls (S.attach u) = cls (T.attach (e u)) :=
  Quotient.sound ⟨(attachIsoLeaf S u).symm.trans
    ((AttachmentMartingaleAux.adjoinLeafGraph_congr S.graph T.graph e u).trans
      (attachIsoLeaf T (e u)))⟩

private theorem degree_congr {S T : FiniteGraph} (e : S.graph ≃g T.graph) (u : Fin S.size) :
    T.degree (e u) = S.degree u := by
  classical
  exact e.degree_eq u

private theorem step_class_congr {S T : FiniteGraph} (h : S.Iso T) :
    S.step.map cls = T.step.map cls := by
  classical
  obtain ⟨e⟩ := h
  have he : (∑' u, (S.degree u : ℝ≥0∞)) = ∑' u, (T.degree u : ℝ≥0∞) := by
    simp only [tsum_fintype]
    exact Fintype.sum_equiv e.toEquiv _ _ fun u => by simp [degree_congr e u]
  unfold FiniteGraph.step
  by_cases hz : (∑' u, (S.degree u : ℝ≥0∞)) = 0
  · have hz' := he.symm.trans hz
    rw [dite_eq_right (not_not_intro hz), dite_eq_right (not_not_intro hz'), PMF.pure_map, PMF.pure_map,
      show cls S = cls T from Quotient.sound ⟨e⟩]
  · have hz' : (∑' u, (T.degree u : ℝ≥0∞)) ≠ 0 := he ▸ hz
    rw [dite_eq_left hz, dite_eq_left hz', PMF.map_comp, PMF.map_comp]
    ext C
    simp only [PMF.map_apply, tsum_fintype, PMF.normalize_apply, Function.comp_apply]
    exact Fintype.sum_equiv e.toEquiv _ _ fun u => by
      change (if C = cls (S.attach u) then _ else _) =
        (if C = cls (T.attach (e u)) then _ else _)
      rw [attach_congr e u, show T.degree (e.toEquiv u) = S.degree u from degree_congr e u]
      simp only [tsum_fintype] at he ⊢
      rw [he]

private noncomputable def classStep : GraphClass → PMF GraphClass :=
  Quotient.lift (fun S : FiniteGraph => S.step.map cls) fun _ _ h => step_class_congr h

private theorem law_succ (S : FiniteGraph) {n : ℕ} (hn : S.size ≤ n) :
    S.lpamLaw (n + 1) = (S.lpamLaw n).bind FiniteGraph.step := by
  unfold FiniteGraph.lpamLaw
  rw [show n + 1 - S.size = (n - S.size) + 1 by omega, Function.iterate_succ_apply']

private theorem class_law_succ (S : FiniteGraph) {n : ℕ} (hn : S.size ≤ n) :
    lpamClassLaw S (n + 1) = (lpamClassLaw S n).bind classStep := by
  rw [lpamClassLaw, law_succ S hn, PMF.map_bind, lpamClassLaw, PMF.bind_map]
  rfl

private theorem class_law_congr {S T : FiniteGraph} (h : S.Iso T) (n : ℕ) :
    lpamClassLaw S n = lpamClassLaw T n := by
  obtain ⟨e⟩ := h
  have hs := seed_iso_size e
  have hbase : ∀ k, lpamClassLaw S (S.size + k) = lpamClassLaw T (S.size + k) := by
    intro k
    induction k with
    | zero =>
      simp only [lpamClassLaw, FiniteGraph.lpamLaw, Nat.add_zero, Nat.sub_self,
        ← hs, Function.iterate_zero_apply, PMF.pure_map]
      exact congrArg PMF.pure (Quotient.sound ⟨e⟩ : cls S = cls T)
    | succ k ih =>
      rw [← Nat.add_assoc, class_law_succ S (by omega), class_law_succ T (by omega), ih]
  by_cases hn : S.size ≤ n
  · simpa only [Nat.add_sub_of_le hn] using hbase (n - S.size)
  · have hS : n - S.size = 0 := by omega
    have hT : n - T.size = 0 := by omega
    simp only [lpamClassLaw, FiniteGraph.lpamLaw, hS, hT, Function.iterate_zero_apply, PMF.pure_map]
    exact congrArg PMF.pure (Quotient.sound ⟨e⟩ : cls S = cls T)

private theorem step_support_finite (S : FiniteGraph) : S.step.support.Finite := by
  classical
  unfold FiniteGraph.step
  split
  · rw [PMF.support_map]
    exact (Set.toFinite _).image _
  · simp

private theorem law_support_finite (S : FiniteGraph) (n : ℕ) : (S.lpamLaw n).support.Finite := by
  have h : ∀ k : ℕ, ((fun p : PMF FiniteGraph => p.bind FiniteGraph.step)^[k]
      (PMF.pure S)).support.Finite := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', PMF.support_bind]
      exact ih.biUnion fun T _ => step_support_finite T
  exact h (n - S.size)

private theorem event_le_one {α : Type*} (p : PMF α) (A : Set α) :
    p.toOuterMeasure A ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x ∈ A <;> simp [hx]

private theorem tv_bdd {α : Type*} (p q : PMF α) :
    BddAbove (Set.range fun A : Set α => |(p.toOuterMeasure A).toReal -
      (q.toOuterMeasure A).toReal|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨A, rfl⟩
  have hp := ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (event_le_one p A))
    ENNReal.one_ne_top |>.2 (event_le_one p A)
  have hq := ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (event_le_one q A))
    ENNReal.one_ne_top |>.2 (event_le_one q A)
  simp only [ENNReal.toReal_one] at hp hq
  have := ENNReal.toReal_nonneg (a := p.toOuterMeasure A)
  have := ENNReal.toReal_nonneg (a := q.toOuterMeasure A)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem event_le_tv {α : Type*} (p q : PMF α) (A : Set α) :
    |(p.toOuterMeasure A).toReal - (q.toOuterMeasure A).toReal| ≤ tvDist p q :=
  le_ciSup (tv_bdd p q) A

private theorem tv_nonneg {α : Type*} (p q : PMF α) : 0 ≤ tvDist p q :=
  (abs_nonneg _).trans (event_le_tv p q ∅)

private theorem tv_symm {α : Type*} (p q : PMF α) : tvDist p q = tvDist q p := by
  simp only [tvDist, abs_sub_comm (a := (p.toOuterMeasure _).toReal)]

private theorem tv_triangle {α : Type*} (p q r : PMF α) :
    tvDist p r ≤ tvDist p q + tvDist q r := by
  apply ciSup_le
  intro A
  exact (abs_sub_le _ (q.toOuterMeasure A).toReal _).trans
    (add_le_add (event_le_tv p q A) (event_le_tv q r A))

private theorem sum_weight_toReal {α : Type*} (p : PMF α) (s : Finset α)
    (hs : p.support ⊆ s) (f : α → ℝ≥0∞) (hf : ∀ x, f x ≠ ∞) :
    (∑' x, p x * f x).toReal = ∑ x ∈ s, (p x).toReal * (f x).toReal := by
  classical
  rw [tsum_eq_sum (s := s) (fun x hx => by
    rw [(p.apply_eq_zero_iff x).mpr (fun hm => hx (hs hm)), zero_mul])]
  rw [ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (p.apply_ne_top x) (hf x))]
  simp only [ENNReal.toReal_mul]

private theorem event_sum {α : Type*} (p : PMF α) (s : Finset α) (hs : p.support ⊆ s)
    (A : Set α) [DecidablePred (· ∈ A)] :
    (p.toOuterMeasure A).toReal = ∑ x ∈ s.filter (· ∈ A), (p x).toReal := by
  rw [PMF.toOuterMeasure_apply]
  have h : A.indicator p = fun x => p x * A.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [h, sum_weight_toReal p s hs]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ A <;> simp [hx]
  · intro x
    by_cases hx : x ∈ A <;> simp [hx]

private theorem signed_sum_le_tv {α : Type*} (p q : PMF α) (s : Finset α)
    (hp : p.support ⊆ s) (hq : q.support ⊆ s) (f : α → ℝ)
    (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1) :
    (∑ x ∈ s, ((p x).toReal - (q x).toReal) * f x) ≤ tvDist p q := by
  classical
  let A : Set α := {x | (q x).toReal ≤ (p x).toReal}
  calc
    _ ≤ ∑ x ∈ s, if x ∈ A then (p x).toReal - (q x).toReal else 0 := by
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hx
      · exact mul_le_of_le_one_right (sub_nonneg.mpr hx) (hf₁ x)
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hx)) (hf₀ x)
    _ = (p.toOuterMeasure A).toReal - (q.toOuterMeasure A).toReal := by
      rw [event_sum p s hp A, event_sum q s hq A, ← Finset.sum_sub_distrib, Finset.sum_filter]
    _ ≤ _ := (le_abs_self _).trans (event_le_tv p q A)

private theorem tv_bind_le {α β : Type*} (p q : PMF α) (s : Finset α)
    (hp : p.support ⊆ s) (hq : q.support ⊆ s) (K : α → PMF β) :
    tvDist (p.bind K) (q.bind K) ≤ tvDist p q := by
  apply ciSup_le
  intro A
  let f (x : α) := ((K x).toOuterMeasure A).toReal
  have hf₀ (x : α) : 0 ≤ f x := ENNReal.toReal_nonneg
  have hK (x : α) := ne_top_of_le_ne_top ENNReal.one_ne_top (event_le_one (K x) A)
  have hf₁ (x : α) : f x ≤ 1 := by
    simpa [f] using (ENNReal.toReal_le_toReal (hK x) ENNReal.one_ne_top).2
      (event_le_one (K x) A)
  simp only [PMF.toOuterMeasure_bind_apply, sum_weight_toReal p s hp _ hK,
    sum_weight_toReal q s hq _ hK, ← Finset.sum_sub_distrib, ← sub_mul]
  have h₁ := signed_sum_le_tv p q s hp hq f hf₀ hf₁
  have h₂ := (signed_sum_le_tv q p s hq hp f hf₀ hf₁).trans_eq (tv_symm q p)
  apply abs_le.mpr
  refine ⟨?_, h₁⟩
  apply neg_le.mp
  rw [← Finset.sum_neg_distrib]
  simpa only [← neg_mul, neg_sub, f] using h₂

private theorem class_support_finite (S : FiniteGraph) (n : ℕ) :
    (lpamClassLaw S n).support.Finite := by
  rw [lpamClassLaw, PMF.support_map]
  exact (law_support_finite S n).image _

private theorem class_dist_tendsto (S T : FiniteGraph) :
    Tendsto (fun n => tvDist (lpamClassLaw S n) (lpamClassLaw T n)) atTop (𝓝 (seedDist S T)) := by
  classical
  let N := max S.size T.size
  let f (n : ℕ) := tvDist (lpamClassLaw S n) (lpamClassLaw T n)
  have ha : Antitone (fun k : ℕ => f (k + N)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    have hS : S.size ≤ k + N := (le_max_left _ _).trans (Nat.le_add_left _ _)
    have hT : T.size ≤ k + N := (le_max_right _ _).trans (Nat.le_add_left _ _)
    let p := lpamClassLaw S (k + N)
    let q := lpamClassLaw T (k + N)
    let h := (class_support_finite S (k + N)).union (class_support_finite T (k + N))
    have hc := tv_bind_le p q h.toFinset
      (fun x hx => h.mem_toFinset.mpr (Or.inl hx))
      (fun x hx => h.mem_toFinset.mpr (Or.inr hx)) classStep
    simpa only [f, Nat.succ_add, ← class_law_succ S hS, ← class_law_succ T hT, p, q] using hc
  have hb : BddBelow (Set.range fun k : ℕ => f (k + N)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact tv_nonneg _ _⟩
  have hc := (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciInf ha hb)
  simpa only [seedDist, ← hc.limUnder_eq] using hc

private theorem degree_attach_old (S : FiniteGraph) (u v : Fin S.size) :
    (S.attach u).degree v.castSucc = S.degree v + if v = u then 1 else 0 := by
  classical
  have he : attachIsoLeaf S u (some v) = v.castSucc :=
    finSuccEquiv'_symm_some_below (Fin.castSucc_lt_last v)
  unfold FiniteGraph.degree
  rw [← he, (attachIsoLeaf S u).degree_eq]
  have h := AttachmentMartingaleAux.degree_adjoinLeaf_some S.graph u v
  by_cases hv : v = u <;> simpa only [ite_eq_left, ite_eq_right, hv] using h

private theorem degree_attach_new (S : FiniteGraph) (u : Fin S.size) :
    (S.attach u).degree (Fin.last S.size) = 1 := by
  classical
  have he : attachIsoLeaf S u none = Fin.last S.size := rfl
  unfold FiniteGraph.degree
  rw [← he, (attachIsoLeaf S u).degree_eq]
  exact AttachmentMartingaleAux.degree_adjoinLeaf_none S.graph u

private theorem attach_in_support (S : FiniteGraph) (u : Fin S.size) (hu : 0 < S.degree u) :
    S.attach u ∈ S.step.support := by
  classical
  have hdeg : (S.degree u : ℝ≥0∞) ≠ 0 := by exact_mod_cast hu.ne'
  have hn : (∑' v, (S.degree v : ℝ≥0∞)) ≠ 0 :=
    fun h => hdeg (ENNReal.tsum_eq_zero.mp h u)
  rw [FiniteGraph.step, dite_eq_left hn, PMF.mem_support_map_iff]
  exact ⟨u, (PMF.mem_support_normalize_iff _ _ _).mpr hdeg, rfl⟩

private theorem exists_grow_at_vertex (S : FiniteGraph) (u : Fin S.size) (hu : 0 < S.degree u)
    (D : ℕ) (hD : 1 ≤ D) (hbound : ∀ v, v ≠ u → S.degree v ≤ D) (k : ℕ) :
    ∃ T ∈ (S.lpamLaw (S.size + k)).support,
      ∃ v : Fin T.size, T.degree v = S.degree u + k ∧ ∀ w, w ≠ v → T.degree w ≤ D := by
  induction k with
  | zero =>
    exact ⟨S, by simp [FiniteGraph.lpamLaw], u, by simp, hbound⟩
  | succ k ih =>
    obtain ⟨T, hT, v, hv, hother⟩ := ih
    refine ⟨T.attach v, ?_, v.castSucc, ?_, ?_⟩
    · rw [← Nat.add_assoc, law_succ S (by omega), PMF.mem_support_bind_iff]
      exact ⟨T, hT, attach_in_support T v (by omega)⟩
    · rw [degree_attach_old]
      simp [hv, Nat.add_assoc]
    · intro w hw
      refine Fin.lastCases ?_ (fun z hz => ?_) w hw
      · intro _
        rw [degree_attach_new]
        exact hD
      · have hz' : z ≠ v := fun h => hz (congrArg Fin.castSucc h)
        simpa [degree_attach_old, hz'] using hother z hz'

private theorem exists_outside_seed_class (S T : FiniteGraph) (hS : S.IsTree)
    (hS3 : 3 ≤ S.size) (hst : S.size ≤ T.size) (hne : ¬ S.Iso T) :
    ∃ U ∈ (S.lpamLaw T.size).support, ¬ U.Iso T := by
  classical
  by_cases heq : S.size = T.size
  · exact ⟨S, by simp [FiniteGraph.lpamLaw, ← heq], hne⟩
  let : Nontrivial (Fin S.size) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have ht : S.graph.IsTree := hS
  obtain ⟨u, hu⟩ := S.graph.exists_maximal_degree_vertex
  obtain ⟨v, hv⟩ := ht.exists_vert_degree_one_of_nontrivial
  have hmax (w : Fin S.size) : S.degree w ≤ S.degree u := by
    simpa [FiniteGraph.degree, hu] using S.graph.degree_le_maxDegree w
  have hu₂ : 2 ≤ S.degree u := by
    by_contra! h
    have hsum : ∑ w : Fin S.size, S.degree w ≤ S.size := by
      simpa using Finset.sum_le_sum (s := Finset.univ)
        (fun w _ => show S.degree w ≤ 1 by have := hmax w; omega)
    have hd := S.graph.sum_degrees_eq_twice_card_edges
    have he := ht.card_edgeFinset
    rw [Fintype.card_fin] at he
    change (∑ w : Fin S.size, S.degree w) = _ at hd
    omega
  have hv₁ : S.degree v = 1 := hv
  let k := T.size - S.size
  have hk : 0 < k := by dsimp [k]; omega
  have hn : S.size + k = T.size := Nat.add_sub_of_le hst
  obtain ⟨U, hU, a, ha, _⟩ := exists_grow_at_vertex S u (by omega)
    (S.degree u) (by omega) (fun w _ => hmax w) k
  obtain ⟨V, hV, b, hb, hb'⟩ := exists_grow_at_vertex S v (by omega)
    (S.degree u) (by omega) (fun w _ => hmax w) k
  rw [hn] at hU hV
  by_cases hUT : U.Iso T
  · refine ⟨V, hV, ?_⟩
    rintro ⟨eV⟩
    obtain ⟨eU⟩ := hUT
    let e := eU.trans eV.symm
    have hd := degree_congr e a
    by_cases h : e a = b
    · rw [h, hb, hv₁, ha] at hd
      omega
    · have hsmall := hb' (e a) h
      omega
  · exact ⟨U, hU, hUT⟩

private theorem degree_pos_of_tree (S : FiniteGraph) (hS : S.IsTree) (hn : 2 ≤ S.size)
    (u : Fin S.size) : 0 < S.degree u := by
  classical
  let : Nontrivial (Fin S.size) := Fin.nontrivial_iff_two_le.mpr hn
  exact (show S.graph.IsTree from hS).connected.preconnected.degree_pos_of_nontrivial u

private noncomputable def degreePattern (S : FiniteGraph) (hS : S.IsTree) (hn : 2 ≤ S.size) :
    DecoratedTree :=
  ⟨S.size, S.graph, hS, fun u => ⟨S.degree u, degree_pos_of_tree S hS hn u⟩⟩

private theorem observable_nonneg (τ : DecoratedTree) (T : FiniteGraph) :
    0 ≤ observable τ T := Nat.cast_nonneg _

private theorem degreePattern_pos (S : FiniteGraph) (hS : S.IsTree) (hn : 2 ≤ S.size) :
    0 < observable (degreePattern S hS hn) S := by
  classical
  let τ := degreePattern S hS hn
  let φ : DecoratedEmbedding τ S.graph := ⟨SimpleGraph.Hom.id, fun _ _ h => h⟩
  change 0 < (decoratedObservable τ S.graph : ℝ)
  exact_mod_cast Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨φ, Finset.mem_univ _, Finset.prod_pos fun u _ => Nat.descFactorial_pos.mpr le_rfl⟩

open scoped Classical in
private theorem degreePattern_value (S T : FiniteGraph) (hS : S.IsTree) (hn : 2 ≤ S.size)
    (hT : T.IsTree) (hsize : T.size = S.size) :
    observable (degreePattern S hS hn) T =
      if T.Iso S then observable (degreePattern S hS hn) S else 0 := by
  classical
  let τ := degreePattern S hS hn
  by_cases hi : T.Iso S
  · rw [ite_eq_left hi]
    obtain ⟨e⟩ := hi
    exact congrArg (fun x : ℕ => (x : ℝ)) (decoratedObservable_congr τ T.graph S.graph e)
  · rw [ite_eq_right hi]
    have hnemb : IsEmpty (DecoratedEmbedding τ T.graph) := by
      refine ⟨fun φ => hi ?_⟩
      have hb : Function.Bijective φ.1 := (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨φ.2, by simpa [τ, degreePattern] using hsize.symm⟩
      let e := Equiv.ofBijective φ.1 hb
      let g := SimpleGraph.Iso.map e S.graph
      have hle : S.graph.map e ≤ T.graph := φ.1.map_le
      have heq : S.graph.map e = T.graph :=
        le_antisymm hle ((SimpleGraph.isTree_iff_minimal_connected.mp hT).le_of_le
          (g.isTree_iff.mp hS).connected hle)
      have g' : S.graph ≃g T.graph := heq ▸ g
      exact ⟨g'.symm⟩
    let := hnemb
    change (decoratedObservable τ T.graph : ℝ) = 0
    simp [decoratedObservable]

private theorem integral_pmf_finset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (s : Finset α) (hs : p.support ⊆ s) (f : α → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂p.toMeasure) = ∑ x ∈ s, (p x).toReal * f x := by
  classical
  have ha : ∀ᵐ x ∂p.toMeasure, x ∈ p.support := by
    rw [ae_iff]
    exact (p.toMeasure_apply_eq_zero_iff p.support_countable.measurableSet.compl).mpr
      disjoint_compl_right
  have hi : Integrable f p.toMeasure := by
    apply (integrable_const (∑ x ∈ s, ‖f x‖)).mono' hf.aestronglyMeasurable
    filter_upwards [ha] with x hx
    exact Finset.single_le_sum (fun y _ => norm_nonneg (f y)) (hs hx)
  rw [PMF.integral_eq_tsum p f hi, tsum_eq_sum (s := s)]
  · simp only [smul_eq_mul]
  · intro x hx
    rw [(p.apply_eq_zero_iff x).mpr fun h => hx (hs h), ENNReal.toReal_zero, zero_smul]

private theorem mean_eq_integral_law
    (hMap : ∀ (S : FiniteGraph) (k : ℕ),
      (lpamProcess S).map (fun ω => ω k) = (S.lpamLaw (S.size + k)).toMeasure)
    (S : FiniteGraph) (f : FiniteGraph → ℝ) {n : ℕ} (hn : S.size ≤ n) :
    lpamMean S f n = ∫ T, f T ∂(S.lpamLaw n).toMeasure := by
  unfold lpamMean
  rw [← Nat.add_sub_of_le hn, ← hMap]
  have h := integral_map (μ := lpamProcess S)
    (measurable_pi_apply (n - S.size)).aemeasurable
    ((measurable_from_top (f := f)).aestronglyMeasurable)
  simpa only [Nat.add_sub_cancel_left] using h.symm

private theorem support_isTree_size
    (hMap : ∀ (S : FiniteGraph) (k : ℕ),
      (lpamProcess S).map (fun ω => ω k) = (S.lpamLaw (S.size + k)).toMeasure)
    (hTree : ∀ (S : FiniteGraph), S.IsTree → 2 ≤ S.size → ∀ k : ℕ,
      ∀ᵐ ω ∂(lpamProcess S), (ω k).IsTree ∧ (ω k).size = S.size + k)
    (S : FiniteGraph) (hS : S.IsTree) (hS₂ : 2 ≤ S.size) {n : ℕ} (hn : S.size ≤ n)
    (T : FiniteGraph) (hT : T ∈ (S.lpamLaw n).support) : T.IsTree ∧ T.size = n := by
  let k := n - S.size
  have he : S.size + k = n := Nat.add_sub_of_le hn
  have ha := (ae_map_iff (μ := lpamProcess S)
    (f := fun ω : ℕ → FiniteGraph => ω k) (measurable_pi_apply k).aemeasurable
    (p := fun U : FiniteGraph => U.IsTree ∧ U.size = S.size + k) (by trivial)).mpr
    (hTree S hS hS₂ k)
  rw [hMap, he, ae_iff_of_countable] at ha
  exact ha T (by simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton T)]
    using (PMF.mem_support_iff _ _).mp hT)

private theorem exists_different_means
    (hMap : ∀ (S : FiniteGraph) (k : ℕ),
      (lpamProcess S).map (fun ω => ω k) = (S.lpamLaw (S.size + k)).toMeasure)
    (hTree : ∀ (S : FiniteGraph), S.IsTree → 2 ≤ S.size → ∀ k : ℕ,
      ∀ᵐ ω ∂(lpamProcess S), (ω k).IsTree ∧ (ω k).size = S.size + k)
    (S T : FiniteGraph) (hS : S.IsTree) (hT : T.IsTree) (hS₃ : 3 ≤ S.size) (hT₃ : 3 ≤ T.size)
    (hle : S.size ≤ T.size) (hne : ¬ S.Iso T) :
    ∃ τ : DecoratedTree, lpamMean S (observable τ) T.size ≠ lpamMean T (observable τ) T.size := by
  classical
  have hT₂ : 2 ≤ T.size := by omega
  let τ := degreePattern T hT hT₂
  refine ⟨τ, ne_of_lt ?_⟩
  rw [mean_eq_integral_law hMap S _ hle, mean_eq_integral_law hMap T _ le_rfl]
  rw [show T.lpamLaw T.size = PMF.pure T by simp [FiniteGraph.lpamLaw], PMF.toMeasure_pure,
    integral_dirac _ T]
  let p := S.lpamLaw T.size
  let s := (law_support_finite S T.size).toFinset
  have hp : p.support ⊆ s := fun _ h => (Set.Finite.mem_toFinset _).mpr h
  obtain ⟨U, hU, hUne⟩ := exists_outside_seed_class S T hS hS₃ hle hne
  have hval (V : FiniteGraph) (hV : V ∈ s) : observable τ V ≤ observable τ T := by
    have hsupp : V ∈ p.support := (Set.Finite.mem_toFinset _).mp hV
    obtain ⟨hVt, hVs⟩ := support_isTree_size hMap hTree S hS (by omega) hle V hsupp
    change observable (degreePattern T hT hT₂) V ≤ observable τ T
    rw [degreePattern_value T V hT hT₂ hVt hVs]
    split
    · exact le_rfl
    · exact observable_nonneg _ _
  have hUzero : observable τ U = 0 := by
    obtain ⟨hUt, hUs⟩ := support_isTree_size hMap hTree S hS (by omega) hle U hU
    change observable (degreePattern T hT hT₂) U = 0
    rw [degreePattern_value T U hT hT₂ hUt hUs, ite_eq_right hUne]
  have hone : ∑ x ∈ s, (p x).toReal = 1 := by
    simpa [p.tsum_coe] using (sum_weight_toReal p s hp (fun _ => 1) fun _ => ENNReal.one_ne_top).symm
  rw [integral_pmf_finset p s hp _ measurable_from_top]
  calc
    _ < ∑ V ∈ s, (p V).toReal * observable τ T := by
      refine Finset.sum_lt_sum (fun V hV => mul_le_mul_of_nonneg_left (hval V hV)
        ENNReal.toReal_nonneg) ⟨U, hp hU, ?_⟩
      rw [hUzero]
      exact mul_lt_mul_of_pos_left (degreePattern_pos T hT hT₂)
        (ENNReal.toReal_pos hU (p.apply_ne_top U))
    _ = _ := by rw [← Finset.sum_mul, hone, one_mul]

private theorem decorated_lt_wf : WellFounded ((· < ·) : DecoratedTree → DecoratedTree → Prop) := by
  refine Subrelation.wf ?_ (InvImage.wf
    (fun σ : DecoratedTree => (σ.weight, σ.vertexCount)) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  intro σ τ h
  rcases h with ⟨h, _⟩ | ⟨h, hv⟩
  · exact Prod.Lex.left _ _ h
  · exact Prod.lex_def.mpr (Or.inr ⟨h, hv⟩)

private noncomputable def combination (c : ℕ → DecoratedTree → DecoratedTree →₀ ℝ)
    (n : ℕ) (τ : DecoratedTree) (S : FiniteGraph) : ℝ :=
  (c n τ).sum fun σ a => a * observable σ S

private theorem combination_congr (c : ℕ → DecoratedTree → DecoratedTree →₀ ℝ)
    (n : ℕ) (τ : DecoratedTree) (S T : FiniteGraph) (h : S.Iso T) :
    combination c n τ S = combination c n τ T := by
  obtain ⟨e⟩ := h
  unfold combination Finsupp.sum observable
  simp only [decoratedObservable_congr _ _ _ e]

private theorem combination_mean
    (hLp : ∀ (S : FiniteGraph) (k : ℕ) (f : FiniteGraph → ℝ) (p : ℝ≥0∞),
      MemLp (fun ω => f (ω k)) p (lpamProcess S))
    (c : ℕ → DecoratedTree → DecoratedTree →₀ ℝ) (τ : DecoratedTree) (S : FiniteGraph) (n : ℕ) :
    lpamMean S (combination c n τ) n =
      (c n τ).sum fun σ a => a * lpamMean S (observable σ) n := by
  unfold lpamMean combination Finsupp.sum
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro σ _
    exact ((hLp S (n - S.size) (observable σ) 1).integrable le_rfl).const_mul _

private theorem exists_different_combination_means
    (hLp : ∀ (S : FiniteGraph) (k : ℕ) (f : FiniteGraph → ℝ) (p : ℝ≥0∞),
      MemLp (fun ω => f (ω k)) p (lpamProcess S))
    (c : ℕ → DecoratedTree → DecoratedTree →₀ ℝ) (n : ℕ) (S T : FiniteGraph)
    (htri : ∀ τ σ, c n τ σ ≠ 0 → σ ≤ τ) (hpos : ∀ τ, 0 < c n τ τ)
    (hex : ∃ τ : DecoratedTree, lpamMean S (observable τ) n ≠ lpamMean T (observable τ) n) :
    ∃ τ : DecoratedTree, lpamMean S (combination c n τ) n ≠ lpamMean T (combination c n τ) n := by
  classical
  obtain ⟨τ, hτ, hmin⟩ := decorated_lt_wf.has_min _ hex
  refine ⟨τ, ?_⟩
  rw [combination_mean hLp, combination_mean hLp]
  unfold Finsupp.sum
  intro heq
  have hnon := mul_ne_zero (hpos τ).ne' (sub_ne_zero.mpr hτ)
  apply hnon
  have hmem : τ ∈ (c n τ).support := Finsupp.mem_support_iff.mpr (hpos τ).ne'
  let d (σ : DecoratedTree) :=
    c n τ σ * (lpamMean S (observable σ) n - lpamMean T (observable σ) n)
  have hz : ∑ σ ∈ (c n τ).support, d σ = 0 := by
    simp only [d, mul_sub, Finset.sum_sub_distrib, heq, sub_self]
  rw [Finset.sum_eq_single τ (fun σ hσ hne => ?_) (fun h => False.elim (h hmem))] at hz
  · exact hz
  · have hs := htri τ σ (Finsupp.mem_support_iff.mp hσ)
    have he : lpamMean S (observable σ) n = lpamMean T (observable σ) n :=
      not_not.mp (fun h => hmin σ h (lt_of_le_of_ne hs hne))
    simp [d, he]

private theorem sum_abs_mass_le {α : Type*} (p q : PMF α) (s : Finset α)
    (hp : p.support ⊆ s) (hq : q.support ⊆ s) :
    (∑ x ∈ s, |(p x).toReal - (q x).toReal|) ≤ 2 * tvDist p q := by
  classical
  let d (x : α) := (p x).toReal - (q x).toReal
  let f (x : α) : ℝ := if 0 ≤ d x then 1 else 0
  let g (x : α) : ℝ := if 0 ≤ d x then 0 else 1
  have hf := signed_sum_le_tv p q s hp hq f
    (fun x => by dsimp [f]; split <;> norm_num)
    (fun x => by dsimp [f]; split <;> norm_num)
  have hg := signed_sum_le_tv q p s hq hp g
    (fun x => by dsimp [g]; split <;> norm_num)
    (fun x => by dsimp [g]; split <;> norm_num)
  rw [tv_symm q p] at hg
  calc
    _ = (∑ x ∈ s, d x * f x) + ∑ x ∈ s, ((q x).toReal - (p x).toReal) * g x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      change |d x| = _
      by_cases hx : 0 ≤ d x
      · simp [f, g, hx, abs_of_nonneg hx]
      · rw [abs_of_neg (lt_of_not_ge hx)]
        simp only [f, g, ite_eq_right hx, mul_zero, mul_one, zero_add]
        exact neg_sub _ _
    _ ≤ _ := by linarith

private theorem mean_gap_sq_le {α : Type*} (p q : PMF α) (s : Finset α)
    (hp : p.support ⊆ s) (hq : q.support ⊆ s) (f : α → ℝ) :
    ((∑ x ∈ s, (p x).toReal * f x) - ∑ x ∈ s, (q x).toReal * f x) ^ 2 ≤
      (2 * tvDist p q) * ((∑ x ∈ s, (p x).toReal * f x ^ 2) +
        ∑ x ∈ s, (q x).toReal * f x ^ 2) := by
  let d (x : α) := (p x).toReal - (q x).toReal
  have hab (x : α) : |d x| ≤ (p x).toReal + (q x).toReal := by
    have hp₀ : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
    have hq₀ : 0 ≤ (q x).toReal := ENNReal.toReal_nonneg
    apply abs_le.mpr
    dsimp [d]
    constructor <;> linarith
  have hc : (∑ x ∈ s, |d x| * |f x|) ^ 2 ≤
      (∑ x ∈ s, |d x|) * ∑ x ∈ s, |d x| * f x ^ 2 := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (r := fun x => |d x| * |f x|) (f := fun x => |d x|) (g := fun x => |d x| * f x ^ 2)
    · exact fun _ _ => abs_nonneg _
    · exact fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    · intro x _
      rw [mul_pow, sq_abs (f x), pow_two |d x|, mul_assoc]
  calc
    _ = |∑ x ∈ s, d x * f x| ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul, sq_abs, d]
    _ ≤ (∑ x ∈ s, |d x| * |f x|) ^ 2 := by
      apply (sq_le_sq₀ (abs_nonneg _) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (abs_nonneg _) (abs_nonneg _))).mpr
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun x => d x * f x) s
    _ ≤ _ := hc
    _ ≤ _ := by
      have ha := sum_abs_mass_le p q s hp hq
      have hb : (∑ x ∈ s, |d x| * f x ^ 2) ≤
          (∑ x ∈ s, (p x).toReal * f x ^ 2) + ∑ x ∈ s, (q x).toReal * f x ^ 2 := by
        rw [← Finset.sum_add_distrib]
        simp_rw [← add_mul]
        exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hab x) (sq_nonneg _)
      exact mul_le_mul ha hb
        (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
        (mul_nonneg (by norm_num) (tv_nonneg p q))

private theorem square_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) (R : ℝ≥0) (hR : eLpNorm f 2 μ ≤ R) :
    (∫ x, f x ^ 2 ∂μ) ≤ (R : ℝ) ^ 2 := by
  have he := hf.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num)
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hnon : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  simp only [htwo, Real.rpow_two, Real.norm_eq_abs, sq_abs] at he
  rw [inv_eq_one_div, ← Real.sqrt_eq_rpow] at he
  have hh := ENNReal.toReal_mono ENNReal.coe_ne_top hR
  rw [he, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.coe_toReal] at hh
  exact (Real.sqrt_le_iff.mp hh).2

private local instance : MeasurableSingletonClass GraphClass := ⟨fun _ => trivial⟩

private noncomputable def classCombination
    (c : ℕ → DecoratedTree → DecoratedTree →₀ ℝ) (n : ℕ) (τ : DecoratedTree) : GraphClass → ℝ :=
  Quotient.lift (combination c n τ) (combination_congr c n τ)

private theorem class_integral_eq_coordinate
    (hMap : ∀ (S : FiniteGraph) (k : ℕ),
      (lpamProcess S).map (fun ω => ω k) = (S.lpamLaw (S.size + k)).toMeasure)
    (S : FiniteGraph) {n : ℕ} (hn : S.size ≤ n) (f : GraphClass → ℝ) :
    (∫ C, f C ∂(lpamClassLaw S n).toMeasure) =
      ∫ ω, f (cls (ω (n - S.size))) ∂lpamProcess S := by
  have hm : Measurable (fun U : FiniteGraph => cls U) := measurable_from_top
  unfold lpamClassLaw
  change (∫ C, f C ∂((S.lpamLaw n).map cls).toMeasure) = _
  rw [← PMF.toMeasure_map cls _ hm, integral_map hm.aemeasurable
    (measurable_from_top (f := f)).aestronglyMeasurable]
  exact (mean_eq_integral_law hMap S (fun U => f (cls U)) hn).symm

private theorem combination_const_mean (c : ℕ → DecoratedTree → DecoratedTree →₀ ℝ)
    (τ : DecoratedTree) (S : FiniteGraph)
    (hM : Martingale (decoratedCombination c τ S) classFiltration (lpamProcess S))
    {m n : ℕ} (hm : S.size ≤ m) (hmn : m ≤ n) :
    lpamMean S (combination c m τ) m = lpamMean S (combination c n τ) n := by
  have h := hM.setIntegral_eq (Nat.sub_le_sub_right hmn S.size)
    (s := Set.univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  change (∫ ω, combination c (S.size + (m - S.size)) τ (ω (m - S.size)) ∂lpamProcess S) =
    ∫ ω, combination c (S.size + (n - S.size)) τ (ω (n - S.size)) ∂lpamProcess S at h
  rwa [Nat.add_sub_of_le hm, Nat.add_sub_of_le (hm.trans hmn)] at h

private theorem seedDist_pos_of_combination
    (hMap : ∀ (S : FiniteGraph) (k : ℕ),
      (lpamProcess S).map (fun ω => ω k) = (S.lpamLaw (S.size + k)).toMeasure)
    (hLp : ∀ (S : FiniteGraph) (k : ℕ) (f : FiniteGraph → ℝ) (p : ℝ≥0∞),
      MemLp (fun ω => f (ω k)) p (lpamProcess S))
    (c : ℕ → DecoratedTree → DecoratedTree →₀ ℝ) (τ : DecoratedTree)
    (S T : FiniteGraph) (m : ℕ) (hSm : S.size ≤ m) (hTm : T.size ≤ m)
    (hS : Martingale (decoratedCombination c τ S) classFiltration (lpamProcess S))
    (hT : Martingale (decoratedCombination c τ T) classFiltration (lpamProcess T))
    (R Q : ℝ≥0) (hR : ∀ k, eLpNorm (decoratedCombination c τ S k) 2 (lpamProcess S) ≤ R)
    (hQ : ∀ k, eLpNorm (decoratedCombination c τ T k) 2 (lpamProcess T) ≤ Q)
    (hne : lpamMean S (combination c m τ) m ≠ lpamMean T (combination c m τ) m) :
    0 < seedDist S T := by
  classical
  let δ := lpamMean S (combination c m τ) m - lpamMean T (combination c m τ) m
  let B : ℝ := (R : ℝ) ^ 2 + (Q : ℝ) ^ 2 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hδ : 0 < δ ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hbd : ∀ n ≥ m, δ ^ 2 / (2 * B) ≤ tvDist (lpamClassLaw S n) (lpamClassLaw T n) := by
    intro n hn
    let p := lpamClassLaw S n
    let q := lpamClassLaw T n
    let hs := (class_support_finite S n).union (class_support_finite T n)
    let s := hs.toFinset
    have hp : p.support ⊆ s := fun _ h => hs.mem_toFinset.mpr (Or.inl h)
    have hq : q.support ⊆ s := fun _ h => hs.mem_toFinset.mpr (Or.inr h)
    let F := classCombination c n τ
    have hF : Measurable F := measurable_from_top
    have hpow : Measurable (fun C => F C ^ 2) := hF.pow_const 2
    have mean_eq (U : FiniteGraph) (hU : U.size ≤ m) :
        (∫ C, F C ∂(lpamClassLaw U n).toMeasure) = lpamMean U (combination c n τ) n :=
      class_integral_eq_coordinate hMap U (hU.trans hn) F
    have square_le (U : FiniteGraph) (hU : U.size ≤ m) (r : ℝ≥0)
        (hr : ∀ k, eLpNorm (decoratedCombination c τ U k) 2 (lpamProcess U) ≤ r) :
        (∫ C, F C ^ 2 ∂(lpamClassLaw U n).toMeasure) ≤ (r : ℝ) ^ 2 := by
      rw [class_integral_eq_coordinate hMap U (hU.trans hn)]
      let k := n - U.size
      have he : U.size + k = n := Nat.add_sub_of_le (hU.trans hn)
      have hr' := hr k
      change eLpNorm (fun ω => combination c (U.size + k) τ (ω k)) 2 (lpamProcess U) ≤ r at hr'
      rw [he] at hr'
      exact square_integral_le (hLp U k (combination c n τ) 2) r hr'
    have hm := mean_gap_sq_le p q s hp hq F
    rw [← integral_pmf_finset p s hp F hF, ← integral_pmf_finset q s hq F hF,
      ← integral_pmf_finset p s hp _ hpow, ← integral_pmf_finset q s hq _ hpow,
      mean_eq S hSm, mean_eq T hTm,
      ← combination_const_mean c τ S hS hSm hn, ← combination_const_mean c τ T hT hTm hn] at hm
    have hSq := add_le_add (square_le S hSm R hR) (square_le T hTm Q hQ)
    have hSq' : ((∫ C, F C ^ 2 ∂p.toMeasure) + ∫ C, F C ^ 2 ∂q.toMeasure) ≤ B :=
      hSq.trans (le_add_of_nonneg_right (by norm_num))
    have hh := hm.trans (mul_le_mul_of_nonneg_left hSq' (mul_nonneg (by norm_num) (tv_nonneg p q)))
    apply (div_le_iff₀ (by positivity : 0 < 2 * B)).mpr
    convert hh using 1
    ring
  exact (div_pos hδ (by positivity)).trans_le
    (ge_of_tendsto (class_dist_tendsto S T) ((eventually_ge_atTop m).mono fun n hn => hbd n hn))

private theorem seedDist_symm (S T : FiniteGraph) : seedDist S T = seedDist T S := by
  unfold seedDist
  congr 1
  funext n
  exact tv_symm _ _

private theorem seedDist_of_iso {S T : FiniteGraph} (h : S.Iso T) : seedDist S T = 0 := by
  apply tendsto_nhds_unique (class_dist_tendsto S T)
  convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) using 1
  funext n
  rw [class_law_congr h n]
  simp [tvDist]

/-- Proposition 5 implies the limit and metric assertions of Theorem 1. -/
theorem theorem1_of
    (h5 : ∃ c : ℕ → DecoratedTree → DecoratedTree →₀ ℝ,
      (∀ n τ σ, c n τ σ ≠ 0 → σ ≤ τ) ∧
      (∀ n τ, 2 ≤ n → 0 < c n τ τ) ∧
      ∀ S : FiniteGraph, S.IsTree → 2 ≤ S.size → ∀ τ,
        Martingale (decoratedCombination c τ S) classFiltration (lpamProcess S) ∧
        Martingale (decoratedCombination c τ S) labelledFiltration (lpamProcess S) ∧
        ∃ R : ℝ≥0, ∀ k, eLpNorm (decoratedCombination c τ S k) 2 (lpamProcess S) ≤ R)
    (hMap : ∀ (S : FiniteGraph) (k : ℕ),
      (lpamProcess S).map (fun ω => ω k) = (S.lpamLaw (S.size + k)).toMeasure)
    (hTree : ∀ (S : FiniteGraph) (_hS : S.IsTree) (_hS2 : 2 ≤ S.size) (k : ℕ),
      ∀ᵐ ω ∂(lpamProcess S), (ω k).IsTree ∧ (ω k).size = S.size + k)
    (hLp : ∀ (S : FiniteGraph) (k : ℕ) (f : FiniteGraph → ℝ) (p : ℝ≥0∞),
      MemLp (fun ω => f (ω k)) p (lpamProcess S)) :
    (∀ S₁ S₂ : FiniteGraph, S₁.IsTree → S₂.IsTree → 2 ≤ S₁.size → 2 ≤ S₂.size →
      Tendsto (fun n => tvDist (lpamClassLaw S₁ n) (lpamClassLaw S₂ n)) atTop
        (𝓝 (seedDist S₁ S₂))) ∧
    (∀ S₁ S₂ : FiniteGraph, S₁.IsTree → S₂.IsTree → 3 ≤ S₁.size → 3 ≤ S₂.size →
      (seedDist S₁ S₂ = 0 ↔ S₁.Iso S₂)) ∧
    (∀ S₁ S₂ : FiniteGraph, S₁.IsTree → S₂.IsTree → 3 ≤ S₁.size → 3 ≤ S₂.size →
      0 ≤ seedDist S₁ S₂ ∧ seedDist S₁ S₂ = seedDist S₂ S₁) ∧
    (∀ S₁ S₂ S₃ : FiniteGraph, S₁.IsTree → S₂.IsTree → S₃.IsTree →
      3 ≤ S₁.size → 3 ≤ S₂.size → 3 ≤ S₃.size →
        seedDist S₁ S₃ ≤ seedDist S₁ S₂ + seedDist S₂ S₃) := by
  obtain ⟨c, htri, hdiag, hM⟩ := h5
  have hpos (S T : FiniteGraph) (hS : S.IsTree) (hT : T.IsTree) (hS₃ : 3 ≤ S.size)
      (hT₃ : 3 ≤ T.size) (hle : S.size ≤ T.size) (hne : ¬ S.Iso T) : 0 < seedDist S T := by
    have hex := exists_different_means hMap hTree S T hS hT hS₃ hT₃ hle hne
    obtain ⟨τ, hτ⟩ := exists_different_combination_means hLp c T.size S T
      (htri T.size) (fun τ => hdiag T.size τ (by omega)) hex
    obtain ⟨hMS, _, R, hR⟩ := hM S hS (by omega) τ
    obtain ⟨hMT, _, Q, hQ⟩ := hM T hT (by omega) τ
    exact seedDist_pos_of_combination hMap hLp c τ S T T.size hle le_rfl hMS hMT R Q hR hQ hτ
  refine ⟨fun S T _ _ _ _ => class_dist_tendsto S T, ?_, ?_, ?_⟩
  · intro S T hS hT hS₃ hT₃
    refine ⟨?_, seedDist_of_iso⟩
    intro hz
    by_contra hne
    rcases le_total S.size T.size with hle | hle
    · exact (hpos S T hS hT hS₃ hT₃ hle hne).ne' hz
    · have hne' : ¬ T.Iso S := fun ⟨e⟩ => hne ⟨e.symm⟩
      exact (hpos T S hT hS hT₃ hS₃ hle hne').ne' ((seedDist_symm T S).trans hz)
  · intro S T _ _ _ _
    exact ⟨ge_of_tendsto (class_dist_tendsto S T)
      (Eventually.of_forall fun _ => tv_nonneg _ _), seedDist_symm S T⟩
  · intro S T U _ _ _ _ _ _
    exact le_of_tendsto_of_tendsto' (class_dist_tendsto S U)
      ((class_dist_tendsto S T).add (class_dist_tendsto T U)) (fun _ => tv_triangle _ _ _)

end PreferentialAttachmentSeed
