/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.LooptreeDefs
public import BGW.RandomGrowth.RemyProcess

/-!
# Looptrees and gluings as multigraphs

The finite-history coupling for looptrees and glued Rémy trees preserves loops and multiple
edges. Cylinder uniqueness then gives the equality of laws in Proposition 10.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.StableTrees
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.graphIsoClassMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSpace

namespace PreferentialAttachmentSeed

local instance multigraphClassMeasurableSpace : MeasurableSpace MultigraphClass := ⊤

private theorem multigraphClass_congr {V W E F : Type*} [Finite V] [Finite W]
    [Finite E] [Finite F] (ends : E → Sym2 V) (ends' : F → Sym2 W)
    (φ : V ≃ W) (ψ : E ≃ F) (h : ∀ e, ends' (ψ e) = (ends e).map φ) :
    multigraphClass ends = multigraphClass ends' := by
  classical
  unfold multigraphClass
  apply Quotient.sound
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite F
  let σ : Fin (Nat.card V) ≃ Fin (Nat.card W) :=
    (Finite.equivFin V).symm.trans (φ.trans (Finite.equivFin W))
  refine ⟨σ, ?_⟩
  calc
    _ = (Finset.univ : Finset E).val.map (fun e =>
        Sym2.map (Finite.equivFin W) ((ends e).map φ)) := by
      simp only [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro e _
      change Sym2.map σ (Sym2.map (Finite.equivFin V) (ends e)) =
        Sym2.map (Finite.equivFin W) (Sym2.map φ (ends e))
      induction ends e using Sym2.ind with
      | _ x y => simp [σ]
    _ = (Finset.univ : Finset E).val.map (fun e =>
          Sym2.map (Finite.equivFin W) (ends' (ψ e))) := by
      apply Multiset.map_congr rfl
      intro e _
      rw [h]
    _ = ((Finset.univ : Finset E).val.map ψ).map
        (fun f => Sym2.map (Finite.equivFin W) (ends' f)) := by
      rw [Multiset.map_map]
      rfl
    _ = (Finset.univ : Finset F).val.map
        (fun f => Sym2.map (Finite.equivFin W) (ends' f)) := by
      rw [Multiset.map_univ_val_equiv]
    _ = ((Finset.univ : Finset F).val.map ends').map
        (Sym2.map (Finite.equivFin W)) := by
      rw [Multiset.map_map]
      rfl

private theorem multigraphClass_of_isRemyLoopIso {n : ℕ} {T : Marchal.LTree n}
    {t : PlaneTree} {φ : RemyGluPoint T ≃ LoopPrimePoint t}
    {ψ : T.G.edgeSet ≃ PlaneCorner t} (h : IsRemyLoopIso T t φ ψ) :
    multigraphClass (loopEdgeEnds t) = multigraphClass (remyGluEnds T) := by
  symm
  apply multigraphClass_congr (remyGluEnds T) (loopEdgeEnds t) φ ψ
  intro e
  have he := h e
  generalize hz : remyGluEnds T e = z at he ⊢
  induction z using Sym2.ind with
  | _ x y =>
    simp only [Sym2.map_mk] at he ⊢
    unfold planeCornerEnds at he
    unfold loopEdgeEnds
    rw [Sym2.eq_iff] at he ⊢
    rcases he with he | he
    · exact Or.inl ⟨LoopPrimePoint.ext (Subtype.ext he.1),
        LoopPrimePoint.ext (Subtype.ext he.2)⟩
    · exact Or.inr ⟨LoopPrimePoint.ext (Subtype.ext he.1),
        LoopPrimePoint.ext (Subtype.ext he.2)⟩


private instance multigraphRemyStateFinite (n : ℕ) : Finite (Marchal.State n) :=
  Marchal.finite_state n

variable {n : ℕ}

open scoped Classical in
private theorem multigraph_card_edges (T : Marchal.LTree n) :
    Fintype.card T.G.edgeSet + 1 = T.m := by
  simpa only [SimpleGraph.edgeFinset_card, Fintype.card_fin] using
    T.tree.card_edgeFinset

open scoped Classical in
private theorem multigraph_card_of_loop_equivs {T : Marchal.LTree n} {t : PlaneTree}
    (φ : RemyGluPoint T ≃ LoopPrimePoint t) (ψ : T.G.edgeSet ≃ PlaneCorner t) :
    T.m = 2 * n ∧ t.size = n := by
  have hv := Nat.card_congr φ
  rw [card_remyGluPoint, Nat.card_eq_fintype_card, card_loopPrimePoint] at hv
  have he := Fintype.card_congr ψ
  rw [card_planeCorner] at he
  have ht := PlaneTree.size_pos t
  have hm := multigraph_card_edges T
  have hlo := Fintype.card_le_of_injective T.labels T.labels.injective
  simp only [Fintype.card_fin] at hlo
  omega

open scoped Classical in
private theorem multigraph_binary_of_vertex_count {T : Marchal.LTree n} (hm : T.m = 2 * n) :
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
  have hedges := multigraph_card_edges T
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

private noncomputable def multigraphCornerChoice (t : PlaneTree) : PMF (PlaneCorner t) :=
  PMF.ofFintype (fun _ => (Fintype.card (PlaneCorner t) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

open scoped Classical in
private theorem multigraphRemyStep_map_corner {k : ℕ} (T : Marchal.LTree (k + 1))
    (t : PlaneTree) (ψ : T.G.edgeSet ≃ PlaneCorner t)
    (hb : ∀ v, T.G.degree v = 1 ∨ T.G.degree v = 3) (ht : t.size = k + 1) :
    (multigraphCornerChoice t).map (fun c => (⟦Marchal.graft T (.inl (ψ.symm c))⟧ :
      Marchal.State (k + 2))) =
      Marchal.step (α := 2) one_lt_two le_rfl k ⟦T⟧ := by
  classical
  have hden : ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * 2 - 1) =
      (Fintype.card (PlaneCorner t) : ℝ≥0∞) := by
    rw [card_planeCorner, ht, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      show ((k + 1 : ℕ) : ℝ) * 2 - 1 = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring]
    exact ENNReal.ofReal_natCast _
  ext a : 1
  change ((multigraphCornerChoice t).map _) a = Marchal.stepRep one_lt_two le_rfl T a
  unfold multigraphCornerChoice Marchal.stepRep
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_sum_type]
  simp only [PMF.ofFintype_apply, Marchal.selectionPMF_apply,
    Marchal.selectionWeight_two_binary T hb, ENNReal.ofReal_one, ENNReal.ofReal_zero,
    hden, one_mul, div_eq_mul_inv, zero_mul, ite_self, Finset.sum_const_zero, add_zero]
  exact Fintype.sum_equiv ψ.symm _ _ (fun _ => rfl)

private structure MatchedMultigraph (n : ℕ) where
  tree : Marchal.LTree n
  plane : PlaneTree
  points : RemyGluPoint tree ≃ LoopPrimePoint plane
  corners : tree.G.edgeSet ≃ PlaneCorner plane
  iso : IsRemyLoopIso tree plane points corners

private noncomputable def MatchedMultigraph.ofExists {n : ℕ} (T : Marchal.LTree n)
    (t : PlaneTree) (h : ∃ φ ψ, IsRemyLoopIso T t φ ψ) : MatchedMultigraph n :=
  ⟨T, t, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

private noncomputable def multigraphMatchSeed : MatchedMultigraph 1 :=
  MatchedMultigraph.ofExists (Quotient.out Marchal.startState) PlaneTree.leaf
    (isRemyLoopIso_one _)

private noncomputable def graftMultigraphMatch {k : ℕ} (p : MatchedMultigraph (k + 1))
    (c : PlaneCorner p.plane) : MatchedMultigraph (k + 2) := by
  let e := p.corners.symm c
  have h := p.iso.graft e
  rw [show p.corners e = c from p.corners.apply_symm_apply c] at h
  exact MatchedMultigraph.ofExists (Marchal.graft p.tree (.inl e)) (planeGraft p.plane c)
    (by obtain ⟨φ, ψ, h, _⟩ := h; exact ⟨φ, ψ, h⟩)

private noncomputable def jointMultigraphHistory :
    (k : ℕ) → PMF ((i : Fin (k + 1)) → MatchedMultigraph ((i : ℕ) + 1))
  | 0 => PMF.pure (Fin.cons (α := fun i : Fin 1 => MatchedMultigraph ((i : ℕ) + 1))
      multigraphMatchSeed (fun i => i.elim0))
  | k + 1 => (jointMultigraphHistory k).bind fun h =>
      (multigraphCornerChoice (h (Fin.last k)).plane).map fun c =>
        Fin.snoc (α := fun i : Fin (k + 2) => MatchedMultigraph ((i : ℕ) + 1)) h
          (graftMultigraphMatch (h (Fin.last k)) c)

private theorem jointMultigraphHistory_map_plane (k : ℕ) :
    (jointMultigraphHistory k).map (fun h i => (h i).plane) = planeHistoryLaw k := by
  induction k with
  | zero =>
    rw [jointMultigraphHistory, planeHistoryLaw, PMF.pure_map]
    congr 1
    funext i
    have hi : i = 0 := Fin.eq_zero i
    rw [hi]
    rfl
  | succ k ih =>
    rw [jointMultigraphHistory, planeHistoryLaw, PMF.map_bind, ← ih, PMF.bind_map]
    congr 1
    funext h
    change ((multigraphCornerChoice (h (Fin.last k)).plane).map _).map _ =
      (((multigraphCornerChoice (h (Fin.last k)).plane).map
        (planeGraft (h (Fin.last k)).plane)).map _)
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext c i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.snoc_last]
      rfl
    · simp only [Function.comp_apply, Fin.snoc_castSucc]

private theorem jointMultigraphHistory_map_remy (k : ℕ) :
    (jointMultigraphHistory k).map (fun h (i : Fin (k + 1)) =>
      (⟦(h i).tree⟧ : Marchal.State ((i : ℕ) + 1))) = remyHistoryLaw k := by
  induction k with
  | zero =>
    rw [jointMultigraphHistory, remyHistoryLaw, PMF.pure_map]
    congr 1
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact Quotient.out_eq _
  | succ k ih =>
    rw [jointMultigraphHistory, remyHistoryLaw, PMF.map_bind, ← ih, PMF.bind_map]
    congr 1
    funext h
    let p : MatchedMultigraph (k + 1) := h (Fin.last k)
    have hc := multigraph_card_of_loop_equivs p.points p.corners
    have hs := multigraphRemyStep_map_corner (k := k) p.tree p.plane p.corners
      (multigraph_binary_of_vertex_count hc.1) hc.2
    change ((multigraphCornerChoice p.plane).map _).map _ =
      (Marchal.step one_lt_two le_rfl k ⟦p.tree⟧).map _
    rw [← hs, PMF.map_comp, PMF.map_comp]
    congr 1
    funext c i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.snoc_last]
      rfl
    · simp only [Function.comp_apply, Fin.snoc_castSucc]
      rfl

private theorem loopGlu_multigraphHistoryLaw_eq (k : ℕ) :
    (planeHistoryLaw k).map (fun h i => multigraphClass (loopEdgeEnds (h i))) =
      (remyHistoryLaw k).map (fun h i => multigraphClass (remyGluEnds (h i).out)) := by
  rw [← jointMultigraphHistory_map_plane, ← jointMultigraphHistory_map_remy,
    PMF.map_comp, PMF.map_comp]
  congr 1
  funext h i
  have hout : (h i).tree ≈
      (⟦(h i).tree⟧ : Marchal.State ((i : ℕ) + 1)).out := Setoid.symm (Quotient.mk_out (h i).tree)
  obtain ⟨φ, ψ, hiso⟩ := (h i).iso.congr hout
  exact multigraphClass_of_isRemyLoopIso hiso

private def iicFinEquiv (k : ℕ) : Finset.Iic k ≃ Fin (k + 1) where
  toFun i := ⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩
  invFun i := ⟨i, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def historyEquiv (X : ℕ → Type*) (k : ℕ) :
    (Π i : Finset.Iic k, X (i : ℕ)) ≃ ((i : Fin (k + 1)) → X (i : ℕ)) :=
  Equiv.piCongrLeft (fun i : Fin (k + 1) => X (i : ℕ)) (iicFinEquiv k)

private theorem measurable_historyEquiv {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (k : ℕ) : Measurable (historyEquiv X k) := by
  unfold historyEquiv
  apply measurable_piCongrLeft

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

private theorem measurable_loopMultigraphSequence : Measurable loopMultigraphSequence := by
  rw [measurable_pi_iff]
  intro n
  exact (measurable_of_countable
    (fun t : PlaneTree => multigraphClass (loopEdgeEnds t))).comp (measurable_pi_apply n)

private theorem measurable_gluMultigraphSequence : Measurable gluMultigraphSequence := by
  rw [measurable_pi_iff]
  intro n
  exact (measurable_of_countable
    (fun t : Marchal.State (n + 1) => multigraphClass (remyGluEnds t.out))).comp
      (measurable_pi_apply n)

private def multigraphHistory (k : ℕ) (ω : ℕ → MultigraphClass) :
    Fin (k + 1) → MultigraphClass :=
  fun i => ω (i : ℕ)

private theorem measurable_multigraphHistory (k : ℕ) : Measurable (multigraphHistory k) := by
  change Measurable (finHistory _ k)
  exact measurable_finHistory k

private theorem planeProcessLaw_map_observedMultigraphHistory (k : ℕ) :
    (planeProcessLaw.map loopMultigraphSequence).map (multigraphHistory k) =
      ((planeHistoryLaw k).map
        (fun h i => multigraphClass (loopEdgeEnds (h i)))).toMeasure := by
  calc
    (planeProcessLaw.map loopMultigraphSequence).map (multigraphHistory k) =
        planeProcessLaw.map (multigraphHistory k ∘ loopMultigraphSequence) :=
      Measure.map_map (measurable_multigraphHistory k) measurable_loopMultigraphSequence
    _ = planeProcessLaw.map
        ((fun h i => multigraphClass (loopEdgeEnds (h i))) ∘ planeHistory k) := by
      rfl
    _ = (planeProcessLaw.map (planeHistory k)).map
        (fun h i => multigraphClass (loopEdgeEnds (h i))) :=
      (Measure.map_map (measurable_of_countable _) (measurable_planeHistory k)).symm
    _ = ((planeHistoryLaw k).toMeasure).map
        (fun h i => multigraphClass (loopEdgeEnds (h i))) := by
      rw [planeProcessLaw_map_history]
    _ = ((planeHistoryLaw k).map
        (fun h i => multigraphClass (loopEdgeEnds (h i)))).toMeasure :=
      PMF.toMeasure_map _ _ (measurable_of_countable _)

private theorem remyProcessLaw_map_observedMultigraphHistory (k : ℕ) :
    (remyProcessLaw.map gluMultigraphSequence).map (multigraphHistory k) =
      ((remyHistoryLaw k).map
        (fun h i => multigraphClass (remyGluEnds (h i).out))).toMeasure := by
  calc
    (remyProcessLaw.map gluMultigraphSequence).map (multigraphHistory k) =
        remyProcessLaw.map (multigraphHistory k ∘ gluMultigraphSequence) :=
      Measure.map_map (measurable_multigraphHistory k) measurable_gluMultigraphSequence
    _ = remyProcessLaw.map
        ((fun h i => multigraphClass (remyGluEnds (h i).out)) ∘ remyHistory k) := by
      rfl
    _ = (remyProcessLaw.map (remyHistory k)).map
        (fun h i => multigraphClass (remyGluEnds (h i).out)) :=
      (Measure.map_map (measurable_of_countable _) (measurable_remyHistory k)).symm
    _ = ((remyHistoryLaw k).toMeasure).map
        (fun h i => multigraphClass (remyGluEnds (h i).out)) := by
      rw [remyProcessLaw_map_history]
    _ = ((remyHistoryLaw k).map
        (fun h i => multigraphClass (remyGluEnds (h i).out))).toMeasure :=
      PMF.toMeasure_map _ _ (measurable_of_countable _)

private theorem loopGlu_observedMultigraphHistoryLaw_eq (k : ℕ) :
    (planeProcessLaw.map loopMultigraphSequence).map (multigraphHistory k) =
      (remyProcessLaw.map gluMultigraphSequence).map (multigraphHistory k) := by
  rw [planeProcessLaw_map_observedMultigraphHistory,
    remyProcessLaw_map_observedMultigraphHistory, loopGlu_multigraphHistoryLaw_eq]

private theorem loopGlu_multigraphProcessLaw_eq :
    planeProcessLaw.map loopMultigraphSequence = remyProcessLaw.map gluMultigraphSequence := by
  apply ext_of_generate_finite (measurableCylinders (fun _ : ℕ => MultigraphClass))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro s hs
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
    let k := I.sup id
    let J := Finset.Iic k
    have hIJ : I ⊆ J := by
      intro i hi
      exact Finset.mem_Iic.mpr (Finset.le_sup (f := id) hi)
    let T : Set ((i : J) → MultigraphClass) :=
      Finset.restrict₂ (π := fun _ : ℕ => MultigraphClass) hIJ ⁻¹' S
    have hT : MeasurableSet T := by
      apply hS.preimage
      rw [measurable_pi_iff]
      exact fun _ => measurable_pi_apply _
    let U : Set ((i : Fin (k + 1)) → MultigraphClass) :=
      (historyEquiv (fun _ : ℕ => MultigraphClass) k).symm ⁻¹' T
    have hU : MeasurableSet U := by
      apply hT.preimage
      exact measurable_historyEquiv_symm k
    have hcyl : MeasureTheory.cylinder (α := fun _ : ℕ => MultigraphClass) I S =
        MeasureTheory.cylinder (α := fun _ : ℕ => MultigraphClass) J T := by
      rfl
    rw [hcyl]
    calc
      (planeProcessLaw.map loopMultigraphSequence)
        (MeasureTheory.cylinder (α := fun _ : ℕ => MultigraphClass) J T) =
          ((planeProcessLaw.map loopMultigraphSequence).map (multigraphHistory k)) U := by
        rw [Measure.map_apply (measurable_multigraphHistory k) hU]
        rfl
      _ = ((remyProcessLaw.map gluMultigraphSequence).map (multigraphHistory k)) U := by
        rw [loopGlu_observedMultigraphHistoryLaw_eq]
      _ = (remyProcessLaw.map gluMultigraphSequence)
        (MeasureTheory.cylinder (α := fun _ : ℕ => MultigraphClass) J T) := by
        rw [Measure.map_apply (measurable_multigraphHistory k) hU]
        rfl
  · simp

/-- **Proposition 10.** The planted looptrees and glued Rémy trees have the same laws as
multigraphs up to isomorphism and as simplified graphs up to isomorphism. -/
theorem proposition10_proof :
    planeProcessLaw.map loopMultigraphSequence = remyProcessLaw.map gluMultigraphSequence ∧
      planeProcessLaw.map plantedLoopSequence = remyProcessLaw.map remyGluSequence := by
  exact ⟨loopGlu_multigraphProcessLaw_eq, loopGlu_processLaw_eq⟩

end PreferentialAttachmentSeed
