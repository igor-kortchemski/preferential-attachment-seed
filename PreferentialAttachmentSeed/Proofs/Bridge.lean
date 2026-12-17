/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Proofs for the process and the plane tree model of `random-trees-lean`
-/

@[expose] public section

namespace PreferentialAttachmentSeed

open MeasureTheory ProbabilityTheory
open BGW.RandomGrowth
open scoped ENNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner BigOperators

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass

private noncomputable def iicZeroMeasurableEquivFinite :
    (Π _i : Finset.Iic 0, FiniteGraph) ≃ᵐ FiniteGraph where
  toFun h := h ⟨0, by simp⟩
  invFun t _ := t
  left_inv h := by
    funext i
    have hi : i = ⟨0, by simp⟩ := by
      apply Subtype.ext
      simpa using Finset.mem_Iic.mp i.2
    subst i
    rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := .of_eval (fun _ => measurable_id)

private theorem lpamProcess_map_zero_measure (S : FiniteGraph) :
    (lpamProcess S).map (fun ω => ω 0) = Measure.dirac S := by
  rw [show (fun ω : ℕ → FiniteGraph => ω 0) =
      iicZeroMeasurableEquivFinite ∘ Preorder.frestrictLe 0 from rfl,
    ← Measure.map_map iicZeroMeasurableEquivFinite.measurable
      (Preorder.measurable_frestrictLe 0),
    lpamProcess, Kernel.trajMeasure,
    Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
    Measure.map_comp _ _ iicZeroMeasurableEquivFinite.measurable,
    Kernel.id_map iicZeroMeasurableEquivFinite.measurable,
    Measure.deterministic_comp_eq_map iicZeroMeasurableEquivFinite.measurable,
    Measure.map_dirac, Measure.map_dirac]
  rfl

private theorem bind_pmf_toMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α] (p : PMF α) (f : α → PMF β) :
    p.toMeasure.bind (fun a => (f a).toMeasure) = (p.bind f).toMeasure := by
  ext s hs
  rw [Measure.bind_apply hs (measurable_of_countable _).aemeasurable,
    PMF.toMeasure_bind_apply p f s hs, lintegral_countable']
  apply tsum_congr
  intro a
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]

/-- Coordinate zero of the labelled process is almost surely the seed. -/
theorem lpamProcess_map_zero (S : FiniteGraph) : ∀ᵐ ω ∂(lpamProcess S), ω 0 = S := by
  have h0 : Measurable (fun ω : ℕ → FiniteGraph => ω 0) := measurable_pi_apply 0
  apply ae_of_ae_map h0.aemeasurable (p := fun T => T = S)
  rw [lpamProcess_map_zero_measure]
  simp

/-- The one-coordinate marginal is the law defined by iterating the preferential attachment step. -/
theorem lpamProcess_map_eval_proof (S : FiniteGraph) (k : ℕ) :
    (lpamProcess S).map (fun ω => ω k) = (S.lpamLaw (S.size + k)).toMeasure := by
  induction k with
  | zero =>
      rw [lpamProcess_map_zero_measure]
      simp [FiniteGraph.lpamLaw, PMF.toMeasure_pure]
  | succ k ih =>
      have hpair := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ => FiniteGraph) (μ₀ := Measure.dirac S) (κ := lpamKernel) (a := k)
      change (lpamProcess S).map (Preorder.frestrictLe k) ⊗ₘ lpamKernel k =
        (lpamProcess S).map (fun ω => (Preorder.frestrictLe k ω, ω (k + 1))) at hpair
      let last : (Π _i : Finset.Iic k, FiniteGraph) → FiniteGraph :=
        fun h => h ⟨k, by simp⟩
      have hlast : Measurable last := measurable_of_countable _
      have heval : (fun ω : ℕ → FiniteGraph => ω k) = last ∘ Preorder.frestrictLe k := rfl
      calc
        (lpamProcess S).map (fun ω => ω (k + 1)) =
            ((lpamProcess S).map (fun ω => (Preorder.frestrictLe k ω, ω (k + 1)))).snd := by
          rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
          rfl
        _ = ((lpamProcess S).map (Preorder.frestrictLe k) ⊗ₘ lpamKernel k).snd := by
          rw [hpair]
        _ = lpamKernel k ∘ₘ (lpamProcess S).map (Preorder.frestrictLe k) :=
          Measure.snd_compProd _ _
        _ = ((lpamProcess S).map (Preorder.frestrictLe k)).bind
            (fun h => (last h).step.toMeasure) := rfl
        _ = (((lpamProcess S).map (Preorder.frestrictLe k)).map last).bind
            (fun T => T.step.toMeasure) := by
          rw [Measure.bind_map hlast.aemeasurable (measurable_of_countable _).aemeasurable]
        _ = ((lpamProcess S).map (fun ω => ω k)).bind (fun T => T.step.toMeasure) := by
          rw [heval, Measure.map_map hlast (Preorder.measurable_frestrictLe k)]
        _ = (S.lpamLaw (S.size + k)).toMeasure.bind (fun T => T.step.toMeasure) := by rw [ih]
        _ = ((S.lpamLaw (S.size + k)).bind FiniteGraph.step).toMeasure :=
          bind_pmf_toMeasure _ _
        _ = (S.lpamLaw (S.size + (k + 1))).toMeasure := by
          simp [FiniteGraph.lpamLaw, Function.iterate_succ_apply']

private theorem ae_lpamProcess_induction (S : FiniteGraph) (R : ℕ → FiniteGraph → Prop)
    (hzero : R 0 S) (hstep : ∀ k T, R k T → ∀ᵐ U ∂T.step.toMeasure, R (k + 1) U) (k : ℕ) :
    ∀ᵐ ω ∂(lpamProcess S), R k (ω k) := by
  induction k with
  | zero =>
      have h0 : Measurable (fun ω : ℕ → FiniteGraph => ω 0) := measurable_pi_apply 0
      apply ae_of_ae_map h0.aemeasurable (p := R 0)
      rw [lpamProcess_map_zero_measure]
      simp [hzero]
  | succ k ih =>
      have hfirst : ∀ᵐ h ∂((lpamProcess S).map (Preorder.frestrictLe k)),
          R k (h ⟨k, by simp⟩) := by
        exact (ae_map_iff (Preorder.measurable_frestrictLe k).aemeasurable
          MeasurableSet.of_discrete).mpr ih
      have hcomp : ∀ᵐ z ∂((lpamProcess S).map (Preorder.frestrictLe k) ⊗ₘ
          lpamKernel k), R (k + 1) z.2 := by
        apply Measure.ae_compProd_of_ae_ae MeasurableSet.of_discrete
        filter_upwards [hfirst] with h hh
        exact hstep k (h ⟨k, by simp⟩) hh
      have hpair := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ => FiniteGraph) (μ₀ := Measure.dirac S) (κ := lpamKernel) (a := k)
      change (lpamProcess S).map (Preorder.frestrictLe k) ⊗ₘ lpamKernel k =
        (lpamProcess S).map (fun ω => (Preorder.frestrictLe k ω, ω (k + 1))) at hpair
      rw [hpair] at hcomp
      exact ae_of_ae_map
        ((Preorder.measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))).aemeasurable hcomp

private theorem ae_step_size_le (S : FiniteGraph) :
    ∀ᵐ T ∂S.step.toMeasure, T.size ≤ S.size + 1 := by
  rw [MeasureTheory.ae_iff,
    PMF.toMeasure_apply_eq_zero_iff S.step MeasurableSet.of_discrete]
  apply Set.disjoint_left.mpr
  intro T hT hsize
  simp only [Set.mem_ofPred_eq] at hsize
  rw [FiniteGraph.step] at hT
  split at hT
  · rw [PMF.mem_support_map_iff] at hT
    obtain ⟨u, _, rfl⟩ := hT
    exact hsize le_rfl
  · rw [PMF.mem_support_pure_iff] at hT
    subst T
    exact hsize (Nat.le_add_right _ _)

private noncomputable def adjoinLeafGraphCongr {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) (u : V) :
    BGW.RandomGrowth.adjoinLeafGraph G u ≃g BGW.RandomGrowth.adjoinLeafGraph H (e u) := by
  let E := Equiv.optionCongr e.toEquiv
  exact
    { __ := E
      map_rel_iff' := by
        intro x y
        cases x <;> cases y <;>
          simp [BGW.RandomGrowth.adjoinLeafGraph, E, SimpleGraph.map_adj',
            SimpleGraph.edge_adj, e.map_rel_iff] }

private noncomputable def attachIsoAdjoinLeaf (T : FiniteGraph) (u : Fin T.size) :
    (T.attach u).graph ≃g BGW.RandomGrowth.adjoinLeafGraph T.graph u := by
  let E : Fin (T.attach u).size ≃ Option (Fin T.size) := finSuccEquivLast
  exact
    { __ := E
      map_rel_iff' := by
        intro x y
        have hlast : E (Fin.last T.size) = none := finSuccEquivLast_last
        have hcast (i : Fin T.size) : E i.castSucc = some i := finSuccEquivLast_castSucc i
        change (BGW.RandomGrowth.adjoinLeafGraph T.graph u).Adj (E x) (E y) ↔
          (T.graph.map Fin.castSuccEmb ⊔ SimpleGraph.edge u.castSucc (Fin.last T.size)).Adj x y
        induction x using Fin.lastCases <;> induction y using Fin.lastCases <;>
          simp only [hlast, hcast] <;>
          simp [BGW.RandomGrowth.adjoinLeafGraph, SimpleGraph.map_adj', SimpleGraph.edge_adj] ;
          exact fun _ => (Fin.castSucc_ne_last _).symm }

/-- A finite tree has a plane representative. -/
theorem exists_planeTree (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size) :
    ∃ t : BGW.PlaneTree, 2 ≤ t.size ∧ t.size = S.size ∧ Nonempty (t.vertexGraph ≃g S.graph) := by
  simpa using exists_planeTree_vertexGraph_iso S.graph hS (by simpa using hS2)

private theorem attach_isTree (T : FiniteGraph) (hT : T.IsTree) (hT2 : 2 ≤ T.size)
    (u : Fin T.size) : (T.attach u).IsTree := by
  obtain ⟨t, _, _, ⟨e⟩⟩ := exists_planeTree T hT hT2
  let c : PlaneCorner t :=
    ⟨e.symm u, ⟨BGW.Looptrees.childCount t (e.symm u).1, Nat.lt_succ_self _⟩⟩
  have hg : Nonempty (BGW.RandomGrowth.adjoinLeafGraph t.vertexGraph (e.symm u) ≃g
      (planeGraft t c).vertexGraph) := by
    simpa [c] using planeGraft_vertexGraph_iso_adjoinLeaf t c
  have hi : (T.attach u).graph ≃g (planeGraft t c).vertexGraph :=
    (attachIsoAdjoinLeaf T u).trans
      ((adjoinLeafGraphCongr T.graph t.vertexGraph e.symm u).trans
        hg.some)
  exact hi.isTree_iff.mpr (planeGraft t c).vertexGraph_isTree

private theorem sum_degrees (T : FiniteGraph) (hT : T.IsTree) (hT2 : 2 ≤ T.size) :
    ∑ u, T.degree u = 2 * T.size - 2 := by
  classical
  change ∑ u, T.graph.degree u = _
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hcard := hT.card_edgeFinset
  simp only [Fintype.card_fin] at hcard
  omega

private theorem sum_degrees_ne_zero (T : FiniteGraph) (hT : T.IsTree) (hT2 : 2 ≤ T.size) :
    ∑' u, (T.degree u : ℝ≥0∞) ≠ 0 := by
  rw [tsum_fintype]
  have hpos : 0 < ∑ u, T.degree u := by rw [sum_degrees T hT hT2]; omega
  exact_mod_cast hpos.ne'

private theorem ae_step_isTree_size (T : FiniteGraph) (hT : T.IsTree) (hT2 : 2 ≤ T.size) :
    ∀ᵐ U ∂T.step.toMeasure, U.IsTree ∧ U.size = T.size + 1 := by
  rw [MeasureTheory.ae_iff,
    PMF.toMeasure_apply_eq_zero_iff T.step MeasurableSet.of_discrete]
  apply Set.disjoint_left.mpr
  intro U hU hbad
  simp only [Set.mem_ofPred_eq] at hbad
  rw [FiniteGraph.step, dite_eq_left (sum_degrees_ne_zero T hT hT2)] at hU
  rw [PMF.mem_support_map_iff] at hU
  obtain ⟨u, _, rfl⟩ := hU
  exact hbad ⟨attach_isTree T hT hT2 u, rfl⟩

/-- A property kept by every step with positive probability holds along the whole process. -/
theorem lpamProcess_isTree_size (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size) (k : ℕ) :
    ∀ᵐ ω ∂(lpamProcess S), (ω k).IsTree ∧ (ω k).size = S.size + k := by
  apply ae_lpamProcess_induction S (fun k T => T.IsTree ∧ T.size = S.size + k) ⟨hS, rfl⟩ _ k
  intro k T hT
  filter_upwards [ae_step_isTree_size T hT.1 (hT.2 ▸ by omega)] with U hU
  exact ⟨hU.1, by rw [hU.2, hT.2]; omega⟩

/-- Conditional expectation of a function of the next tree, for the labelled filtration. -/
theorem lpamProcess_condExp_next (S : FiniteGraph) (k : ℕ) (f : FiniteGraph → ℝ)
    (hf : Integrable (fun ω => f (ω (k + 1))) (lpamProcess S)) :
    (lpamProcess S)[fun ω => f (ω (k + 1)) | labelledFiltration k] =ᵐ[lpamProcess S]
      fun ω => ∫ T, f T ∂(ω k).step.toMeasure := by
  let : Nonempty FiniteGraph := ⟨S⟩
  have hX := Preorder.measurable_frestrictLe (X := fun _ : ℕ => FiniteGraph) k
  let g : (Π _i : Finset.Iic k, FiniteGraph) × FiniteGraph → ℝ := fun p => f p.2
  have hc := ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib
    (μ := lpamProcess S) hX (measurable_pi_apply (k + 1)).aemeasurable
    (measurable_of_countable g).stronglyMeasurable hf
  change (lpamProcess S)[fun ω => f (ω (k + 1)) |
    Filtration.piLE (X := fun _ : ℕ => FiniteGraph) k] =ᵐ[lpamProcess S] _
  rw [Filtration.piLE_eq_comap_frestrictLe]
  have hk := ae_of_ae_map hX.aemeasurable
    (Kernel.condDistrib_trajMeasure (X := fun _ : ℕ => FiniteGraph)
      (μ₀ := Measure.dirac S) (κ := lpamKernel) (a := k))
  filter_upwards [hc, hk] with ω hω hkω
  change condDistrib (fun ω : ℕ → FiniteGraph => ω (k + 1)) (Preorder.frestrictLe k)
    (lpamProcess S) (Preorder.frestrictLe k ω) = _ at hkω
  change (lpamProcess S)[fun a => g (Preorder.frestrictLe k a, a (k + 1)) |
    MeasurableSpace.comap (Preorder.frestrictLe k) MeasurableSpace.pi] ω = _
  rw [hω, hkω]
  rfl

/-- The mean of a function after one step from a tree with at least two vertices. -/
theorem integral_step (T : FiniteGraph) (hT : T.IsTree) (hT2 : 2 ≤ T.size) (f : FiniteGraph → ℝ) :
    ∫ U, f U ∂T.step.toMeasure =
      (2 * (T.size : ℝ) - 2)⁻¹ * ∑ u, (T.degree u : ℝ) * f (T.attach u) := by
  classical
  rw [FiniteGraph.step, dite_eq_left (sum_degrees_ne_zero T hT hT2),
    ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable,
    PMF.integral_eq_sum]
  simp_rw [PMF.normalize_apply, tsum_fintype]
  have hsum : (∑ u, (T.degree u : ℝ≥0∞)) = ((2 * T.size - 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast sum_degrees T hT hT2
  rw [hsum]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    Nat.cast_sub (by omega : 2 ≤ 2 * T.size), Nat.cast_mul, Nat.cast_ofNat, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

private theorem ae_coordinate_size_le (S : FiniteGraph) (k : ℕ) :
    ∀ᵐ ω ∂(lpamProcess S), (ω k).size ≤ S.size + k := by
  apply ae_lpamProcess_induction S (fun k T => T.size ≤ S.size + k) (by simp) _ k
  intro k T hT
  filter_upwards [ae_step_size_le T] with U hU
  omega

private noncomputable def boundedGraphData (N : ℕ) (T : {T : FiniteGraph // T.size ≤ N}) :
    Σ n : Fin (N + 1), SimpleGraph (Fin n) :=
  ⟨⟨T.1.size, Nat.lt_succ_of_le T.2⟩, T.1.graph⟩

private theorem boundedGraphData_injective (N : ℕ) : Function.Injective (boundedGraphData N) := by
  rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ h
  cases h
  rfl

/-- Every function of one coordinate is in every `L^p`: the coordinate takes finitely many values. -/
theorem memLp_coordinate (S : FiniteGraph) (k : ℕ) (f : FiniteGraph → ℝ) (p : ℝ≥0∞) :
    MemLp (fun ω => f (ω k)) p (lpamProcess S) := by
  let : Finite {T : FiniteGraph // T.size ≤ S.size + k} :=
    Finite.of_injective (boundedGraphData (S.size + k)) (boundedGraphData_injective _)
  let g (T : {T : FiniteGraph // T.size ≤ S.size + k}) := ‖f T.1‖
  obtain ⟨B, hB⟩ := (Set.finite_range g).bddAbove
  apply MemLp.of_bound (μ := lpamProcess S)
    ((measurable_of_countable f).comp (measurable_pi_apply k)).aestronglyMeasurable B
  filter_upwards [ae_coordinate_size_le S k] with ω hω
  exact hB ⟨⟨ω k, hω⟩, rfl⟩

theorem classFiltration_le_labelledFiltration (k : ℕ) : classFiltration k ≤ labelledFiltration k := by
  rw [labelledFiltration, Filtration.piLE_eq_comap_frestrictLe]
  apply iSup₂_le
  intro j hj
  apply MeasurableSpace.comap_le_comap_of_eq_comp
    (fun h => (⟦h ⟨j, Finset.mem_Iic.mpr hj⟩⟧ : GraphClass))
  · exact measurable_of_countable _
  · rfl

theorem stronglyMeasurable_class (k : ℕ) (f : FiniteGraph → ℝ)
    (hf : ∀ S T : FiniteGraph, S.Iso T → f S = f T) :
    StronglyMeasurable[classFiltration k] fun ω : ℕ → FiniteGraph => f (ω k) := by
  let : Nonempty FiniteGraph := ⟨⟨0, ⊥⟩⟩
  let q : FiniteGraph → GraphClass := fun T => ⟦T⟧
  let repr := Function.invFun q
  let F : GraphClass → ℝ := fun C => f (repr C)
  have hm : Measurable[classFiltration k] (fun ω : ℕ → FiniteGraph => q (ω k)) := by
    rw [measurable_iff_comap_le]
    exact le_iSup₂_of_le k le_rfl le_rfl
  have heq : (fun ω : ℕ → FiniteGraph => f (ω k)) = F ∘ fun ω => q (ω k) := by
    funext ω
    have hr : q (repr (q (ω k))) = q (ω k) := Function.invFun_eq ⟨ω k, rfl⟩
    exact (hf _ _ (Quotient.exact hr)).symm
  rw [heq]
  exact ((measurable_of_countable F).comp hm).stronglyMeasurable

theorem observable_congr (τ : DecoratedTree) {S T : FiniteGraph} (h : S.Iso T) :
    observable τ S = observable τ T := by
  obtain ⟨e⟩ := h
  unfold observable
  exact congrArg (fun n : ℕ => (n : ℝ)) (decoratedObservable_congr τ _ _ e)


private theorem seededLpamLaw_condExp_next_bridge (S : BGW.PlaneTree) (k : ℕ)
    (f : BGW.PlaneTree → ℝ)
    (hf : Integrable (fun ω => f (ω (k + 1))) (seededLpamLaw S)) :
    (seededLpamLaw S)[fun ω => f (ω (k + 1)) |
      Filtration.piLE (X := fun _ : ℕ => BGW.PlaneTree) k] =ᵐ[seededLpamLaw S]
    fun ω => ∫ s, f s ∂(lpamStep (ω k)).toMeasure := by
  let : Nonempty BGW.PlaneTree := ⟨S⟩
  have hX := Preorder.measurable_frestrictLe (X := fun _ : ℕ => BGW.PlaneTree) k
  let g : (Π _i : Finset.Iic k, BGW.PlaneTree) × BGW.PlaneTree → ℝ := fun p => f p.2
  have hc := ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib
    (μ := seededLpamLaw S) hX (measurable_pi_apply (k + 1)).aemeasurable
    (measurable_of_countable g).stronglyMeasurable hf
  rw [Filtration.piLE_eq_comap_frestrictLe]
  have hk := ae_of_ae_map hX.aemeasurable
    (Kernel.condDistrib_trajMeasure (X := fun _ : ℕ => BGW.PlaneTree)
      (μ₀ := Measure.dirac S) (κ := lpamStepKernel) (a := k))
  filter_upwards [hc, hk] with ω hω hkω
  change condDistrib (fun ω : ℕ → BGW.PlaneTree => ω (k + 1)) (Preorder.frestrictLe k)
    (seededLpamLaw S) (Preorder.frestrictLe k ω) = _ at hkω
  change (seededLpamLaw S)[fun a => g (Preorder.frestrictLe k a, a (k + 1)) |
    MeasurableSpace.comap (Preorder.frestrictLe k) MeasurableSpace.pi] ω = _
  rw [hω, hkω, lpamStepKernel_apply]
  rfl

open scoped Classical in
private theorem lpamStep_support_finite (t : BGW.PlaneTree) : (lpamStep t).support.Finite := by
  unfold lpamStep
  split
  · rw [PMF.support_map]
    exact (Set.finite_univ.subset (Set.subset_univ _)).image _
  · rw [PMF.support_pure]
    exact Set.finite_singleton _

open scoped Classical in
private noncomputable def planeOutcomes (t : BGW.PlaneTree) : Finset BGW.PlaneTree :=
  (lpamStep_support_finite t).toFinset

open scoped Classical in
private noncomputable def reachablePlanes (S : BGW.PlaneTree) : ℕ → Finset BGW.PlaneTree
  | 0 => {S}
  | k + 1 => (reachablePlanes S k).biUnion planeOutcomes

private theorem ae_reachablePlanes (S : BGW.PlaneTree) (k : ℕ) :
    ∀ᵐ ω ∂(seededLpamLaw S), ω k ∈ reachablePlanes S k := by
  classical
  induction k with
  | zero =>
      have h0 : Measurable (fun ω : ℕ → BGW.PlaneTree => ω 0) := measurable_pi_apply 0
      apply ae_of_ae_map h0.aemeasurable (p := fun t => t ∈ reachablePlanes S 0)
      rw [seededLpamLaw_map_zero]
      simp [reachablePlanes]
  | succ k ih =>
      have hfirst : ∀ᵐ h ∂((seededLpamLaw S).map (Preorder.frestrictLe k)),
          h ⟨k, by simp⟩ ∈ reachablePlanes S k := by
        exact (ae_map_iff (Preorder.measurable_frestrictLe k).aemeasurable
          MeasurableSet.of_discrete).mpr ih
      have hcomp : ∀ᵐ z ∂((seededLpamLaw S).map (Preorder.frestrictLe k) ⊗ₘ
          lpamStepKernel k), z.2 ∈ reachablePlanes S (k + 1) := by
        apply Measure.ae_compProd_of_ae_ae MeasurableSet.of_discrete
        filter_upwards [hfirst] with h hh
        have hsupport : ∀ᵐ s ∂(lpamStep (h ⟨k, by simp⟩)).toMeasure,
            s ∈ (lpamStep (h ⟨k, by simp⟩)).support := by
          rw [MeasureTheory.ae_iff, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
          exact Set.disjoint_left.mpr fun _ hs hns => hns hs
        filter_upwards [hsupport] with s hs
        rw [reachablePlanes]
        apply Finset.mem_biUnion.mpr
        exact ⟨h ⟨k, by simp⟩, hh, (lpamStep_support_finite _).mem_toFinset.mpr hs⟩
      have hpair := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ => BGW.PlaneTree) (μ₀ := Measure.dirac S) (κ := lpamStepKernel) (a := k)
      change (seededLpamLaw S).map (Preorder.frestrictLe k) ⊗ₘ lpamStepKernel k =
        (seededLpamLaw S).map (fun ω => (Preorder.frestrictLe k ω, ω (k + 1))) at hpair
      rw [hpair] at hcomp
      exact ae_of_ae_map
        ((Preorder.measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))).aemeasurable hcomp

private theorem memLp_plane_coordinate (S : BGW.PlaneTree) (k : ℕ)
    (f : BGW.PlaneTree → ℝ) (p : ℝ≥0∞) :
    MemLp (fun ω => f (ω k)) p (seededLpamLaw S) := by
  classical
  let g (t : BGW.PlaneTree) := ‖f t‖
  obtain ⟨B, hB⟩ := ((reachablePlanes S k).image g).bddAbove
  apply MemLp.of_bound (μ := seededLpamLaw S)
    ((measurable_of_countable f).comp (measurable_pi_apply k)).aestronglyMeasurable B
  filter_upwards [ae_reachablePlanes S k] with ω hω
  exact hB (Finset.mem_image_of_mem g hω)

private noncomputable def finiteGraphOfGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    FiniteGraph where
  size := Fintype.card V
  graph := G.comap (Fintype.equivFin V).symm

private noncomputable def isoFiniteGraphOfGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ≃g (finiteGraphOfGraph G).graph :=
  (SimpleGraph.Iso.comap (Fintype.equivFin V).symm G).symm

private theorem integral_step_congr {S T : FiniteGraph} (hS : S.IsTree) (hS2 : 2 ≤ S.size)
    (hT : T.IsTree) (hT2 : 2 ≤ T.size) (e : S.graph ≃g T.graph) (f : FiniteGraph → ℝ)
    (hf : ∀ A B : FiniteGraph, A.Iso B → f A = f B) :
    ∫ U, f U ∂S.step.toMeasure = ∫ U, f U ∂T.step.toMeasure := by
  classical
  have hsize : S.size = T.size := by simpa using Fintype.card_congr e.toEquiv
  have hnorm : 2 * (S.size : ℝ) - 2 = 2 * (T.size : ℝ) - 2 := by rw [hsize]
  rw [integral_step S hS hS2, integral_step T hT hT2, hnorm]
  apply congrArg (fun x : ℝ => (2 * (T.size : ℝ) - 2)⁻¹ * x)
  refine Fintype.sum_equiv e.toEquiv _ _ (fun u => ?_)
  have hi : (S.attach u).Iso (T.attach (e u)) :=
    ⟨(attachIsoAdjoinLeaf S u).trans
      ((adjoinLeafGraphCongr S.graph T.graph e u).trans (attachIsoAdjoinLeaf T (e u)).symm)⟩
  change (S.degree u : ℝ) * f (S.attach u) = (T.degree (e u) : ℝ) * f (T.attach (e u))
  rw [show T.degree (e u) = S.degree u from e.degree_eq u, hf _ _ hi]

open scoped Classical in
private noncomputable def totalStepMean (f : FiniteGraph → ℝ) (T : FiniteGraph) : ℝ :=
  if T.IsTree ∧ 2 ≤ T.size then ∫ U, f U ∂T.step.toMeasure else 0

private theorem totalStepMean_congr (f : FiniteGraph → ℝ)
    (hf : ∀ A B : FiniteGraph, A.Iso B → f A = f B) {S T : FiniteGraph} (h : S.Iso T) :
    totalStepMean f S = totalStepMean f T := by
  classical
  obtain ⟨e⟩ := h
  have hsize : S.size = T.size := by simpa using Fintype.card_congr e.toEquiv
  by_cases hgood : S.IsTree ∧ 2 ≤ S.size
  · have hgoodT : T.IsTree ∧ 2 ≤ T.size := ⟨e.isTree_iff.mp hgood.1, hsize ▸ hgood.2⟩
    rw [totalStepMean, totalStepMean, ite_eq_left hgood, ite_eq_left hgoodT]
    exact integral_step_congr hgood.1 hgood.2 hgoodT.1 hgoodT.2 e f hf
  · have hgoodT : ¬(T.IsTree ∧ 2 ≤ T.size) := by
      intro hT
      exact hgood ⟨e.isTree_iff.mpr hT.1, hsize.symm ▸ hT.2⟩
    rw [totalStepMean, totalStepMean, ite_eq_right hgood, ite_eq_right hgoodT]

private theorem totalStepMean_plane (F : FiniteGraph → ℝ)
    (hF : ∀ A B : FiniteGraph, A.Iso B → F A = F B) (s : BGW.PlaneTree) (T : FiniteGraph)
    (e : Nonempty (s.vertexGraph ≃g T.graph)) :
    F (finiteGraphOfGraph s.vertexGraph) = F T := by
  apply hF
  exact ⟨(isoFiniteGraphOfGraph s.vertexGraph).symm.trans e.some⟩

open scoped Classical in
private theorem integral_lpamStep_eq_sum (t : BGW.PlaneTree) (ht : 2 ≤ t.size)
    (g : BGW.PlaneTree → ℝ) (a : t.Vertex → ℝ)
    (ha : ∀ c : LpamCorner t, g (planeGraft t c.1) = a c.1.1) :
    (∫ s, g s ∂(lpamStep t).toMeasure) = ((2 * t.size - 2 : ℕ) : ℝ)⁻¹ *
      ∑ u : t.Vertex, (t.vertexGraph.degree u : ℝ) * a u := by
  classical
  let : MeasurableSpace (LpamCorner t) := ⊤
  let : MeasurableSingletonClass (LpamCorner t) := ⟨fun _ => trivial⟩
  let : MeasurableSpace t.Vertex := ⊤
  let : MeasurableSingletonClass t.Vertex := ⟨fun _ => trivial⟩
  rw [← lpamCornerPmf_map_graft t ht]
  calc
    _ = ∫ c, g (planeGraft t c.1) ∂(lpamCornerPmf t ht).toMeasure := by
      rw [← PMF.toMeasure_map _ _ (measurable_of_countable _)]
      exact integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable
    _ = ∫ c, a c.1.1 ∂(lpamCornerPmf t ht).toMeasure := by
      apply integral_congr_ae
      filter_upwards with c
      exact ha c
    _ = ∫ u, a u ∂((lpamCornerPmf t ht).map (fun c => c.1.1)).toMeasure := by
      rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
        integral_map (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]
    _ = _ := by
      rw [integral_fintype (.of_finite (μ := ((lpamCornerPmf t ht).map
        (fun c => c.1.1)).toMeasure))]
      simp only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        lpamCornerPmf_map_center t ht, div_eq_mul_inv, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring

open scoped Classical in
private theorem integral_step_plane (t : BGW.PlaneTree) (T : FiniteGraph) (ht : 2 ≤ t.size)
    (hT : T.IsTree) (hT2 : 2 ≤ T.size) (e : t.vertexGraph ≃g T.graph) (f : FiniteGraph → ℝ)
    (_hf : ∀ A B : FiniteGraph, A.Iso B → f A = f B) (g : BGW.PlaneTree → ℝ)
    (hg : ∀ (s : BGW.PlaneTree) (A : FiniteGraph), Nonempty (s.vertexGraph ≃g A.graph) →
      g s = f A) :
    ∫ U, f U ∂T.step.toMeasure = ∫ s, g s ∂(lpamStep t).toMeasure := by
  classical
  let a : t.Vertex → ℝ := fun u => f (T.attach (e u))
  have ha : ∀ c : LpamCorner t, g (planeGraft t c.1) = a c.1.1 := by
    intro c
    apply hg
    exact ⟨(planeGraft_vertexGraph_iso_adjoinLeaf t c.1).some.symm.trans
      ((adjoinLeafGraphCongr t.vertexGraph T.graph e c.1.1).trans
        (attachIsoAdjoinLeaf T (e c.1.1)).symm)⟩
  rw [integral_lpamStep_eq_sum t ht g a ha, integral_step T hT hT2]
  have hsize : t.size = T.size := by
    rw [← BGW.ContinuumTrees.FiniteTree.card_vertex]
    simpa using Fintype.card_congr e.toEquiv
  have hnorm : (((2 * t.size - 2 : ℕ) : ℝ)) = 2 * (T.size : ℝ) - 2 := by
    rw [hsize, Nat.cast_sub (by omega : 2 ≤ 2 * T.size)]
    push_cast
    ring
  rw [hnorm]
  apply congrArg (fun x : ℝ => (2 * (T.size : ℝ) - 2)⁻¹ * x)
  symm
  refine Fintype.sum_equiv e.toEquiv _ _ (fun u => ?_)
  change (t.vertexGraph.degree u : ℝ) * f (T.attach (e u)) =
    (T.degree (e u) : ℝ) * f (T.attach (e u))
  rw [show T.degree (e u) = t.vertexGraph.degree u from e.degree_eq u]

private theorem canonical_isTree_size (t : BGW.PlaneTree) (ht : 2 ≤ t.size) :
    (finiteGraphOfGraph t.vertexGraph).IsTree ∧ 2 ≤ (finiteGraphOfGraph t.vertexGraph).size := by
  constructor
  · exact (isoFiniteGraphOfGraph t.vertexGraph).isTree_iff.mp t.vertexGraph_isTree
  · simpa [finiteGraphOfGraph, BGW.ContinuumTrees.FiniteTree.card_vertex] using ht

private theorem integral_process_succ (S : FiniteGraph) (k : ℕ) (f : FiniteGraph → ℝ) :
    ∫ ω, f (ω (k + 1)) ∂(lpamProcess S) =
      ∫ ω, (∫ T, f T ∂(ω k).step.toMeasure) ∂(lpamProcess S) := by
  rw [← integral_condExp (labelledFiltration.le k)]
  exact integral_congr_ae (lpamProcess_condExp_next S k f
    (memLp_one_iff_integrable.mp (memLp_coordinate S (k + 1) f 1)))

private theorem integral_plane_succ (S : BGW.PlaneTree) (k : ℕ) (f : BGW.PlaneTree → ℝ) :
    ∫ ω, f (ω (k + 1)) ∂(seededLpamLaw S) =
      ∫ ω, (∫ s, f s ∂(lpamStep (ω k)).toMeasure) ∂(seededLpamLaw S) := by
  rw [← integral_condExp (Filtration.piLE.le k)]
  exact integral_congr_ae (seededLpamLaw_condExp_next_bridge S k f
    (memLp_one_iff_integrable.mp (memLp_plane_coordinate S (k + 1) f 1)))

/-- At each time, the process started from `S` and the library's plane process started from a plane
tree isomorphic to `S` give the same expectation to a function of the isomorphism class. -/
theorem integral_coordinate_eq_plane (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size)
    (t : BGW.PlaneTree) (e : t.vertexGraph ≃g S.graph) (k : ℕ)
    (f : FiniteGraph → ℝ) (hf : ∀ S T : FiniteGraph, S.Iso T → f S = f T)
    (g : BGW.PlaneTree → ℝ)
    (hg : ∀ (s : BGW.PlaneTree) (T : FiniteGraph), Nonempty (s.vertexGraph ≃g T.graph) → g s = f T) :
    ∫ ω, f (ω k) ∂(lpamProcess S) = ∫ ω, g (ω k) ∂(seededLpamLaw t) := by
  classical
  have htS : t.size = S.size := by
    rw [← BGW.ContinuumTrees.FiniteTree.card_vertex]
    simpa using Fintype.card_congr e.toEquiv
  have ht2 : 2 ≤ t.size := htS ▸ hS2
  induction k generalizing f g with
  | zero =>
      have hleft : ∫ ω, f (ω 0) ∂(lpamProcess S) = f S := by
        rw [← integral_map (measurable_pi_apply 0).aemeasurable
          (measurable_of_countable f).aestronglyMeasurable, lpamProcess_map_zero_measure]
        simp
      have hright : ∫ ω, g (ω 0) ∂(seededLpamLaw t) = g t := by
        rw [← integral_map (measurable_pi_apply 0).aemeasurable
          (measurable_of_countable g).aestronglyMeasurable, seededLpamLaw_map_zero]
        simp
      rw [hleft, hright, hg t S ⟨e⟩]
  | succ k ih =>
      let F : FiniteGraph → ℝ := totalStepMean f
      let G : BGW.PlaneTree → ℝ := fun s => F (finiteGraphOfGraph s.vertexGraph)
      have hF : ∀ A B : FiniteGraph, A.Iso B → F A = F B := by
        intro A B hAB
        exact totalStepMean_congr f hf hAB
      have hG : ∀ (s : BGW.PlaneTree) (T : FiniteGraph),
          Nonempty (s.vertexGraph ≃g T.graph) → G s = F T := by
        intro s T hsT
        exact totalStepMean_plane F hF s T hsT
      calc
        ∫ ω, f (ω (k + 1)) ∂(lpamProcess S) =
            ∫ ω, (∫ T, f T ∂(ω k).step.toMeasure) ∂(lpamProcess S) :=
          integral_process_succ S k f
        _ = ∫ ω, F (ω k) ∂(lpamProcess S) := by
          apply integral_congr_ae
          filter_upwards [lpamProcess_isTree_size S hS hS2 k] with ω hω
          have hgood : (ω k).IsTree ∧ 2 ≤ (ω k).size := ⟨hω.1, by omega⟩
          change (∫ T, f T ∂(ω k).step.toMeasure) = totalStepMean f (ω k)
          rw [totalStepMean, ite_eq_left hgood]
        _ = ∫ ω, G (ω k) ∂(seededLpamLaw t) := ih F hF G hG
        _ = ∫ ω, (∫ s, g s ∂(lpamStep (ω k)).toMeasure) ∂(seededLpamLaw t) := by
          apply integral_congr_ae
          filter_upwards [seededLpamLaw_size t k] with ω hω
          have htω : 2 ≤ (ω k).size := by omega
          have hcan := canonical_isTree_size (ω k) htω
          change totalStepMean f (finiteGraphOfGraph (ω k).vertexGraph) = _
          rw [totalStepMean, ite_eq_left hcan]
          exact integral_step_plane (ω k) (finiteGraphOfGraph (ω k).vertexGraph) htω
            hcan.1 hcan.2 (isoFiniteGraphOfGraph (ω k).vertexGraph) f hf g hg
        _ = ∫ ω, g (ω (k + 1)) ∂(seededLpamLaw t) := (integral_plane_succ t k g).symm

end PreferentialAttachmentSeed
