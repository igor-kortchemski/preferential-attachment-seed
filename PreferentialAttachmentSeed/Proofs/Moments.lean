/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Bridge
public import BGW.RandomGrowth.AttachmentMartingaleAuxOverlap
public import BGW.RandomGrowth.AttachmentMartingaleAuxUniform
public import BGW.RandomGrowth.AttachmentMartingaleAuxUpper
public import BGW.Tree.Finite

/-!
# Proofs for Corollary 7, Lemmas 8 and 9
-/

@[expose] public section

namespace PreferentialAttachmentSeed

open Filter MeasureTheory ProbabilityTheory
open BGW.Looptrees BGW.RandomGrowth
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner BigOperators

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.graphIsoClassMeasurableSpace

private instance : Countable GraphIsoClass := by
  have hinj : Function.Injective
      (fun G : FinSimpleGraph => (⟨G.card, G.graph⟩ : Σ n, SimpleGraph (Fin n))) := by
    rintro ⟨n, G⟩ ⟨m, H⟩ h
    cases h
    rfl
  let : Countable FinSimpleGraph := hinj.countable
  exact Quotient.countable

local instance : MeasurableSingletonClass GraphIsoClass := ⟨fun _ => trivial⟩

private theorem planeMemLpCoordinate (S : BGW.PlaneTree) (n : ℕ) (p : ℝ≥0∞)
    (f : BGW.PlaneTree → ℝ) : MemLp (fun ω => f (ω n)) p (seededLpamLaw S) := by
  let g (t : BGW.PlaneTree) := ‖f t‖
  obtain ⟨B, hB⟩ := ((BGW.PlaneTree.finite_size_eq (S.size + n)).image g).bddAbove
  apply MemLp.of_bound (μ := seededLpamLaw S)
    ((measurable_of_countable f).comp (measurable_pi_apply n)).aestronglyMeasurable B
  filter_upwards [seededLpamLaw_size S n] with ω hω
  exact hB ⟨ω n, hω, rfl⟩

private theorem planeMemLpObservable (τ : DecoratedTree) (S : BGW.PlaneTree)
    (n : ℕ) (p : ℝ≥0∞) : MemLp (observableProcess τ n) p (seededLpamLaw S) :=
  planeMemLpCoordinate S n p (fun t => decoratedObservable τ t.vertexGraph)

private theorem planeStronglyMeasurableHistory (n : ℕ) (f : BGW.PlaneTree → ℝ)
    (hf : ∀ t s : BGW.PlaneTree, (t.vertexGraph ≃g s.vertexGraph) → f t = f s) :
    StronglyMeasurable[graphClassFiltration n] (fun ω => f (ω n)) := by
  let : Nonempty BGW.PlaneTree := ⟨BGW.PlaneTree.leaf⟩
  let g (t : BGW.PlaneTree) := graphIsoClass t.vertexGraph
  let repr := Function.invFun g
  let F : (Π _i : Finset.Iic n, GraphIsoClass) → ℝ :=
    fun h => f (repr (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩))
  have heq : (fun ω => f (ω n)) = F ∘ planeGraphClassHistory n := by
    funext ω
    let q := g (ω n)
    have hr : g (repr q) = q := Function.invFun_eq ⟨ω n, rfl⟩
    obtain ⟨e⟩ := (graphIsoClass_eq_iff (repr q).vertexGraph (ω n).vertexGraph).mp hr
    exact (hf _ _ e).symm
  rw [heq]
  exact ((measurable_of_countable F).comp
    (comap_measurable (planeGraphClassHistory n))).stronglyMeasurable

private theorem planeStronglyAdaptedObservable (σ : DecoratedTree) :
    StronglyAdapted (Filtration.piLE (X := fun _ : ℕ => BGW.PlaneTree))
      (observableProcess σ) := by
  intro n
  exact (planeStronglyMeasurableHistory n
    (fun t => (decoratedObservable σ t.vertexGraph : ℝ))
    (fun _ _ e => by rw [decoratedObservable_congr _ _ _ e])).mono
      (graphClassFiltration_le_piLE n)

private theorem planeCondExpPair (S : BGW.PlaneTree) (n : ℕ)
    (f : BGW.PlaneTree → BGW.PlaneTree → ℝ)
    (hf : Integrable (fun ω => f (ω n) (ω (n + 1))) (seededLpamLaw S)) :
    (seededLpamLaw S)[fun ω => f (ω n) (ω (n + 1)) |
      Filtration.piLE (X := fun _ : ℕ => BGW.PlaneTree) n] =ᵐ[seededLpamLaw S]
    fun ω => ∫ s, f (ω n) s ∂(lpamStep (ω n)).toMeasure := by
  let : Nonempty BGW.PlaneTree := ⟨BGW.PlaneTree.leaf⟩
  have hX := Preorder.measurable_frestrictLe (X := fun _ : ℕ => BGW.PlaneTree) n
  let g : (Π _i : Finset.Iic n, BGW.PlaneTree) × BGW.PlaneTree → ℝ :=
    fun p => f (p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩) p.2
  have hc := ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib
    (μ := seededLpamLaw S) hX (measurable_pi_apply (n + 1)).aemeasurable
    (measurable_of_countable g).stronglyMeasurable hf
  rw [Filtration.piLE_eq_comap_frestrictLe]
  have hk := ae_of_ae_map hX.aemeasurable
    (Kernel.condDistrib_trajMeasure (X := fun _ : ℕ => BGW.PlaneTree)
      (μ₀ := Measure.dirac S) (κ := lpamStepKernel) (a := n))
  filter_upwards [hc, hk] with ω hω hkω
  change condDistrib (fun ω : ℕ → BGW.PlaneTree => ω (n + 1)) (Preorder.frestrictLe n)
    (seededLpamLaw S) (Preorder.frestrictLe n ω) = _ at hkω
  change (seededLpamLaw S)[fun a => g (Preorder.frestrictLe n a, a (n + 1)) |
    MeasurableSpace.comap (Preorder.frestrictLe n) MeasurableSpace.pi] ω = _
  rw [hω, hkω, lpamStepKernel_apply]
  rfl

open scoped Classical in
private theorem planeGraftMeanEqSum (τ : DecoratedTree) (F : ℝ → ℝ) (t : BGW.PlaneTree)
    {C : Type*} [Fintype C] (p : PMF C) (graft : C → BGW.PlaneTree) (center : C → t.Vertex)
    (hg : ∀ c, Nonempty (adjoinLeafGraph t.vertexGraph (center c) ≃g (graft c).vertexGraph))
    (hp : ∀ u, (p.map center) u =
      (t.vertexGraph.degree u : ℝ≥0∞) / ((2 * t.size - 2 : ℕ) : ℝ≥0∞)) :
    (∫ s, F (decoratedObservable τ s.vertexGraph : ℝ) ∂(p.map graft).toMeasure) =
      ((2 * t.size - 2 : ℕ) : ℝ)⁻¹ *
        ∑ u : t.Vertex, (t.vertexGraph.degree u : ℝ) *
          F (decoratedObservable τ (adjoinLeafGraph t.vertexGraph u) : ℝ) := by
  classical
  let : MeasurableSpace C := ⊤
  let : MeasurableSingletonClass C := ⟨fun _ => trivial⟩
  let : MeasurableSpace t.Vertex := ⊤
  let : MeasurableSingletonClass t.Vertex := ⟨fun _ => trivial⟩
  let f (u : t.Vertex) : ℝ := F (decoratedObservable τ (adjoinLeafGraph t.vertexGraph u) : ℝ)
  calc
    _ = ∫ c, F (decoratedObservable τ (graft c).vertexGraph : ℝ) ∂p.toMeasure := by
      rw [← PMF.toMeasure_map graft p (measurable_of_countable graft)]
      exact integral_map (measurable_of_countable graft).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable
    _ = ∫ c, f (center c) ∂p.toMeasure := by
      apply integral_congr_ae
      filter_upwards with c
      obtain ⟨e⟩ := hg c
      exact congrArg (fun k : ℕ => F (k : ℝ)) (decoratedObservable_congr τ _ _ e.symm)
    _ = ∫ u, f u ∂(p.map center).toMeasure := by
      rw [← PMF.toMeasure_map center p (measurable_of_countable center),
        integral_map (measurable_of_countable center).aemeasurable
          (measurable_of_countable f).aestronglyMeasurable]
    _ = _ := by
      rw [integral_fintype (.of_finite (μ := (p.map center).toMeasure))]
      simp only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        hp, div_eq_mul_inv, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        smul_eq_mul, Finset.mul_sum, f]
      apply Finset.sum_congr rfl
      intro u _
      ring


open scoped Classical in
private theorem planeLpamStepIntegralObservableApply (τ : DecoratedTree) (F : ℝ → ℝ)
    (t : BGW.PlaneTree) (ht : 2 ≤ t.size) :
    (∫ s, F (decoratedObservable τ s.vertexGraph : ℝ) ∂(lpamStep t).toMeasure) =
      ((2 * t.size - 2 : ℕ) : ℝ)⁻¹ *
        ∑ u : t.Vertex, (t.vertexGraph.degree u : ℝ) *
          F (decoratedObservable τ (adjoinLeafGraph t.vertexGraph u) : ℝ) := by
  classical
  rw [← lpamCornerPmf_map_graft t ht]
  exact planeGraftMeanEqSum τ F t (lpamCornerPmf t ht)
    (fun c => planeGraft t c.1) (fun c => c.1.1)
    (fun c => planeGraft_vertexGraph_iso_adjoinLeaf t c.1) (lpamCornerPmf_map_center t ht)

private theorem planeIncrementPower (S : BGW.PlaneTree) (hS : 2 ≤ S.size)
    (τ : DecoratedTree) :
    AttachmentMartingale.PowerLogBound (fun m => ∫ ω,
      (observableProcess τ (m - S.size + 1) ω - observableProcess τ (m - S.size) ω) ^ 2
        ∂(seededLpamLaw S)) (2 * AttachmentMartingale.attachmentExponent τ - 3 / 2) := by
  classical
  by_cases hτ : 1 < τ.weight
  · obtain ⟨c, _, hc, hg⟩ := AttachmentMartingale.sum_degree_graft_increment_sq_le τ hτ
    have he : 2 * AttachmentMartingale.attachmentExponent τ = τ.weight := by
      rw [AttachmentMartingale.attachmentExponent, ite_eq_right (ne_of_gt hτ)]
      ring
    rw [he]
    refine AttachmentMartingale.power_bound_of_graft_step (seededLpamLaw S)
      observableProcess S.size τ hτ c hc (fun σ => ?_) (fun n => ?_)
    · by_cases hh : 1 < σ.weight
      · rw [AttachmentMartingale.attachmentExponent, ite_eq_right (ne_of_gt hh)]
        exact AttachmentMartingale.powerLogBound_iff.mpr
          (decorated_mean_polylog_upper σ hh S hS)
      · obtain rfl := AttachmentMartingale.eq_weightOne_of_weight_le_one σ (by omega)
        simpa only [AttachmentMartingale.attachmentExponent, weightOne_weight, ite_true] using
          AttachmentMartingale.totalDegree_mean_power _ hS _ (observableProcess_weightOne S)
    · let F := Filtration.piLE (X := fun _ : ℕ => BGW.PlaneTree)
      let D (t : BGW.PlaneTree) : ℝ := decoratedObservable τ t.vertexGraph
      let f (t u : BGW.PlaneTree) : ℝ := (D u - D t) ^ 2
      have hf : Integrable (fun ω => f (ω n) (ω (n + 1))) (seededLpamLaw S) :=
        ((planeMemLpObservable τ S (n + 1) 2).sub
          (planeMemLpObservable τ S n 2)).integrable_sq
      refine AttachmentMartingale.integral_le_of_condExp_weighted_le (F.le n) _ c.support c _
        (fun σ => observableProcess σ n)
        (fun σ _ => integrable_observableProcess σ S n) ?_
      filter_upwards [planeCondExpPair S n f hf, seededLpamLaw_size S n]
        with ω hω ht
      have htn : 2 ≤ (ω n).size := ht ▸ (by omega : 2 ≤ S.size + n)
      have hcast : (((2 * (ω n).size - 2 : ℕ) : ℝ)) = 2 * (S.size + n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega), ht]
        push_cast
        rfl
      change (seededLpamLaw S)[fun a => f (a n) (a (n + 1)) |
        Filtration.piLE (X := fun _ : ℕ => BGW.PlaneTree) n] ω ≤ _
      rw [hω]
      change (∫ u, ((decoratedObservable τ u.vertexGraph : ℝ) - D (ω n)) ^ 2
        ∂(lpamStep (ω n)).toMeasure) ≤ _
      rw [planeLpamStepIntegralObservableApply τ (fun z => (z - D (ω n)) ^ 2) _ htn, hcast]
      have hm : (2 : ℝ) ≤ S.size + n := by exact_mod_cast (show 2 ≤ S.size + n by omega)
      exact mul_le_mul_of_nonneg_left (hg (ω n) htn) (inv_nonneg.mpr (by linarith))
  · obtain rfl := AttachmentMartingale.eq_weightOne_of_weight_le_one τ (by omega)
    simpa only [AttachmentMartingale.attachmentExponent, weightOne_weight, ite_true] using
      AttachmentMartingale.totalDegree_increment_power S.size _ (observableProcess_weightOne S)

private theorem planeSquarePower (S : BGW.PlaneTree) (hS : 2 ≤ S.size)
    (τ : DecoratedTree) :
    AttachmentMartingale.PowerLogBound (fun m => ∫ ω, observableProcess τ (m - S.size) ω ^ 2
      ∂(seededLpamLaw S)) (2 * AttachmentMartingale.attachmentExponent τ) := by
  obtain ⟨a, ha, hb, _, hM⟩ := exists_attachmentMartingale
  have hb' (ρ σ : DecoratedTree) : AttachmentMartingale.PowerLogBound (fun m => a m ρ σ) 0 :=
    AttachmentMartingale.powerLogBound_iff.mpr (by
      simpa only [PolylogLe, Real.rpow_zero] using hb ρ σ)
  refine AttachmentMartingale.observable_secondMoment_from_correction
    observableProcess S.size hS a ha hb'
    (fun σ n => planeMemLpObservable σ S n 2) ?_ τ
  intro ρ
  exact AttachmentMartingale.triangular_martingale_secondMoment
    (Filtration.piLE (X := fun _ : ℕ => BGW.PlaneTree)) observableProcess S.size ρ a ha (hb' ρ)
    planeStronglyAdaptedObservable (fun σ n => planeMemLpObservable σ S n 2)
    (planeIncrementPower S hS) (hM S hS ρ).1

private theorem integralObservablePowerEqPlane (S : FiniteGraph) (hS : S.IsTree)
    (hS2 : 2 ≤ S.size) (t : BGW.PlaneTree) (e : t.vertexGraph ≃g S.graph)
    (τ : DecoratedTree) (k q : ℕ) :
    ∫ ω, observable τ (ω k) ^ q ∂(lpamProcess S) =
      ∫ ω, observableProcess τ k ω ^ q ∂(seededLpamLaw t) := by
  apply integral_coordinate_eq_plane S hS hS2 t e k
    (fun T => observable τ T ^ q) _ (fun s => (decoratedObservable τ s.vertexGraph : ℝ) ^ q) _
  · intro A B hAB
    rw [observable_congr τ hAB]
  · intro s T hsT
    obtain ⟨i⟩ := hsT
    simp only [observable]
    rw [decoratedObservable_congr τ _ _ i]

private theorem lpamMeanEqPlane (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size)
    (t : BGW.PlaneTree) (hts : t.size = S.size) (e : t.vertexGraph ≃g S.graph)
    (τ : DecoratedTree) (m : ℕ) :
    lpamMean S (observable τ) m = ∫ ω, seededObservable τ t m ω ∂(seededLpamLaw t) := by
  unfold lpamMean seededObservable
  rw [hts]
  simpa only [observableProcess, pow_one] using
    integralObservablePowerEqPlane S hS hS2 t e τ (m - S.size) 1

private theorem lpamSquareMeanEqPlane (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size)
    (t : BGW.PlaneTree) (e : t.vertexGraph ≃g S.graph) (τ : DecoratedTree) (m : ℕ) :
    lpamMean S (fun T => observable τ T ^ 2) m =
      ∫ ω, observableProcess τ (m - S.size) ω ^ 2 ∂(seededLpamLaw t) := by
  simpa only [lpamMean] using
    integralObservablePowerEqPlane S hS hS2 t e τ (m - S.size) 2

private theorem graphObservableWeightOne (S : FiniteGraph) (hS : S.IsTree)
    (hS2 : 2 ≤ S.size) (n : ℕ) :
    ∀ᵐ ω ∂(lpamProcess S), observable weightOne (ω n) = 2 * (S.size + n : ℝ) - 2 := by
  classical
  filter_upwards [lpamProcess_isTree_size S hS hS2 n] with ω hω
  have hsum : ∑ u, (ω n).degree u = 2 * (ω n).size - 2 := by
    change ∑ u, (ω n).graph.degree u = _
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
    have hcard := hω.1.card_edgeFinset
    simp only [Fintype.card_fin] at hcard
    omega
  rw [observable, decoratedObservable_weightOne]
  change ((∑ u, (ω n).degree u : ℕ) : ℝ) = _
  rw [hsum, hω.2, Nat.cast_sub (by omega : 2 ≤ 2 * (S.size + n))]
  push_cast
  ring

private noncomputable def graphProcess (τ : DecoratedTree) (n : ℕ)
    (ω : ℕ → FiniteGraph) : ℝ := observable τ (ω n)

private theorem graphMeanPower (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size)
    (τ : DecoratedTree) :
    AttachmentMartingale.PowerLogBound (lpamMean S (observable τ))
      (AttachmentMartingale.attachmentExponent τ) := by
  obtain ⟨t, ht, hts, ⟨e⟩⟩ := exists_planeTree S hS hS2
  by_cases hτ : 1 < τ.weight
  · rw [AttachmentMartingale.attachmentExponent, ite_eq_right (ne_of_gt hτ)]
    apply AttachmentMartingale.powerLogBound_iff.mpr
    have heq : lpamMean S (observable τ) =
        fun m => ∫ ω, seededObservable τ t m ω ∂(seededLpamLaw t) := by
      funext m
      exact lpamMeanEqPlane S hS hS2 t hts e τ m
    rw [heq]
    simpa only [PolylogLe] using decorated_mean_polylog_upper τ hτ t ht
  · obtain rfl := AttachmentMartingale.eq_weightOne_of_weight_le_one τ (by omega)
    rw [AttachmentMartingale.attachmentExponent, weightOne_weight, ite_eq_left rfl]
    change AttachmentMartingale.PowerLogBound
      (fun m => ∫ ω, observable weightOne (ω (m - S.size)) ∂(lpamProcess S)) 1
    simpa only [graphProcess] using
      AttachmentMartingale.totalDegree_mean_power S.size hS2 (graphProcess weightOne)
        (graphObservableWeightOne S hS hS2)

private theorem graphMeanLower (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size)
    (τ : DecoratedTree) :
    PolylogLe (fun m => (m : ℝ) ^ AttachmentMartingale.attachmentExponent τ)
      (lpamMean S (observable τ)) := by
  obtain ⟨t, ht, hts, ⟨e⟩⟩ := exists_planeTree S hS hS2
  by_cases hτ : 1 < τ.weight
  · rw [AttachmentMartingale.attachmentExponent, ite_eq_right (ne_of_gt hτ)]
    have heq : lpamMean S (observable τ) =
        fun m => ∫ ω, seededObservable τ t m ω ∂(seededLpamLaw t) := by
      funext m
      exact lpamMeanEqPlane S hS hS2 t hts e τ m
    rw [heq]
    exact decorated_mean_polylog_lower τ hτ t ht
  · obtain rfl := AttachmentMartingale.eq_weightOne_of_weight_le_one τ (by omega)
    rw [AttachmentMartingale.attachmentExponent, weightOne_weight, ite_eq_left rfl]
    change PolylogLe (fun m => (m : ℝ) ^ (1 : ℝ))
      (fun m => ∫ ω, observable weightOne (ω (m - S.size)) ∂(lpamProcess S))
    simpa only [PolylogLe, graphProcess] using
      AttachmentMartingale.totalDegree_mean_lower S.size hS2 (graphProcess weightOne)
        (graphObservableWeightOne S hS hS2)

private theorem graphSquarePower (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size)
    (τ : DecoratedTree) :
    AttachmentMartingale.PowerLogBound (lpamMean S (fun T => observable τ T ^ 2))
      (2 * AttachmentMartingale.attachmentExponent τ) := by
  obtain ⟨t, ht, hts, ⟨e⟩⟩ := exists_planeTree S hS hS2
  apply AttachmentMartingale.powerLogBound_iff.mpr
  have h := AttachmentMartingale.powerLogBound_iff.mp (planeSquarePower t ht τ)
  simpa only [hts, lpamSquareMeanEqPlane S hS hS2 t e τ] using h

private noncomputable def adjoinLeafGraphCongrMoment {V W : Type*}
    [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) (u : V) :
    adjoinLeafGraph G u ≃g adjoinLeafGraph H (e u) where
  toEquiv := Equiv.optionCongr e
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;>
      simp [BGW.RandomGrowth.adjoinLeafGraph, SimpleGraph.map_adj',
        SimpleGraph.edge_adj, e.map_rel_iff]

private noncomputable def attachIsoAdjoinLeafMoment (T : FiniteGraph) (u : Fin T.size) :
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

private theorem lpamProcessCondExpPair (S : FiniteGraph) (n : ℕ)
    (f : FiniteGraph → FiniteGraph → ℝ)
    (hf : Integrable (fun ω => f (ω n) (ω (n + 1))) (lpamProcess S)) :
    (lpamProcess S)[fun ω => f (ω n) (ω (n + 1)) | labelledFiltration n] =ᵐ[lpamProcess S]
      fun ω => ∫ T, f (ω n) T ∂(ω n).step.toMeasure := by
  let : Nonempty FiniteGraph := ⟨S⟩
  have hX := Preorder.measurable_frestrictLe (X := fun _ : ℕ => FiniteGraph) n
  let g : (Π _i : Finset.Iic n, FiniteGraph) × FiniteGraph → ℝ :=
    fun p => f (p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩) p.2
  have hc := ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib
    (μ := lpamProcess S) hX (measurable_pi_apply (n + 1)).aemeasurable
    (measurable_of_countable g).stronglyMeasurable hf
  rw [labelledFiltration, Filtration.piLE_eq_comap_frestrictLe]
  have hk := ae_of_ae_map hX.aemeasurable
    (Kernel.condDistrib_trajMeasure (X := fun _ : ℕ => FiniteGraph)
      (μ₀ := Measure.dirac S) (κ := lpamKernel) (a := n))
  filter_upwards [hc, hk] with ω hω hkω
  change condDistrib (fun ω : ℕ → FiniteGraph => ω (n + 1)) (Preorder.frestrictLe n)
    (lpamProcess S) (Preorder.frestrictLe n ω) = _ at hkω
  change (lpamProcess S)[fun a => g (Preorder.frestrictLe n a, a (n + 1)) |
    MeasurableSpace.comap (Preorder.frestrictLe n) MeasurableSpace.pi] ω = _
  rw [hω, hkω]
  rfl

private theorem graphIncrementPower (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size)
    (τ : DecoratedTree) :
    AttachmentMartingale.PowerLogBound (fun m => ∫ ω,
      (graphProcess τ (m - S.size + 1) ω - graphProcess τ (m - S.size) ω) ^ 2
        ∂(lpamProcess S)) (2 * AttachmentMartingale.attachmentExponent τ - 3 / 2) := by
  classical
  by_cases hτ : 1 < τ.weight
  · obtain ⟨c, _, hc, hg⟩ := AttachmentMartingale.sum_degree_graft_increment_sq_le τ hτ
    have he : 2 * AttachmentMartingale.attachmentExponent τ = τ.weight := by
      rw [AttachmentMartingale.attachmentExponent, ite_eq_right (ne_of_gt hτ)]
      ring
    rw [he]
    refine AttachmentMartingale.power_bound_of_graft_step (lpamProcess S)
      graphProcess S.size τ hτ c hc (fun σ => ?_) (fun n => ?_)
    · change AttachmentMartingale.PowerLogBound (lpamMean S (observable σ)) _
      exact graphMeanPower S hS hS2 σ
    · let D (T : FiniteGraph) : ℝ := observable τ T
      let f (T U : FiniteGraph) : ℝ := (D U - D T) ^ 2
      have hf : Integrable (fun ω => f (ω n) (ω (n + 1))) (lpamProcess S) :=
        ((memLp_coordinate S (n + 1) D 2).sub (memLp_coordinate S n D 2)).integrable_sq
      refine AttachmentMartingale.integral_le_of_condExp_weighted_le
        (labelledFiltration.le n) _ c.support c _ (fun σ => graphProcess σ n)
        (fun σ _ => memLp_one_iff_integrable.mp (memLp_coordinate S n (observable σ) 1)) ?_
      filter_upwards [lpamProcessCondExpPair S n f hf, lpamProcess_isTree_size S hS hS2 n]
        with ω hω ht
      have htn : 2 ≤ (ω n).size := by omega
      change (lpamProcess S)[fun a => f (a n) (a (n + 1)) | labelledFiltration n] ω ≤ _
      rw [hω]
      change (∫ U, (observable τ U - observable τ (ω n)) ^ 2 ∂(ω n).step.toMeasure) ≤ _
      rw [integral_step (ω n) ht.1 htn]
      have hcast : 2 * ((ω n).size : ℝ) - 2 = 2 * (S.size + n : ℝ) - 2 := by
        rw [ht.2]
        push_cast
        ring
      rw [hcast]
      obtain ⟨t, ht2, _, ⟨e⟩⟩ := exists_planeTree (ω n) ht.1 htn
      have hgraft : (∑ u, ((ω n).degree u : ℝ) *
          (observable τ ((ω n).attach u) - observable τ (ω n)) ^ 2) ≤
          ∑ σ ∈ c.support, c σ * observable σ (ω n) := by
        calc
          _ = ∑ u : t.Vertex, (t.vertexGraph.degree u : ℝ) *
              ((decoratedObservable τ (adjoinLeafGraph t.vertexGraph u) : ℝ) -
                (decoratedObservable τ t.vertexGraph : ℝ)) ^ 2 := by
            symm
            refine Fintype.sum_equiv e.toEquiv _ _ (fun u => ?_)
            have hi : adjoinLeafGraph t.vertexGraph u ≃g ((ω n).attach (e.toEquiv u)).graph :=
              (adjoinLeafGraphCongrMoment t.vertexGraph (ω n).graph e u).trans
                (attachIsoAdjoinLeafMoment (ω n) (e u)).symm
            simp only [observable]
            rw [decoratedObservable_congr τ _ _ hi, decoratedObservable_congr τ _ _ e,
              show (ω n).degree (e.toEquiv u) = t.vertexGraph.degree u from e.degree_eq u]
          _ ≤ ∑ σ ∈ c.support, c σ * (decoratedObservable σ t.vertexGraph : ℝ) := hg t ht2
          _ = _ := by
            apply Finset.sum_congr rfl
            intro σ _
            rw [observable, decoratedObservable_congr σ _ _ e]
      have hm : (0 : ℝ) ≤ (2 * (S.size + n : ℝ) - 2)⁻¹ := by
        apply inv_nonneg.mpr
        have htwo : (2 : ℝ) ≤ S.size + n := by exact_mod_cast (show 2 ≤ S.size + n by omega)
        linarith
      exact mul_le_mul_of_nonneg_left hgraft hm
  · obtain rfl := AttachmentMartingale.eq_weightOne_of_weight_le_one τ (by omega)
    simpa only [AttachmentMartingale.attachmentExponent, weightOne_weight, ite_true] using
      AttachmentMartingale.totalDegree_increment_power S.size (graphProcess weightOne)
        (graphObservableWeightOne S hS hS2)

private theorem pairObservable_bounds (τ σ : DecoratedTree) (T : FiniteGraph) :
    0 ≤ pairObservable τ σ T ∧ pairObservable τ σ T ≤ observable τ T * observable σ T := by
  classical
  let A (p : DecoratedEmbedding τ T.graph × DecoratedEmbedding σ T.graph) : ℝ :=
    (∏ u, ((T.degree (p.1.1 u)).descFactorial (τ.label u : ℕ) : ℝ)) *
      ∏ u, ((T.degree (p.2.1 u)).descFactorial (σ.label u : ℕ) : ℝ)
  have hA (p : DecoratedEmbedding τ T.graph × DecoratedEmbedding σ T.graph) : 0 ≤ A p := by
    dsimp only [A]
    positivity
  constructor
  · unfold pairObservable
    exact Finset.sum_nonneg fun p _ => by
      split_ifs
      · exact hA p
      · exact le_rfl
  · calc
      pairObservable τ σ T ≤ ∑ p, A p := by
        unfold pairObservable
        apply Finset.sum_le_sum
        intro p _
        split_ifs
        · exact le_rfl
        · exact hA p
      _ = observable τ T * observable σ T := by
        simp only [A, observable, decoratedObservable, Nat.cast_sum, Nat.cast_prod,
          FiniteGraph.degree, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Proof of Corollary 7. -/
theorem corollary7_proof (τ : DecoratedTree) (hτ : 1 < τ.weight)
    (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size) :
    PolylogLe (fun n => (n : ℝ) ^ ((τ.weight : ℝ) / 2)) (lpamMean S (observable τ)) ∧
    PolylogLe (lpamMean S (observable τ)) (fun n => (n : ℝ) ^ ((τ.weight : ℝ) / 2)) := by
  obtain ⟨t, ht, hts, ⟨e⟩⟩ := exists_planeTree S hS hS2
  have heq : lpamMean S (observable τ) =
      fun m => ∫ ω, seededObservable τ t m ω ∂(seededLpamLaw t) := by
    funext m
    exact lpamMeanEqPlane S hS hS2 t hts e τ m
  constructor
  · rw [heq]
    exact decorated_mean_polylog_lower τ hτ t ht
  · rw [heq]
    exact decorated_mean_polylog_upper τ hτ t ht

/-- Proof of Lemma 8. -/
theorem lemma8_proof (τ : DecoratedTree) (hτ : 1 < τ.weight)
    (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size) :
    PolylogLe (lpamMean S fun T => observable τ T ^ 2) (fun n => (n : ℝ) ^ (τ.weight : ℝ)) ∧
    PolylogLe
      (fun n => ∫ ω, (observable τ (ω (n + 1 - S.size)) - observable τ (ω (n - S.size))) ^ 2
        ∂(lpamProcess S))
      (fun n => (n : ℝ) ^ (-(3 / 2) : ℝ) * (n : ℝ) ^ (τ.weight : ℝ)) := by
  have he : 2 * AttachmentMartingale.attachmentExponent τ = τ.weight := by
    rw [AttachmentMartingale.attachmentExponent, ite_eq_right (ne_of_gt hτ)]
    ring
  constructor
  · have h := graphSquarePower S hS hS2 τ
    rw [he] at h
    exact AttachmentMartingale.powerLogBound_iff.mp h
  · have h := graphIncrementPower S hS hS2 τ
    rw [he] at h
    obtain ⟨C, hC, γ, h⟩ := AttachmentMartingale.powerLogBound_iff.mp h
    refine ⟨C, hC, γ, ?_⟩
    filter_upwards [h, eventually_ge_atTop (1 : ℕ), eventually_ge_atTop S.size] with n hn hn' hnS
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1 : |∫ ω, (observable τ (ω (n - S.size + 1)) -
        observable τ (ω (n - S.size))) ^ 2 ∂(lpamProcess S)| ≤
        C * Real.log n ^ γ * |(n : ℝ) ^ ((τ.weight : ℝ) - 3 / 2)| := by
      simpa only [graphProcess] using hn
    have hidx : n + 1 - S.size = n - S.size + 1 := by omega
    rw [hidx, ← Real.rpow_add hn0,
      show -(3 / 2 : ℝ) + (τ.weight : ℝ) = (τ.weight : ℝ) - 3 / 2 by ring]
    exact hn1

/-- Proof of Lemma 9. -/
theorem lemma9_proof (τ τ' : DecoratedTree)
    (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size) :
    PolylogLe (lpamMean S (pairObservable τ τ'))
      (fun n => lpamMean S (observable τ) n * lpamMean S (observable τ') n) := by
  let Z : ℕ → (ℕ → FiniteGraph) → ℝ := fun n ω => pairObservable τ τ' (ω n)
  have hz := AttachmentMartingale.power_bound_of_pair_comparison (μ := lpamProcess S) S.size
    (graphProcess τ) (graphProcess τ') Z
    (AttachmentMartingale.attachmentExponent τ) (AttachmentMartingale.attachmentExponent τ')
    (by
      change AttachmentMartingale.PowerLogBound (lpamMean S (fun T => observable τ T ^ 2)) _
      exact graphSquarePower S hS hS2 τ)
    (by
      change AttachmentMartingale.PowerLogBound (lpamMean S (fun T => observable τ' T ^ 2)) _
      exact graphSquarePower S hS hS2 τ')
    (fun n => memLp_coordinate S n (observable τ) 2)
    (fun n => memLp_coordinate S n (observable τ') 2)
    (fun n => memLp_one_iff_integrable.mp (memLp_coordinate S n (pairObservable τ τ') 1))
    (fun n ω => pairObservable_bounds τ τ' (ω n))
  exact AttachmentMartingale.polylog_le_mul_of_power hz
    (graphMeanLower S hS hS2 τ) (graphMeanLower S hS hS2 τ')

end PreferentialAttachmentSeed
