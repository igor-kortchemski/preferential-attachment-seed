/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Bridge
public import PreferentialAttachmentSeed.Proofs.Recurrence
public import BGW.RandomGrowth.AttachmentMartingaleAuxEnergy
public import BGW.RandomGrowth.AttachmentMartingaleAuxHistory
public import BGW.RandomGrowth.AttachmentMartingaleAuxOverlap
public import BGW.RandomGrowth.AttachmentMartingaleAuxTriangular
public import BGW.RandomGrowth.AttachmentMartingaleAuxUniform
public import BGW.RandomGrowth.AttachmentMartingaleAuxUpper

/-!
# Proofs for Proposition 5
-/

@[expose] public section

namespace PreferentialAttachmentSeed

open Filter MeasureTheory ProbabilityTheory
open BGW.RandomGrowth
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner BigOperators Classical

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass

private noncomputable def graphProcessMartingale (τ : DecoratedTree) (n : ℕ)
    (ω : ℕ → FiniteGraph) : ℝ := observable τ (ω n)

private theorem graphObservableWeightOneMartingale (S : FiniteGraph) (hS : S.IsTree)
    (hS2 : 2 ≤ S.size) (n : ℕ) :
    ∀ᵐ ω ∂(lpamProcess S), graphProcessMartingale weightOne n ω = 2 * (S.size + n : ℝ) - 2 := by
  simpa only [graphProcessMartingale, Nat.cast_add] using (lemma6_proof).2 S hS hS2 n

private theorem graphMeanPowerMartingale (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size)
    (τ : DecoratedTree) :
    AttachmentMartingale.PowerLogBound (lpamMean S (observable τ))
      (AttachmentMartingale.attachmentExponent τ) := by
  obtain ⟨t, ht, hts, ⟨e⟩⟩ := exists_planeTree S hS hS2
  have heq (m : ℕ) : lpamMean S (observable τ) m =
      ∫ ω, seededObservable τ t m ω ∂(seededLpamLaw t) := by
    have h := integral_coordinate_eq_plane S hS hS2 t e (m - S.size)
      (observable τ) (fun _ _ h => observable_congr τ h)
      (fun s => (decoratedObservable τ s.vertexGraph : ℝ)) (by
        intro s T hsT
        obtain ⟨e'⟩ := hsT
        change (decoratedObservable τ s.vertexGraph : ℝ) =
          (decoratedObservable τ T.graph : ℝ)
        exact congrArg (fun n : ℕ => (n : ℝ))
          (decoratedObservable_congr τ s.vertexGraph T.graph e'))
    unfold lpamMean seededObservable
    rw [hts]
    exact h
  apply AttachmentMartingale.powerLogBound_iff.mpr
  by_cases hτ : 1 < τ.weight
  · rw [AttachmentMartingale.attachmentExponent, ite_eq_right (ne_of_gt hτ)]
    simpa only [PolylogLe, heq] using decorated_mean_polylog_upper τ hτ t ht
  · obtain rfl := AttachmentMartingale.eq_weightOne_of_weight_le_one τ (by omega)
    apply AttachmentMartingale.powerLogBound_iff.mp
    change AttachmentMartingale.PowerLogBound
      (fun m => ∫ ω, observable weightOne (ω (m - S.size)) ∂(lpamProcess S)) 1
    simpa only [AttachmentMartingale.attachmentExponent, weightOne_weight, ite_true,
      graphProcessMartingale] using
      AttachmentMartingale.totalDegree_mean_power S.size hS2
        (graphProcessMartingale weightOne) (graphObservableWeightOneMartingale S hS hS2)

private noncomputable def attachIsoAdjoinLeafMartingale (T : FiniteGraph) (u : Fin T.size) :
    (T.attach u).graph ≃g AttachmentMartingaleAux.adjoinLeafGraph T.graph u := by
  let E : Fin (T.attach u).size ≃ Option (Fin T.size) := finSuccEquivLast
  exact
    { __ := E
      map_rel_iff' := by
        intro x y
        have hlast : E (Fin.last T.size) = none := finSuccEquivLast_last
        have hcast (i : Fin T.size) : E i.castSucc = some i := finSuccEquivLast_castSucc i
        change (AttachmentMartingaleAux.adjoinLeafGraph T.graph u).Adj (E x) (E y) ↔
          (T.graph.map Fin.castSuccEmb ⊔ SimpleGraph.edge u.castSucc (Fin.last T.size)).Adj x y
        induction x using Fin.lastCases <;> induction y using Fin.lastCases <;>
          simp only [hlast, hcast] <;>
          simp [AttachmentMartingaleAux.adjoinLeafGraph, SimpleGraph.map_adj',
            SimpleGraph.edge_adj] ; exact fun _ => (Fin.castSucc_ne_last _).symm }

private noncomputable def attachIsoPlaneAdjoinLeafMartingale (t : BGW.PlaneTree) (T : FiniteGraph)
    (e : t.vertexGraph ≃g T.graph) (u : t.Vertex) :
    (T.attach (e u)).graph ≃g AttachmentMartingaleAux.adjoinLeafGraph t.vertexGraph u := by
  have h := (attachIsoAdjoinLeafMartingale T (e u)).trans
    (AttachmentMartingaleAux.adjoinLeafGraph_congr T.graph t.vertexGraph e.symm (e u))
  simpa using h

private theorem lpamProcessCondExpPairMartingale (S : FiniteGraph) (n : ℕ)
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

private theorem graphIncrementPowerMartingale (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size)
    (τ : DecoratedTree) :
    AttachmentMartingale.PowerLogBound (fun m => ∫ ω,
      (graphProcessMartingale τ (m - S.size + 1) ω -
        graphProcessMartingale τ (m - S.size) ω) ^ 2 ∂(lpamProcess S))
      (2 * AttachmentMartingale.attachmentExponent τ - 3 / 2) := by
  classical
  by_cases hτ : 1 < τ.weight
  · obtain ⟨c, _, hc, hg⟩ := AttachmentMartingale.sum_degree_graft_increment_sq_le τ hτ
    have he : 2 * AttachmentMartingale.attachmentExponent τ = τ.weight := by
      rw [AttachmentMartingale.attachmentExponent, ite_eq_right (ne_of_gt hτ)]
      ring
    rw [he]
    refine AttachmentMartingale.power_bound_of_graft_step (lpamProcess S)
      graphProcessMartingale S.size τ hτ c hc (fun σ => ?_) (fun n => ?_)
    · change AttachmentMartingale.PowerLogBound (lpamMean S (observable σ))
        (AttachmentMartingale.attachmentExponent σ)
      exact graphMeanPowerMartingale S hS hS2 σ
    · let D (T : FiniteGraph) : ℝ := observable τ T
      let f (T U : FiniteGraph) : ℝ := (D U - D T) ^ 2
      have hf : Integrable (fun ω => f (ω n) (ω (n + 1))) (lpamProcess S) :=
        ((memLp_coordinate S (n + 1) D 2).sub (memLp_coordinate S n D 2)).integrable_sq
      refine AttachmentMartingale.integral_le_of_condExp_weighted_le
        (labelledFiltration.le n) _ c.support c _ (fun σ => graphProcessMartingale σ n)
        (fun σ _ => memLp_one_iff_integrable.mp (memLp_coordinate S n (observable σ) 1)) ?_
      filter_upwards [lpamProcessCondExpPairMartingale S n f hf,
        lpamProcess_isTree_size S hS hS2 n] with ω hω ht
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
              ((decoratedObservable τ (AttachmentMartingaleAux.adjoinLeafGraph t.vertexGraph u) : ℝ) -
                (decoratedObservable τ t.vertexGraph : ℝ)) ^ 2 := by
            symm
            refine Fintype.sum_equiv e.toEquiv _ _ (fun u => ?_)
            have hi : AttachmentMartingaleAux.adjoinLeafGraph t.vertexGraph u ≃g
                ((ω n).attach (e u)).graph := (attachIsoPlaneAdjoinLeafMartingale t (ω n) e u).symm
            simp only [observable]
            rw [decoratedObservable_congr τ _ _ hi, decoratedObservable_congr τ _ _ e,
              show (ω n).degree (e.toEquiv u) = t.vertexGraph.degree u from e.degree_eq u]
            rfl
          _ ≤ ∑ σ ∈ c.support, c σ * (decoratedObservable σ t.vertexGraph : ℝ) := hg t ht2
          _ = _ := by
            apply Finset.sum_congr rfl
            intro σ _
            rw [observable, decoratedObservable_congr σ _ _ e]
      have hm0 : (0 : ℝ) ≤ 2 * (S.size + n : ℝ) - 2 := by
        have hn' : (2 : ℝ) ≤ (S.size + n : ℕ) := by exact_mod_cast (show 2 ≤ S.size + n by omega)
        push_cast at hn'
        linarith
      exact mul_le_mul_of_nonneg_left hgraft (inv_nonneg.mpr hm0)
  · obtain rfl := AttachmentMartingale.eq_weightOne_of_weight_le_one τ (by omega)
    simpa only [AttachmentMartingale.attachmentExponent, weightOne_weight, ite_true] using
      AttachmentMartingale.totalDegree_increment_power S.size (graphProcessMartingale weightOne)
        (graphObservableWeightOneMartingale S hS hS2)

private theorem graphStronglyAdaptedMartingale (σ : DecoratedTree) :
    StronglyAdapted labelledFiltration (graphProcessMartingale σ) := by
  intro n
  exact (stronglyMeasurable_class n (observable σ)
    (fun _ _ h => observable_congr σ h)).mono (classFiltration_le_labelledFiltration n)

private theorem decoratedCombination_eq_martingaleProcess
    (a : ℕ → DecoratedTree → DecoratedTree →₀ ℝ) (τ : DecoratedTree)
    (S : FiniteGraph) (k : ℕ) :
    decoratedCombination
        (fun n ρ => attachmentNormalization ρ n • (Finsupp.single ρ 1 - a n ρ)) τ S k =
      fun ω => attachmentNormalization τ (S.size + k) *
        (graphProcessMartingale τ k ω -
          ∑ σ ∈ (a (S.size + k) τ).support,
            a (S.size + k) τ σ * graphProcessMartingale σ k ω) := by
  funext ω
  change Finsupp.linearCombination ℝ (fun σ => observable σ (ω k))
    (attachmentNormalization τ (S.size + k) •
      (Finsupp.single τ 1 - a (S.size + k) τ)) = _
  simp only [map_smul, map_sub, smul_eq_mul, Finsupp.linearCombination_apply,
    graphProcessMartingale]
  rw [Finsupp.sum_single_index (zero_mul _)]
  simp only [one_mul, Finsupp.sum]

/-- Proof of Proposition 5. -/
theorem proposition5_proof :
    ∃ c : ℕ → DecoratedTree → DecoratedTree →₀ ℝ,
      (∀ n τ σ, c n τ σ ≠ 0 → σ ≤ τ) ∧
      (∀ n τ, 2 ≤ n → 0 < c n τ τ) ∧
      ∀ S : FiniteGraph, S.IsTree → 2 ≤ S.size → ∀ τ,
        Martingale (decoratedCombination c τ S) classFiltration (lpamProcess S) ∧
        Martingale (decoratedCombination c τ S) labelledFiltration (lpamProcess S) ∧
        ∃ R : ℝ≥0, ∀ k, eLpNorm (decoratedCombination c τ S k) 2 (lpamProcess S) ≤ R := by
  classical
  obtain ⟨⟨c, _, hclt, hrec⟩, _⟩ := lemma6_proof
  obtain ⟨a, ha, hpow, _, hrow⟩ := AttachmentMartingale.exists_triangular_coefficients c hclt
  let b : ℕ → DecoratedTree → DecoratedTree →₀ ℝ :=
    fun n τ => attachmentNormalization τ n • (Finsupp.single τ 1 - a n τ)
  have hble (n : ℕ) (τ σ : DecoratedTree) (h : b n τ σ ≠ 0) : σ ≤ τ := by
    by_cases hstown : σ = τ
    · subst σ
      exact le_rfl
    · have hsingle : Finsupp.single τ (1 : ℝ) σ = 0 := Finsupp.single_eq_of_ne hstown
      have hane : a n τ σ ≠ 0 := by
        intro hzero
        apply h
        simp [b, hsingle, hzero]
      exact (ha n τ σ hane).le
  have hbpos (n : ℕ) (τ : DecoratedTree) (hn : 2 ≤ n) : 0 < b n τ τ := by
    have hzero : a n τ τ = 0 := by
      by_contra h
      exact (lt_irrefl τ) (ha n τ τ h)
    simp [b, hzero, attachmentNormalization_pos τ hn]
  refine ⟨b, hble, hbpos, fun S hS hS2 τ => ?_⟩
  have hrec' (σ : DecoratedTree) (hσ : 1 < σ.weight) (n : ℕ) :
      (lpamProcess S)[graphProcessMartingale σ (n + 1) | labelledFiltration n] =ᵐ[lpamProcess S]
        fun ω => (1 + (σ.weight : ℝ) / (2 * (S.size + n : ℝ) - 2)) *
            graphProcessMartingale σ n ω +
          (2 * (S.size + n : ℝ) - 2)⁻¹ *
            ∑ ρ ∈ (c σ).support, c σ ρ * graphProcessMartingale ρ n ω := by
    change (lpamProcess S)[fun ω => observable σ (ω (n + 1)) | labelledFiltration n] =ᵐ[lpamProcess S]
      fun ω => (1 + (σ.weight : ℝ) / (2 * (S.size + n : ℝ) - 2)) * observable σ (ω n) +
        (2 * (S.size + n : ℝ) - 2)⁻¹ * ∑ ρ ∈ (c σ).support, c σ ρ * observable ρ (ω n)
    simpa only [Nat.cast_add, Finsupp.sum] using
      hrec S hS hS2 σ hσ n labelledFiltration (by simp)
  have hrow' := AttachmentMartingale.condExp_eq_recurrenceRow labelledFiltration
    graphProcessMartingale S.size hS2 c hclt
      (graphObservableWeightOneMartingale S hS hS2) hrec'
  have hM : Martingale (fun n ω => attachmentNormalization τ (S.size + n) *
      (graphProcessMartingale τ n ω -
        ∑ σ ∈ (a (S.size + n) τ).support,
          a (S.size + n) τ σ * graphProcessMartingale σ n ω))
      labelledFiltration (lpamProcess S) := by
    simpa only [attachmentNormalization, AttachmentMartingale.paperDiagonal] using
      AttachmentMartingale.martingale_of_triangular_row labelledFiltration graphProcessMartingale
        S.size hS2 c a τ graphStronglyAdaptedMartingale
        (fun σ n => memLp_one_iff_integrable.mp (memLp_coordinate S n (observable σ) 1))
        hrow' (fun n hn => hrow n hn τ)
  obtain ⟨C, hC, hL⟩ := AttachmentMartingale.triangular_martingale_secondMoment
    labelledFiltration graphProcessMartingale S.size τ a ha (hpow τ)
      graphStronglyAdaptedMartingale (fun σ n => memLp_coordinate S n (observable σ) 2)
      (graphIncrementPowerMartingale S hS hS2) (by
        simpa only [attachmentNormalization, AttachmentMartingale.paperDiagonal] using hM)
  have hR : ∃ R : ℝ≥0, ∀ n, eLpNorm (fun ω => attachmentNormalization τ (S.size + n) *
      (graphProcessMartingale τ n ω -
        ∑ σ ∈ (a (S.size + n) τ).support,
          a (S.size + n) τ σ * graphProcessMartingale σ n ω)) 2 (lpamProcess S) ≤ R := by
    apply AttachmentMartingale.eLpNorm_two_uniform _ (fun n => ?_) hC hL
    have hi := memLp_finsetSum (a (S.size + n) τ).support (fun σ _ =>
      (memLp_coordinate S n (observable σ) 2).const_mul (a (S.size + n) τ σ))
    exact ((memLp_coordinate S n (observable τ) 2).sub hi).const_mul
      (attachmentNormalization τ _)
  have hMclass : Martingale (fun n ω => attachmentNormalization τ (S.size + n) *
      (graphProcessMartingale τ n ω -
        ∑ σ ∈ (a (S.size + n) τ).support,
          a (S.size + n) τ σ * graphProcessMartingale σ n ω))
      classFiltration (lpamProcess S) := by
    have hadapt : StronglyAdapted classFiltration (fun n ω =>
        attachmentNormalization τ (S.size + n) *
          (graphProcessMartingale τ n ω -
            ∑ σ ∈ (a (S.size + n) τ).support,
              a (S.size + n) τ σ * graphProcessMartingale σ n ω)) := by
      intro i
      let f (T : FiniteGraph) : ℝ := attachmentNormalization τ (S.size + i) *
        (observable τ T - ∑ σ ∈ (a (S.size + i) τ).support,
          a (S.size + i) τ σ * observable σ T)
      exact stronglyMeasurable_class i f (by
        intro A B hAB
        simp only [f]
        have hsum : (∑ σ ∈ (a (S.size + i) τ).support,
            a (S.size + i) τ σ * observable σ A) =
            ∑ σ ∈ (a (S.size + i) τ).support, a (S.size + i) τ σ * observable σ B := by
          apply Finset.sum_congr rfl
          intro σ _
          rw [observable_congr σ hAB]
        rw [observable_congr τ hAB, hsum])
    refine ⟨hadapt, ?_⟩
    intro i j hij
    have htower := condExp_condExp_of_le (μ := lpamProcess S)
      (f := fun ω => attachmentNormalization τ (S.size + j) *
        (graphProcessMartingale τ j ω -
          ∑ σ ∈ (a (S.size + j) τ).support,
            a (S.size + j) τ σ * graphProcessMartingale σ j ω))
      (classFiltration_le_labelledFiltration i) (labelledFiltration.le i)
    exact htower.symm.trans ((condExp_congr_ae (hM.2 i j hij)).trans
      (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (classFiltration.le i)
        (hadapt i) (hM.integrable i))))
  rw [show decoratedCombination b τ S = fun n ω => attachmentNormalization τ (S.size + n) *
      (graphProcessMartingale τ n ω -
        ∑ σ ∈ (a (S.size + n) τ).support,
          a (S.size + n) τ σ * graphProcessMartingale σ n ω) from by
    funext n
    exact decoratedCombination_eq_martingaleProcess a τ S n]
  exact ⟨hMclass, hM, hR⟩

end PreferentialAttachmentSeed
