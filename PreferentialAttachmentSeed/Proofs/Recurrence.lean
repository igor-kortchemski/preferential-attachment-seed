/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Bridge
public import BGW.RandomGrowth.AttachmentMartingaleAuxRecurrence

/-!
# Proofs for Lemma 6
-/

@[expose] public section

namespace PreferentialAttachmentSeed

open MeasureTheory ProbabilityTheory
open BGW.RandomGrowth
open scoped ENNReal BGW.RandomGrowth BigOperators Classical

private noncomputable def attachIsoAdjoinLeaf (T : FiniteGraph) (u : Fin T.size) :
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

private noncomputable def attachIsoPlaneAdjoinLeaf (t : BGW.PlaneTree) (T : FiniteGraph)
    (e : t.vertexGraph ≃g T.graph) (u : t.Vertex) :
    (T.attach (e u)).graph ≃g AttachmentMartingaleAux.adjoinLeafGraph t.vertexGraph u := by
  have h := (attachIsoAdjoinLeaf T (e u)).trans
    (AttachmentMartingaleAux.adjoinLeafGraph_congr T.graph t.vertexGraph e.symm (e u))
  simpa using h

private theorem observable_congr_aux (τ : DecoratedTree) {S T : FiniteGraph}
    (e : S.graph ≃g T.graph) : observable τ S = observable τ T := by
  change (decoratedObservable τ S.graph : ℝ) = (decoratedObservable τ T.graph : ℝ)
  exact congrArg (fun n : ℕ => (n : ℝ)) (decoratedObservable_congr τ S.graph T.graph e)

private theorem integral_step_recurrence (c : DecoratedTree → DecoratedTree →₀ ℝ)
    (hc : ∀ (τ : DecoratedTree), 1 < τ.weight →
      ∀ (t : BGW.PlaneTree), 2 ≤ t.size →
        (∑ u : t.Vertex, (t.vertexGraph.degree u : ℝ) *
          decoratedObservable τ
            (AttachmentMartingaleAux.adjoinLeafGraph t.vertexGraph u)) =
        ((decoratedObservable weightOne t.vertexGraph : ℝ) + τ.weight) *
          decoratedObservable τ t.vertexGraph +
        ∑ σ ∈ (c τ).support, c τ σ * decoratedObservable σ t.vertexGraph)
    (τ : DecoratedTree) (hτ : 1 < τ.weight) (T : FiniteGraph) (hT : T.IsTree)
    (hT2 : 2 ≤ T.size) :
    ∫ U, observable τ U ∂T.step.toMeasure =
      (1 + (τ.weight : ℝ) / (2 * (T.size : ℝ) - 2)) * observable τ T +
      (2 * (T.size : ℝ) - 2)⁻¹ * (c τ).sum fun σ a => a * observable σ T := by
  classical
  obtain ⟨t, ht, hsize, ⟨e⟩⟩ := exists_planeTree T hT hT2
  let r : ℝ := (c τ).sum fun σ a => a * observable σ T
  have ho (σ : DecoratedTree) :
      decoratedObservable σ t.vertexGraph = observable σ T := by
    change (decoratedObservable σ t.vertexGraph : ℝ) = (decoratedObservable σ T.graph : ℝ)
    exact congrArg (fun n : ℕ => (n : ℝ)) (decoratedObservable_congr σ t.vertexGraph T.graph e)
  have hr : r = ∑ σ ∈ (c τ).support, c τ σ * observable σ T := rfl
  have hweighted :
      (∑ u : t.Vertex, (t.vertexGraph.degree u : ℝ) *
        decoratedObservable τ (AttachmentMartingaleAux.adjoinLeafGraph t.vertexGraph u)) =
      ((decoratedObservable weightOne t.vertexGraph : ℝ) + τ.weight) *
        decoratedObservable τ t.vertexGraph + r := by
    rw [hr]
    simpa only [ho] using hc τ hτ t ht
  have hmean := AttachmentMartingaleAux.graft_mean_from_weighted_sum τ t T.size hsize hT2 r hweighted
  have hsum :
      (∑ u : Fin T.size, (T.degree u : ℝ) * observable τ (T.attach u)) =
        ∑ u : t.Vertex, (t.vertexGraph.degree u : ℝ) *
          decoratedObservable τ (AttachmentMartingaleAux.adjoinLeafGraph t.vertexGraph u) := by
    symm
    refine Fintype.sum_equiv e.toEquiv _ _ (fun u => ?_)
    rw [show T.degree (e.toEquiv u) = t.vertexGraph.degree u from e.degree_eq u]
    apply congrArg (fun x : ℝ => (t.vertexGraph.degree u : ℝ) * x)
    change (decoratedObservable τ
      (AttachmentMartingaleAux.adjoinLeafGraph t.vertexGraph u) : ℝ) =
      (decoratedObservable τ (T.attach (e.toEquiv u)).graph : ℝ)
    exact congrArg (fun n : ℕ => (n : ℝ)) (decoratedObservable_congr τ (T.attach (e u)).graph
      (AttachmentMartingaleAux.adjoinLeafGraph t.vertexGraph u)
      (attachIsoPlaneAdjoinLeaf t T e u)).symm
  have hnorm : (((2 * t.size - 2 : ℕ) : ℝ)) = 2 * (T.size : ℝ) - 2 := by
    rw [hsize, Nat.cast_sub (by omega : 2 ≤ 2 * T.size)]
    push_cast
    ring
  rw [integral_step T hT hT2]
  calc
    _ = ((2 * t.size - 2 : ℕ) : ℝ)⁻¹ *
        (∑ u : t.Vertex, (t.vertexGraph.degree u : ℝ) *
          decoratedObservable τ (AttachmentMartingaleAux.adjoinLeafGraph t.vertexGraph u)) := by
      rw [hnorm, hsum]
    _ = (1 + (τ.weight : ℝ) / (2 * (T.size : ℝ) - 2)) * observable τ T +
        (2 * (T.size : ℝ) - 2)⁻¹ * r := by simpa only [ho] using hmean
    _ = _ := rfl

private theorem recurrence_labelled (c : DecoratedTree → DecoratedTree →₀ ℝ)
    (hc : ∀ (τ : DecoratedTree), 1 < τ.weight →
      ∀ (t : BGW.PlaneTree), 2 ≤ t.size →
        (∑ u : t.Vertex, (t.vertexGraph.degree u : ℝ) *
          decoratedObservable τ (AttachmentMartingaleAux.adjoinLeafGraph t.vertexGraph u)) =
        ((decoratedObservable weightOne t.vertexGraph : ℝ) + τ.weight) *
          decoratedObservable τ t.vertexGraph +
        ∑ σ ∈ (c τ).support, c τ σ * decoratedObservable σ t.vertexGraph)
    (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size) (τ : DecoratedTree)
    (hτ : 1 < τ.weight) (k : ℕ) :
    (lpamProcess S)[fun ω => observable τ (ω (k + 1)) | labelledFiltration k] =ᵐ[lpamProcess S]
      fun ω => (1 + (τ.weight : ℝ) / (2 * ((S.size + k : ℕ) : ℝ) - 2)) * observable τ (ω k) +
        (2 * ((S.size + k : ℕ) : ℝ) - 2)⁻¹ * (c τ).sum fun σ a => a * observable σ (ω k) := by
  have hnext := lpamProcess_condExp_next S k (observable τ)
    (memLp_one_iff_integrable.mp (memLp_coordinate S (k + 1) (observable τ) 1))
  refine hnext.trans ?_
  filter_upwards [lpamProcess_isTree_size S hS hS2 k] with ω hω
  have ht2 : 2 ≤ (ω k).size := by omega
  rw [integral_step_recurrence c hc τ hτ (ω k) hω.1 ht2, hω.2]

private theorem recurrence_class (c : DecoratedTree → DecoratedTree →₀ ℝ)
    (hc : ∀ (τ : DecoratedTree), 1 < τ.weight →
      ∀ (t : BGW.PlaneTree), 2 ≤ t.size →
        (∑ u : t.Vertex, (t.vertexGraph.degree u : ℝ) *
          decoratedObservable τ (AttachmentMartingaleAux.adjoinLeafGraph t.vertexGraph u)) =
        ((decoratedObservable weightOne t.vertexGraph : ℝ) + τ.weight) *
          decoratedObservable τ t.vertexGraph +
        ∑ σ ∈ (c τ).support, c τ σ * decoratedObservable σ t.vertexGraph)
    (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size) (τ : DecoratedTree)
    (hτ : 1 < τ.weight) (k : ℕ) :
    (lpamProcess S)[fun ω => observable τ (ω (k + 1)) | classFiltration k] =ᵐ[lpamProcess S]
      fun ω => (1 + (τ.weight : ℝ) / (2 * ((S.size + k : ℕ) : ℝ) - 2)) * observable τ (ω k) +
        (2 * ((S.size + k : ℕ) : ℝ) - 2)⁻¹ * (c τ).sum fun σ a => a * observable σ (ω k) := by
  classical
  let f (T : FiniteGraph) : ℝ :=
    (1 + (τ.weight : ℝ) / (2 * ((S.size + k : ℕ) : ℝ) - 2)) * observable τ T +
      (2 * ((S.size + k : ℕ) : ℝ) - 2)⁻¹ * (c τ).sum fun σ a => a * observable σ T
  have hstrong : StronglyMeasurable[classFiltration k] (fun ω => f (ω k)) :=
    stronglyMeasurable_class k f (by
      intro A B ⟨e⟩
      have ho (σ : DecoratedTree) : observable σ A = observable σ B := observable_congr_aux σ e
      simp only [f, ho])
  have hint : Integrable (fun ω => f (ω k)) (lpamProcess S) :=
    memLp_one_iff_integrable.mp (memLp_coordinate S k f 1)
  have htower := condExp_condExp_of_le (μ := lpamProcess S)
    (f := fun ω => observable τ (ω (k + 1)))
    (classFiltration_le_labelledFiltration k) (labelledFiltration.le k)
  exact htower.symm.trans ((condExp_congr_ae (recurrence_labelled c hc S hS hS2 τ hτ k)).trans
    (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (classFiltration.le k) hstrong hint)))

private theorem observable_weightOne_eq (T : FiniteGraph) (hT : T.IsTree) (hT2 : 2 ≤ T.size) :
    observable weightOne T = 2 * (T.size : ℝ) - 2 := by
  obtain ⟨t, _, hsize, ⟨e⟩⟩ := exists_planeTree T hT hT2
  calc
    observable weightOne T = (decoratedObservable weightOne t.vertexGraph : ℝ) := by
      change (decoratedObservable weightOne T.graph : ℝ) =
        (decoratedObservable weightOne t.vertexGraph : ℝ)
      exact congrArg (fun n : ℕ => (n : ℝ))
        (decoratedObservable_congr weightOne t.vertexGraph T.graph e).symm
    _ = ((2 * t.size - 2 : ℕ) : ℝ) := by rw [decoratedObservable_weightOne_planeTree]
    _ = 2 * (T.size : ℝ) - 2 := by
      rw [hsize, Nat.cast_sub (by omega : 2 ≤ 2 * T.size)]
      push_cast
      ring

/-- Proof of Lemma 6. -/
theorem lemma6_proof :
    (∃ c : DecoratedTree → DecoratedTree →₀ ℝ,
      (∀ τ σ, 0 ≤ c τ σ) ∧
      (∀ τ σ, c τ σ ≠ 0 → σ < τ) ∧
      ∀ S : FiniteGraph, S.IsTree → 2 ≤ S.size → ∀ τ, 1 < τ.weight → ∀ k : ℕ,
        ∀ F ∈ ({classFiltration, labelledFiltration} : Set (Filtration ℕ _)),
          (lpamProcess S)[fun ω => observable τ (ω (k + 1)) | F k] =ᵐ[lpamProcess S]
            fun ω => (1 + (τ.weight : ℝ) / (2 * ((S.size + k : ℕ) : ℝ) - 2)) * observable τ (ω k) +
              (2 * ((S.size + k : ℕ) : ℝ) - 2)⁻¹ * (c τ).sum fun σ a => a * observable σ (ω k)) ∧
    ∀ S : FiniteGraph, S.IsTree → 2 ≤ S.size → ∀ k : ℕ, ∀ᵐ ω ∂(lpamProcess S),
      observable weightOne (ω k) = 2 * ((S.size + k : ℕ) : ℝ) - 2 := by
  obtain ⟨c, hcnonneg, hclt, hc⟩ := AttachmentMartingaleAux.sum_degree_decorated_adjoinLeaf
  refine ⟨⟨c, hcnonneg, hclt, ?_⟩, ?_⟩
  · intro S hS hS2 τ hτ k F hF
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl
    · exact recurrence_class c hc S hS hS2 τ hτ k
    · exact recurrence_labelled c hc S hS hS2 τ hτ k
  · intro S hS hS2 k
    filter_upwards [lpamProcess_isTree_size S hS hS2 k] with ω hω
    have ht2 : 2 ≤ (ω k).size := by omega
    rw [observable_weightOne_eq (ω k) hω.1 ht2, hω.2]

end PreferentialAttachmentSeed
