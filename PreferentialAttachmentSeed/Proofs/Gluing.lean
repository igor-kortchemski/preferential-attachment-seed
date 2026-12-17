/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.LooptreeDefs
public import Mathlib.Data.Fintype.Order
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Gluings of real trees

Separation of finite and infinite metric identifications, comparison of prefix gluings, and
continuity of gluing under marked Gromov--Hausdorff convergence.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.graphIsoClassMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSpace

namespace PreferentialAttachmentSeed

private lemma exists_lipschitz_separator {ι X : Type*} [MetricSpace X] [Finite ι]
    (a b : ι → X) (u v : X)
    (huv : ¬Relation.EqvGen (IdentificationQuotient.IsPrescribedPair a b) u v) :
    ∃ g : X → ℝ, LipschitzWith 1 g ∧ (∀ i, g (a i) = g (b i)) ∧ g u ≠ g v := by
  classical
  let E : X → X → Prop := Relation.EqvGen (IdentificationQuotient.IsPrescribedPair a b)
  let S : Set X := insert u (insert v (Set.range a ∪ Set.range b))
  let f : X → ℝ := fun z ↦ if E u z then 0 else 1
  have huS : u ∈ S := mem_insert _ _
  have hvS : v ∈ S := mem_insert_of_mem _ (mem_insert _ _)
  have haS (i : ι) : a i ∈ S :=
    mem_insert_of_mem _ (mem_insert_of_mem _ (Or.inl (mem_range_self i)))
  have hbS (i : ι) : b i ∈ S :=
    mem_insert_of_mem _ (mem_insert_of_mem _ (Or.inr (mem_range_self i)))
  have hS : S.Finite := (((Set.finite_range a).union (Set.finite_range b)).insert v).insert u
  let _ : Fintype S := hS.fintype
  let P := {p : S × S // (p.1 : X) ≠ p.2}
  obtain ⟨K : ℝ, hK⟩ := Finite.exists_le (fun p : P ↦
    dist (f (p.1.1 : X)) (f (p.1.2 : X)) / dist (p.1.1 : X) (p.1.2 : X))
  let C : ℝ := max K 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hf_lip : LipschitzOnWith 1 (fun z ↦ f z / C) S := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z hz w hw
    simp only [NNReal.coe_one, one_mul]
    by_cases hzw : z = w
    · subst w
      simp
    have hbound : dist (f z) (f w) / dist z w ≤ K :=
      hK ⟨((⟨z, hz⟩ : S), (⟨w, hw⟩ : S)), hzw⟩
    have hfbound : dist (f z) (f w) ≤ C * dist z w :=
      (div_le_iff₀ (dist_pos.mpr hzw)).mp (hbound.trans (le_max_left _ _))
    calc
      dist (f z / C) (f w / C) = dist (f z) (f w) / C := by
        rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hC, ← Real.dist_eq]
      _ ≤ dist z w := by
        apply (div_le_iff₀ hC).2
        simpa [mul_comm] using hfbound
  obtain ⟨g, hg, hgS⟩ := hf_lip.extend_real
  have hgu : g u = 0 := by
    rw [← hgS huS]
    have huu : E u u := Relation.EqvGen.refl u
    simp [f, huu]
  have hgv : g v = 1 / C := by
    rw [← hgS hvS]
    simp [f, E, huv]
  refine ⟨g, hg, ?_, ?_⟩
  · intro i
    rw [← hgS (haS i), ← hgS (hbS i)]
    apply congrArg (· / C)
    have hab : E (a i) (b i) :=
      Relation.EqvGen.rel _ _ ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    have hiff : E u (a i) ↔ E u (b i) :=
      ⟨fun h ↦ Relation.EqvGen.trans _ _ _ h hab,
        fun h ↦ Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hab)⟩
    exact if_congr hiff rfl rfl
  · rw [hgu, hgv]
    exact (ne_of_gt (div_pos zero_lt_one hC)).symm

private lemma dist_proj_eq_zero_iff_eqvGen_of_finite {ι X : Type*} [MetricSpace X]
    [Finite ι] (a b : ι → X) (u v : X) :
    dist (IdentificationQuotient.proj a b u) (IdentificationQuotient.proj a b v) = 0 ↔
      Relation.EqvGen (IdentificationQuotient.IsPrescribedPair a b) u v := by
  constructor
  · intro hzero
    by_contra huv
    obtain ⟨g, hg, hpairs, hguv⟩ := exists_lipschitz_separator a b u v huv
    have hle := IdentificationQuotient.le_dist_proj a b g hg
      (fun i ↦ dist_eq_zero.mpr (hpairs i)) u v
    rw [hzero] at hle
    exact hguv (dist_eq_zero.mp (le_antisymm hle dist_nonneg))
  · intro h
    apply dist_eq_zero.mpr
    induction h with
    | rel u v h =>
        obtain ⟨i, hi | hi⟩ := h
        · rw [hi.1, hi.2, IdentificationQuotient.proj_left_eq_right]
        · rw [hi.1, hi.2]
          exact (IdentificationQuotient.proj_left_eq_right a b i).symm
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ huv hvw => exact huv.trans hvw

/-- Lemma 11: gluing identifies exactly the points related by the generated attachment relation. -/
theorem lemma11_proof {X : Type*} [MetricSpace X] [CompactSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (hbinary : IsBinary X) (N : ℕ∞) (hN : 1 ≤ N)
    (x : ℕ → X) (hx : InjOn x {i | (i : ℕ∞) < N}) (hleaf : ∀ i : ℕ, (i : ℕ∞) < N → degree (x i) = 1)
    (a b : X) :
    dist (gluProj h4 hseg x N a) (gluProj h4 hseg x N b) = 0 ↔
      Relation.EqvGen (IdentificationQuotient.IsPrescribedPair (gluLeft x N)
        (gluRight h4 hseg x N)) a b := by
  induction N using ENat.recTopCoe with
  | top =>
      apply dist_gluProj_eq_zero_iff_eqvGen h4 hseg x ?_ ?_ hbinary a b
      · intro i j hij
        exact hx (by simp) (by simp) hij
      · intro i
        exact hleaf i (by simp)
  | coe m =>
      let e : GluIndex (m : ℕ∞) → Fin m := fun i ↦
        ⟨i.1 + 1, by exact_mod_cast i.2⟩
      let _ : Finite (GluIndex (m : ℕ∞)) := Finite.of_injective e (by
        intro i j hij
        apply Subtype.ext
        have h := congrArg Fin.val hij
        dsimp [e] at h
        omega)
      exact dist_proj_eq_zero_iff_eqvGen_of_finite
        (gluLeft x (m : ℕ∞)) (gluRight h4 hseg x (m : ℕ∞)) a b

/-- Proposition 12: omitting attachments after a prefix costs at most twice its net radius. -/
theorem proposition12_proof :
    (∀ (X : Type) [MetricSpace X] [CompactSpace X] (h4 : FourPoint X)
      (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (N : ℕ∞) (k : ℕ), (k : ℕ∞) < N →
        ghDist (Glu h4 hseg x (k + 1)) (Glu h4 hseg x N) ≤
          2 * netRadius (fun j : Fin (k + 1) => x j)) ∧
    ∀ (V : Type) [Finite V] (G : SimpleGraph V) (hG : G.IsTree) (x : ℕ → V) (N : ℕ∞) (k : ℕ),
      (k : ℕ∞) < N →
        letI := hG.connected.metricSpace
        ghDist (DiscreteGlu hG x (k + 1)) (DiscreteGlu hG x N) ≤
          2 * netRadius (fun j : Fin (k + 1) => x j) := by
  constructor
  · intro X _ _ h4 hseg x N k hk
    have hN : (k + 1 : ℕ∞) ≤ N := by
      simpa only [ENat.natCast_add, ENat.natCast_one] using Order.add_one_le_of_lt hk
    exact ghDist_glu_prefix_le h4 hseg x hN
  · intro V _ G hG x N k hk
    let _ := hG.connected.metricSpace
    have hN : (k + 1 : ℕ∞) ≤ N := by
      simpa only [ENat.natCast_add, ENat.natCast_one] using Order.add_one_le_of_lt hk
    exact ghDist_discreteGlu_prefix_le hG x hN

/-- Lemma 13: marked Gromov–Hausdorff convergence is preserved by gluing a fixed label prefix. -/
theorem lemma13_proof {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (k : ℕ)
    {X : Ω → ℕ → Type} {Y : Ω → Type} [∀ ω n, MetricSpace (X ω n)] [∀ ω n, CompactSpace (X ω n)]
    [∀ ω, MetricSpace (Y ω)] [∀ ω, CompactSpace (Y ω)]
    (h4X : ∀ ω n, FourPoint (X ω n)) (hsegX : ∀ ω n (a b : X ω n), ∃ γ, IsSegment a b γ)
    (h4Y : ∀ ω, FourPoint (Y ω)) (hsegY : ∀ ω (a b : Y ω), ∃ γ, IsSegment a b γ)
    (x : ∀ ω n, ℕ → X ω n) (y : ∀ ω, ℕ → Y ω)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => markedGHDist k (x ω n) (y ω)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ghDist (Glu (h4X ω n) (hsegX ω n) (x ω n) (k + 1))
      (Glu (h4Y ω) (hsegY ω) (y ω) (k + 1))) atTop (𝓝 0) := by
  exact tendsto_ghDist_glu_ae P k h4X hsegX h4Y hsegY x y h
