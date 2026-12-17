/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.DimensionUpper
public import PreferentialAttachmentSeed.Proofs.Nested.Aldous
public import PreferentialAttachmentSeed.Proofs.Nested.LocalMass

/-!
# Proofs of Lemma 15 and Proposition 4
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees
open scoped ENNReal NNReal

namespace PreferentialAttachmentSeed

/-- Proof of Lemma 15. -/
theorem lemma15_proof (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ (z : TreeSample) ∂brownianSampleLaw, ∀ᵐ x ∂z.looptreeMass,
      Tendsto (fun r : ℝ => z.looptreeMass.real (Metric.ball x r) / r ^ (2 - ε)) (𝓝[>] 0) (𝓝 0) :=
  ae_ball_mass logMassWalk codedSubtreeCoupling ε hε

/-- Proof of Proposition 4. -/
theorem proposition4_proof :
    ∀ᵐ (z : TreeSample) ∂brownianSampleLaw, dimH (univ : Set (BrownianLooptree z)) = 2 := by
  filter_upwards [ae_dimH_brownianLooptree_le, ae_le_dimH logMassWalk codedSubtreeCoupling]
    with z h₁ h₂
  exact le_antisymm h₁ h₂

end PreferentialAttachmentSeed
