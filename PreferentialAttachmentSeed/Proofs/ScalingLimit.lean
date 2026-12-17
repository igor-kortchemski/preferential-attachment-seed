/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.BrownianLooptree
public import PreferentialAttachmentSeed.Proofs.Remy.Assembly

/-!
# Proof of Theorem 2
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees
open GromovHausdorff
open scoped BGW.RandomGrowth

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.remyStateMeasurableSpace

namespace PreferentialAttachmentSeed

/-- The Borel `σ`-field of the Gromov–Hausdorff space. -/
noncomputable local instance ghSpaceBorelTheorem2 : MeasurableSpace GHSpace := borel GHSpace

/-- Proof of Theorem 2. -/
theorem theorem2_proof :
    ∃ Z : (ℕ → PlaneTree) → GHSpace, Measurable Z ∧
      planeProcessLaw.map Z = scaledBrownianLooptreeLaw brownianCRTScale ∧
      ∀ᵐ ω ∂planeProcessLaw, Tendsto (plantedLoopGHSequence ω) atTop (𝓝 (Z ω)) := by
  obtain ⟨ν, hν, hB, heU, hpoint⟩ := Remy.exists_remyPointed
  exact tendsto_remyLoop_brownianLooptree_of_remyPointed ν (fun ω => ω.1) (fun ω => ω.2.1)
    (fun ω => ω.2.2) measurable_fst measurable_snd hB heU hpoint

end PreferentialAttachmentSeed
