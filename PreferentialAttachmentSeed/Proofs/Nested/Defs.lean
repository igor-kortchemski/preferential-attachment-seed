/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.LooptreeDefs
public import Mathlib.Probability.Distributions.Exponential

/-!
# Shared definitions for the nested subtrees

The rescaled distances between the root, a point and the extra mark of a nested subtree, their law
for the Brownian tree, and the two parts of Proposition 16 as propositions, which serve as
hypotheses for the dimension of the Brownian looptree.
-/

@[expose] public section

open MeasureTheory BGW BGW.ContinuumTrees
open scoped ENNReal

namespace PreferentialAttachmentSeed

/-- The distances from the root of the subtree `𝒯^i` to the point coded by `t`, from the root to
`Y`, and from the point coded by `t` to `Y`, divided by `√μ(𝒯^i)`. -/
noncomputable def PointedTreeSample.rescaledDistances (y : PointedTreeSample) (i : ℕ)
    (t : unitInterval) : ℝ × ℝ × ℝ :=
  let q := Coding.projection y.1.1 t
  let r := Real.sqrt (y.subtreeMass i)
  (dist (y.root i) q / r, dist (y.root i) y.extra / r, dist q y.extra / r)

/-- The joint law of the distances between three independent uniform points of the Brownian tree:
first to third, first to second, third to second. -/
noncomputable def threeDistanceLaw : Measure (ℝ × ℝ × ℝ) :=
  ((ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
    ((volume : Measure unitInterval).prod ((volume : Measure unitInterval).prod volume))).map
      fun w => (Coding.codingDist w.1 w.2.1 w.2.2.2, Coding.codingDist w.1 w.2.1 w.2.2.1,
        Coding.codingDist w.1 w.2.2.2 w.2.2.1)

/-- The first part of Proposition 16. -/
def LogMassWalk : Prop :=
  (∀ᵐ y ∂pointedSampleLaw, -Real.log (y.subtreeMass 1) = 0) ∧
    pointedSampleLaw.map (fun y (i : ℕ) =>
      -Real.log (y.subtreeMass (i + 2)) - -Real.log (y.subtreeMass (i + 1))) =
      Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure (1 / 2)

/-- The second part of Proposition 16. -/
def CodedSubtreeCoupling : Prop :=
  ∀ i, 1 ≤ i →
    ∃ ρ : Measure (PointedTreeSample × (C(unitInterval, ℝ) × unitInterval × unitInterval)),
      ρ.map Prod.fst = pointedSampleLaw ∧
      ρ.map (fun w => (w.1.subtreeMass i, w.2)) =
        (pointedSampleLaw.map fun y => y.subtreeMass i).prod
          ((ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
            ((volume : Measure unitInterval).prod volume)) ∧
      ∀ᵐ w ∂ρ, w.1.IsCodedSubtree i w.2.1 w.2.2.1 w.2.2.2

end PreferentialAttachmentSeed
