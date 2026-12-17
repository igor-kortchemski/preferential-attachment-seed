/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.BrownianLooptree
public import BGW.ContinuumTrees.LeafMeasure
public import BGW.StableTrees.ExactPlaneTreeLaw
public import BGW.Tree.GraphMetric
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Shared definitions for the scaling limit of Rémy's trees

Distances between labels of a Rémy state, full binary plane trees, and the labelled tree obtained
from a full binary plane tree by attaching an extra leaf below its root.

The coordinate `n` of Rémy's trajectory is the tree with the labels `0, …, n + 1`.
-/

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees
open BGW.ContinuumTrees.FiniteTree BGW.ContinuumTrees.LeafMeasure
open scoped Classical

namespace PreferentialAttachmentSeed.Remy

/-- The graph distance between the labels `i` and `j` of a labelled tree. Indices beyond the last
label stand for the label `0`. -/
noncomputable def treeDist {n : ℕ} (T : Marchal.LTree n) (i j : ℕ) : ℕ :=
  T.G.dist (remyLabels T i) (remyLabels T j)

/-- The graph distance between the labels `i` and `j` of a state, read on its chosen
representative. -/
noncomputable def stateDist {n : ℕ} (s : Marchal.State n) (i j : ℕ) : ℕ :=
  treeDist (remyRep s) i j

/-- The distance between two labels at the coordinate `n` of a trajectory, divided by
`√(n + 1)`. -/
noncomputable def scaledDist (ω : (n : ℕ) → Marchal.State (n + 1)) (n i j : ℕ) : ℝ :=
  (stateDist (ω n) i j : ℝ) / Real.sqrt (n + 1)

/-- Plane trees in which every vertex has no child or two children. -/
inductive FullBinary : PlaneTree → Prop
  | leaf : FullBinary PlaneTree.leaf
  | node {l r : PlaneTree} : FullBinary l → FullBinary r → FullBinary (PlaneTree.node [l, r])

/-- The offspring law giving probability `1 / 2` to `0` and to `2`. -/
noncomputable def binaryOffspring : PMF ℕ :=
  PMF.ofFinset (fun n => if n = 0 ∨ n = 2 then 2⁻¹ else 0) {0, 2}
    (by simp [ENNReal.inv_two_add_inv_two]) (by intro n hn; simpa using hn)

/-- The graph of a plane tree with one more vertex, `none`, joined to the root. -/
def stemGraph (t : PlaneTree) : SimpleGraph (Option t.Vertex) :=
  SimpleGraph.fromRel fun x y =>
    (∃ u v, x = some u ∧ y = some v ∧ (PlaneTree.vertexGraph t).Adj u v) ∨
      (x = none ∧ y = some (root t))

/-- The label `i ≤ k` is put on the leaf of rank `σ i`, and the label `k + 1` on the added
vertex. -/
noncomputable def stemLabel (k : ℕ) (t : PlaneTree) (σ : Equiv.Perm (Fin (k + 1))) :
    Fin (k + 2) → Option t.Vertex :=
  Fin.lastCases none fun i => some (leafVertex t (σ i))

/-- The labelled tree `T` is the plane tree `t` with its added vertex and the labels given by
`σ`. -/
def IsStem {k : ℕ} (T : Marchal.LTree (k + 1)) (t : PlaneTree)
    (σ : Equiv.Perm (Fin (k + 1))) : Prop :=
  ∃ e : T.G ≃g stemGraph t, ∀ i, e (T.labels i) = stemLabel k t σ i

/-- The state of the plane tree `t` with its added vertex and the labels given by `σ`. It is an
arbitrary state when `t` is not a full binary tree with `k + 1` leaves. -/
noncomputable def stemState (k : ℕ) (t : PlaneTree) (σ : Equiv.Perm (Fin (k + 1))) :
    Marchal.State (k + 1) :=
  if h : ∃ T : Marchal.LTree (k + 1), IsStem T t σ then ⟦h.choose⟧
  else (Marchal.law (α := 2) one_lt_two le_rfl k).support_nonempty.some

/-- The matrix of distances, multiplied by `2√2`, between the sampled points of the tree coded by
an excursion. -/
noncomputable def sampleMatrix (z : C(unitInterval, ℝ) × (ℕ → unitInterval)) (i j : ℕ) : ℝ :=
  2 * Real.sqrt 2 * Coding.codingDist z.1 (z.2 i) (z.2 j)

/-- `D` is almost surely the limit of the rescaled distances between labels. -/
def IsLimitMatrix (D : ((n : ℕ) → Marchal.State (n + 1)) → ℕ → ℕ → ℝ) : Prop :=
  ∀ᵐ ω ∂BGW.RandomGrowth.remyProcessLaw, ∀ i j, 0 ≤ D ω i j ∧
    Filter.Tendsto (fun n => scaledDist ω n i j) Filter.atTop (nhds (D ω i j))

end PreferentialAttachmentSeed.Remy
