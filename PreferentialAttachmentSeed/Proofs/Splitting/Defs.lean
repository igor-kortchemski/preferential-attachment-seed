/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.LooptreeDefs
public import PreferentialAttachmentSeed.Proofs.Remy.Defs
public import Mathlib.Data.Nat.Nth

/-!
# Splitting the Brownian tree at a branching point: definitions

Rémy's chain started from the tree with three leaves grows in the three branches at its branching
point, which receive the new leaves like the colours of a Pólya urn. In the limit, the matrix of the
distances between the sampled points of the Brownian tree splits into three matrices of the same kind.
-/

@[expose] public section

open Filter MeasureTheory Topology
open BGW BGW.StableTrees BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open scoped Classical

namespace PreferentialAttachmentSeed

namespace Splitting

/-! ### Labels in the branches -/

/-- The number of occurrences of the colour `c` among the first `k` letters. -/
noncomputable def colourCount {C : Type*} (δ : ℕ → C) (k : ℕ) (c : C) : ℕ :=
  Nat.count (fun j => δ j = c) k

/-- The branch of the label `a`: the labels `0, 1, 2` are in the branches `0, 1, 2`, and the label
`k + 3` in the branch `δ k`. -/
def branchOf (δ : ℕ → Fin 3) (a : ℕ) : Fin 3 :=
  if h : a < 3 then ⟨a, h⟩ else δ (a - 3)

/-- The rank of the label `a` in its branch: `0` is the branching point, `1` the first label. -/
noncomputable def rankOf (δ : ℕ → Fin 3) (a : ℕ) : ℕ :=
  if a < 3 then 1 else 2 + colourCount δ (a - 3) (δ (a - 3))

/-- The matrix obtained by joining three matrices at their index `0`. -/
noncomputable def joinMatrix {R : Type*} [Add R] (δ : ℕ → Fin 3) (D : Fin 3 → ℕ → ℕ → R)
    (a b : ℕ) : R :=
  if branchOf δ a = branchOf δ b then D (branchOf δ a) (rankOf δ a) (rankOf δ b)
  else D (branchOf δ a) (rankOf δ a) 0 + D (branchOf δ b) (rankOf δ b) 0

/-! ### Recovering the branches from a distance matrix -/

/-- The distances between the sampled points of the tree coded by an excursion. -/
noncomputable def distMatrix (z : TreeSample) (i j : ℕ) : ℝ :=
  Coding.codingDist z.1 (z.2 i) (z.2 j)

/-- The distance from the point `0` to the branching point of the points `0, 1, 2`. -/
noncomputable def branchHeight (D : ℕ → ℕ → ℝ) : ℝ := (D 0 1 + D 0 2 - D 1 2) / 2

/-- The distance from the point `a` to the branching point of the points `0, 1, 2`. -/
noncomputable def branchRadius (D : ℕ → ℕ → ℝ) (a : ℕ) : ℝ :=
  max (D 0 a - branchHeight D) (D 1 a - (D 0 1 - branchHeight D))

/-- The points `a` and `c` are in the same component of the complement of the branching point. -/
def InBranch (D : ℕ → ℕ → ℝ) (c a : ℕ) : Prop := D a c < branchRadius D a + branchRadius D c

/-- The indices `a ≥ 3` of the branch of the point `c`, in increasing order. -/
noncomputable def branchIndex (D : ℕ → ℕ → ℝ) (c n : ℕ) : ℕ :=
  Nat.nth (fun a => 3 ≤ a ∧ InBranch D c a) n

/-- The asymptotic proportion of the points in the branch of the point `c`. -/
noncomputable def branchWeight (D : ℕ → ℕ → ℝ) (c : ℕ) : ℝ :=
  limsup (fun n : ℕ => (Nat.count (fun j => InBranch D c (j + 3)) n : ℝ) / n) atTop

/-- The index, in the whole matrix, of the point of rank `a ≥ 1` of the branch of the point `c`. -/
noncomputable def branchLabel (D : ℕ → ℕ → ℝ) (c a : ℕ) : ℕ :=
  if a ≤ 1 then c else branchIndex D c (a - 2)

/-- The rescaled distances in the branch of the point `c`: its point `0` is the branching point, its
point `1` is the point `c`, followed by the other points of the branch, in increasing order. -/
noncomputable def branchMatrix (D : ℕ → ℕ → ℝ) (c a b : ℕ) : ℝ :=
  (if a = 0 then if b = 0 then 0 else branchRadius D (branchLabel D c b)
    else if b = 0 then branchRadius D (branchLabel D c a)
    else D (branchLabel D c a) (branchLabel D c b)) / Real.sqrt (branchWeight D c)

end Splitting

/-! ### The points of the nested subtrees -/

namespace PointedTreeSample

variable (y : PointedTreeSample)

/-- The indices `j ≥ 1` of the sample points of `𝒯^i`, in increasing order. -/
noncomputable def hit (i n : ℕ) : ℕ :=
  Nat.nth (fun j => 1 ≤ j ∧ y.1.point j ∈ y.subtree i) n

/-- The points `P̃_i`, `Y`, and then the sample points of `𝒯^i`, in increasing order. -/
noncomputable def subtreePoint (i : ℕ) : ℕ → Coding.Space y.1.1
  | 0 => y.root i
  | 1 => y.extra
  | n + 2 => y.1.point (y.hit i n)

/-- The distances between these points, divided by `√μ(𝒯^i)`. -/
noncomputable def subtreeMatrix (i a b : ℕ) : ℝ :=
  dist (y.subtreePoint i a) (y.subtreePoint i b) / Real.sqrt (y.subtreeMass i)

/-- The sample with the point `Y` inserted after the point `X₀`. -/
def reindex : TreeSample :=
  (y.1.1, fun n => match n with
    | 0 => y.1.2 0
    | 1 => y.2
    | n + 2 => y.1.2 (n + 1))

end PointedTreeSample

end PreferentialAttachmentSeed
