/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Influence of the seed graph in preferential attachment trees

Theorem 1 of N. Curien, T. Duquesne, I. Kortchemski and I. Manolescu, *Scaling limits and influence
of the seed graph in preferential attachment trees*, J. Éc. polytech. Math. 2 (2015), 1–34,
arXiv:1406.1758: the asymptotic total variation distance `d` between the laws of the linear
preferential attachment trees started from two seeds is a metric on trees with at least three
vertices, considered up to isomorphism.

A finite graph is a graph on `Fin size`. One step joins a new vertex to a vertex chosen with
probability proportional to its degree. Trees are considered up to graph isomorphism by passing to
`GraphClass`. For a seed `S`, the tree `T_n^{(S)}` with `n` vertices is obtained from `S` by
repeating this step, and `d(S₁, S₂)` is the limit as `n → ∞` of the total variation distance between
the laws of `T_n^{(S₁)}` and `T_n^{(S₂)}`, taken up to isomorphism. The formal statement also asserts
that this limit exists, for trees with at least two vertices; the paper refers to Bubeck, Mossel and
Rácz for the fact that `d` is a pseudo-metric.
This file depends on Mathlib only.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace PreferentialAttachmentSeed

/-- A finite simple graph, with vertex set `Fin size`. -/
structure FiniteGraph where
  /-- The number of vertices. -/
  size : ℕ
  /-- The graph on the vertices `0, …, size - 1`. -/
  graph : SimpleGraph (Fin size)

namespace FiniteGraph

/-- The graph is a tree: connected and without cycles. -/
def IsTree (S : FiniteGraph) : Prop := S.graph.IsTree

/-- Two finite graphs are isomorphic. -/
def Iso (S T : FiniteGraph) : Prop := Nonempty (S.graph ≃g T.graph)

/-- Isomorphism is an equivalence relation. -/
instance isoSetoid : Setoid FiniteGraph where
  r := Iso
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

open scoped Classical in
/-- The degree of a vertex. -/
noncomputable def degree (S : FiniteGraph) (u : Fin S.size) : ℕ := S.graph.degree u

/-- The graph obtained by joining a new vertex, the last one, to the vertex `u` by an edge. -/
def attach (S : FiniteGraph) (u : Fin S.size) : FiniteGraph where
  size := S.size + 1
  graph := S.graph.map Fin.castSuccEmb ⊔ SimpleGraph.edge u.castSucc (Fin.last S.size)

open scoped Classical in
/-- One step of linear preferential attachment: a new vertex is joined to a vertex chosen with
probability proportional to its degree. A graph without edges, which is never reached from a tree
with at least two vertices, is left unchanged. -/
noncomputable def step (S : FiniteGraph) : PMF FiniteGraph :=
  if h : ∑' u, (S.degree u : ℝ≥0∞) ≠ 0 then
    (PMF.normalize (fun u => (S.degree u : ℝ≥0∞)) h
      (by rw [tsum_fintype]; exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.natCast_ne_top _)).map
        S.attach
  else PMF.pure S

/-- The law of the preferential attachment tree `T_n^{(S)}` with `n` vertices started from the seed
`S`, that is, after `n - S.size` steps. It is meaningful for `n ≥ S.size`. -/
noncomputable def lpamLaw (S : FiniteGraph) (n : ℕ) : PMF FiniteGraph :=
  (fun p => p.bind step)^[n - S.size] (PMF.pure S)

end FiniteGraph

/-- Finite graphs up to isomorphism. -/
abbrev GraphClass : Type := Quotient FiniteGraph.isoSetoid

/-- The law of `T_n^{(S)}` as a tree considered up to graph isomorphism. -/
noncomputable def lpamClassLaw (S : FiniteGraph) (n : ℕ) : PMF GraphClass :=
  (S.lpamLaw n).map (Quotient.mk _)

/-- The total variation distance between two discrete laws: the supremum over all events of the
difference of their probabilities. -/
noncomputable def tvDist {α : Type*} (p q : PMF α) : ℝ :=
  ⨆ A : Set α, |(p.toOuterMeasure A).toReal - (q.toOuterMeasure A).toReal|

/-- The asymptotic total variation distance `d(S₁, S₂)` between two seeds: the limit as `n → ∞` of
the total variation distance between `T_n^{(S₁)}` and `T_n^{(S₂)}`, considered up to isomorphism.
Theorem 1 asserts that the limit exists for trees with at least two vertices; `limUnder` is a junk
value when there is no limit. -/
noncomputable def seedDist (S₁ S₂ : FiniteGraph) : ℝ :=
  limUnder atTop fun n => tvDist (lpamClassLaw S₁ n) (lpamClassLaw S₂ n)

/-- **Theorem 1.** The function `d` is a metric on trees with at least three vertices, considered up
to isomorphism. The limit defining `d` exists for all trees with at least two vertices. -/
theorem theorem1 :
    (∀ S₁ S₂ : FiniteGraph, S₁.IsTree → S₂.IsTree → 2 ≤ S₁.size → 2 ≤ S₂.size →
      Tendsto (fun n => tvDist (lpamClassLaw S₁ n) (lpamClassLaw S₂ n)) atTop
        (𝓝 (seedDist S₁ S₂))) ∧
    (∀ S₁ S₂ : FiniteGraph, S₁.IsTree → S₂.IsTree → 3 ≤ S₁.size → 3 ≤ S₂.size →
      (seedDist S₁ S₂ = 0 ↔ S₁.Iso S₂)) ∧
    (∀ S₁ S₂ : FiniteGraph, S₁.IsTree → S₂.IsTree → 3 ≤ S₁.size → 3 ≤ S₂.size →
      0 ≤ seedDist S₁ S₂ ∧ seedDist S₁ S₂ = seedDist S₂ S₁) ∧
    (∀ S₁ S₂ S₃ : FiniteGraph, S₁.IsTree → S₂.IsTree → S₃.IsTree →
      3 ≤ S₁.size → 3 ≤ S₂.size → 3 ≤ S₃.size →
        seedDist S₁ S₃ ≤ seedDist S₁ S₂ + seedDist S₂ S₃) := by
  sorry

end PreferentialAttachmentSeed
