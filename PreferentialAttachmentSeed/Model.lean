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
# Linear preferential attachment trees

The linear preferential attachment model (LPAM) started from a finite seed tree, the isomorphism
classes of its trees, and the asymptotic total variation distance between two seeds. This file
depends on Mathlib only.

A finite graph is a graph on `Fin size`. One step joins a new vertex to a vertex chosen with
probability proportional to its degree. Trees are considered up to graph isomorphism by passing to
`GraphClass`.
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

end PreferentialAttachmentSeed
