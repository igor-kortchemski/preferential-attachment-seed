/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Model
public import PreferentialAttachmentSeed.LooptreeDefs
public import PreferentialAttachmentSeed.Proofs.Looptree

/-!
# Scaling limits of looptrees: statements of Sections 3 and 4

Theorem 2, Corollary 3, Propositions 4, 10, 12, 14, 16, 17, 18 and Lemmas 11, 13, 15.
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

/-- The Borel `σ`-field of the Gromov–Hausdorff space. -/
noncomputable local instance : MeasurableSpace GHSpace := borel GHSpace

/-- **Theorem 2.** Almost surely, `n^{-1/2} Loop(T_n^⊸)` converges in the Gromov–Hausdorff topology,
to a random compact metric space with the law of `2√2 𝓛`, where `𝓛` is the Brownian looptree. -/
theorem theorem2 :
    ∃ Z : (ℕ → PlaneTree) → GHSpace, Measurable Z ∧
      planeProcessLaw.map Z = scaledBrownianLooptreeLaw brownianCRTScale ∧
      ∀ᵐ ω ∂planeProcessLaw, Tendsto (plantedLoopGHSequence ω) atTop (𝓝 (Z ω)) := by
  exact theorem2_proof

/-- **Corollary 3.** For every plane tree `S` with at least two vertices, `n^{-1/2} Loop(T_n^{(S)})`
converges almost surely in the Gromov–Hausdorff topology. The limit has the law of `2√2 𝓛^(S)`: one
modified Brownian looptree for each corner `c` of `S`, with distances multiplied by `√α_c`, where
`α` has the Dirichlet law with parameters `1/2`, glued along the edges of `S`. -/
theorem corollary3 (S : PlaneTree) (hS : 2 ≤ S.size) :
    ∃ (Z : (ℕ → PlaneTree) → GHSpace) (L : SeedSample S → GHSpace),
      Measurable Z ∧ Measurable L ∧
      (∀ᵐ z ∂(seedSampleLaw S), IsChainGluing
        (fun c => 2 * Real.sqrt 2 * Real.sqrt (z.weight c)) z.Rel (L z).Rep) ∧
      (seededLpamLaw S).map Z = (seedSampleLaw S).map L ∧
      ∀ᵐ ω ∂(seededLpamLaw S), Tendsto (fun k => scaledLoopGH (ω k)) atTop (𝓝 (Z ω)) := by
  exact corollary3_proof S hS

/-- **Proposition 4.** Almost surely, the Hausdorff dimension of the Brownian looptree is `2`. -/
theorem proposition4 :
    ∀ᵐ (z : TreeSample) ∂brownianSampleLaw, dimH (univ : Set (BrownianLooptree z)) = 2 := by
  exact proposition4_proof

/-- Every set of isomorphism classes of multigraphs is measurable. -/
local instance : MeasurableSpace MultigraphClass := ⊤

/-- **Proposition 10.** The sequences `(Loop(T_n^⊸))_{n ≥ 1}` and `(Glu(B_n))_{n ≥ 1}` have the same
law, as sequences of graphs up to isomorphism: first with loops and multiple edges, then for the
simple graphs obtained by forgetting them, which have the same graph distance. -/
theorem proposition10 :
    planeProcessLaw.map loopMultigraphSequence = remyProcessLaw.map gluMultigraphSequence ∧
      planeProcessLaw.map plantedLoopSequence = remyProcessLaw.map remyGluSequence := by
  exact proposition10_proof

/-- **Lemma 11.** Let `X` be a compact binary real tree with distinct leaves `x_i`, `i < N`, where
`1 ≤ N ≤ ∞`. Then `Δ(a, b) = 0` if and only if `a ∼ b`. -/
theorem lemma11 {X : Type*} [MetricSpace X] [CompactSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (hbinary : IsBinary X) (N : ℕ∞) (hN : 1 ≤ N)
    (x : ℕ → X) (hx : InjOn x {i | (i : ℕ∞) < N}) (hleaf : ∀ i : ℕ, (i : ℕ∞) < N → degree (x i) = 1)
    (a b : X) :
    dist (gluProj h4 hseg x N a) (gluProj h4 hseg x N b) = 0 ↔
      Relation.EqvGen (IdentificationQuotient.IsPrescribedPair (gluLeft x N)
        (gluRight h4 hseg x N)) a b := by
  exact lemma11_proof h4 hseg hbinary N hN x hx hleaf a b

/-- **Proposition 12.** For `0 ≤ k < N`, the gluings of a tree along `x_0, …, x_k` and along all the
labels are at Gromov–Hausdorff distance at most twice the infimum of the `ε` for which
`x_0, …, x_k` is an `ε`-net. The first part is for real trees, the second for discrete trees. -/
theorem proposition12 :
    (∀ (X : Type) [MetricSpace X] [CompactSpace X] (h4 : FourPoint X)
      (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (N : ℕ∞) (k : ℕ), (k : ℕ∞) < N →
        ghDist (Glu h4 hseg x (k + 1)) (Glu h4 hseg x N) ≤
          2 * netRadius (fun j : Fin (k + 1) => x j)) ∧
    ∀ (V : Type) [Finite V] (G : SimpleGraph V) (hG : G.IsTree) (x : ℕ → V) (N : ℕ∞) (k : ℕ),
      (k : ℕ∞) < N →
        letI := hG.connected.metricSpace
        ghDist (DiscreteGlu hG x (k + 1)) (DiscreteGlu hG x N) ≤
          2 * netRadius (fun j : Fin (k + 1) => x j) := by
  exact proposition12_proof

/-- **Lemma 13.** If labelled compact real trees `(T^(n); x_0^(n), …, x_k^(n))` converge almost surely
to `(T; x_0, …, x_k)` for the pointed Gromov–Hausdorff topology, then their gluings converge almost
surely to the gluing of `(T; x_0, …, x_k)`. -/
theorem lemma13 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (k : ℕ)
    {X : Ω → ℕ → Type} {Y : Ω → Type} [∀ ω n, MetricSpace (X ω n)] [∀ ω n, CompactSpace (X ω n)]
    [∀ ω, MetricSpace (Y ω)] [∀ ω, CompactSpace (Y ω)]
    (h4X : ∀ ω n, FourPoint (X ω n)) (hsegX : ∀ ω n (a b : X ω n), ∃ γ, IsSegment a b γ)
    (h4Y : ∀ ω, FourPoint (Y ω)) (hsegY : ∀ ω (a b : Y ω), ∃ γ, IsSegment a b γ)
    (x : ∀ ω n, ℕ → X ω n) (y : ∀ ω, ℕ → Y ω)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => markedGHDist k (x ω n) (y ω)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ghDist (Glu (h4X ω n) (hsegX ω n) (x ω n) (k + 1))
      (Glu (h4Y ω) (hsegY ω) (y ω) (k + 1))) atTop (𝓝 0) := by
  exact lemma13_proof P k h4X hsegX h4Y hsegY x y h

/-- **Proposition 14.** Let `S` be a plane tree with at least two vertices and let `α` be a Pólya
urn with one colour for each corner of `S`, independent of independent copies of `(T_m^⊸)_{m ≥ 1}`,
one for each corner. Gluing the planted tree `T_{(α_c + 1)/2}^⊸` of the corner `c` in `c`, for every
`c`, gives the law of `T_n^{(S)}`. The first part is for the whole process, the second for each fixed
`n ≥ |S|`. Coordinate `m` of a copy is `T_{m+1}^⊸`. -/
theorem proposition14 (S : PlaneTree) (hS : 2 ≤ S.size) :
    ((urnProcessLaw (LpamCorner S)).prod (Measure.pi fun _ : LpamCorner S => planeProcessLaw)).map
        (fun w k => glueCorners S fun c => w.2 c ((w.1 k c + 1) / 2 - 1)) = seededLpamLaw S ∧
    ∀ n, S.size ≤ n →
      ((urnLaw (LpamCorner S) (n - S.size)).toMeasure.prod
        (Measure.pi fun _ : LpamCorner S => planeProcessLaw)).map
          (fun w => glueCorners S fun c => w.2 c ((w.1 c + 1) / 2 - 1)) =
        (seededLpamLaw S).map fun ω => ω (n - S.size) := by
  exact proposition14_proof S hS

/-- **Lemma 15.** For every `ε > 0`, almost surely, `ν(B_r(x)) / r^{2-ε} → 0` as `r → 0`, for
`ν`-almost every point `x` of the Brownian looptree. -/
theorem lemma15 (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ (z : TreeSample) ∂brownianSampleLaw, ∀ᵐ x ∂z.looptreeMass,
      Tendsto (fun r : ℝ => z.looptreeMass.real (Metric.ball x r) / r ^ (2 - ε)) (𝓝[>] 0) (𝓝 0) := by
  exact lemma15_proof ε hε

/-- **Proposition 16.** (i) `(-log μ(𝒯^i))_{i ≥ 1}` is a random walk started from `0`, whose steps
are exponential variables with parameter `1/2`. (ii) For every `i ≥ 1`, the tree
`μ(𝒯^i)^{-1/2} 𝒯^i` with its normalized mass measure has the law of the Brownian tree, and `Y` and
`P̃_i` are two independent uniform points of it, all independent of `μ(𝒯^i)`: for a coupling `ρ`
with an excursion and two independent uniform times, independent of `μ(𝒯^i)`, it is the coded tree
with the two coded points. -/
theorem proposition16 :
    ((∀ᵐ y ∂pointedSampleLaw, -Real.log (y.subtreeMass 1) = 0) ∧
      pointedSampleLaw.map (fun y (i : ℕ) =>
        -Real.log (y.subtreeMass (i + 2)) - -Real.log (y.subtreeMass (i + 1))) =
        Measure.infinitePi fun _ : ℕ => expMeasure (1 / 2)) ∧
    ∀ i, 1 ≤ i →
      ∃ ρ : Measure (PointedTreeSample × (C(unitInterval, ℝ) × unitInterval × unitInterval)),
        ρ.map Prod.fst = pointedSampleLaw ∧
        ρ.map (fun w => (w.1.subtreeMass i, w.2)) =
          (pointedSampleLaw.map fun y => y.subtreeMass i).prod
            ((ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
              ((volume : Measure unitInterval).prod volume)) ∧
        ∀ᵐ w ∂ρ, w.1.IsCodedSubtree i w.2.1 w.2.2.1 w.2.2.2 := by
  exact proposition16_proof

/-- **Proposition 17.** Almost surely, for every `i ≥ 2` and every point `x` of the tree outside
`𝒯^i`, `Δ(π(x), π(Y)) ≥ 𝒳_i`. -/
theorem proposition17 :
    ∀ᵐ y ∂pointedSampleLaw, ∀ i, 2 ≤ i → ∀ x ∉ y.subtree i,
      y.crossing i ≤ dist (y.1.proj x) (y.1.proj y.extra) := by
  exact proposition17_proof

/-- **Proposition 18.** For a layered Markov chain on a countable set, the limit
`d(x, y) = lim d_TV(X_n^{(x)}, X_n^{(y)})` exists and equals `d_TV(ν_x, ν_y)` for every Poisson
boundary `(E, ν)`. Moreover the space of trajectories with its tail `σ`-field is one, `ν_x` being
the law of the chain started from `x`. -/
theorem proposition18 {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (Q : LayeredChain V) :
    (∀ (E : Type*) [MeasurableSpace E] (ν : V → Measure E), Q.IsPoissonBoundary ν → ∀ x y,
      Tendsto (fun n => tvDist (Q.lawAt x n) (Q.lawAt y n)) atTop (𝓝 (measureTvDist (ν x) (ν y)))) ∧
    ∃ P : V → Measure (ℕ → V),
      (∀ x (n : ℕ) (A : ℕ → Set V),
        P x {ω | ∀ k ≤ n, ω (Q.layer x + k) ∈ A k} = Q.pathMass x n A) ∧
      @LayeredChain.IsPoissonBoundary V Q (ℕ → V) (tailField V)
        fun x => (P x).trim (tailField_le V) := by
  exact proposition18_proof Q

end PreferentialAttachmentSeed
