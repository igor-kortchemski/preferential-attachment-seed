/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.BrownianLooptree
public import BGW.Looptrees.DiscreteDist
public import BGW.RandomGrowth.AttachmentMartingale
public import BGW.ContinuumTrees.GluingSeparation
public import BGW.ContinuumTrees.DiscreteGluing
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Looptrees: definitions for Sections 3 and 4

Plane trees, looptrees, Rémy's chain and the Brownian looptree are those of the library
`random-trees-lean`. This file adds the plane trees grown in the corners of a seed, the Pólya urn,
the limit space of a seed, the nested subtrees used for the Hausdorff dimension, and the Poisson
boundary of a layered Markov chain.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

namespace PreferentialAttachmentSeed

/-! ### Samples of the Brownian looptree -/

/-- A Brownian excursion and the coding times of the sample points `X₀, X₁, …`. -/
abbrev TreeSample : Type := C(unitInterval, ℝ) × (ℕ → unitInterval)

/-- The sample point `X_i` of the tree coded by the excursion. -/
noncomputable def TreeSample.point (z : TreeSample) (i : ℕ) : Coding.Space z.1 :=
  Coding.projection z.1 (z.2 i)

/-- Any two points of the coded tree are joined by a segment. -/
theorem TreeSample.segments (z : TreeSample) (a b : Coding.Space z.1) :
    ∃ γ, IsSegment a b γ :=
  (Coding.isRealTree z.1 a b).1

/-- The point `P_{i+1}` of the span of `X₀, …, X_i` closest to `X_{i+1}`. -/
noncomputable def TreeSample.attachment (z : TreeSample) (i : ℕ) : Coding.Space z.1 :=
  attachmentPoint (Coding.fourPoint z.1) z.segments z.point i

/-- The Brownian looptree of a sample: the tree with `X_i` and `P_i` identified for `i ≥ 1`. -/
abbrev BrownianLooptree (z : TreeSample) : Type :=
  Glu (Coding.fourPoint z.1) z.segments z.point ⊤

/-- The projection `π` from the tree to the Brownian looptree. -/
noncomputable def TreeSample.proj (z : TreeSample) : Coding.Space z.1 → BrownianLooptree z :=
  gluProj (Coding.fourPoint z.1) z.segments z.point ⊤

noncomputable instance (z : TreeSample) : MeasurableSpace (BrownianLooptree z) := borel _

instance (z : TreeSample) : BorelSpace (BrownianLooptree z) := ⟨rfl⟩

/-- The measure `ν`: the image of the mass measure `μ` of the tree by `π`. -/
noncomputable def TreeSample.looptreeMass (z : TreeSample) : Measure (BrownianLooptree z) :=
  (Coding.mass z.1 : Measure (Coding.Space z.1)).map z.proj

/-! ### Multigraphs up to isomorphism -/

/-- A finite multigraph on an initial segment of the natural numbers: the multiset of the pairs of
ends of its edges. Loops and multiple edges are allowed. -/
structure FinMultigraph where
  /-- The number of vertices. -/
  card : ℕ
  /-- The edges, each given by its two ends. -/
  edges : Multiset (Sym2 (Fin card))

/-- Isomorphism of multigraphs: a bijection of the vertices that preserves the multiset of edges. -/
instance FinMultigraph.isoSetoid : Setoid FinMultigraph where
  r A B := ∃ σ : Fin A.card ≃ Fin B.card, A.edges.map (Sym2.map σ) = B.edges
  iseqv :=
    ⟨fun A => ⟨Equiv.refl _, by simp⟩,
      fun {A B} ⟨σ, h⟩ => ⟨σ.symm, by
        rw [← h, Multiset.map_map, ← Sym2.map_comp]
        simp⟩,
      fun {A B C} ⟨σ, h⟩ ⟨τ, k⟩ => ⟨σ.trans τ, by
        rw [← k, ← h, Multiset.map_map, ← Sym2.map_comp]
        rfl⟩⟩

/-- Isomorphism classes of finite multigraphs. -/
def MultigraphClass : Type := Quotient FinMultigraph.isoSetoid

/-- The isomorphism class of the multigraph with vertices `V` and edges `E`, the edge `e` having
the ends `ends e`. -/
noncomputable def multigraphClass {V E : Type*} [Finite V] [Finite E] (ends : E → Sym2 V) :
    MultigraphClass :=
  letI := Fintype.ofFinite E
  Quotient.mk _ ⟨Nat.card V, (Finset.univ.val.map ends).map (Sym2.map (Finite.equivFin V))⟩

/-- The edge of the looptree of a planted plane tree `t` given by the corner `(u, j)`: it joins the
consecutive points `j` and `j + 1` of the cycle of `u`, which is made of `u` and its children. -/
def loopEdgeEnds (t : PlaneTree) (c : PlaneCorner t) : Sym2 (LoopPrimePoint t) :=
  s(⟨⟨cycleVertex c.1.1 c.2, isVertex_cycleVertex c.1 c.2⟩⟩,
    ⟨⟨cycleVertex c.1.1 ((c.2 + 1) % (childCount t c.1.1 + 1)),
      isVertex_cycleVertex c.1 ⟨_, Nat.mod_lt _ (Nat.succ_pos _)⟩⟩⟩)

/-- The looptrees of a sequence of planted plane trees, as multigraphs up to isomorphism. -/
noncomputable def loopMultigraphSequence (ω : ℕ → PlaneTree) (n : ℕ) : MultigraphClass :=
  multigraphClass (loopEdgeEnds (ω n))

/-- The gluings of a sequence of labelled trees, as multigraphs up to isomorphism: the edges are
those of the tree. -/
noncomputable def gluMultigraphSequence (ω : (n : ℕ) → StableTrees.Marchal.State (n + 1)) (n : ℕ) :
    MultigraphClass :=
  multigraphClass (remyGluEnds (ω n).out)

/-! ### Plane trees grown in the corners of a seed -/

/-- Glue the planted tree `P u j` in the corner `j` of the vertex with address `u`, for every `u`
and `j`: the children of the root of `P u j` are inserted, in order, just before the child `j` of
`u`, or after the last child. -/
def glueCornersAux : PlaneTree → (List ℕ → ℕ → PlaneTree) → PlaneTree
  | WType.mk n f, P => .node
      ((List.finRange n).flatMap (fun i : Fin n =>
        (P [] i).children ++ [glueCornersAux (f i) fun u j => P ((i : ℕ) :: u) j]) ++
        (P [] n).children)

open scoped Classical in
/-- The plane tree obtained from `S` by gluing the planted tree `P c` in each corner `c`. -/
noncomputable def glueCorners (S : PlaneTree) (P : LpamCorner S → PlaneTree) : PlaneTree :=
  glueCornersAux S fun u j =>
    if h : ∃ c : LpamCorner S, c.1.1.1 = u ∧ (c.1.2 : ℕ) = j then P h.choose else PlaneTree.leaf

/-- The edge of `S` just before the corner `c`, named by its endpoint farther from the root. -/
def leftEdge (S : PlaneTree) (c : LpamCorner S) : List ℕ :=
  if (c.1.2 : ℕ) = 0 then
    if c.1.1.1 = [] then [childCount S [] - 1] else c.1.1.1
  else c.1.1.1 ++ [(c.1.2 : ℕ) - 1]

/-- The edge of `S` just after the corner `c`, named by its endpoint farther from the root. -/
def rightEdge (S : PlaneTree) (c : LpamCorner S) : List ℕ :=
  if (c.1.2 : ℕ) = childCount S c.1.1.1 then c.1.1.1 else c.1.1.1 ++ [(c.1.2 : ℕ)]

/-! ### Pólya's urn -/

section Urn

variable {C : Type} [Fintype C]

open scoped Classical in
/-- One draw: a ball is drawn uniformly at random and put back with two more of its colour. -/
noncomputable def urnStep (a : C → ℕ) : PMF (C → ℕ) :=
  if h : (∑' c, (a c : ℝ≥0∞)) ≠ 0 then
    (PMF.normalize (fun c => (a c : ℝ≥0∞)) h (by
      rw [tsum_fintype]
      exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.natCast_ne_top _)).map
        fun c => Function.update a c (a c + 2)
  else PMF.pure a

/-- The law `Pól(n, N)` of the state of the urn after `n` draws, started with one ball of each of
the `N` colours in `C`. -/
noncomputable def urnLaw (C : Type) [Fintype C] (n : ℕ) : PMF (C → ℕ) :=
  (fun p => p.bind urnStep)^[n] (PMF.pure fun _ => 1)

/-- The transition kernel of the urn, reading the last state of the history. -/
noncomputable def urnKernel (C : Type) [Fintype C] (n : ℕ) :
    Kernel (Π _i : Finset.Iic n, C → ℕ) (C → ℕ) :=
  Kernel.ofFunOfCountable fun h => (urnStep (h ⟨n, by simp⟩)).toMeasure

instance (n : ℕ) : IsMarkovKernel (urnKernel C n) where
  isProbabilityMeasure h := by
    change IsProbabilityMeasure (urnStep (h ⟨n, by simp⟩)).toMeasure
    infer_instance

/-- The law of the sequence of states of the urn, started with one ball of each colour. -/
noncomputable def urnProcessLaw (C : Type) [Fintype C] : Measure (ℕ → C → ℕ) :=
  Kernel.trajMeasure (X := fun _ => C → ℕ) (Measure.dirac fun _ => 1) (urnKernel C)

end Urn

/-! ### The limit space of a seed -/

section Chains

variable {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)]

open scoped Classical in
/-- The distance on a disjoint union of spaces, the `i`-th one multiplied by `w i`; points of
different spaces are at infinite distance. -/
noncomputable def unionEDist (w : I → ℝ) (a b : Σ i, X i) : ℝ≥0∞ :=
  if h : a.1 = b.1 then ENNReal.ofReal (w b.1 * dist (h ▸ a.2) b.2) else ⊤

/-- The pseudo-distance `Δ` for the relation `r`: the infimum of `∑ d(p_i, q_i)` over the chains
with `p_0 = a`, `q_k = b` and `q_i` related to `p_{i+1}`. -/
noncomputable def chainEDist (w : I → ℝ) (r : (Σ i, X i) → (Σ i, X i) → Prop)
    (a b : Σ i, X i) : ℝ≥0∞ :=
  ⨅ (k : ℕ) (p : ℕ → Σ i, X i) (q : ℕ → Σ i, X i)
    (_ : p 0 = a ∧ q k = b ∧ ∀ i < k, r (q i) (p (i + 1))),
      ∑ i ∈ Finset.range (k + 1), unionEDist w (p i) (q i)

/-- `Y` is the gluing of the disjoint union along `r`: a quotient whose distance is `Δ`. -/
def IsChainGluing (w : I → ℝ) (r : (Σ i, X i) → (Σ i, X i) → Prop)
    (Y : Type*) [MetricSpace Y] : Prop :=
  ∃ f : (Σ i, X i) → Y, Function.Surjective f ∧ ∀ a b, edist (f a) (f b) = chainEDist w r a b

end Chains

/-- For every corner of the seed, a Gamma variable of parameter `1/2` and a tree sample. -/
abbrev SeedSample (S : PlaneTree) : Type := LpamCorner S → ℝ × TreeSample

/-- The law of independent Gamma variables and tree samples, one for each corner. -/
noncomputable def seedSampleLaw (S : PlaneTree) : Measure (SeedSample S) :=
  Measure.pi fun _ => (gammaMeasure (1 / 2) 1).prod brownianSampleLaw

/-- The weights `α_c`: Gamma variables divided by their sum, so that they have the Dirichlet law
with all parameters `1/2`. -/
noncomputable def SeedSample.weight {S : PlaneTree} (z : SeedSample S) (c : LpamCorner S) : ℝ :=
  (z c).1 / ∑ c', (z c').1

/-- The point `a` of the tree of the corner `c` is the end on the edge `e` of that corner. -/
def SeedSample.IsEnd {S : PlaneTree} (z : SeedSample S) (e : List ℕ)
    (a : Σ c, Coding.Space (z c).2.1) : Prop :=
  (a.2 = (z a.1).2.point 0 ∧ leftEdge S a.1 = e) ∨
    (a.2 = (z a.1).2.point 1 ∧ rightEdge S a.1 = e)

/-- The identifications that define `𝓛^(S)`: in each tree, `X_i ~ P_i` for `i ≥ 2`; between the
trees, the ends of corners on a common edge of `S`. -/
def SeedSample.Rel {S : PlaneTree} (z : SeedSample S) (a b : Σ c, Coding.Space (z c).2.1) : Prop :=
  (∃ (c : LpamCorner S) (i : ℕ), 1 ≤ i ∧
    ((a = ⟨c, (z c).2.point (i + 1)⟩ ∧ b = ⟨c, (z c).2.attachment i⟩) ∨
      (a = ⟨c, (z c).2.attachment i⟩ ∧ b = ⟨c, (z c).2.point (i + 1)⟩))) ∨
  ∃ e, z.IsEnd e a ∧ z.IsEnd e b

/-- `n^{-1/2} Loop(T)` for a plane tree `T` with `n` vertices, as a point of the
Gromov–Hausdorff space. -/
noncomputable def scaledLoopGH (t : PlaneTree) : GHSpace :=
  graphIsoClassGH ⟨1 / Real.sqrt t.size, one_div_pos.2 (Real.sqrt_pos.2
    (Nat.cast_pos.2 t.size_pos))⟩ (graphIsoClass (loopGraph t))

/-! ### Nested subtrees around a uniform point -/

/-- A tree sample and the coding time of one more uniform point `Y`. -/
abbrev PointedTreeSample : Type := TreeSample × unitInterval

/-- The law of a tree sample and of an independent uniform coding time. -/
noncomputable def pointedSampleLaw : Measure PointedTreeSample :=
  brownianSampleLaw.prod volume

namespace PointedTreeSample

variable (y : PointedTreeSample)

/-- The point `Y`. -/
noncomputable def extra : Coding.Space y.1.1 := Coding.projection y.1.1 y.2

/-- The first index `i ≥ 1` with `X_i` in `T`. -/
noncomputable def firstIndex (T : Set (Coding.Space y.1.1)) : ℕ :=
  sInf {i | 1 ≤ i ∧ y.1.point i ∈ T}

/-- The branching point of `p`, `q` and `Y`: the point of `[p, q]` closest to `Y`. -/
noncomputable def branching (p q : Coding.Space y.1.1) : Coding.Space y.1.1 :=
  spanProjection (Coding.fourPoint y.1.1) y.1.segments ![p, q] y.extra

/-- The root `P̃_{j+1}` and the subtree `𝒯^{j+1}`, starting with `X₀` and the whole tree. -/
noncomputable def nested : ℕ → Coding.Space y.1.1 × Set (Coding.Space y.1.1)
  | 0 => (y.1.point 0, Set.univ)
  | j + 1 =>
    let p := (nested j).1
    let T := (nested j).2
    let b := y.branching p (y.1.point (y.firstIndex T))
    (b, insert b (connectedComponentIn (T \ {b}) y.extra))

/-- The root `P̃_i` of `𝒯^i`, for `i ≥ 1`. -/
noncomputable def root (i : ℕ) : Coding.Space y.1.1 := (y.nested (i - 1)).1

/-- The subtree `𝒯^i`, for `i ≥ 1`. -/
noncomputable def subtree (i : ℕ) : Set (Coding.Space y.1.1) := (y.nested (i - 1)).2

/-- The index `k_i`. -/
noncomputable def index (i : ℕ) : ℕ := y.firstIndex (y.subtree i)

/-- The mass `μ(𝒯^i)`. -/
noncomputable def subtreeMass (i : ℕ) : ℝ :=
  (Coding.mass y.1.1 : Measure (Coding.Space y.1.1)).real (y.subtree i)

/-- The length `𝒳_i = min(d(P̃_i, P̃_{i+1}), d(X_{k_i}, P̃_{i+1}))`. -/
noncomputable def crossing (i : ℕ) : ℝ :=
  min (dist (y.root i) (y.root (i + 1))) (dist (y.1.point (y.index i)) (y.root (i + 1)))

/-- The tree `μ(𝒯^i)^{-1/2} 𝒯^i`, with its normalized mass measure and the points `P̃_i` and `Y`,
is the tree coded by `e` with its mass measure and the points coded by `s` and `t`. -/
def IsCodedSubtree (i : ℕ) (e : C(unitInterval, ℝ)) (s t : unitInterval) : Prop :=
  ∃ f : Coding.Space e → Coding.Space y.1.1,
    (∀ a b, dist (f a) (f b) = Real.sqrt (y.subtreeMass i) * dist a b) ∧
    Set.range f = y.subtree i ∧
    f (Coding.projection e s) = y.root i ∧ f (Coding.projection e t) = y.extra ∧
    (Coding.mass e : Measure (Coding.Space e)).map f =
      ProbabilityTheory.cond (Coding.mass y.1.1 : Measure (Coding.Space y.1.1)) (y.subtree i)

end PointedTreeSample

/-! ### The Poisson boundary of a layered Markov chain -/

/-- A Markov chain on a countable set cut into layers, whose steps go from each layer to the
next. -/
structure LayeredChain (V : Type*) where
  /-- The layer of a state. -/
  layer : V → ℕ
  /-- The law of one step. -/
  step : V → PMF V
  /-- A step goes to the next layer. -/
  layer_step : ∀ x, ∀ y ∈ (step x).support, layer y = layer x + 1

namespace LayeredChain

variable {V : Type*} (Q : LayeredChain V)

/-- The law of `X_n^{(x)}`: the state in the layer `n` of the chain started from `x`. -/
noncomputable def lawAt (x : V) (n : ℕ) : PMF V :=
  (fun p => p.bind Q.step)^[n - Q.layer x] (PMF.pure x)

/-- The probability that the chain started from `x` satisfies `X_k ∈ A_k` for its first `n + 1`
states. -/
noncomputable def pathMass : V → ℕ → (ℕ → Set V) → ℝ≥0∞
  | x, 0, A => (A 0).indicator 1 x
  | x, n + 1, A =>
    (A 0).indicator 1 x * ∑' y, Q.step x y * pathMass y n fun k => A (k + 1)

/-- A harmonic function: the mean of `h` after one step from `x` is `h(x)`. -/
def IsHarmonic (h : V → ℝ) : Prop :=
  ∀ x, h x = ∑' y, (Q.step x y).toReal * h y

/-- A Poisson boundary: probability measures `ν_x`, harmonic in `x`, that represent every bounded
harmonic function by a measurable function with the same bound. -/
structure IsPoissonBoundary {E : Type*} [MeasurableSpace E] (ν : V → Measure E) : Prop where
  prob : ∀ x, IsProbabilityMeasure (ν x)
  harmonic : ∀ A, MeasurableSet A → ∀ x, ν x A = ∑' y, Q.step x y * ν y A
  representation : ∀ (h : V → ℝ) (M : ℝ), Q.IsHarmonic h → (∀ x, |h x| ≤ M) →
    ∃ H : E → ℝ, Measurable H ∧ (∀ ξ, |H ξ| ≤ M) ∧ ∀ x, h x = ∫ ξ, H ξ ∂(ν x)

end LayeredChain

/-- The total variation distance between two measures: `sup_A |μ(A) - ν(A)|`, over the measurable
sets. -/
noncomputable def measureTvDist {E : Type*} [MeasurableSpace E] (μ ν : Measure E) : ℝ :=
  ⨆ A : {A : Set E // MeasurableSet A}, |μ.real A - ν.real A|

/-- The tail `σ`-field of sequences. -/
@[instance_reducible] def tailField (V : Type*) [MeasurableSpace V] : MeasurableSpace (ℕ → V) :=
  ⨅ n, ⨆ k ≥ n, MeasurableSpace.comap (fun ω : ℕ → V => ω k) inferInstance

theorem tailField_le (V : Type*) [MeasurableSpace V] :
    tailField V ≤ (inferInstance : MeasurableSpace (ℕ → V)) :=
  (iInf_le _ 0).trans (iSup₂_le fun k _ => (measurable_pi_apply k).comap_le)

end PreferentialAttachmentSeed
