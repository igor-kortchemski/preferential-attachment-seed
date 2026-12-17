/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Seed.Chains
public import BGW.ContinuumTrees.Gluing

/-!
# Gromov--Hausdorff estimates for finite gluings

Correspondences between the summands give correspondences between the glued spaces.  A finite
collection of compact spaces has a compact gluing, and the chain distance on a graph quotient is
the graph distance.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

namespace PreferentialAttachmentSeed

/-- A total relation with distortion at most `η` gives a Gromov--Hausdorff bound. -/
theorem ghDist_le_of_correspondence {Y Y' : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [MetricSpace Y'] [CompactSpace Y'] [Nonempty Y'] (R : Y → Y' → Prop) (h : ∀ y, ∃ y', R y y')
    (h' : ∀ y', ∃ y, R y y') {η : ℝ}
    (hR : ∀ y z y' z', R y y' → R z z' → |dist y z - dist y' z'| ≤ η) : ghDist Y Y' ≤ 2 * η := by
  classical
  let Φ : ↥(Set.univ : Set Y) → Y' := fun y => (h y).choose
  have hη : 0 ≤ η := by
    let y : Y := Classical.choice inferInstance
    rcases h y with ⟨y', hy'⟩
    exact (abs_nonneg _).trans (hR y y y' y' hy' hy')
  have hΦ (y : (Set.univ : Set Y)) : R y (Φ y) := (h y).choose_spec
  have H := ghDist_le_of_approx_subsets (ε₁ := 0) (ε₂ := 2 * η) (ε₃ := η) Φ
    (fun y => ⟨y, Set.mem_univ y, by simp⟩)
    (fun y' => by
      rcases h' y' with ⟨y, hy⟩
      refine ⟨⟨y, Set.mem_univ y⟩, ?_⟩
      have hd := hR y y y' (Φ ⟨y, Set.mem_univ y⟩) hy (hΦ ⟨y, Set.mem_univ y⟩)
      simpa using hd)
    (fun y z => by
      exact (hR y z (Φ y) (Φ z) (hΦ y) (hΦ z)).trans (by linarith))
  convert H using 1; ring

/-- Two gluings are close when the chain distances of corresponding points are. -/
theorem ghDist_le_of_chainGluing {I : Type*} {X X' : I → Type*} [∀ i, PseudoMetricSpace (X i)]
    [∀ i, PseudoMetricSpace (X' i)] {w w' : I → ℝ} {r : (Σ i, X i) → (Σ i, X i) → Prop}
    {r' : (Σ i, X' i) → (Σ i, X' i) → Prop} {Y Y' : Type*} [MetricSpace Y] [CompactSpace Y]
    [Nonempty Y] [MetricSpace Y'] [CompactSpace Y'] [Nonempty Y'] (hY : IsChainGluing w r Y)
    (hY' : IsChainGluing w' r' Y') (R : ∀ i, X i → X' i → Prop) (hR : ∀ i x, ∃ x', R i x x')
    (hR' : ∀ i x', ∃ x, R i x x') {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ a b a' b', UnionRel R a a' → UnionRel R b b' →
      chainEDist w' r' a' b' ≤ chainEDist w r a b + ENNReal.ofReal η ∧
        chainEDist w r a b ≤ chainEDist w' r' a' b' + ENNReal.ofReal η) :
    ghDist Y Y' ≤ 2 * η := by
  classical
  rcases hY with ⟨f, hf, hfdist⟩
  rcases hY' with ⟨f', hf', hf'dist⟩
  let S : Y → Y' → Prop := fun y y' => ∃ a a', f a = y ∧ f' a' = y' ∧ UnionRel R a a'
  have hS : ∀ y, ∃ y', S y y' := by
    intro y
    rcases hf y with ⟨a, rfl⟩
    rcases a with ⟨i, x⟩
    rcases hR i x with ⟨x', hx'⟩
    exact ⟨f' ⟨i, x'⟩, ⟨⟨i, x⟩, ⟨i, x'⟩, rfl, rfl, i, x, x', rfl, rfl, hx'⟩⟩
  have hS' : ∀ y', ∃ y, S y y' := by
    intro y'
    rcases hf' y' with ⟨a', rfl⟩
    rcases a' with ⟨i, x'⟩
    rcases hR' i x' with ⟨x, hx⟩
    exact ⟨f ⟨i, x⟩, ⟨⟨i, x⟩, ⟨i, x'⟩, rfl, rfl, i, x, x', rfl, rfl, hx⟩⟩
  apply ghDist_le_of_correspondence S hS hS'
  rintro _ _ _ _ ⟨a, a', rfl, rfl, ha⟩ ⟨b, b', rfl, rfl, hb⟩
  have hab := h a b a' b' ha hb
  have hfin : chainEDist w r a b ≠ ⊤ := by rw [← hfdist]; exact edist_ne_top _ _
  have hfin' : chainEDist w' r' a' b' ≠ ⊤ := by rw [← hf'dist]; exact edist_ne_top _ _
  have hd : dist (f a) (f b) = (chainEDist w r a b).toReal := by
    calc
      _ = (edist (f a) (f b)).toReal := by rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
      _ = _ := congrArg ENNReal.toReal (hfdist a b)
  have hd' : dist (f' a') (f' b') = (chainEDist w' r' a' b').toReal := by
    calc
      _ = (edist (f' a') (f' b')).toReal := by rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
      _ = _ := congrArg ENNReal.toReal (hf'dist a' b')
  rw [hd, hd']
  rw [abs_le]
  constructor
  · have ht := (ENNReal.toReal_le_toReal hfin' (by finiteness)).2 hab.1
    rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη] at ht
    linarith
  · have ht := (ENNReal.toReal_le_toReal hfin (by finiteness)).2 hab.2
    rw [ENNReal.toReal_add hfin' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη] at ht
    linarith

/-- Two realizations with the same chain distance are isometric. -/
theorem toGHSpace_eq_of_chainGluing {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)]
    {w : I → ℝ} {r : (Σ i, X i) → (Σ i, X i) → Prop} {Y Y' : Type*} [MetricSpace Y]
    [CompactSpace Y] [Nonempty Y] [MetricSpace Y'] [CompactSpace Y'] [Nonempty Y']
    (hY : IsChainGluing w r Y) (hY' : IsChainGluing w r Y') : toGHSpace Y = toGHSpace Y' := by
  classical
  rcases hY with ⟨f, hf, hfdist⟩
  rcases hY' with ⟨f', hf', hf'dist⟩
  let g : Y → (Σ i, X i) := fun y => (hf y).choose
  have hg (y : Y) : f (g y) = y := (hf y).choose_spec
  let F : Y → Y' := fun y => f' (g y)
  have hF (a : Σ i, X i) : F (f a) = f' a := by
    rw [← edist_eq_zero, hf'dist, ← hfdist, hg]
    simp
  have hFsurj : Function.Surjective F := by
    intro y'
    rcases hf' y' with ⟨a, rfl⟩
    exact ⟨f a, hF a⟩
  have hFiso : Isometry F := by
    intro y z
    rcases hf y with ⟨a, rfl⟩
    rcases hf z with ⟨b, rfl⟩
    rw [hF, hF, hf'dist, hfdist]
  apply toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
  let g' : Y' → (Σ i, X i) := fun y' => (hf' y').choose
  let G : Y' → Y := fun y' => f (g' y')
  have hg' (y' : Y') : f' (g' y') = y' := (hf' y').choose_spec
  have hG (a : Σ i, X i) : G (f' a) = f a := by
    dsimp only [G]
    rw [← edist_eq_zero, hfdist, ← hf'dist, hg']
    simp
  refine ⟨{ toFun := F, invFun := G, isometry_toFun := hFiso, left_inv := ?_, right_inv := ?_ }⟩
  · intro y
    rcases hf y with ⟨a, rfl⟩
    rw [hF, hG]
  · intro y'
    rcases hf' y' with ⟨a, rfl⟩
    rw [hG, hF]




/-- The disjoint union, made into a separate type so that its chain pseudometric is local. -/
private def ChainPoint {I : Type} (X : I → Type) (_w : I → ℝ)
    (_r : (Σ i, X i) → (Σ i, X i) → Prop) : Type := Σ i, X i

/-- A finite union of compact spaces with finite chain distances has a compact gluing. -/
theorem exists_chainGluing {I : Type} [Finite I] {X : I → Type} [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [Nonempty (Σ i, X i)] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {r : (Σ i, X i) → (Σ i, X i) → Prop} (hr : ∀ a b, r a b → r b a)
    (hfin : ∀ a b, chainEDist w r a b ≠ ⊤) : ∃ Z : GHSpace, IsChainGluing w r Z.Rep := by
  classical
  let chainPointPseudoEMetric : PseudoEMetricSpace (ChainPoint X w r) :=
    PseudoEMetricSpace.ofEDist (fun a b => chainEDist w r a b)
      (chainEDist_self w r) (fun _ _ => chainEDist_comm w hr _ _)
      (fun _ _ _ => chainEDist_triangle hw r _ _ _)
  let Z := SeparationQuotient (ChainPoint X w r)
  let q : (Σ i, X i) → Z := fun a => SeparationQuotient.mk a
  have hq (a b : Σ i, X i) : edist (q a) (q b) = chainEDist w r a b := rfl
  have hqfin : ∀ z z' : Z, edist z z' ≠ ⊤ := by
    intro z z'
    obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk z
    obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk z'
    exact hfin a b
  let chainQuotientMetric : MetricSpace Z := EMetricSpace.toMetricSpace hqfin
  let chainQuotientNonempty : Nonempty Z := ⟨SeparationQuotient.mk (Classical.choice (inferInstance : Nonempty (Σ i, X i)))⟩
  let qi : ∀ i, X i → Z := fun i x => q ⟨i, x⟩
  have hqi (i : I) : Continuous (qi i) := by
    apply (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (w i)) (fun x y => ?_)).continuous
    change (chainEDist w r ⟨i, x⟩ ⟨i, y⟩).toReal ≤ (Real.toNNReal (w i) : ℝ) * dist x y
    rw [Real.coe_toNNReal _ (hw i), ← ENNReal.toReal_ofReal (mul_nonneg (hw i) dist_nonneg)]
    exact (ENNReal.toReal_le_toReal (hfin _ _) ENNReal.ofReal_ne_top).2
      (chainEDist_le_dist w r i x y)
  let chainQuotientCompact : CompactSpace Z := by
    refine ⟨?_⟩
    have hunion : (⋃ i, range (qi i)) = (Set.univ : Set Z) := by
      apply Set.eq_univ_of_forall
      intro z
      obtain ⟨⟨i, x⟩, rfl⟩ := SeparationQuotient.surjective_mk z
      exact Set.mem_iUnion.2 ⟨i, ⟨x, rfl⟩⟩
    rw [← hunion]
    exact isCompact_iUnion fun i => isCompact_range (hqi i)
  refine ⟨toGHSpace Z, ?_⟩
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp
    (toGHSpace Z).toGHSpace_rep.symm
  refine ⟨fun a => e (q a), e.surjective.comp ?_, ?_⟩
  · intro z
    obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk z
    exact ⟨a, rfl⟩
  · intro a b
    exact (e.isometry.edist_eq (q a) (q b)).trans (hq a b)

private theorem graphDist_le_of_walk {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.Connected) (f : V → W)
    (hadj : ∀ u v, f u ≠ f v → G.Adj u v → H.Adj (f u) (f v))
    {u v : V} (p : G.Walk u v) : H.dist (f u) (f v) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w huv p ih =>
      calc
        H.dist (f u) (f w) ≤ H.dist (f u) (f v) + H.dist (f v) (f w) := hH.dist_triangle
        _ ≤ 1 + p.length := by
          apply add_le_add _ ih
          by_cases heq : f u = f v
          · simp [heq]
          · exact H.dist_le (hadj u v heq huv).toWalk
        _ = (SimpleGraph.Walk.cons huv p).length := by simp [Nat.add_comm]

private theorem chainEDist_eq_zero_of_eqvGen {I : Type*} {X : I → Type*}
    [∀ i, PseudoMetricSpace (X i)] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {r : (Σ i, X i) → (Σ i, X i) → Prop} (hr : ∀ a b, r a b → r b a)
    {a b : Σ i, X i} (h : Relation.EqvGen r a b) : chainEDist w r a b = 0 := by
  induction h with
  | rel a b hab => exact chainEDist_eq_zero_of_rel w hab
  | refl a => exact chainEDist_self w r a
  | symm a b _ ih => rw [chainEDist_comm w hr]; exact ih
  | trans a b c _ _ hab hbc =>
      apply le_antisymm _ bot_le
      calc
        chainEDist w r a c ≤ chainEDist w r a b + chainEDist w r b c :=
          chainEDist_triangle hw r _ _ _
        _ = 0 := by rw [hab, hbc, add_zero]

/-- The graph distance of a connected quotient of a finite union of connected graphs is the chain
distance for the identifications; `s` is a common scale. -/
theorem chainEDist_eq_graph_dist {I : Type*} {V : I → Type*} [∀ i, MetricSpace (V i)]
    (G : ∀ i, SimpleGraph (V i)) (hG : ∀ i, (G i).Connected)
    (hdist : ∀ i (x y : V i), dist x y = (G i).dist x y) {W : Type*} (H : SimpleGraph W)
    (hH : H.Connected) (f : (Σ i, V i) → W) (_hf : Function.Surjective f)
    (r : (Σ i, V i) → (Σ i, V i) → Prop) (hr : ∀ a b, r a b → r b a)
    (hker : ∀ a b, f a = f b ↔ Relation.EqvGen r a b)
    (hadj : ∀ u v, H.Adj u v ↔ u ≠ v ∧ ∃ i x y, (G i).Adj x y ∧ f ⟨i, x⟩ = u ∧ f ⟨i, y⟩ = v)
    {s : ℝ} (hs : 0 ≤ s) (a b : Σ i, V i) :
    chainEDist (fun _ => s) r a b = ENNReal.ofReal (s * H.dist (f a) (f b)) := by
  let D : (Σ i, V i) → (Σ i, V i) → ℝ≥0∞ := fun a b =>
    ENNReal.ofReal (s * H.dist (f a) (f b))
  have hDle : D a b ≤ chainEDist (fun _ => s) r a b := by
    apply le_chainEDist (fun _ => s) r D
    · intro a b c
      dsimp only [D]
      rw [← ENNReal.ofReal_add (mul_nonneg hs (Nat.cast_nonneg _))
        (mul_nonneg hs (Nat.cast_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hH.dist_triangle) hs
    · intro i x y
      obtain ⟨p, hp⟩ := (hG i).exists_walk_length_eq_dist x y
      have hwalk : H.dist (f ⟨i, x⟩) (f ⟨i, y⟩) ≤ p.length :=
        graphDist_le_of_walk hH (fun x : V i => f ⟨i, x⟩) (fun u v hne huv => (hadj _ _).2
          ⟨hne, i, u, v, huv, rfl, rfl⟩) p
      dsimp only [D]
      apply ENNReal.ofReal_le_ofReal
      rw [hdist, ← hp]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hwalk) hs
    · intro a b hab
      have heq : f a = f b := (hker a b).2 (Relation.EqvGen.rel a b hab)
      simp [D, heq]
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist (f a) (f b)
    have lift : ∀ {u v : W} (p : H.Walk u v) (a : Σ i, V i), f a = u →
        ∃ c, f c = v ∧ chainEDist (fun _ => s) r a c ≤ ENNReal.ofReal (s * p.length) := by
      intro u v p
      induction p with
      | nil =>
          intro a ha
          exact ⟨a, ha, by simp [chainEDist_self]⟩
      | @cons u v w huv p ih =>
          intro a ha
          obtain ⟨_, i, x, y, hxy, hfx, hfy⟩ := (hadj u v).1 huv
          obtain ⟨c, hc, hchain⟩ := ih ⟨i, y⟩ hfy
          refine ⟨c, hc, ?_⟩
          have haz : chainEDist (fun _ => s) r a ⟨i, x⟩ = 0 :=
            chainEDist_eq_zero_of_eqvGen (fun _ => hs) hr ((hker _ _).1 (ha.trans hfx.symm))
          have hleg : chainEDist (fun _ => s) r ⟨i, x⟩ ⟨i, y⟩ ≤ ENNReal.ofReal s := by
            calc
              _ ≤ ENNReal.ofReal (s * dist x y) := chainEDist_le_dist (fun _ => s) r i x y
              _ = ENNReal.ofReal (s * (G i).dist x y) := by rw [← hdist]
              _ = ENNReal.ofReal s := by rw [(G i).dist_eq_one_iff_adj.mpr hxy]; simp
          calc
            chainEDist (fun _ => s) r a c ≤
                chainEDist (fun _ => s) r a ⟨i, x⟩ + chainEDist (fun _ => s) r ⟨i, x⟩ c :=
              chainEDist_triangle (fun _ => hs) r _ _ _
            _ ≤ chainEDist (fun _ => s) r a ⟨i, x⟩ +
                (chainEDist (fun _ => s) r ⟨i, x⟩ ⟨i, y⟩ +
                  chainEDist (fun _ => s) r ⟨i, y⟩ c) :=
              add_le_add le_rfl (chainEDist_triangle (fun _ => hs) r _ _ _)
            _ ≤ 0 + (ENNReal.ofReal s + ENNReal.ofReal (s * p.length)) :=
              add_le_add haz.le (add_le_add hleg hchain)
            _ = ENNReal.ofReal (s * (SimpleGraph.Walk.cons huv p).length) := by
              simp only [SimpleGraph.Walk.length_cons, zero_add]
              rw [← ENNReal.ofReal_add hs (mul_nonneg hs (Nat.cast_nonneg _))]
              congr 1
              push_cast
              ring
    obtain ⟨c, hc, hchain⟩ := lift p a rfl
    have hzero : chainEDist (fun _ => s) r c b = 0 :=
      chainEDist_eq_zero_of_eqvGen (fun _ => hs) hr ((hker _ _).1 hc)
    calc
      chainEDist (fun _ => s) r a b ≤
          chainEDist (fun _ => s) r a c + chainEDist (fun _ => s) r c b :=
        chainEDist_triangle (fun _ => hs) r _ _ _
      _ = chainEDist (fun _ => s) r a c := by rw [hzero, add_zero]
      _ ≤ ENNReal.ofReal (s * p.length) := hchain
      _ = ENNReal.ofReal (s * H.dist (f a) (f b)) := by rw [hp]
  · exact hDle

/-- A marked Gromov-Hausdorff bound gives a correspondence that matches the marks. -/
theorem exists_correspondence_of_markedGHDist {X Y : Type} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (k : ℕ) (x : ℕ → X) (y : ℕ → Y) {η : ℝ}
    (h : markedGHDist k x y < η) :
    ∃ R : X → Y → Prop, (∀ a, ∃ b, R a b) ∧ (∀ b, ∃ a, R a b) ∧ (∀ j ≤ k, R (x j) (y j)) ∧
      ∀ a b a' b', R a a' → R b b' → |dist a b - dist a' b'| ≤ 2 * η := by
  classical
  have hη : 0 < η := (markedGHDist_nonneg k x y).trans_lt h
  obtain ⟨C, hC⟩ := exists_markedCouplingCost_lt_markedGHDist_add k x y
    (show 0 < η - markedGHDist k x y by linarith)
  have hC' : markedCouplingCost k C x y < η := by linarith
  have hcost := (markedCouplingCost_le_iff k C x y).mp le_rfl
  have hH : Metric.hausdorffDist (range C.left) (range C.right) < η := hcost.1.trans_lt hC'
  have hfin : Metric.hausdorffEDist (range C.left) (range C.right) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty _) (range_nonempty _)
      (isCompact_range C.left_isometry.continuous).isBounded
      (isCompact_range C.right_isometry.continuous).isBounded
  let R : X → Y → Prop := fun a b => dist (C.left a) (C.right b) < η
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt
      (mem_range_self a : C.left a ∈ range C.left) hH hfin
    exact ⟨b, hb⟩
  · intro b
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt'
      (mem_range_self b : C.right b ∈ range C.right) hH hfin
    exact ⟨a, ha⟩
  · intro j hj
    exact (dist_marked_le_markedCouplingCost k C x y ⟨j, by omega⟩).trans_lt hC'
  · intro a b a' b' ha hb
    change dist (C.left a) (C.right a') < η at ha
    change dist (C.left b) (C.right b') < η at hb
    rw [← C.left_isometry.dist_eq, ← C.right_isometry.dist_eq]
    have h₁ := dist_triangle4 (C.left a) (C.right a') (C.right b') (C.left b)
    have h₂ := dist_triangle4 (C.right a') (C.left a) (C.left b) (C.right b')
    rw [dist_comm (C.right b') (C.left b)] at h₁
    rw [dist_comm (C.right a') (C.left a)] at h₂
    rw [abs_le]
    constructor <;> linarith

end PreferentialAttachmentSeed
