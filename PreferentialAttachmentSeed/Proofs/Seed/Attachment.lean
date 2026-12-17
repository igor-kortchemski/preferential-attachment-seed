/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.RealTree
public import BGW.ContinuumTrees.ReducedTree
public import BGW.ContinuumTrees.Gluing
public import BGW.ContinuumTrees.GluingLimit
public import BGW.Looptrees.DiscreteDist
public import BGW.RandomGrowth.AttachmentMartingale

/-!
# Attachment points and retractions

The gate length of a new label, its attachment distance formula, stability under
correspondences, and projections to finite label spans.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

namespace PreferentialAttachmentSeed

/-- The distance from `x (i + 1)` to the subtree spanned by `x 0, …, x i`, read on the distances
between the labels. -/
noncomputable def gateLength {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) (i : ℕ) : ℝ :=
  ⨅ ab : Fin (i + 1) × Fin (i + 1),
    (dist (x (i + 1)) (x ab.1) + dist (x (i + 1)) (x ab.2) - dist (x ab.1) (x ab.2)) / 2

/-- The distances from `p` to all points are those of the attachment point of `x (i + 1)` to the
subtree spanned by `x 0, …, x i`. -/
def IsGate {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) (i : ℕ) (p : X) : Prop :=
  ∀ z, dist z p = max (dist z (x (i + 1)) - gateLength x i)
    (dist z (x 0) - (dist (x (i + 1)) (x 0) - gateLength x i))

private theorem gateLength_eq_finset_inf {X : Type*} [PseudoMetricSpace X]
    (x : ℕ → X) (i : ℕ) :
    gateLength x i =
      Finset.univ.inf' Finset.univ_nonempty fun ab : Fin (i + 1) × Fin (i + 1) =>
        (dist (x (i + 1)) (x ab.1) + dist (x (i + 1)) (x ab.2) -
          dist (x ab.1) (x ab.2)) / 2 := by
  let f : Fin (i + 1) × Fin (i + 1) → ℝ := fun ab =>
    (dist (x (i + 1)) (x ab.1) + dist (x (i + 1)) (x ab.2) -
      dist (x ab.1) (x ab.2)) / 2
  change (⨅ ab, f ab) = Finset.univ.inf' Finset.univ_nonempty f
  apply le_antisymm
  · obtain ⟨ab, -, hab⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ :
      Finset (Fin (i + 1) × Fin (i + 1)))) Finset.univ_nonempty f
    rw [hab]
    exact Finite.ciInf_le f ab
  · apply le_ciInf
    intro ab
    exact Finset.inf'_le f (Finset.mem_univ ab)

private theorem gateLength_eq_dist_attachmentPoint {X : Type*} [MetricSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (i : ℕ) :
    gateLength x i = dist (x (i + 1)) (attachmentPoint h4 hseg x i) := by
  let j : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  let y : Fin (i + 1 + 1) → X := fun a => x a
  calc
    gateLength x i = stickLength (distanceMatrix (i + 1 + 1) y) j := by
      rw [gateLength_eq_finset_inf]
      rfl
    _ = Metric.infDist (y j.succ) (span (prefixSample y j)) :=
      stickLength_distanceMatrix h4 hseg y j
    _ = dist (y j.succ) (spanProjection h4 hseg (prefixSample y j) (y j.succ)) :=
      (dist_spanProjection h4 hseg _ _).symm
    _ = dist (x (i + 1)) (attachmentPoint h4 hseg x i) := by
      rw [show prefixSample y j = (fun a : Fin (i + 1) => x a) from rfl,
        show y j.succ = x (i + 1) from rfl]
      rfl

/-- On a real tree, the attachment point satisfies the stated max-distance formula. -/
private theorem isGate_of_gateLength_eq {X : Type*} [MetricSpace X] (h4 : FourPoint X)
    (x : ℕ → X) (i : ℕ) (p : X)
    (hp : gateLength x i = dist (x (i + 1)) p)
    (hpath : dist (x (i + 1)) (x 0) = dist (x (i + 1)) p + dist p (x 0)) :
    IsGate x i p := by
  intro z
  let L := gateLength x i
  let H := dist p (x 0)
  let A := dist z (x (i + 1))
  let B := dist z (x 0)
  have hL : dist (x (i + 1)) p = L := hp.symm
  have hD : dist (x (i + 1)) (x 0) = L + H := by rw [hpath, hL]
  have htriA : A ≤ dist z p + L := by
    calc
      A ≤ dist z p + dist p (x (i + 1)) := dist_triangle z p (x (i + 1))
      _ = dist z p + L := by rw [dist_comm p, hL]
  have htriB : B ≤ dist z p + H := dist_triangle z p (x 0)
  have hfour := h4 z p (x (i + 1)) (x 0)
  rw [hD, dist_comm p (x (i + 1)), hL] at hfour
  change dist z p + (L + H) ≤ max (A + H) (B + L) at hfour
  change dist z p = max (A - L) (B - (dist (x (i + 1)) (x 0) - L))
  rw [hD, show L + H - L = H by ring]
  apply le_antisymm
  · rcases le_total (A - L) (B - H) with h | h
    · rw [max_eq_right h]
      have hm : max (A + H) (B + L) = B + L := max_eq_right (by linarith)
      change dist z p ≤ B - H
      dsimp only [A, B, L, H] at hm htriA htriB ⊢
      rw [hm] at hfour
      linarith
    · rw [max_eq_left h]
      have hm : max (A + H) (B + L) = A + H := max_eq_left (by linarith)
      change dist z p ≤ A - L
      dsimp only [A, B, L, H] at hm htriA htriB ⊢
      rw [hm] at hfour
      linarith
  · apply max_le
    · change A - L ≤ dist z p
      linarith
    · change B - H ≤ dist z p
      linarith

theorem isGate_attachmentPoint {X : Type*} [MetricSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (i : ℕ) :
    IsGate x i (attachmentPoint h4 hseg x i) := by
  apply isGate_of_gateLength_eq h4 x i _ (gateLength_eq_dist_attachmentPoint h4 hseg x i)
  exact dist_eq_dist_spanProjection_add_dist h4 hseg (fun j : Fin (i + 1) => x j)
    (x (i + 1)) (sample_mem_span _ 0)



private theorem gateLength_attained {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) (i : ℕ) :
    ∃ ab : Fin (i + 1) × Fin (i + 1),
      (dist (x (i + 1)) (x ab.1) + dist (x (i + 1)) (x ab.2) -
        dist (x ab.1) (x ab.2)) / 2 = gateLength x i := by
  obtain ⟨ab, -, hab⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ :
    Finset (Fin (i + 1) × Fin (i + 1)))) Finset.univ_nonempty (fun ab :
      Fin (i + 1) × Fin (i + 1) =>
        (dist (x (i + 1)) (x ab.1) + dist (x (i + 1)) (x ab.2) -
          dist (x ab.1) (x ab.2)) / 2)
  exact ⟨ab, hab.symm.trans (gateLength_eq_finset_inf x i).symm⟩

/-- Adding the attachment points of corresponding labels to a correspondence multiplies its
distortion by at most `6`. -/
theorem abs_sub_le_of_gates {X X' : Type*} [PseudoMetricSpace X] [PseudoMetricSpace X'] {w w' : ℝ}
    (hw : 0 ≤ w) (hw' : 0 ≤ w') (R : X → X' → Prop) {δ : ℝ}
    (hR : ∀ a b a' b', R a a' → R b b' → |w * dist a b - w' * dist a' b'| ≤ δ)
    (x p : ℕ → X) (x' p' : ℕ → X') (k : ℕ) (hx : ∀ j ≤ k, R (x j) (x' j))
    (hp : ∀ i < k, IsGate x i (p i)) (hp' : ∀ i < k, IsGate x' i (p' i))
    {a b : X} {a' b' : X'} (ha : R a a' ∨ ∃ i < k, a = p i ∧ a' = p' i)
    (hb : R b b' ∨ ∃ i < k, b = p i ∧ b' = p' i) :
    |w * dist a b - w' * dist a' b'| ≤ 6 * δ := by
  have hδ : 0 ≤ δ := by
    have h := hR (x 0) (x 0) (x' 0) (x' 0) (hx 0 (Nat.zero_le k)) (hx 0 (Nat.zero_le k))
    simpa using h
  have hgate (i : ℕ) (hi : i < k) :
      |w * gateLength x i - w' * gateLength x' i| ≤ 3 * δ / 2 := by
    have hterm (ab : Fin (i + 1) × Fin (i + 1)) :
        |(w * dist (x (i + 1)) (x ab.1) + w * dist (x (i + 1)) (x ab.2) -
            w * dist (x ab.1) (x ab.2)) / 2 -
          (w' * dist (x' (i + 1)) (x' ab.1) + w' * dist (x' (i + 1)) (x' ab.2) -
            w' * dist (x' ab.1) (x' ab.2)) / 2| ≤ 3 * δ / 2 := by
      have h₁ := hR (x (i + 1)) (x ab.1) (x' (i + 1)) (x' ab.1)
        (hx (i + 1) (by omega)) (hx ab.1 (by have := ab.1.isLt; omega))
      have h₂ := hR (x (i + 1)) (x ab.2) (x' (i + 1)) (x' ab.2)
        (hx (i + 1) (by omega)) (hx ab.2 (by have := ab.2.isLt; omega))
      have h₃ := hR (x ab.1) (x ab.2) (x' ab.1) (x' ab.2)
        (hx ab.1 (by have := ab.1.isLt; omega)) (hx ab.2 (by have := ab.2.isLt; omega))
      rw [abs_le] at h₁ h₂ h₃ ⊢
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
    rw [abs_le]
    constructor
    · obtain ⟨ab, hab⟩ := gateLength_attained x i
      let A := (dist (x (i + 1)) (x ab.1) + dist (x (i + 1)) (x ab.2) -
        dist (x ab.1) (x ab.2)) / 2
      let B := (dist (x' (i + 1)) (x' ab.1) + dist (x' (i + 1)) (x' ab.2) -
        dist (x' ab.1) (x' ab.2)) / 2
      have hA : A = gateLength x i := hab
      have hsA : w * A =
          (w * dist (x (i + 1)) (x ab.1) + w * dist (x (i + 1)) (x ab.2) -
            w * dist (x ab.1) (x ab.2)) / 2 := by dsimp only [A]; ring
      have hsB : w' * B =
          (w' * dist (x' (i + 1)) (x' ab.1) + w' * dist (x' (i + 1)) (x' ab.2) -
            w' * dist (x' ab.1) (x' ab.2)) / 2 := by dsimp only [B]; ring
      have hinf : gateLength x' i ≤ B := by
        exact Finite.ciInf_le (fun cd : Fin (i + 1) × Fin (i + 1) =>
          (dist (x' (i + 1)) (x' cd.1) + dist (x' (i + 1)) (x' cd.2) -
            dist (x' cd.1) (x' cd.2)) / 2) ab
      have hub := mul_le_mul_of_nonneg_left hinf hw'
      have ht := hterm ab
      rw [abs_le] at ht
      calc
        -(3 * δ / 2) ≤
            (w * dist (x (i + 1)) (x ab.1) + w * dist (x (i + 1)) (x ab.2) -
              w * dist (x ab.1) (x ab.2)) / 2 -
            (w' * dist (x' (i + 1)) (x' ab.1) + w' * dist (x' (i + 1)) (x' ab.2) -
              w' * dist (x' ab.1) (x' ab.2)) / 2 := ht.1
        _ = w * A - w' * B := by rw [hsA, hsB]
        _ = w * gateLength x i - w' * B := by rw [hA]
        _ ≤ w * gateLength x i - w' * gateLength x' i := sub_le_sub le_rfl hub
    · obtain ⟨ab, hab⟩ := gateLength_attained x' i
      let A := (dist (x (i + 1)) (x ab.1) + dist (x (i + 1)) (x ab.2) -
        dist (x ab.1) (x ab.2)) / 2
      let B := (dist (x' (i + 1)) (x' ab.1) + dist (x' (i + 1)) (x' ab.2) -
        dist (x' ab.1) (x' ab.2)) / 2
      have hB : B = gateLength x' i := hab
      have hsA : w * A =
          (w * dist (x (i + 1)) (x ab.1) + w * dist (x (i + 1)) (x ab.2) -
            w * dist (x ab.1) (x ab.2)) / 2 := by dsimp only [A]; ring
      have hsB : w' * B =
          (w' * dist (x' (i + 1)) (x' ab.1) + w' * dist (x' (i + 1)) (x' ab.2) -
            w' * dist (x' ab.1) (x' ab.2)) / 2 := by dsimp only [B]; ring
      have hinf : gateLength x i ≤ A := by
        exact Finite.ciInf_le (fun cd : Fin (i + 1) × Fin (i + 1) =>
          (dist (x (i + 1)) (x cd.1) + dist (x (i + 1)) (x cd.2) -
            dist (x cd.1) (x cd.2)) / 2) ab
      have hub := mul_le_mul_of_nonneg_left hinf hw
      have ht := hterm ab
      rw [abs_le] at ht
      calc
        w * gateLength x i - w' * gateLength x' i ≤ w * A - w' * gateLength x' i :=
          sub_le_sub hub le_rfl
        _ = w * A - w' * B := by rw [hB]
        _ = (w * dist (x (i + 1)) (x ab.1) + w * dist (x (i + 1)) (x ab.2) -
              w * dist (x ab.1) (x ab.2)) / 2 -
            (w' * dist (x' (i + 1)) (x' ab.1) + w' * dist (x' (i + 1)) (x' ab.2) -
              w' * dist (x' ab.1) (x' ab.2)) / 2 := by rw [hsA, hsB]
        _ ≤ 3 * δ / 2 := ht.2
  have hone (i : ℕ) (hi : i < k) {a : X} {a' : X'} (ha : R a a') :
      |w * dist a (p i) - w' * dist a' (p' i)| ≤ 7 * δ / 2 := by
    have h₁ := hR a (x (i + 1)) a' (x' (i + 1)) ha (hx (i + 1) (by omega))
    have h₂ := hR a (x 0) a' (x' 0) ha (hx 0 (Nat.zero_le k))
    have h₃ := hR (x (i + 1)) (x 0) (x' (i + 1)) (x' 0)
      (hx (i + 1) (by omega)) (hx 0 (Nat.zero_le k))
    have hg := hgate i hi
    rw [hp i hi a, hp' i hi a', mul_max_of_nonneg _ _ hw, mul_max_of_nonneg _ _ hw']
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    apply max_le
    · rw [abs_le] at h₁ hg ⊢
      constructor <;> linarith [h₁.1, h₁.2, hg.1, hg.2]
    · rw [abs_le] at h₂ h₃ hg ⊢
      constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2, hg.1, hg.2]
  have htwo (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k) :
      |w * dist (p i) (p j) - w' * dist (p' i) (p' j)| ≤ 6 * δ := by
    have h₁ := hone j hj (hx (i + 1) (by omega))
    have h₂ := hone j hj (hx 0 (Nat.zero_le k))
    have h₃ := hR (x (i + 1)) (x 0) (x' (i + 1)) (x' 0)
      (hx (i + 1) (by omega)) (hx 0 (Nat.zero_le k))
    have hg := hgate i hi
    rw [dist_comm (x (i + 1)) (p j), dist_comm (x' (i + 1)) (p' j)] at h₁
    rw [dist_comm (x 0) (p j), dist_comm (x' 0) (p' j)] at h₂
    rw [dist_comm (p i) (p j), dist_comm (p' i) (p' j),
      hp i hi (p j), hp' i hi (p' j), mul_max_of_nonneg _ _ hw, mul_max_of_nonneg _ _ hw']
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    apply max_le
    · rw [abs_le] at h₁ hg ⊢
      constructor <;> linarith [h₁.1, h₁.2, hg.1, hg.2]
    · rw [abs_le] at h₂ h₃ hg ⊢
      constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2, hg.1, hg.2]
  rcases ha with ha | ⟨i, hi, rfl, rfl⟩
  · rcases hb with hb | ⟨j, hj, rfl, rfl⟩
    · exact (hR _ _ _ _ ha hb).trans (by linarith)
    · exact (hone j hj ha).trans (by linarith)
  · rcases hb with hb | ⟨j, hj, rfl, rfl⟩
    · rw [dist_comm (p i) b, dist_comm (p' i) b']
      exact (hone i hi hb).trans (by linarith)
    · exact htwo i hi j hj

private theorem span_prefix_mono {X : Type*} [MetricSpace X] {m n : ℕ}
    (hmn : m ≤ n) (x : ℕ → X) :
    span (fun j : Fin (m + 1) => x j) ⊆ span (fun j : Fin (n + 1) => x j) := by
  intro z hz
  simp only [span, mem_iUnion] at hz ⊢
  obtain ⟨i, j, hz⟩ := hz
  exact ⟨Fin.castLE (Nat.add_le_add_right hmn 1) i,
    Fin.castLE (Nat.add_le_add_right hmn 1) j, hz⟩

/-- Projection of a real tree to the subtree spanned by its first labels. -/
theorem exists_retraction {X : Type*} [MetricSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (k : ℕ) {ε : ℝ}
    (hnet : ∀ z, ∃ j ≤ k, dist z (x j) ≤ ε) :
    ∃ ρ : X → X, (∀ a b, dist (ρ a) (ρ b) ≤ dist a b) ∧ (∀ z, dist z (ρ z) ≤ ε) ∧
      (∀ j ≤ k, ρ (x j) = x j) ∧
      (∀ i < k, ρ (attachmentPoint h4 hseg x i) = attachmentPoint h4 hseg x i) ∧
      ∀ i, k ≤ i → ρ (x (i + 1)) = ρ (attachmentPoint h4 hseg x i) := by
  let ρ := spanProjection h4 hseg (fun j : Fin (k + 1) => x j)
  refine ⟨ρ, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    simpa using (lipschitzWith_spanProjection h4 hseg
      (fun j : Fin (k + 1) => x j)).dist_le_mul a b
  · intro z
    obtain ⟨j, hj, hjz⟩ := hnet z
    exact (dist_spanProjection_le h4 hseg (fun a : Fin (k + 1) => x a) (z := z) (q := x (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (k + 1)))
      (sample_mem_span _ ⟨j, Nat.lt_succ_of_le hj⟩)).trans hjz
  · intro j hj
    exact spanProjection_of_mem h4 hseg _ _ (sample_mem_span _ ⟨j, Nat.lt_succ_of_le hj⟩)
  · intro i hi
    apply spanProjection_of_mem
    exact span_prefix_mono (Nat.le_of_lt hi) x
      (spanProjection_mem h4 hseg (fun j : Fin (i + 1) => x j) (x (i + 1)))
  · intro i hi
    exact (spanProjection_spanProjection_of_subset h4 hseg _ _
      (span_prefix_mono hi x) (x (i + 1))).symm

set_option linter.style.haveILetI false in
theorem isGate_discreteAttachment {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    (x : ℕ → V) (i : ℕ) :
    letI := hG.connected.metricSpace
    IsGate x i (discreteAttachment G x i) := by
  letI graphMetric : MetricSpace V := hG.connected.metricSpace
  obtain ⟨Y, hY, hCompact, h4, hseg, ι, hι, -⟩ :=
    exists_isometric_halfNet_realization G hG
  letI realizationMetric : MetricSpace Y := hY
  letI realizationCompact : CompactSpace Y := hCompact
  have hattach : ι (discreteAttachment G x i) = attachmentPoint h4 hseg (ι ∘ x) i :=
    isometry_discreteAttachment hG h4 hseg ι hι x i
  have hg : gateLength (ι ∘ x) i = gateLength x i := by
    simp only [gateLength, Function.comp_apply, hι.dist_eq]
  intro z
  have h := isGate_attachmentPoint h4 hseg (ι ∘ x) i (ι z)
  rw [← hattach] at h
  simpa only [Function.comp_apply, hι.dist_eq, hg] using h


private theorem isometry_discreteSpanProjection {V Y : Type*} [Finite V] [MetricSpace Y]
    {G : SimpleGraph V} (hG : G.IsTree) (h4 : FourPoint Y)
    (hseg : ∀ a b : Y, ∃ γ, IsSegment a b γ) (ι : V → Y)
    (hι : letI := hG.connected.metricSpace; Isometry ι)
    (x : ℕ → V) (m : ℕ) (u : V) :
    ι (discreteSpanProjection G x m u) =
      spanProjection h4 hseg (fun j : Fin (m + 1) => ι (x j)) (ι u) := by
  let y := Function.update x (m + 1) u
  have hy : y (m + 1) = u := by simp only [y, Function.update_self]
  have hprefix : (fun j : Fin (m + 1) => (ι ∘ y) j) = (fun j : Fin (m + 1) => ι (x j)) := by
    funext j
    have hj : (j : ℕ) ≠ m + 1 := by have := j.isLt; omega
    simp only [Function.comp_apply, y, Function.update_of_ne hj]
  have hspan : discreteSpan G y m = discreteSpan G x m := by
    ext v
    constructor <;> rintro ⟨a, b, hab⟩ <;> refine ⟨a, b, ?_⟩
    · have ha : (a : ℕ) ≠ m + 1 := by have := a.isLt; omega
      have hb : (b : ℕ) ≠ m + 1 := by have := b.isLt; omega
      simpa only [y, Function.update_of_ne ha, Function.update_of_ne hb] using hab
    · have ha : (a : ℕ) ≠ m + 1 := by have := a.isLt; omega
      have hb : (b : ℕ) ≠ m + 1 := by have := b.isLt; omega
      simpa only [y, Function.update_of_ne ha, Function.update_of_ne hb] using hab
  have hproj : discreteSpanProjection G y m u = discreteSpanProjection G x m u := by
    unfold discreteSpanProjection
    simp only [hspan]
  have h := isometry_discreteAttachment hG h4 hseg ι hι y m
  change ι (discreteSpanProjection G y m (y (m + 1))) =
    spanProjection h4 hseg (fun j : Fin (m + 1) => (ι ∘ y) j) ((ι ∘ y) (m + 1)) at h
  rw [hy, hprefix] at h
  simpa only [Function.comp_apply, hy, hproj] using h

set_option linter.style.haveILetI false in
/-- Projection of a finite graph tree to the subtree spanned by its first labels. -/
theorem exists_discrete_retraction {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    (x : ℕ → V) (k : ℕ) {ε : ℝ} (hnet : ∀ z, ∃ j ≤ k, (G.dist z (x j) : ℝ) ≤ ε) :
    ∃ ρ : V → V, (∀ a b, G.dist (ρ a) (ρ b) ≤ G.dist a b) ∧ (∀ z, (G.dist z (ρ z) : ℝ) ≤ ε) ∧
      (∀ j ≤ k, ρ (x j) = x j) ∧
      (∀ i < k, ρ (discreteAttachment G x i) = discreteAttachment G x i) ∧
      ∀ i, k ≤ i → ρ (x (i + 1)) = ρ (discreteAttachment G x i) := by
  letI graphMetric : MetricSpace V := hG.connected.metricSpace
  obtain ⟨Y, hY, hCompact, h4, hseg, ι, hι, -⟩ :=
    exists_isometric_halfNet_realization G hG
  letI realizationMetric : MetricSpace Y := hY
  letI realizationCompact : CompactSpace Y := hCompact
  let ρ := discreteSpanProjection G x k
  have hlabel (j : Fin (k + 1)) : x j ∈ discreteSpan G x k := ⟨j, j, by simp⟩
  have hmono {m n : ℕ} (hmn : m ≤ n) : discreteSpan G x m ⊆ discreteSpan G x n := by
    rintro w ⟨a, b, hab⟩
    exact ⟨⟨a, by have := a.isLt; omega⟩, ⟨b, by have := b.isLt; omega⟩, hab⟩
  refine ⟨ρ, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    have h := (lipschitzWith_discreteSpanProjection hG x k).dist_le_mul a b
    norm_num at h
    change ((G.dist (discreteSpanProjection G x k a) (discreteSpanProjection G x k b) : ℕ) : ℝ) ≤
      ((G.dist a b : ℕ) : ℝ) at h
    exact_mod_cast h
  · intro z
    obtain ⟨j, hj, hjz⟩ := hnet z
    calc
      (G.dist z (ρ z) : ℝ) ≤ (G.dist z (x j) : ℝ) := by
        have hdist := dist_discreteSpanProjection_le G x k (u := z)
          (hlabel ⟨j, Nat.lt_succ_of_le hj⟩)
        rw [G.dist_comm (u := discreteSpanProjection G x k z), G.dist_comm (u := x j)] at hdist
        exact_mod_cast hdist
      _ ≤ ε := hjz
  · intro j hj
    exact discreteSpanProjection_of_mem hG x k (hlabel ⟨j, Nat.lt_succ_of_le hj⟩)
  · intro i hi
    exact discreteSpanProjection_of_mem hG x k
      (hmono (Nat.le_of_lt hi) (discreteSpanProjection_mem G x i (x (i + 1))))
  · intro i hi
    apply hι.injective
    change ι (discreteSpanProjection G x k (x (i + 1))) =
      ι (discreteSpanProjection G x k (discreteAttachment G x i))
    rw [isometry_discreteSpanProjection hG h4 hseg ι hι x k,
      isometry_discreteSpanProjection hG h4 hseg ι hι x k,
      isometry_discreteAttachment hG h4 hseg ι hι x i]
    exact (spanProjection_spanProjection_of_subset h4 hseg _ _
      (span_prefix_mono hi (ι ∘ x)) ((ι ∘ x) (i + 1))).symm

end PreferentialAttachmentSeed
