/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Seed.Chains
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Stability of finite gluings

Deleting repeated jumps and transferring the remaining chain compares the chain distances of two
gluings along finitely many corresponding pairs.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

namespace PreferentialAttachmentSeed

/-- If the departure of one jump can use the arrival of a later jump, the intervening legs
can be deleted without increasing the cost. -/
private theorem shortenChain {A : Type*} (d : A → A → ℝ≥0∞) (r : A → A → Prop)
    {k s t : ℕ} (hst : s < t) (htk : t < k) {u v : ℕ → A}
    (hjumps : ∀ i < k, r (v i) (u (i + 1))) (hskip : r (v s) (u (t + 1))) :
    ∃ (l : ℕ) (U V : ℕ → A), l < k ∧ U 0 = u 0 ∧ V l = v k ∧
      (∀ i < l, r (V i) (U (i + 1))) ∧
      (∑ i ∈ Finset.range (l + 1), d (U i) (V i)) ≤
        ∑ i ∈ Finset.range (k + 1), d (u i) (v i) := by
  let l := k - (t - s)
  let step : ℕ → ℕ := fun i => if i ≤ s then i else i + (t - s)
  have hl : l < k := by dsimp [l]; omega
  have hsl : s < l := by dsimp [l]; omega
  have hlend : l + (t - s) = k := by dsimp [l]; omega
  refine ⟨l, u ∘ step, v ∘ step, hl, ?_, ?_, ?_, ?_⟩
  · simp [step]
  · simp [step, not_le.mpr hsl, hlend]
  · intro i hi
    rcases lt_trichotomy i s with his | rfl | hsi
    · simpa [step, his.le, Nat.succ_le_of_lt his] using hjumps i (hi.trans hl)
    · simpa [step, show ¬i + 1 ≤ i by omega, show i + 1 + (t - i) = t + 1 by omega]
        using hskip
    · have hindex : i + (t - s) < k := by omega
      have hnext : i + 1 + (t - s) = i + (t - s) + 1 := by omega
      simpa [step, not_le.mpr hsi, show ¬i + 1 ≤ s by omega, hnext]
        using hjumps (i + (t - s)) hindex
  · refine Finset.sum_le_sum_of_injOn step ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => bot_le)
    · intro i _ j _ hij
      simp only [step] at hij
      split at hij <;> split at hij <;> omega
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      simp only [Finset.mem_range] at hi ⊢
      dsimp [step]
      split <;> omega

/-- A chain using finitely many prescribed jumps can be shortened to at most as many jumps
as there are indices. -/
private theorem boundChainJumps {A ι : Type*} [Fintype ι] (d : A → A → ℝ≥0∞)
    (p q : ι → A) (a b : A) (k : ℕ) (u v : ℕ → A)
    (hchain : u 0 = a ∧ v k = b ∧ ∀ i < k, ∃ j, v i = p j ∧ u (i + 1) = q j) :
    ∃ (l : ℕ) (U V : ℕ → A), l ≤ Fintype.card ι ∧ U 0 = a ∧ V l = b ∧
      (∀ i < l, ∃ j, V i = p j ∧ U (i + 1) = q j) ∧
      (∑ i ∈ Finset.range (l + 1), d (U i) (V i)) ≤
        ∑ i ∈ Finset.range (k + 1), d (u i) (v i) := by
  induction k using Nat.strong_induction_on generalizing u v with
  | h k ih =>
    by_cases hk : k ≤ Fintype.card ι
    · exact ⟨k, u, v, hk, hchain.1, hchain.2.1, hchain.2.2, le_rfl⟩
    choose label hlabel using fun i : Fin k => hchain.2.2 i i.isLt
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt label
      (by simpa only [Fintype.card_fin] using lt_of_not_ge hk)
    have hordered : ∃ i j : Fin k, i < j ∧ label i = label j := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨i, j, h, heq⟩
      · exact ⟨j, i, h, heq.symm⟩
    obtain ⟨s, t, hst, hsame⟩ := hordered
    have hskip : ∃ j, v s = p j ∧ u ((t : ℕ) + 1) = q j :=
      ⟨label s, (hlabel s).1, hsame ▸ (hlabel t).2⟩
    obtain ⟨m, P, Q, hmk, hP, hQ, hjumps, hcost⟩ :=
      shortenChain d (fun x y => ∃ j, x = p j ∧ y = q j) hst t.isLt hchain.2.2 hskip
    obtain ⟨l, U, V, hl, hU, hV, hshort, hless⟩ :=
      ih m hmk P Q ⟨hP.trans hchain.1, hQ.trans hchain.2.1, hjumps⟩
    exact ⟨l, U, V, hl, hU, hV, hshort, hless.trans hcost⟩

private theorem finiteGluing_leg_le {I : Type*} {X X' : I → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, PseudoMetricSpace (X' i)] {w w' : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i)
    {R : ∀ i, X i → X' i → Prop} {δ : ℝ}
    (hR : ∀ i x y x' y', R i x x' → R i y y' → w' i * dist x' y' ≤ w i * dist x y + δ)
    {a b : Σ i, X i} {a' b' : Σ i, X' i} (ha : UnionRel R a a') (hb : UnionRel R b b') :
    unionEDist w' a' b' ≤ unionEDist w a b + ENNReal.ofReal δ := by
  rcases ha with ⟨i, x, x', rfl, rfl, hx⟩
  rcases hb with ⟨j, y, y', rfl, rfl, hy⟩
  by_cases hij : i = j
  · subst j
    have hδ : 0 ≤ δ := by
      have hnonneg : 0 ≤ w' i * dist x' x' := mul_nonneg (hw' i) dist_nonneg
      simpa using hnonneg.trans (hR i x x x' x' hx hx)
    simp only [unionEDist, ↓reduceDIte]
    rw [← ENNReal.ofReal_add (mul_nonneg (hw i) dist_nonneg) hδ]
    exact ENNReal.ofReal_le_ofReal (hR i x y x' y' hx hy)
  · simp [unionEDist, hij]

/-- Two families of spaces glued along finitely many corresponding pairs: the chain distances of
corresponding points are close when the distances in the summands are. -/
theorem chainEDist_le_of_finite {I : Type*} {X X' : I → Type*} [∀ i, PseudoMetricSpace (X i)]
    [∀ i, PseudoMetricSpace (X' i)] {w w' : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i)
    (R : ∀ i, X i → X' i → Prop) {δ : ℝ}
    (hR : ∀ i x y x' y', R i x x' → R i y y' → w' i * dist x' y' ≤ w i * dist x y + δ)
    {ι : Type*} [Fintype ι] (p q : ι → Σ i, X i) (p' q' : ι → Σ i, X' i)
    (hp : ∀ j, UnionRel R (p j) (p' j)) (hq : ∀ j, UnionRel R (q j) (q' j))
    {a b : Σ i, X i} {a' b' : Σ i, X' i} (ha : UnionRel R a a') (hb : UnionRel R b b') :
    chainEDist w' (fun x y => ∃ j, x = p' j ∧ y = q' j) a' b' ≤
      chainEDist w (fun x y => ∃ j, x = p j ∧ y = q j) a b +
        (Fintype.card ι + 1) * ENNReal.ofReal δ := by
  classical
  conv_rhs => unfold chainEDist
  simp only [ENNReal.iInf_add]
  refine le_iInf fun k => le_iInf fun u => le_iInf fun v => le_iInf fun hchain => ?_
  obtain ⟨l, U, V, hl, hU, hV, hjumps, hcost⟩ :=
    boundChainJumps (unionEDist w) p q a b k u v hchain
  choose label hlabel using fun i : Fin l => hjumps i i.isLt
  let U' : ℕ → Σ i, X' i
    | 0 => a'
    | i + 1 => if hi : i < l then q' (label ⟨i, hi⟩) else a'
  let V' : ℕ → Σ i, X' i := fun i => if hi : i < l then p' (label ⟨i, hi⟩) else b'
  have htarget : U' 0 = a' ∧ V' l = b' ∧
      ∀ i < l, ∃ j, V' i = p' j ∧ U' (i + 1) = q' j := by
    refine ⟨rfl, by simp [V'], fun i hi => ⟨label ⟨i, hi⟩, ?_, ?_⟩⟩
    · simp [V', hi]
    · simp [U', hi]
  have hU' : ∀ i ≤ l, UnionRel R (U i) (U' i) := by
    intro i hi
    cases i with
    | zero => simpa only [U', hU] using ha
    | succ i =>
      have hi' : i < l := by omega
      simpa only [U', dite_eq_left hi', (hlabel ⟨i, hi'⟩).2] using hq (label ⟨i, hi'⟩)
  have hV' : ∀ i ≤ l, UnionRel R (V i) (V' i) := by
    intro i hi
    rcases lt_or_eq_of_le hi with hi | rfl
    · simpa only [V', dite_eq_left hi, (hlabel ⟨i, hi⟩).1] using hp (label ⟨i, hi⟩)
    · simpa [V', hV] using hb
  unfold chainEDist
  refine iInf_le_of_le l <| iInf_le_of_le U' <| iInf_le_of_le V' <| iInf_le_of_le htarget ?_
  calc
    (∑ i ∈ Finset.range (l + 1), unionEDist w' (U' i) (V' i)) ≤
        ∑ i ∈ Finset.range (l + 1), (unionEDist w (U i) (V i) + ENNReal.ofReal δ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hil : i ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact finiteGluing_leg_le hw hw' hR (hU' i hil) (hV' i hil)
    _ = (∑ i ∈ Finset.range (l + 1), unionEDist w (U i) (V i)) +
        ((l : ℝ≥0∞) + 1) * ENNReal.ofReal δ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
    _ ≤ _ := by
      have hcast : (l : ℝ≥0∞) ≤ Fintype.card ι := by exact_mod_cast hl
      exact add_le_add hcost (mul_le_mul_left (add_le_add_left hcast 1) _)

end PreferentialAttachmentSeed
