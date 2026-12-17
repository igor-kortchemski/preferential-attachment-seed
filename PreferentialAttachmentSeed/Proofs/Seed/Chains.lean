/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.LooptreeDefs

/-!
# Chain distances on disjoint unions

Elementary properties of chains of paid legs and prescribed jumps.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

namespace PreferentialAttachmentSeed

/-- Points of two unions that lie in summands with the same index and are related there. -/
def UnionRel {I : Type*} {X X' : I → Type*} (R : ∀ i, X i → X' i → Prop) (a : Σ i, X i)
    (a' : Σ i, X' i) : Prop :=
  ∃ i x x', a = ⟨i, x⟩ ∧ a' = ⟨i, x'⟩ ∧ R i x x'

private theorem unionEDist_triangle {I : Type*} {X : I → Type*}
    [∀ i, PseudoMetricSpace (X i)] (w : I → ℝ) (a b c : Σ i, X i) :
    unionEDist w a c ≤ unionEDist w a b + unionEDist w b c := by
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  rcases c with ⟨k, z⟩
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k
      simp only [unionEDist, ↓reduceDIte]
      by_cases hw : 0 ≤ w i
      · rw [← ENNReal.ofReal_add (mul_nonneg hw dist_nonneg) (mul_nonneg hw dist_nonneg)]
        apply ENNReal.ofReal_le_ofReal
        calc
          w i * dist x z ≤ w i * (dist x y + dist y z) :=
            mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hw
          _ = w i * dist x y + w i * dist y z := by ring
      · have hw' : w i ≤ 0 := le_of_not_ge hw
        have hxy : w i * dist x y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw' dist_nonneg
        have hyz : w i * dist y z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw' dist_nonneg
        have hxz : w i * dist x z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw' dist_nonneg
        simp [ENNReal.ofReal_eq_zero.2 hxy, ENNReal.ofReal_eq_zero.2 hyz,
          ENNReal.ofReal_eq_zero.2 hxz]
    · simp [unionEDist, hik]
  · by_cases hik : i = k
    · subst k
      have hji : j ≠ i := Ne.symm hij
      simp [unionEDist, hij, hji]
    · simp [unionEDist, hij, hik]

private theorem unionEDist_comm {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)]
    (w : I → ℝ) (a b : Σ i, X i) : unionEDist w a b = unionEDist w b a := by
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  by_cases hij : i = j
  · subst j
    simp [unionEDist, dist_comm]
  · have hji : j ≠ i := Ne.symm hij
    simp [unionEDist, hij, hji]

private theorem le_unionEDist {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)]
    (w : I → ℝ) (D : (Σ i, X i) → (Σ i, X i) → ℝ≥0∞)
    (hle : ∀ i (x y : X i), D ⟨i, x⟩ ⟨i, y⟩ ≤ ENNReal.ofReal (w i * dist x y))
    (a b : Σ i, X i) : D a b ≤ unionEDist w a b := by
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  by_cases hij : i = j
  · subst j
    simpa [unionEDist] using hle i x y
  · simp [unionEDist, hij]

theorem chainEDist_self {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] (w : I → ℝ)
    (r : (Σ i, X i) → (Σ i, X i) → Prop) (a : Σ i, X i) : chainEDist w r a a = 0 := by
  apply le_antisymm
  · unfold chainEDist
    refine iInf_le_of_le 0 <| iInf_le_of_le (fun _ => a) <| iInf_le_of_le (fun _ => a) <|
      iInf_le_of_le ⟨rfl, rfl, by simp⟩ ?_
    simp [unionEDist]
  · exact bot_le

theorem chainEDist_le_dist {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] (w : I → ℝ)
    (r : (Σ i, X i) → (Σ i, X i) → Prop) (i : I) (x y : X i) :
    chainEDist w r ⟨i, x⟩ ⟨i, y⟩ ≤ ENNReal.ofReal (w i * dist x y) := by
  unfold chainEDist
  refine iInf_le_of_le 0 <| iInf_le_of_le (fun _ => ⟨i, x⟩) <|
    iInf_le_of_le (fun _ => ⟨i, y⟩) <| iInf_le_of_le ⟨rfl, rfl, by simp⟩ ?_
  simp [unionEDist]

theorem chainEDist_eq_zero_of_rel {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)]
    (w : I → ℝ) {r : (Σ i, X i) → (Σ i, X i) → Prop} {a b : Σ i, X i} (h : r a b) :
    chainEDist w r a b = 0 := by
  apply le_antisymm
  · unfold chainEDist
    let p : ℕ → Σ i, X i := fun n => if n = 0 then a else b
    refine iInf_le_of_le 1 <| iInf_le_of_le p <| iInf_le_of_le p <|
      iInf_le_of_le ⟨by simp [p], by simp [p], by intro i hi; interval_cases i; simpa [p] using h⟩ ?_
    simp [p, unionEDist]
  · exact bot_le

/-- The chain distance is the largest one bounded by the distances of the summands and vanishing on
the related pairs. -/
theorem le_chainEDist {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] (w : I → ℝ)
    (r : (Σ i, X i) → (Σ i, X i) → Prop) (D : (Σ i, X i) → (Σ i, X i) → ℝ≥0∞)
    (htri : ∀ a b c, D a c ≤ D a b + D b c)
    (hle : ∀ i (x y : X i), D ⟨i, x⟩ ⟨i, y⟩ ≤ ENNReal.ofReal (w i * dist x y))
    (hr : ∀ a b, r a b → D a b = 0) (a b : Σ i, X i) : D a b ≤ chainEDist w r a b := by
  unfold chainEDist
  refine le_iInf fun k => le_iInf fun p => le_iInf fun q => le_iInf fun hchain => ?_
  induction k generalizing a b with
  | zero =>
      rcases hchain with ⟨rfl, rfl, _⟩
      simpa using le_unionEDist w D hle (p 0) (q 0)
  | succ k ih =>
      have hfirst : D a (q k) ≤ ∑ i ∈ Finset.range (k + 1), unionEDist w (p i) (q i) :=
        ih a (q k) ⟨hchain.1, rfl, fun i hi => hchain.2.2 i (Nat.lt_succ_of_lt hi)⟩
      have hlast : D (q k) b ≤ unionEDist w (p (k + 1)) (q (k + 1)) := by
        calc
          D (q k) b = D (q k) (q (k + 1)) := by rw [hchain.2.1]
          _ ≤ D (q k) (p (k + 1)) + D (p (k + 1)) (q (k + 1)) := htri _ _ _
          _ = D (p (k + 1)) (q (k + 1)) := by rw [hr _ _ (hchain.2.2 k (Nat.lt_succ_self k)),
            zero_add]
          _ ≤ unionEDist w (p (k + 1)) (q (k + 1)) := le_unionEDist w D hle _ _
      rw [Finset.sum_range_succ]
      exact (htri a (q k) b).trans (add_le_add hfirst hlast)

private theorem chainEDist_mono_rel {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)]
    (w : I → ℝ) {r r' : (Σ i, X i) → (Σ i, X i) → Prop}
    (h : ∀ a b, r a b → r' a b) (a b : Σ i, X i) :
    chainEDist w r' a b ≤ chainEDist w r a b := by
  unfold chainEDist
  refine le_iInf fun k => le_iInf fun p => le_iInf fun q => le_iInf fun hchain => ?_
  refine iInf_le_of_le k <| iInf_le_of_le p <| iInf_le_of_le q <|
    iInf_le_of_le ⟨hchain.1, hchain.2.1, fun i hi => h _ _ (hchain.2.2 i hi)⟩ le_rfl

private theorem chainEDist_comm_le {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)]
    (w : I → ℝ) {r : (Σ i, X i) → (Σ i, X i) → Prop}
    (hr : ∀ a b, r a b → r b a) (a b : Σ i, X i) :
    chainEDist w r b a ≤ chainEDist w r a b := by
  unfold chainEDist
  refine le_iInf fun k => le_iInf fun p => le_iInf fun q => le_iInf fun hchain => ?_
  let P : ℕ → Σ i, X i := fun i => q (k - i)
  let Q : ℕ → Σ i, X i := fun i => p (k - i)
  refine iInf_le_of_le k <| iInf_le_of_le P <| iInf_le_of_le Q <| iInf_le_of_le ⟨?_, ?_, ?_⟩ ?_
  · simpa [P] using hchain.2.1
  · simpa [Q] using hchain.1
  · intro i hi
    have hj : k - (i + 1) < k := by omega
    have horig := hchain.2.2 (k - (i + 1)) hj
    have hidx : k - (i + 1) + 1 = k - i := by omega
    rw [hidx] at horig
    exact hr _ _ horig
  · exact le_of_eq (by
      calc
        _ = ∑ i ∈ Finset.range (k + 1), unionEDist w (q (k - i)) (p (k - i)) := rfl
        _ = ∑ i ∈ Finset.range (k + 1), unionEDist w (q i) (p i) := by
          simpa using Finset.sum_range_reflect (fun i => unionEDist w (q i) (p i)) (k + 1)
        _ = ∑ i ∈ Finset.range (k + 1), unionEDist w (p i) (q i) := by
          apply Finset.sum_congr rfl
          intro i _
          exact unionEDist_comm w _ _)

theorem chainEDist_anti {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] (w : I → ℝ)
    {r r' : (Σ i, X i) → (Σ i, X i) → Prop} (h : ∀ a b, r a b → r' a b) (a b : Σ i, X i) :
    chainEDist w r' a b ≤ chainEDist w r a b :=
  chainEDist_mono_rel w h a b

theorem chainEDist_comm {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] (w : I → ℝ)
    {r : (Σ i, X i) → (Σ i, X i) → Prop} (hr : ∀ a b, r a b → r b a) (a b : Σ i, X i) :
    chainEDist w r a b = chainEDist w r b a :=
  le_antisymm (chainEDist_comm_le w hr b a) (chainEDist_comm_le w hr a b)


theorem chainEDist_triangle {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] {w : I → ℝ}
    (_hw : ∀ i, 0 ≤ w i) (r : (Σ i, X i) → (Σ i, X i) → Prop) (a b c : Σ i, X i) :
    chainEDist w r a c ≤ chainEDist w r a b + chainEDist w r b c := by
  classical
  unfold chainEDist
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun k => le_iInf fun p => le_iInf fun q => le_iInf fun h₁ =>
    le_iInf fun l => le_iInf fun p' => le_iInf fun q' => le_iInf fun h₂ => ?_
  let P : ℕ → Σ i, X i := fun i => if i < l then p' i else if i = l then p' l else p (i - l)
  let Q : ℕ → Σ i, X i := fun i => if i < l then q' i else q (i - l)
  have hP : P 0 = a := by
    rcases l with _ | l <;> simpa [P] using h₂.1
  have hQ : Q (l + k) = c := by simp [Q, h₁.2.1]
  have hrel : ∀ i < l + k, r (Q i) (P (i + 1)) := by
    intro i hi
    by_cases hil : i < l
    · have hi₂ := h₂.2.2 i hil
      by_cases hil' : i + 1 < l
      · simpa [P, Q, hil, hil'] using hi₂
      · have heq : i + 1 = l := by omega
        simp [P, Q, hil, heq]
        simpa [heq] using hi₂
    · have hi₁ := h₁.2.2 (i - l) (by omega)
      simp [P, Q, hil, show ¬i + 1 < l by omega, show i + 1 ≠ l by omega]
      convert hi₁ using 2
      all_goals omega
  refine iInf_le_of_le (l + k) <| iInf_le_of_le P <| iInf_le_of_le Q <|
    iInf_le_of_le ⟨hP, hQ, hrel⟩ ?_
  have hmerge : unionEDist w (p' l) (q 0) ≤
      unionEDist w (p' l) (q' l) + unionEDist w (p 0) (q 0) := by
    calc
      unionEDist w (p' l) (q 0) ≤ unionEDist w (p' l) (q' l) + unionEDist w (q' l) (q 0) :=
        unionEDist_triangle w _ _ _
      _ = unionEDist w (p' l) (q' l) + unionEDist w (p 0) (q 0) := by
        rw [h₂.2.1, h₁.1]
  calc
    (∑ i ∈ Finset.range (l + k + 1), unionEDist w (P i) (Q i)) =
        (∑ i ∈ Finset.range l, unionEDist w (p' i) (q' i)) +
          (unionEDist w (p' l) (q 0) +
            ∑ i ∈ Finset.range k, unionEDist w (p (i + 1)) (q (i + 1))) := by
      rw [show l + k + 1 = l + (k + 1) by omega, Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        simp [P, Q, Finset.mem_range.mp hi]
      · conv_lhs => rw [Finset.sum_range_succ', add_comm]
        congr 1
        · simp [P, Q]
        · apply Finset.sum_congr rfl
          intro i _
          simp [P, Q, show ¬l + (i + 1) < l by omega]
    _ ≤ (∑ i ∈ Finset.range l, unionEDist w (p' i) (q' i)) +
        ((unionEDist w (p' l) (q' l) + unionEDist w (p 0) (q 0)) +
          ∑ i ∈ Finset.range k, unionEDist w (p (i + 1)) (q (i + 1))) := by
      exact add_le_add le_rfl (add_le_add hmerge le_rfl)
    _ = _ := by rw [Finset.sum_range_succ, Finset.sum_range_succ']; ac_rfl

theorem chainEDist_ne_top {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) {r : (Σ i, X i) → (Σ i, X i) → Prop} (hr : ∀ a b, r a b → r b a)
    (hconn : ∀ i j, Relation.EqvGen (fun i j => ∃ x y, r ⟨i, x⟩ ⟨j, y⟩) i j) (a b : Σ i, X i) :
    chainEDist w r a b ≠ ⊤ := by
  let S := fun i j => ∃ x y, r ⟨i, x⟩ ⟨j, y⟩
  have hsame : ∀ i (x y : X i), chainEDist w r ⟨i, x⟩ ⟨i, y⟩ ≠ ⊤ := by
    intro i x y
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (chainEDist_le_dist w r i x y)
  have hrel : ∀ i j, S i j → ∀ (x : X i) (y : X j),
      chainEDist w r ⟨i, x⟩ ⟨j, y⟩ ≠ ⊤ := by
    rintro i j ⟨u, v, huv⟩ x y
    refine ne_top_of_le_ne_top
      (b := chainEDist w r ⟨i, x⟩ ⟨i, u⟩ + chainEDist w r ⟨i, u⟩ ⟨j, v⟩ +
        chainEDist w r ⟨j, v⟩ ⟨j, y⟩) ?_ ?_
    · exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
        ⟨hsame i x u, by simp [chainEDist_eq_zero_of_rel w huv]⟩, hsame j v y⟩
    · calc
        chainEDist w r ⟨i, x⟩ ⟨j, y⟩ ≤
            chainEDist w r ⟨i, x⟩ ⟨i, u⟩ + chainEDist w r ⟨i, u⟩ ⟨j, y⟩ :=
          chainEDist_triangle hw r _ _ _
        _ ≤ (chainEDist w r ⟨i, x⟩ ⟨i, u⟩ + chainEDist w r ⟨i, u⟩ ⟨j, v⟩) +
            chainEDist w r ⟨j, v⟩ ⟨j, y⟩ := by
          simpa [add_assoc] using
            add_le_add (le_refl (chainEDist w r ⟨i, x⟩ ⟨i, u⟩))
              (chainEDist_triangle hw r ⟨i, u⟩ ⟨j, v⟩ ⟨j, y⟩)
  have hall : ∀ i j, Relation.EqvGen S i j →
      ((∀ (x : X i) (y : X j), chainEDist w r ⟨i, x⟩ ⟨j, y⟩ ≠ ⊤) ∧
        (Nonempty (X i) ↔ Nonempty (X j))) := by
    intro i j hij
    induction hij with
    | rel i j h =>
        refine ⟨hrel i j h, ?_⟩
        rcases h with ⟨x, y, _⟩
        exact iff_of_true ⟨x⟩ ⟨y⟩
    | refl i => exact ⟨hsame i, Iff.rfl⟩
    | symm i j _ ih =>
        refine ⟨fun x y => ?_, ih.2.symm⟩
        rw [chainEDist_comm w hr]
        exact ih.1 y x
    | trans i j k _ _ hij hjk =>
        constructor
        · intro x z
          let y : X j := (hij.2.1 ⟨x⟩).some
          exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hij.1 x y, hjk.1 y z⟩)
            (chainEDist_triangle hw r ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩)
        · exact hij.2.trans hjk.2
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  exact (hall i j (hconn i j)).1 x y

private theorem unionEDist_retraction_le {I : Type*} {X : I → Type*}
    [∀ i, PseudoMetricSpace (X i)] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (ρ : ∀ i, X i → X i)
    (hρ : ∀ i x y, dist (ρ i x) (ρ i y) ≤ dist x y) (a b : Σ i, X i) :
    unionEDist w ⟨a.1, ρ a.1 a.2⟩ ⟨b.1, ρ b.1 b.2⟩ ≤ unionEDist w a b := by
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  by_cases hij : i = j
  · subst j
    simp only [unionEDist, ↓reduceDIte]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hρ i x y) (hw i))
  · simp [unionEDist, hij]

private theorem chainEDist_or_eq {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (r : (Σ i, X i) → (Σ i, X i) → Prop) (a b : Σ i, X i) :
    chainEDist w (fun x y => r x y ∨ x = y) a b = chainEDist w r a b := by
  apply le_antisymm
  · exact chainEDist_anti w (fun _ _ h => Or.inl h) a b
  · exact le_chainEDist w (fun x y => r x y ∨ x = y) (chainEDist w r)
      (chainEDist_triangle hw _) (chainEDist_le_dist w _)
      (fun a b h => h.elim (fun hr => chainEDist_eq_zero_of_rel w hr)
        (fun hab => hab ▸ chainEDist_self w r a)) a b

/-- Effect of contractions that move every point by at most `ε`. -/
theorem chainEDist_le_of_retraction {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {r r' : (Σ i, X i) → (Σ i, X i) → Prop} (ρ : ∀ i, X i → X i)
    (hρ : ∀ i x y, dist (ρ i x) (ρ i y) ≤ dist x y) {ε : ℝ} (hε : ∀ i x, w i * dist x (ρ i x) ≤ ε)
    (hr : ∀ i j x y, r ⟨i, x⟩ ⟨j, y⟩ → r' ⟨i, ρ i x⟩ ⟨j, ρ j y⟩ ∨
      (⟨i, ρ i x⟩ : Σ i, X i) = ⟨j, ρ j y⟩) (a b : Σ i, X i) :
    chainEDist w r' a b ≤ chainEDist w r a b + ENNReal.ofReal (2 * ε) := by
  let s := fun x y => r' x y ∨ x = y
  let ρu : (Σ i, X i) → Σ i, X i := fun x => ⟨x.1, ρ x.1 x.2⟩
  have hmap : chainEDist w s (ρu a) (ρu b) ≤ chainEDist w r a b := by
    unfold chainEDist
    refine le_iInf fun k => le_iInf fun p => le_iInf fun q => le_iInf fun hchain => ?_
    refine iInf_le_of_le k <| iInf_le_of_le (fun i => ρu (p i)) <|
      iInf_le_of_le (fun i => ρu (q i)) <| iInf_le_of_le ⟨?_, ?_, ?_⟩ ?_
    · simp [ρu, hchain.1]
    · simp [ρu, hchain.2.1]
    · intro i hi
      rcases hpi : p (i + 1) with ⟨m, x⟩
      rcases hqi : q i with ⟨n, y⟩
      simp only [ρu, hpi, hqi]
      exact hr n m y x (by simpa [hpi, hqi] using hchain.2.2 i hi)
    · apply Finset.sum_le_sum
      intro i _
      exact unionEDist_retraction_le hw ρ hρ (p i) (q i)
  have hstart : ∀ x : Σ i, X i, chainEDist w s x (ρu x) ≤ ENNReal.ofReal ε := by
    rintro ⟨i, x⟩
    exact (chainEDist_le_dist w s i x (ρ i x)).trans
      (ENNReal.ofReal_le_ofReal (hε i x))
  have hend : ∀ x : Σ i, X i, chainEDist w s (ρu x) x ≤ ENNReal.ofReal ε := by
    rintro ⟨i, x⟩
    exact (chainEDist_le_dist w s i (ρ i x) x).trans
      (ENNReal.ofReal_le_ofReal (by simpa [dist_comm] using hε i x))
  have hε0 : 0 ≤ ε := (mul_nonneg (hw a.1) dist_nonneg).trans (hε a.1 a.2)
  calc
    chainEDist w r' a b = chainEDist w s a b := (chainEDist_or_eq hw r' a b).symm
    _ ≤ chainEDist w s a (ρu a) + chainEDist w s (ρu a) b := chainEDist_triangle hw s _ _ _
    _ ≤ chainEDist w s a (ρu a) +
        (chainEDist w s (ρu a) (ρu b) + chainEDist w s (ρu b) b) :=
      add_le_add le_rfl (chainEDist_triangle hw s _ _ _)
    _ = (chainEDist w s a (ρu a) + chainEDist w s (ρu a) (ρu b)) +
        chainEDist w s (ρu b) b := by rw [add_assoc]
    _ ≤ (ENNReal.ofReal ε + chainEDist w r a b) + ENNReal.ofReal ε :=
      add_le_add (add_le_add (hstart a) hmap) (hend b)
    _ = chainEDist w r a b + ENNReal.ofReal (2 * ε) := by
      rw [two_mul, ENNReal.ofReal_add hε0 hε0]
      ac_rfl

end PreferentialAttachmentSeed
