/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Defs
public import PreferentialAttachmentSeed.Proofs.Bridge
public import PreferentialAttachmentSeed.Proofs.Recurrence
public import PreferentialAttachmentSeed.Proofs.Moments
public import PreferentialAttachmentSeed.Proofs.Martingales
public import PreferentialAttachmentSeed.Proofs.SeedMetric

/-!
# Influence of the seed: statements of Section 2

Theorem 1, Proposition 5, Lemma 6, Corollary 7, Lemma 8 and Lemma 9. `PolylogLe a b` is the relation
`a_n ≪ b_n`: for some `C > 0` and some real `γ`, `|a_n| ≤ C (log n)^γ |b_n|` for `n` large enough.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open BGW.RandomGrowth
open scoped ENNReal NNReal BGW.RandomGrowth

namespace PreferentialAttachmentSeed

/-- The two descriptions of the model agree: the tree with `|S| + k` vertices of the process has the
law `lpamLaw`. This is not a numbered result of the paper. -/
theorem lpamProcess_map_eval (S : FiniteGraph) (k : ℕ) :
    (lpamProcess S).map (fun ω => ω k) = (S.lpamLaw (S.size + k)).toMeasure := by
  exact lpamProcess_map_eval_proof S k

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
  exact theorem1_of proposition5_proof lpamProcess_map_eval_proof lpamProcess_isTree_size
    memLp_coordinate

/-- **Proposition 5.** There are constants `c_n(τ, σ)`, zero unless `σ ≼ τ`, with `c_n(τ, τ) > 0` for
`n ≥ 2`, such that for every seed `S` with at least two vertices and every decorated tree `τ` the
process `∑_σ c_n(τ, σ) D_σ(T_n^{(S)})` is a martingale bounded in `L²`. The constants do not depend
on the seed. The martingale property holds for the filtration of the trees up to isomorphism and for
the larger filtration of the labelled trees. -/
theorem proposition5 :
    ∃ c : ℕ → DecoratedTree → DecoratedTree →₀ ℝ,
      (∀ n τ σ, c n τ σ ≠ 0 → σ ≤ τ) ∧
      (∀ n τ, 2 ≤ n → 0 < c n τ τ) ∧
      ∀ S : FiniteGraph, S.IsTree → 2 ≤ S.size → ∀ τ,
        Martingale (decoratedCombination c τ S) classFiltration (lpamProcess S) ∧
        Martingale (decoratedCombination c τ S) labelledFiltration (lpamProcess S) ∧
        ∃ R : ℝ≥0, ∀ k, eLpNorm (decoratedCombination c τ S k) 2 (lpamProcess S) ≤ R := by
  exact proposition5_proof

/-- **Lemma 6.** There are nonnegative constants `c(τ, σ)`, zero unless `σ ≺ τ`, such that for every
seed `S` with at least two vertices, every decorated tree `τ` with `w(τ) > 1` and every
`n = |S| + k`, the conditional expectation of `D_τ(T_{n+1})` given the past is
`(1 + w(τ)/(2n-2)) D_τ(T_n) + (2n-2)⁻¹ ∑_σ c(τ, σ) D_σ(T_n)`. For the one-vertex tree with label one,
`D(T_n) = 2n - 2`. -/
theorem lemma6 :
    (∃ c : DecoratedTree → DecoratedTree →₀ ℝ,
      (∀ τ σ, 0 ≤ c τ σ) ∧
      (∀ τ σ, c τ σ ≠ 0 → σ < τ) ∧
      ∀ S : FiniteGraph, S.IsTree → 2 ≤ S.size → ∀ τ, 1 < τ.weight → ∀ k : ℕ,
        ∀ F ∈ ({classFiltration, labelledFiltration} : Set (Filtration ℕ _)),
          (lpamProcess S)[fun ω => observable τ (ω (k + 1)) | F k] =ᵐ[lpamProcess S]
            fun ω => (1 + (τ.weight : ℝ) / (2 * ((S.size + k : ℕ) : ℝ) - 2)) * observable τ (ω k) +
              (2 * ((S.size + k : ℕ) : ℝ) - 2)⁻¹ * (c τ).sum fun σ a => a * observable σ (ω k)) ∧
    ∀ S : FiniteGraph, S.IsTree → 2 ≤ S.size → ∀ k : ℕ, ∀ᵐ ω ∂(lpamProcess S),
      observable weightOne (ω k) = 2 * ((S.size + k : ℕ) : ℝ) - 2 := by
  exact lemma6_proof

/-- **Corollary 7.** If `w(τ) > 1`, then `n^{w(τ)/2} ≪ E[D_τ(T_n^{(S)})] ≪ n^{w(τ)/2}` for every seed
`S` with at least two vertices. -/
theorem corollary7 (τ : DecoratedTree) (hτ : 1 < τ.weight)
    (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size) :
    PolylogLe (fun n => (n : ℝ) ^ ((τ.weight : ℝ) / 2)) (lpamMean S (observable τ)) ∧
    PolylogLe (lpamMean S (observable τ)) (fun n => (n : ℝ) ^ ((τ.weight : ℝ) / 2)) := by
  exact corollary7_proof τ hτ S hS hS2

/-- **Lemma 8.** If `w(τ) > 1`, then (i) `E[D_τ(T_n)²] ≪ n^{w(τ)}` and
(ii) `E[(D_τ(T_{n+1}) - D_τ(T_n))²] ≪ n^{-3/2} n^{w(τ)}`. -/
theorem lemma8 (τ : DecoratedTree) (hτ : 1 < τ.weight)
    (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size) :
    PolylogLe (lpamMean S fun T => observable τ T ^ 2) (fun n => (n : ℝ) ^ (τ.weight : ℝ)) ∧
    PolylogLe
      (fun n => ∫ ω, (observable τ (ω (n + 1 - S.size)) - observable τ (ω (n - S.size))) ^ 2
        ∂(lpamProcess S))
      (fun n => (n : ℝ) ^ (-(3 / 2) : ℝ) * (n : ℝ) ^ (τ.weight : ℝ)) := by
  exact lemma8_proof τ hτ S hS hS2

/-- **Lemma 9.** For all decorated trees `τ` and `τ'`,
`E[D_{τ, τ'}(T_n)] ≪ E[D_τ(T_n)] E[D_{τ'}(T_n)]`. -/
theorem lemma9 (τ τ' : DecoratedTree)
    (S : FiniteGraph) (hS : S.IsTree) (hS2 : 2 ≤ S.size) :
    PolylogLe (lpamMean S (pairObservable τ τ'))
      (fun n => lpamMean S (observable τ) n * lpamMean S (observable τ') n) := by
  exact lemma9_proof τ τ' S hS hS2

end PreferentialAttachmentSeed
