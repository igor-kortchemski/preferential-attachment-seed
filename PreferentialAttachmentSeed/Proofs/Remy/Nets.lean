/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Remy.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Uniform finite nets in the labelled trees

The vertices of the discrete trees are eventually well approximated by labels in a fixed finite
set.
-/

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.ContinuumTrees.FiniteTree BGW.ContinuumTrees.LeafMeasure BGW.RandomGrowth
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BGW.RandomGrowth
attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.remyStateMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSingletonClass
  BGW.RandomGrowth.remyStateFinite
namespace PreferentialAttachmentSeed.Remy

private theorem exists_net_of_compactSpace {X : Type*} [MetricSpace X] [CompactSpace X]
    (x : ℕ → X) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ j, ∃ i ≤ K, dist (x j) (x i) < ε := by
  obtain ⟨t, ht, htfin, htc⟩ := exists_finite_cover_balls_of_isCompact_closure
    (s := Set.range x)
    (isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)) hε
  let f := Function.invFun x
  have hf {y : X} (hy : y ∈ t) : x (f y) = y := Function.invFun_eq (ht hy)
  refine ⟨htfin.toFinset.sup f, fun j => ?_⟩
  have hj := htc (Set.mem_range_self j)
  simp only [Set.mem_iUnion] at hj
  obtain ⟨y, hy, hjy⟩ := hj
  refine ⟨f y, Finset.le_sup (f := f) (htfin.mem_toFinset.mpr hy), ?_⟩
  rw [hf hy]
  exact hjy

private theorem tendsto_natLog2_div_sqrt :
    Tendsto (fun n : ℕ => (Nat.log2 (n + 1) : ℝ) / Real.sqrt (n + 1)) atTop (𝓝 0) := by
  apply squeeze_zero'
    (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    (Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (Real.log2_le_logb (n + 1)) (Real.sqrt_nonneg _))
  have hshift : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlog := ((isLittleO_log_rpow_atTop (r := (1 : ℝ) / 2) (by norm_num)).comp_tendsto
    hshift).tendsto_div_nhds_zero.div_const (Real.log 2)
  simpa only [Nat.cast_add, Nat.cast_one, Real.sqrt_eq_rpow, Real.logb, div_div,
    Function.comp_apply, zero_div, mul_comm (Real.log 2)] using hlog

/-- A fixed finite set of labels is eventually an arbitrarily fine net in all the
vertices of the discrete trees. -/
theorem exists_uniform_net {X : Type*} [MetricSpace X] [CompactSpace X] (x : ℕ → X) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (ω : (n : ℕ) → Marchal.State (n + 1))
    (hω : ∀ n, (ω n).IsBinary)
    (hnear : ∀ {k : ℕ} (T : Marchal.LTree (k + 1)),
      (∀ v, T.G.degree v = 1 ∨ T.G.degree v = 3) → ∀ v : Fin T.m,
        ∃ i ≤ k + 1, 2 ^ T.G.dist v (remyLabels T i) ≤ k + 1)
    (h : ∀ᶠ n in atTop, ∀ i j, i ≤ n + 1 → j ≤ n + 1 →
      scaledDist ω n i j ≤ 4 * dist (x i) (x j) + δ n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ K in atTop, ∀ n, K ≤ n + 1 → ∀ v : Fin (remyRep (ω n)).m, ∃ i ≤ K,
      ((remyRep (ω n)).G.dist v (remyLabels (remyRep (ω n)) i) : ℝ) / Real.sqrt (n + 1) ≤ ε := by
  obtain ⟨C, hC⟩ := exists_net_of_compactSpace x (show 0 < ε / 16 by positivity)
  have hlarge : ∀ᶠ n in atTop,
      (∀ i j, i ≤ n + 1 → j ≤ n + 1 →
        scaledDist ω n i j ≤ 4 * dist (x i) (x j) + δ n) ∧
      δ n < ε / 4 ∧ (Nat.log2 (n + 1) : ℝ) / Real.sqrt (n + 1) < ε / 2 := by
    filter_upwards [h, hδ.eventually (Iio_mem_nhds (show 0 < ε / 4 by positivity)),
      tendsto_natLog2_div_sqrt.eventually
        (Iio_mem_nhds (show 0 < ε / 2 by positivity))] with n hn hδn hlogn
    exact ⟨hn, hδn, hlogn⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlarge
  filter_upwards [eventually_ge_atTop (max (N + 1) C)] with K hK
  intro n hKn v
  have hnN : N ≤ n := by omega
  obtain ⟨hdist, hδn, hlogn⟩ := hN n hnN
  have hbinary : ∀ u, (remyRep (ω n)).G.degree u = 1 ∨
      (remyRep (ω n)).G.degree u = 3 := by
    have hs := hω n
    rw [← Quotient.out_eq (ω n)] at hs
    exact hs
  obtain ⟨j, hjn, hjpow⟩ := hnear (remyRep (ω n)) hbinary v
  obtain ⟨i, hiC, hij⟩ := hC j
  have hiK : i ≤ K := hiC.trans (le_max_right _ _ |>.trans hK)
  refine ⟨i, hiK, ?_⟩
  have hjlog : (remyRep (ω n)).G.dist v (remyLabels (remyRep (ω n)) j) ≤
      Nat.log2 (n + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by norm_num) hjpow
  have hlabel : ((remyRep (ω n)).G.dist (remyLabels (remyRep (ω n)) j)
      (remyLabels (remyRep (ω n)) i) : ℝ) / Real.sqrt (n + 1) ≤
      4 * dist (x j) (x i) + δ n := by
    simpa only [scaledDist, stateDist, treeDist] using hdist j i hjn (hiK.trans hKn)
  calc
    ((remyRep (ω n)).G.dist v (remyLabels (remyRep (ω n)) i) : ℝ) /
        Real.sqrt (n + 1) ≤
      (((remyRep (ω n)).G.dist v (remyLabels (remyRep (ω n)) j) +
        (remyRep (ω n)).G.dist (remyLabels (remyRep (ω n)) j)
          (remyLabels (remyRep (ω n)) i) : ℕ) : ℝ) / Real.sqrt (n + 1) := by
            gcongr
            exact (remyRep (ω n)).tree.connected.dist_triangle
    _ = ((remyRep (ω n)).G.dist v (remyLabels (remyRep (ω n)) j) : ℝ) /
        Real.sqrt (n + 1) +
      ((remyRep (ω n)).G.dist (remyLabels (remyRep (ω n)) j)
        (remyLabels (remyRep (ω n)) i) : ℝ) / Real.sqrt (n + 1) := by
          rw [Nat.cast_add, add_div]
    _ ≤ (Nat.log2 (n + 1) : ℝ) / Real.sqrt (n + 1) +
        (4 * dist (x j) (x i) + δ n) := by
          exact add_le_add
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjlog) (Real.sqrt_nonneg _)) hlabel
    _ ≤ ε / 2 + (4 * (ε / 16) + ε / 4) := by linarith
    _ = ε := by ring

end PreferentialAttachmentSeed.Remy
