/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Remy.Defs
public import Mathlib.Topology.MetricSpace.Gluing

/-!
# Marked Gromov--Hausdorff bounds from finite nets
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

/-- Finite nets with bounded distance-matrix distortion give a marked Gromov--Hausdorff
bound. -/
theorem markedGHDist_le_of_nets {X Y : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (x : ℕ → X) (y : ℕ → Y) (k K : ℕ) (hk : k ≤ K)
    {r η : ℝ} (hη : 0 < η) (hx : ∀ z, ∃ i ≤ K, dist z (x i) ≤ r)
    (hy : ∀ z, ∃ i ≤ K, dist z (y i) ≤ r)
    (hxy : ∀ i ≤ K, ∀ j ≤ K, |dist (x i) (x j) - dist (y i) (y j)| ≤ 2 * η) :
    markedGHDist k x y ≤ r + η := by
  have hr : 0 ≤ r := by
    obtain ⟨i, hi, hxi⟩ := hx (x 0)
    exact dist_nonneg.trans hxi
  let p : Fin (K + 1) → X := fun i => x i
  let q : Fin (K + 1) → Y := fun i => y i
  let m : MetricSpace (X ⊕ Y) := Metric.glueMetricApprox p q η hη fun i j =>
    hxy i (Nat.lt_succ_iff.mp i.isLt) j (Nat.lt_succ_iff.mp j.isLt)
  let C : BGW.MetricMeasure.GHPCoupling X Y :=
    ⟨X ⊕ Y, m, Sum.inl, Sum.inr,
      Isometry.of_dist_eq fun _ _ => rfl, Isometry.of_dist_eq fun _ _ => rfl⟩
  have hpq (i : Fin (K + 1)) : dist (C.left (x i)) (C.right (y i)) = η :=
    Metric.glueDist_glued_points p q η i
  apply (markedGHDist_le k C x y).trans
  apply (markedCouplingCost_le_iff k C x y).2
  constructor
  · apply Metric.hausdorffDist_le_of_mem_dist (add_nonneg hr hη.le)
    · rintro _ ⟨z, rfl⟩
      obtain ⟨i, hi, hzi⟩ := hx z
      refine ⟨C.right (y i), Set.mem_range_self _, ?_⟩
      calc
        dist (C.left z) (C.right (y i)) ≤
            dist (C.left z) (C.left (x i)) + dist (C.left (x i)) (C.right (y i)) :=
          dist_triangle _ _ _
        _ = dist z (x i) + η := by rw [C.left_isometry.dist_eq, hpq ⟨i, Nat.lt_succ_of_le hi⟩]
        _ ≤ r + η := add_le_add hzi le_rfl
    · rintro _ ⟨z, rfl⟩
      obtain ⟨i, hi, hzi⟩ := hy z
      refine ⟨C.left (x i), Set.mem_range_self _, ?_⟩
      rw [dist_comm]
      calc
        dist (C.left (x i)) (C.right z) ≤
            dist (C.left (x i)) (C.right (y i)) + dist (C.right (y i)) (C.right z) :=
          dist_triangle _ _ _
        _ = η + dist (y i) z := by
          rw [hpq ⟨i, Nat.lt_succ_of_le hi⟩, C.right_isometry.dist_eq]
        _ ≤ r + η := by rw [dist_comm (y i) z]; linarith
  · intro i
    have hi : (i : ℕ) ≤ K := (Nat.lt_succ_iff.mp i.isLt).trans hk
    exact (hpq ⟨i, Nat.lt_succ_of_le hi⟩).le.trans (le_add_of_nonneg_left hr)

end PreferentialAttachmentSeed.Remy
