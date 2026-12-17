/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Remy.Defs
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Full binary plane trees

Leaf enumeration, counting, graph distances, and contour times for full binary plane trees.
-/

@[expose] public section

open BGW BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.PlaneTree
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

/-- The leaves of a two-child node are the prefixed leaves of its children, from left to right. -/
private theorem leafAddrs_node_pair (l r : PlaneTree) :
    leafAddrs (PlaneTree.node [l, r]) =
      (leafAddrs l).map (fun u => 0 :: u) ++ (leafAddrs r).map (fun u => 1 :: u) := by
  classical
  simp [leafAddrs, PlaneTree.IsVertex, IsLeafAddr, PlaneTree.fringe?,
    List.filter_map, Function.comp_def]

/-- A singleton plane tree has exactly one leaf. -/
theorem numLeaves_leaf : numLeaves PlaneTree.leaf = 1 := by
  classical
  simp [numLeaves, leafAddrs, IsLeafAddr, PlaneTree.IsVertex]

/-- The number of leaves of a two-child node is the sum of those of its children. -/
theorem numLeaves_node_pair (l r : PlaneTree) :
    numLeaves (PlaneTree.node [l, r]) = numLeaves l + numLeaves r := by
  simp [numLeaves, leafAddrs_node_pair]


/-- The leaves in the left child keep their rank and acquire address prefix `0`. -/
theorem leafVertex_node_left {l r : PlaneTree} {j : ℕ} (hj : j < numLeaves l) :
    (leafVertex (PlaneTree.node [l, r]) j).val = 0 :: (leafVertex l j).val := by
  have hj' : j < numLeaves (PlaneTree.node [l, r]) := by
    rw [numLeaves_node_pair]
    omega
  rw [leafVertex_val _ hj', leafVertex_val l hj]
  simp only [leafAddrs_node_pair]
  rw [List.getElem_append_left (by simpa [numLeaves] using hj)]
  simp only [List.getElem_map]
  exact congrArg (List.cons 0) (getElem_congr_idx (c := leafAddrs l) (i := j) (j := j) rfl)

/-- The leaves in the right child are shifted by the left leaf count and acquire prefix `1`. -/
theorem leafVertex_node_right {l r : PlaneTree} {j : ℕ} (hj : j < numLeaves r) :
    (leafVertex (PlaneTree.node [l, r]) (numLeaves l + j)).val =
      1 :: (leafVertex r j).val := by
  have hj' : numLeaves l + j < numLeaves (PlaneTree.node [l, r]) := by
    rw [numLeaves_node_pair]
    omega
  rw [leafVertex_val _ hj', leafVertex_val r hj]
  simp only [leafAddrs_node_pair]
  simp [numLeaves]
  exact getElem_congr_idx rfl

private theorem idxOf_map_cons (cs : List (List ℕ)) (j : ℕ) (u : List ℕ) :
    (cs.map (List.cons j)).idxOf (j :: u) = cs.idxOf u := by
  induction cs with
  | nil => rfl
  | cons v cs ih => simp [List.idxOf_cons, ih]

private theorem leafIndex_node_left {l r : PlaneTree} {j : ℕ} (hj : j < numLeaves l) :
    leafIndex (PlaneTree.node [l, r]) j = 1 + leafIndex l j := by
  rw [leafIndex, leafVertex_node_left hj, PlaneTree.vertices_node]
  simp only [List.mapIdx_cons, List.mapIdx_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, Nat.zero_add]
  rw [List.idxOf_cons_ne _ (by simp)]
  rw [List.idxOf_append_of_mem (List.mem_map_of_mem
    ((PlaneTree.mem_vertices_iff l _).mpr (leafVertex l j).property)), idxOf_map_cons]
  simp only [leafIndex]
  omega

private theorem leafIndex_node_right {l r : PlaneTree} {j : ℕ} (hj : j < numLeaves r) :
    leafIndex (PlaneTree.node [l, r]) (numLeaves l + j) =
      1 + l.size + leafIndex r j := by
  rw [leafIndex, leafVertex_node_right hj, PlaneTree.vertices_node]
  simp only [List.mapIdx_cons, List.mapIdx_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, Nat.zero_add]
  rw [List.idxOf_cons_ne _ (by simp)]
  have hnot : 1 :: (leafVertex r j).val ∉ l.vertices.map (List.cons 0) := by
    intro h
    obtain ⟨u, _, hu⟩ := List.mem_map.mp h
    exact Nat.zero_ne_one (List.cons.inj hu).1
  rw [List.idxOf_append_of_notMem hnot, List.length_map, PlaneTree.length_vertices,
    idxOf_map_cons]
  simp only [leafIndex]
  omega

/-- A full binary tree with `m` leaves has `2 * m - 1` vertices, in addition-only form. -/
theorem FullBinary.size_add_one {t : PlaneTree} (ht : FullBinary t) :
    t.size + 1 = 2 * numLeaves t := by
  induction ht with
  | leaf => simp [numLeaves_leaf]
  | node hl hr ihl ihr =>
      simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, numLeaves_node_pair]
      omega

/-- The DFS index of the `j`-th leaf differs from `2 * j` by at most its depth. -/
private theorem FullBinary.leafIndex_bounds {t : PlaneTree} (ht : FullBinary t)
    {j : ℕ} (hj : j < numLeaves t) :
    2 * j ≤ leafIndex t j ∧
      leafIndex t j ≤ 2 * j + (leafVertex t j).val.length := by
  induction ht generalizing j with
  | leaf =>
      rw [numLeaves_leaf] at hj
      have hj0 : j = 0 := by omega
      subst j
      have hval : (leafVertex PlaneTree.leaf 0).val = [] := by
        rw [leafVertex_val _ (by simp [numLeaves_leaf])]
        simp [leafAddrs, IsLeafAddr, PlaneTree.IsVertex]
      simp [leafIndex, hval]
  | @node l r hl hr ihl ihr =>
      rw [numLeaves_node_pair] at hj
      by_cases hleft : j < numLeaves l
      · have h := ihl hleft
        rw [leafIndex_node_left hleft, leafVertex_node_left hleft]
        simp only [List.length_cons]
        omega
      · let j' := j - numLeaves l
        have hj' : j' < numLeaves r := by dsimp [j']; omega
        have hjeq : numLeaves l + j' = j := by dsimp [j']; omega
        have h := ihr hj'
        have hsize := hl.size_add_one
        rw [← hjeq, leafIndex_node_right hj', leafVertex_node_right hj']
        simp only [List.length_cons]
        omega


private def toBinary : PlaneTree → BinaryTree Unit :=
  PlaneTree.fold fun ts =>
    match ts with
    | [l, r] => BinaryTree.node () l r
    | _ => BinaryTree.nil

private def ofBinary : BinaryTree Unit → PlaneTree
  | .nil => PlaneTree.leaf
  | .node _ l r => PlaneTree.node [ofBinary l, ofBinary r]

private theorem toBinary_node_pair (l r : PlaneTree) :
    toBinary (PlaneTree.node [l, r]) = BinaryTree.node () (toBinary l) (toBinary r) := by
  simp only [toBinary, PlaneTree.fold_node, List.map_cons, List.map_nil]

private theorem ofBinary_fullBinary (b : BinaryTree Unit) : FullBinary (ofBinary b) := by
  induction b using BinaryTree.unitRecOn with
  | base => exact FullBinary.leaf
  | ind l r hl hr => exact FullBinary.node hl hr

private theorem numLeaves_ofBinary (b : BinaryTree Unit) :
    numLeaves (ofBinary b) = BinaryTree.numLeaves b := by
  induction b using BinaryTree.unitRecOn with
  | base => exact numLeaves_leaf
  | ind l r hl hr =>
      rw [ofBinary, numLeaves_node_pair, hl, hr]
      rfl

private theorem numNodes_add_one (b : BinaryTree Unit) :
    b.numNodes + 1 = BinaryTree.numLeaves b := by
  induction b using BinaryTree.unitRecOn with
  | base => rfl
  | ind l r hl hr => simp only [BinaryTree.numNodes, BinaryTree.numLeaves] at *; omega

private theorem ofBinary_toBinary {t : PlaneTree} (ht : FullBinary t) :
    ofBinary (toBinary t) = t := by
  induction ht with
  | leaf => rfl
  | @node l r hl hr ihl ihr =>
      rw [toBinary_node_pair]
      simp only [ofBinary, ihl, ihr]

private theorem toBinary_ofBinary (b : BinaryTree Unit) : toBinary (ofBinary b) = b := by
  induction b using BinaryTree.unitRecOn with
  | base => rfl
  | ind l r hl hr =>
      rw [ofBinary, toBinary_node_pair, hl, hr]

private theorem numNodes_toBinary {t : PlaneTree} (ht : FullBinary t) :
    (toBinary t).numNodes + 1 = numLeaves t := by
  induction ht with
  | leaf => exact numLeaves_leaf.symm
  | @node l r hl hr ihl ihr =>
      rw [toBinary_node_pair, numLeaves_node_pair]
      simp only [BinaryTree.numNodes]
      omega

private def fullBinaryEquiv (k : ℕ) :
    {t : PlaneTree // FullBinary t ∧ numLeaves t = k + 1} ≃
      {b : BinaryTree Unit // b.numNodes = k} where
  toFun t := ⟨toBinary t.val, by
    have h := numNodes_toBinary t.property.1
    omega⟩
  invFun b := ⟨ofBinary b.val, ofBinary_fullBinary b.val, by
    rw [numLeaves_ofBinary, ← numNodes_add_one, b.property]⟩
  left_inv t := Subtype.ext (ofBinary_toBinary t.property.1)
  right_inv b := Subtype.ext (toBinary_ofBinary b.val)

/-- The number of full binary plane trees with `k + 1` leaves is the `k`-th Catalan number. -/
theorem ncard_fullBinary (k : ℕ) :
    {t : PlaneTree | FullBinary t ∧ numLeaves t = k + 1}.ncard = catalan k := by
  calc
    {t : PlaneTree | FullBinary t ∧ numLeaves t = k + 1}.ncard =
        {b : BinaryTree Unit | b.numNodes = k}.ncard :=
      Set.ncard_congr' (fullBinaryEquiv k)
    _ = (BinaryTree.treesOfNumNodesEq k).card := by
      rw [← BinaryTree.coe_treesOfNumNodesEq, Set.ncard_coe_finset]
    _ = catalan k := BinaryTree.treesOfNumNodesEq_card_eq_catalan k

private theorem graphDist_cons_same (i : ℕ) (u v : List ℕ) :
    graphDist (i :: u) (i :: v) = graphDist u v := by
  simp only [graphDist, lca, eq_self, ite_true, List.length_cons]
  omega

/-- Address form of the descendant-leaf estimate. -/
private theorem FullBinary.exists_leaf_near_addr {t : PlaneTree} (ht : FullBinary t)
    {u : List ℕ} (hu : t.IsVertex u) :
    ∃ j < numLeaves t, 2 ^ (graphDist u (leafVertex t j).val) ≤ numLeaves t := by
  induction ht generalizing u with
  | leaf =>
      cases u with
      | nil =>
          refine ⟨0, by simp [numLeaves_leaf], ?_⟩
          have hval : (leafVertex PlaneTree.leaf 0).val = [] := by
            rw [leafVertex_val _ (by simp [numLeaves_leaf])]
            simp [leafAddrs, IsLeafAddr, PlaneTree.IsVertex]
          simp [hval, numLeaves_leaf]
      | cons i u => simp [PlaneTree.IsVertex, PlaneTree.leaf] at hu
  | @node l r hl hr ihl ihr =>
      cases u with
      | nil =>
          obtain ⟨jl, hjl, hdl⟩ := ihl (PlaneTree.isVertex_nil l)
          obtain ⟨jr, hjr, hdr⟩ := ihr (PlaneTree.isVertex_nil r)
          simp only [graphDist_root] at hdl hdr
          rcases le_total (2 ^ (leafVertex l jl).val.length)
            (2 ^ (leafVertex r jr).val.length) with hpow | hpow
          · refine ⟨jl, by rw [numLeaves_node_pair]; omega, ?_⟩
            rw [leafVertex_node_left hjl, numLeaves_node_pair]
            simp only [graphDist_root, List.length_cons, pow_succ]
            omega
          · refine ⟨numLeaves l + jr, by rw [numLeaves_node_pair]; omega, ?_⟩
            rw [leafVertex_node_right hjr, numLeaves_node_pair]
            simp only [graphDist_root, List.length_cons, pow_succ]
            omega
      | cons i u =>
          cases i with
          | zero =>
              have hu' : l.IsVertex u := by
                simpa [PlaneTree.IsVertex] using hu
              obtain ⟨j, hj, hdist⟩ := ihl hu'
              refine ⟨j, by rw [numLeaves_node_pair]; omega, ?_⟩
              rw [leafVertex_node_left hj, graphDist_cons_same, numLeaves_node_pair]
              exact hdist.trans (by omega)
          | succ i =>
              cases i with
              | zero =>
                  have hu' : r.IsVertex u := by
                    simpa [PlaneTree.IsVertex] using hu
                  obtain ⟨j, hj, hdist⟩ := ihr hu'
                  refine ⟨numLeaves l + j, by rw [numLeaves_node_pair]; omega, ?_⟩
                  rw [leafVertex_node_right hj, graphDist_cons_same, numLeaves_node_pair]
                  exact hdist.trans (by omega)
              | succ i => simp [PlaneTree.IsVertex] at hu

/-- In a full binary tree, every vertex has a leaf whose distance has power at most the leaf count. -/
theorem FullBinary.exists_leaf_near {t : PlaneTree} (ht : FullBinary t) (u : t.Vertex) :
    ∃ j < numLeaves t, 2 ^ (PlaneTree.vertexGraph t).dist u (leafVertex t j) ≤ numLeaves t := by
  simp only [PlaneTree.vertexGraph_dist]
  exact ht.exists_leaf_near_addr u.property


/-- Leaf contour times approximate their normalized leaf ranks. -/
theorem FullBinary.abs_vertexTime_leaf_sub_le {t : PlaneTree} (ht : FullBinary t)
    (hm : 2 ≤ numLeaves t) (j : ℕ) (hj : j < numLeaves t) :
    |(vertexTime t (leafVertex t j) : ℝ) - (j : ℝ) / numLeaves t| ≤
      ((leafVertex t j).val.length : ℝ) / (4 * ((numLeaves t : ℝ) - 1)) +
        1 / ((numLeaves t : ℝ) - 1) := by
  have hN : (0 : ℝ) < numLeaves t := by exact_mod_cast (show 0 < numLeaves t by omega)
  have hD : (0 : ℝ) < (numLeaves t : ℝ) - 1 := by
    have : (0 : ℝ) < ((numLeaves t - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < numLeaves t - 1 by omega)
    simpa only [Nat.cast_sub (by omega : 1 ≤ numLeaves t), Nat.cast_one] using this
  have hdurationNat : t.contour.length - 1 = 4 * (numLeaves t - 1) := by
    rw [PlaneTree.length_contour]
    have hsize := ht.size_add_one
    omega
  have hduration : ((t.contour.length - 1 : ℕ) : ℝ) =
      4 * ((numLeaves t : ℝ) - 1) := by
    rw [hdurationNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ numLeaves t)]
    norm_num
  have hb := duration_mul_vertexTime_add_depth t (leafVertex t j)
  change ((t.contour.length - 1 : ℕ) : ℝ) * (vertexTime t (leafVertex t j) : ℝ) +
    ((leafVertex t j).val.length : ℝ) = 2 * (leafIndex t j : ℝ) at hb
  rw [hduration] at hb
  have hbounds := ht.leafIndex_bounds hj
  have hlower : 2 * (j : ℝ) ≤ (leafIndex t j : ℝ) := by exact_mod_cast hbounds.1
  have hupper : (leafIndex t j : ℝ) ≤
      2 * (j : ℝ) + ((leafVertex t j).val.length : ℝ) := by exact_mod_cast hbounds.2
  have hmain : |2 * (leafIndex t j : ℝ) - ((leafVertex t j).val.length : ℝ) -
      4 * (j : ℝ)| ≤ ((leafVertex t j).val.length : ℝ) := by
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have heq : (vertexTime t (leafVertex t j) : ℝ) -
      (j : ℝ) / ((numLeaves t : ℝ) - 1) =
      (2 * (leafIndex t j : ℝ) - ((leafVertex t j).val.length : ℝ) - 4 * (j : ℝ)) /
        (4 * ((numLeaves t : ℝ) - 1)) := by
    field_simp [hD.ne']
    nlinarith only [hb]
  have hrank : |(vertexTime t (leafVertex t j) : ℝ) -
      (j : ℝ) / ((numLeaves t : ℝ) - 1)| ≤
      ((leafVertex t j).val.length : ℝ) / (4 * ((numLeaves t : ℝ) - 1)) := by
    rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * ((numLeaves t : ℝ) - 1))]
    exact (div_le_div_iff_of_pos_right (by positivity)).2 hmain
  have hjN : (j : ℝ) ≤ (numLeaves t : ℝ) := by exact_mod_cast hj.le
  have hshiftEq : (j : ℝ) / ((numLeaves t : ℝ) - 1) - (j : ℝ) / (numLeaves t : ℝ) =
      (j : ℝ) / ((numLeaves t : ℝ) * ((numLeaves t : ℝ) - 1)) := by
    field_simp [hN.ne', hD.ne']
    ring
  have hshift : |(j : ℝ) / ((numLeaves t : ℝ) - 1) - (j : ℝ) / (numLeaves t : ℝ)| ≤
      1 / ((numLeaves t : ℝ) - 1) := by
    rw [hshiftEq, abs_of_nonneg (by positivity),
      div_le_div_iff₀ (mul_pos hN hD) hD]
    nlinarith only [mul_le_mul_of_nonneg_right hjN hD.le]
  calc
    |(vertexTime t (leafVertex t j) : ℝ) - (j : ℝ) / numLeaves t| =
        |((vertexTime t (leafVertex t j) : ℝ) - (j : ℝ) / ((numLeaves t : ℝ) - 1)) +
          ((j : ℝ) / ((numLeaves t : ℝ) - 1) - (j : ℝ) / numLeaves t)| := by ring_nf
    _ ≤ |(vertexTime t (leafVertex t j) : ℝ) - (j : ℝ) / ((numLeaves t : ℝ) - 1)| +
          |(j : ℝ) / ((numLeaves t : ℝ) - 1) - (j : ℝ) / numLeaves t| := abs_add_le _ _
    _ ≤ ((leafVertex t j).val.length : ℝ) / (4 * ((numLeaves t : ℝ) - 1)) +
          1 / ((numLeaves t : ℝ) - 1) := add_le_add hrank hshift


end PreferentialAttachmentSeed.Remy
