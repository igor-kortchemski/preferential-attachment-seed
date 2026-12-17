/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Splitting.Defs
public import BGW.Fragmentation.BrownianCutDistanceLawAuxDefs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Recovering the branches from a distance matrix

The branch predicate is measurable, and on the matrix obtained by joining three trees it recovers
exactly the three colour classes. This gives the branch weights and the ordered branch matrices.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

namespace PreferentialAttachmentSeed.Splitting

private theorem measurableDistEntry (i j : ℕ) : Measurable fun D : ℕ → ℕ → ℝ => D i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- The distance matrix depends measurably on the excursion and its sample times. -/
theorem measurable_distMatrix : Measurable distMatrix := by
  rw [measurable_pi_iff]
  intro i
  rw [measurable_pi_iff]
  intro j
  have htimes : Measurable fun z : TreeSample => (z.2 i, z.2 j) :=
    ((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  exact BGW.Fragmentation.BrownianCutDistanceLaw.continuous_codingDistance.measurable.comp
    (measurable_fst.prodMk htimes)

private theorem measurable_branchHeight : Measurable fun D : ℕ → ℕ → ℝ => branchHeight D := by
  unfold branchHeight
  fun_prop

private theorem measurable_branchRadius (a : ℕ) :
    Measurable fun D : ℕ → ℕ → ℝ => branchRadius D a := by
  unfold branchRadius
  exact ((measurableDistEntry 0 a).sub measurable_branchHeight).max
    ((measurableDistEntry 1 a).sub ((measurableDistEntry 0 1).sub measurable_branchHeight))

private theorem measurable_apply_countable {α ι : Type*} [MeasurableSpace α]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {f : α → ι → ℝ} {g : α → ι} (hf : ∀ i, Measurable fun x => f x i)
    (hg : Measurable g) : Measurable fun x => f x (g x) := by
  classical
  have hsum : (fun x => f x (g x)) =
      fun x => ∑' i, Set.indicator {x | g x = i} (fun x => f x i) x := by
    ext x
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [tsum_eq_single (g x)]
    · simp
    · intro i hi
      simp [Ne.symm hi]
  rw [hsum]
  exact Measurable.tsum fun i => (hf i).indicator (measurableSet_eq_fun hg measurable_const)

private theorem measurable_branchRadius_apply :
    Measurable fun x : (ℕ → ℕ → ℝ) × ℕ => branchRadius x.1 x.2 := by
  unfold branchRadius
  apply Measurable.max
  · apply Measurable.sub _ (measurable_branchHeight.comp measurable_fst)
    exact measurable_apply_countable
      (f := fun x : (ℕ → ℕ → ℝ) × ℕ => fun i => x.1 0 i)
      (g := fun x => x.2) (fun i => (measurableDistEntry 0 i).comp measurable_fst) measurable_snd
  · apply Measurable.sub
    · exact measurable_apply_countable
        (f := fun x : (ℕ → ℕ → ℝ) × ℕ => fun i => x.1 1 i)
        (g := fun x => x.2) (fun i => (measurableDistEntry 1 i).comp measurable_fst) measurable_snd
    · exact ((measurableDistEntry 0 1).comp measurable_fst).sub
        (measurable_branchHeight.comp measurable_fst)

private theorem measurable_distEntry_apply :
    Measurable fun x : (ℕ → ℕ → ℝ) × ℕ × ℕ => x.1 x.2.1 x.2.2 := by
  exact measurable_apply_countable
    (f := fun x : (ℕ → ℕ → ℝ) × ℕ × ℕ => fun i => x.1 i x.2.2)
    (g := fun x => x.2.1) (fun i => measurable_apply_countable
      (f := fun x : (ℕ → ℕ → ℝ) × ℕ × ℕ => fun j => x.1 i j)
      (g := fun x => x.2.2) (fun j => (measurableDistEntry i j).comp measurable_fst)
      (measurable_snd.comp measurable_snd)) (measurable_fst.comp measurable_snd)

private theorem measurable_inBranch (c a : ℕ) :
    MeasurableSet {D : ℕ → ℕ → ℝ | InBranch D c a} := by
  exact measurableSet_lt (measurableDistEntry a c)
    ((measurable_branchRadius a).add (measurable_branchRadius c))

private theorem measurable_count {α : Type*} [MeasurableSpace α] (p : α → ℕ → Prop) [hdec : ∀ x, DecidablePred (p x)]
    (hp : ∀ a, MeasurableSet {x | p x a}) (n : ℕ) :
    Measurable fun x => Nat.count (p x) n := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
      simp_rw [Nat.count_succ]
      exact ih.add (Measurable.ite (hp n) measurable_const measurable_const)

private theorem count_bounded_iff (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    (∀ b, Nat.count p b ≤ n) ↔ ∃ hf : (Set.ofPred p).Finite, hf.toFinset.card ≤ n := by
  constructor
  · intro h
    rcases (Set.ofPred p).finite_or_infinite with hf | hi
    · refine ⟨hf, ?_⟩
      by_contra hn
      have hc := Nat.count_nth_succ (fun _ => Nat.lt_of_not_ge hn)
      have := h (Nat.nth p n + 1)
      omega
    · have hc := Nat.count_nth_succ_of_infinite hi (n + 1)
      have := h (Nat.nth p (n + 1) + 1)
      omega
  · rintro ⟨hf, hn⟩ b
    exact (Nat.count_le_card hf b).trans hn

private theorem nth_eq_iff (p : ℕ → Prop) [DecidablePred p] (n a : ℕ) :
    Nat.nth p n = a ↔
      (p a ∧ Nat.count p a = n) ∨ (a = 0 ∧ ∀ b, Nat.count p b ≤ n) := by
  constructor
  · intro h
    rcases (Set.ofPred p).finite_or_infinite with hf | hi
    · by_cases hn : hf.toFinset.card ≤ n
      · exact Or.inr ⟨by rw [← h, Nat.nth_of_card_le _ hn],
          (count_bounded_iff p n).mpr ⟨hf, hn⟩⟩
      · exact Or.inl ⟨h ▸ Nat.nth_mem_of_lt_card hf (Nat.lt_of_not_ge hn),
          by rw [← h, Nat.count_nth_of_lt_card_finite hf (Nat.lt_of_not_ge hn)]⟩
    · exact Or.inl ⟨h ▸ Nat.nth_mem_of_infinite hi n,
        by rw [← h, Nat.count_nth_of_infinite hi]⟩
  · rintro (⟨ha, rfl⟩ | ⟨rfl, hbound⟩)
    · exact Nat.nth_count ha
    · obtain ⟨hf, hn⟩ := (count_bounded_iff p n).mp hbound
      exact Nat.nth_of_card_le _ hn

private theorem measurable_nth {α : Type*} [MeasurableSpace α] (p : α → ℕ → Prop) [hdec : ∀ x, DecidablePred (p x)]
    (hp : ∀ a, MeasurableSet {x | p x a}) (n : ℕ) :
    Measurable fun x => Nat.nth (p x) n := by
  classical
  refine measurable_to_countable' fun a => ?_
  have heq : {x | Nat.nth (p x) n = a} =
      {x | p x a ∧ Nat.count (p x) a = n} ∪
        {x | a = 0 ∧ ∀ b, Nat.count (p x) b ≤ n} := by
    ext x
    exact nth_eq_iff (p x) n a
  change MeasurableSet {x | Nat.nth (p x) n = a}
  rw [heq]
  apply MeasurableSet.union
  · exact (hp a).inter (measurableSet_eq_fun (measurable_count p hp a) measurable_const)
  · by_cases ha : a = 0
    · subst a
      simp only [true_and]
      have hi : MeasurableSet (⋂ b, {x | Nat.count (p x) b ≤ n}) :=
        MeasurableSet.iInter fun b => measurableSet_le (measurable_count p hp b)
          (measurable_const : Measurable fun _ : α => (n : ℕ))
      rw [Set.ofPred_forall]
      exact hi
    · simp [ha]

private theorem measurable_branchIndex (c n : ℕ) :
    Measurable fun D : ℕ → ℕ → ℝ => branchIndex D c n := by
  unfold branchIndex
  classical
  exact measurable_nth (hdec := fun _ => Classical.decPred _) _
    (fun a => (measurableSet_le
      (measurable_const : Measurable fun _ : ℕ → ℕ → ℝ => (3 : ℕ)) measurable_const).inter
      (measurable_inBranch c a)) n

private theorem measurable_branchLabel (c a : ℕ) :
    Measurable fun D : ℕ → ℕ → ℝ => branchLabel D c a := by
  unfold branchLabel
  exact Measurable.ite (measurableSet_le measurable_const measurable_const) measurable_const
    (measurable_branchIndex c (a - 2))

/-- The asymptotic weight of a branch is a measurable function of the distance matrix. -/
theorem measurable_branchWeight (c : ℕ) : Measurable fun D : ℕ → ℕ → ℝ => branchWeight D c := by
  classical
  unfold branchWeight
  apply Measurable.limsup
  intro n
  exact Measurable.div
    ((measurable_from_nat : Measurable fun n : ℕ => (n : ℝ)).comp
      (measurable_count (hdec := fun _ => Classical.decPred _) _
        (fun j => measurable_inBranch c (j + 3)) n))
    (measurable_const : Measurable fun _ : ℕ → ℕ → ℝ => (n : ℝ))

/-- Every entry of a recovered branch matrix is measurable. -/
theorem measurable_branchMatrix (c : ℕ) : Measurable fun D : ℕ → ℕ → ℝ => branchMatrix D c := by
  rw [measurable_pi_iff]
  intro a
  rw [measurable_pi_iff]
  intro b
  unfold branchMatrix
  apply Measurable.div
  · by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · subst b
        simp
      · simp only [hb, ↓reduceIte]
        exact measurable_branchRadius_apply.comp (measurable_id.prodMk (measurable_branchLabel c b))
    · by_cases hb : b = 0
      · subst b
        simp only [ha, ↓reduceIte]
        exact measurable_branchRadius_apply.comp (measurable_id.prodMk (measurable_branchLabel c a))
      · simp only [ha, hb, ↓reduceIte]
        exact measurable_distEntry_apply.comp
          (measurable_id.prodMk ((measurable_branchLabel c a).prodMk (measurable_branchLabel c b)))
  · exact Real.continuous_sqrt.measurable.comp (measurable_branchWeight c)

/-- The first sample point of the Brownian tree is a leaf, different from the other ones. -/
theorem ae_distMatrix_lt : ∀ᵐ z ∂brownianSampleLaw, ∀ i ≥ 1, ∀ j ≥ 1,
    distMatrix z i j < distMatrix z i 0 + distMatrix z j 0 := by
  filter_upwards [ae_brownianSample_gluSeparated] with z hz
  have hne (k : ℕ) (hk : 1 ≤ k) : z.point k ≠ z.point 0 := by
    intro h
    have := hz.1 h
    omega
  let sampleNontrivial : Nontrivial (Coding.Space z.1) :=
    ⟨⟨z.point 0, z.point 1, (hne 1 le_rfl).symm⟩⟩
  have hleaf : IsLeaf (z.point 0) :=
    (@isLeaf_iff_degree_eq_one (Coding.Space z.1) _ sampleNontrivial
      (Coding.fourPoint z.1) z.segments _).mpr (hz.2.1 0)
  intro i hi j hj
  change dist (z.point i) (z.point j) < dist (z.point i) (z.point 0) + dist (z.point j) (z.point 0)
  rw [dist_comm (z.point j) (z.point 0)]
  refine lt_of_le_of_ne (dist_triangle _ _ _) ?_
  intro heq
  have hmem : z.point 0 ∈ segment (z.point i) (z.point j) := mem_segment_iff.mpr heq.symm
  rcases hleaf _ _ hmem with h | h
  · exact hne i hi h.symm
  · exact hne j hj h.symm

private theorem branchOf_fin (δ : ℕ → Fin 3) (c : Fin 3) : branchOf δ c.val = c := by
  fin_cases c <;> simp [branchOf]

private theorem rankOf_fin (δ : ℕ → Fin 3) (c : Fin 3) : rankOf δ c.val = 1 := by
  fin_cases c <;> simp [rankOf]

private theorem branchOf_add_three (δ : ℕ → Fin 3) (j : ℕ) :
    branchOf δ (j + 3) = δ j := by
  have h : ¬j + 3 < 3 := by omega
  simp [branchOf, h]

private theorem branchOf_zero (δ : ℕ → Fin 3) : branchOf δ 0 = 0 := by simp [branchOf]
private theorem branchOf_one (δ : ℕ → Fin 3) : branchOf δ 1 = 1 := by simp [branchOf]
private theorem branchOf_two (δ : ℕ → Fin 3) : branchOf δ 2 = 2 := by simp [branchOf]
private theorem rankOf_zero (δ : ℕ → Fin 3) : rankOf δ 0 = 1 := by simp [rankOf]
private theorem rankOf_one (δ : ℕ → Fin 3) : rankOf δ 1 = 1 := by simp [rankOf]

private theorem branchLabel_one (D : ℕ → ℕ → ℝ) (c : ℕ) : branchLabel D c 1 = c := by
  simp [branchLabel]

private theorem rankOf_add_three (δ : ℕ → Fin 3) (j : ℕ) :
    rankOf δ (j + 3) = 2 + colourCount δ j (δ j) := by
  have h : ¬j + 3 < 3 := by omega
  simp [rankOf, colourCount, h]
  congr

private theorem count_eq_count (p : ℕ → Prop) (n : ℕ) (i₁ i₂ : DecidablePred p) :
    @Nat.count p i₁ n = @Nat.count p i₂ n := by
  have h : i₁ = i₂ := Subsingleton.elim _ _
  cases h
  rfl

private theorem count_eq_colourCount (δ : ℕ → Fin 3) (c : Fin 3)
    [DecidablePred fun j => δ j = c] (n : ℕ) :
    Nat.count (fun j => δ j = c) n = colourCount δ n c := by
  unfold colourCount
  exact count_eq_count _ _ _ _

@[simp] private theorem distMatrix_self (z : TreeSample) (i : ℕ) : distMatrix z i i = 0 := by
  exact Coding.codingDist_self _ _

private theorem distMatrix_comm (z : TreeSample) (i j : ℕ) :
    distMatrix z i j = distMatrix z j i := Coding.codingDist_comm _ _ _

private theorem distMatrix_triangle (z : TreeSample) (i j k : ℕ) :
    distMatrix z i k ≤ distMatrix z i j + distMatrix z j k :=
  Coding.codingDist_triangle _ _ _ _

private theorem branchHeight_join (δ : ℕ → Fin 3) (W : Fin 3 → ℝ) (z : Fin 3 → TreeSample) :
    branchHeight (joinMatrix δ fun c i j => Real.sqrt (W c) * distMatrix (z c) i j) =
      Real.sqrt (W 0) * distMatrix (z 0) 1 0 := by
  simp [branchHeight, joinMatrix, branchOf, rankOf]
  ring

private theorem branchRadius_join (δ : ℕ → Fin 3) (W : Fin 3 → ℝ)
    (z : Fin 3 → TreeSample) (a : ℕ) :
    branchRadius (joinMatrix δ fun c i j => Real.sqrt (W c) * distMatrix (z c) i j) a =
      Real.sqrt (W (branchOf δ a)) * distMatrix (z (branchOf δ a)) (rankOf δ a) 0 := by
  generalize hd : branchOf δ a = d
  fin_cases d
  · have htri := distMatrix_triangle (z 0) 1 0 (rankOf δ a)
    rw [distMatrix_comm (z 0) 0 (rankOf δ a)] at htri
    have hle : Real.sqrt (W 0) * distMatrix (z 0) 1 (rankOf δ a) -
        Real.sqrt (W 0) * distMatrix (z 0) 1 0 ≤
        Real.sqrt (W 0) * distMatrix (z 0) (rankOf δ a) 0 := by
      have := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg (W 0))
      nlinarith
    rw [branchRadius, branchHeight_join]
    simp only [joinMatrix, branchOf_zero, branchOf_one, rankOf_zero, rankOf_one, hd]
    norm_num [Fin.ext_iff]
    linarith [hle]
  · have htri := distMatrix_triangle (z 1) 1 0 (rankOf δ a)
    rw [distMatrix_comm (z 1) 0 (rankOf δ a)] at htri
    have hle : Real.sqrt (W 1) * distMatrix (z 1) 1 (rankOf δ a) -
        Real.sqrt (W 1) * distMatrix (z 1) 1 0 ≤
        Real.sqrt (W 1) * distMatrix (z 1) (rankOf δ a) 0 := by
      have := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg (W 1))
      nlinarith
    rw [branchRadius, branchHeight_join]
    simp only [joinMatrix, branchOf_zero, branchOf_one, rankOf_zero, rankOf_one, hd]
    norm_num [Fin.ext_iff]
    linarith [hle]
  · rw [branchRadius, branchHeight_join]
    simp only [joinMatrix, branchOf_zero, branchOf_one, rankOf_zero, rankOf_one, hd]
    norm_num [Fin.ext_iff]

private theorem inBranch_join (δ : ℕ → Fin 3) (W : Fin 3 → ℝ) (hW : ∀ c, 0 < W c)
    (z : Fin 3 → TreeSample)
    (hz : ∀ c, ∀ i ≥ 1, ∀ j ≥ 1, distMatrix (z c) i j < distMatrix (z c) i 0 + distMatrix (z c) j 0)
    (c : Fin 3) (a : ℕ) :
    InBranch (joinMatrix δ fun c i j => Real.sqrt (W c) * distMatrix (z c) i j) c.val a ↔
      branchOf δ a = c := by
  rw [InBranch, branchRadius_join, branchRadius_join, branchOf_fin δ c, rankOf_fin δ c]
  by_cases ha : branchOf δ a = c
  · simp only [ha, joinMatrix, branchOf_fin δ c, rankOf_fin δ c, ↓reduceIte]
    have hr : 1 ≤ rankOf δ a := by
      unfold rankOf
      split <;> omega
    have h := hz c (rankOf δ a) hr 1 le_rfl
    constructor
    · intro _
      trivial
    · intro _
      have hs := Real.sqrt_pos.2 (hW c)
      nlinarith
  · simp [joinMatrix, branchOf_fin δ c, rankOf_fin δ c, ha]

private theorem colour_infinite (δ : ℕ → Fin 3)
    (hδ' : ∀ c, Tendsto (fun k => colourCount δ k c) atTop atTop) (c : Fin 3) :
    {j | δ j = c}.Infinite := by
  rcases (Set.ofPred fun j => δ j = c).finite_or_infinite with hf | hi
  · obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (hδ' c) (hf.toFinset.card + 1)
    have hle : colourCount δ N c ≤ hf.toFinset.card := by
      unfold colourCount
      exact @Nat.count_le_card (fun j => δ j = c) (Classical.decPred _) hf N
    have := hN N le_rfl
    omega
  · exact hi

private theorem colourCount_nth (δ : ℕ → Fin 3) {c : Fin 3} (hi : {j | δ j = c}.Infinite)
    (n : ℕ) : colourCount δ (Nat.nth (fun j => δ j = c) n) (δ (Nat.nth (fun j => δ j = c) n)) = n := by
  have hmem : δ (Nat.nth (fun j => δ j = c) n) = c := Nat.nth_mem_of_infinite hi n
  calc
    colourCount δ (Nat.nth (fun j => δ j = c) n) (δ (Nat.nth (fun j => δ j = c) n)) =
        Nat.count (fun j => δ j = c) (Nat.nth (fun j => δ j = c) n) := by
      rw [hmem]
      exact (count_eq_colourCount δ c _).symm
    _ = n := Nat.count_nth_of_infinite hi n

private theorem tail_infinite (δ : ℕ → Fin 3)
    (hδ' : ∀ c, Tendsto (fun k => colourCount δ k c) atTop atTop) (c : Fin 3) :
    {a | 3 ≤ a ∧ branchOf δ a = c}.Infinite := by
  apply Set.infinite_of_injOn_mapsTo (f := fun j => j + 3) (s := {j | δ j = c})
    (by intro a _ b _ hab; dsimp at hab; omega) _ (colour_infinite δ hδ' c)
  rintro j (hj : δ j = c)
  change 3 ≤ j + 3 ∧ branchOf δ (j + 3) = c
  exact ⟨by omega, by simpa only [branchOf_add_three] using hj⟩

private theorem branchIndex_join (δ : ℕ → Fin 3) (W : Fin 3 → ℝ) (hW : ∀ c, 0 < W c)
    (z : Fin 3 → TreeSample)
    (hz : ∀ c, ∀ i ≥ 1, ∀ j ≥ 1, distMatrix (z c) i j < distMatrix (z c) i 0 + distMatrix (z c) j 0)
    (hδ' : ∀ c, Tendsto (fun k => colourCount δ k c) atTop atTop) (c : Fin 3) (n : ℕ) :
    branchIndex (joinMatrix δ fun c i j => Real.sqrt (W c) * distMatrix (z c) i j) c.val n =
      Nat.nth (fun j => δ j = c) n + 3 := by
  let q : ℕ → Prop := fun a => 3 ≤ a ∧ branchOf δ a = c
  have hq : (Set.ofPred q).Infinite := tail_infinite δ hδ' c
  have hnz : Nat.nth q n ≠ 0 := by
    intro hzero
    have hm := Nat.nth_mem_of_infinite hq n
    rw [hzero] at hm
    exact (Nat.not_succ_le_zero 2) hm.1
  have hadd := Nat.nth_add (p := q) (n := n) (m := 3)
    (fun k hk => by simp [q, show k < 3 from hk]) hnz
  unfold branchIndex
  simp_rw [inBranch_join δ W hW z hz c]
  change Nat.nth q n = _
  rw [← hadd]
  congr 1
  apply congrFun
  funext j
  simp [q, branchOf_add_three]

private theorem branchWeight_join (δ : ℕ → Fin 3) (W : Fin 3 → ℝ) (hW : ∀ c, 0 < W c)
    (z : Fin 3 → TreeSample)
    (hz : ∀ c, ∀ i ≥ 1, ∀ j ≥ 1, distMatrix (z c) i j < distMatrix (z c) i 0 + distMatrix (z c) j 0)
    (hδ : ∀ c, Tendsto (fun k : ℕ => (colourCount δ k c : ℝ) / k) atTop (𝓝 (W c)))
    (c : Fin 3) :
    branchWeight (joinMatrix δ fun c i j => Real.sqrt (W c) * distMatrix (z c) i j) c.val = W c := by
  unfold branchWeight
  simp_rw [inBranch_join δ W hW z hz c, branchOf_add_three]
  simp_rw [count_eq_colourCount]
  exact (hδ c).limsup_eq

private theorem branchLabel_join_two_le (δ : ℕ → Fin 3) (W : Fin 3 → ℝ) (hW : ∀ c, 0 < W c)
    (z : Fin 3 → TreeSample)
    (hz : ∀ c, ∀ i ≥ 1, ∀ j ≥ 1, distMatrix (z c) i j < distMatrix (z c) i 0 + distMatrix (z c) j 0)
    (hδ' : ∀ c, Tendsto (fun k => colourCount δ k c) atTop atTop) (c : Fin 3) (a : ℕ)
    (ha : 2 ≤ a) :
    branchLabel (joinMatrix δ fun c i j => Real.sqrt (W c) * distMatrix (z c) i j) c.val a =
      Nat.nth (fun j => δ j = c) (a - 2) + 3 := by
  simp [branchLabel, branchIndex_join δ W hW z hz hδ' c, Nat.not_le.mpr (show 1 < a by omega)]

private theorem rank_branchLabel_join (δ : ℕ → Fin 3) (W : Fin 3 → ℝ) (hW : ∀ c, 0 < W c)
    (z : Fin 3 → TreeSample)
    (hz : ∀ c, ∀ i ≥ 1, ∀ j ≥ 1, distMatrix (z c) i j < distMatrix (z c) i 0 + distMatrix (z c) j 0)
    (hδ' : ∀ c, Tendsto (fun k => colourCount δ k c) atTop atTop) (c : Fin 3) (a : ℕ)
    (ha : 2 ≤ a) :
    rankOf δ (branchLabel
      (joinMatrix δ fun c i j => Real.sqrt (W c) * distMatrix (z c) i j) c.val a) = a := by
  rw [branchLabel_join_two_le δ W hW z hz hδ' c a ha, rankOf_add_three]
  have hc : colourCount δ (Nat.nth (fun j => δ j = c) (a - 2))
      (δ (Nat.nth (fun j => δ j = c) (a - 2))) = a - 2 :=
    colourCount_nth δ (colour_infinite δ hδ' c) (a - 2)
  rw [hc]
  omega

/-- The branches of a joined matrix are recovered from the distances. -/
theorem branch_joinMatrix (δ : ℕ → Fin 3) (W : Fin 3 → ℝ) (hW : ∀ c, 0 < W c)
    (z : Fin 3 → TreeSample)
    (hz : ∀ c, ∀ i ≥ 1, ∀ j ≥ 1, distMatrix (z c) i j < distMatrix (z c) i 0 + distMatrix (z c) j 0)
    (hδ : ∀ c, Tendsto (fun k : ℕ => (colourCount δ k c : ℝ) / k) atTop (𝓝 (W c)))
    (hδ' : ∀ c, Tendsto (fun k => colourCount δ k c) atTop atTop) (c : Fin 3) :
    branchWeight (joinMatrix δ fun c i j => Real.sqrt (W c) * distMatrix (z c) i j) c.val = W c ∧
      branchMatrix (joinMatrix δ fun c i j => Real.sqrt (W c) * distMatrix (z c) i j) c.val =
        distMatrix (z c) := by
  refine ⟨branchWeight_join δ W hW z hz hδ c, ?_⟩
  unfold branchMatrix
  rw [branchWeight_join δ W hW z hz hδ c]
  funext a b
  have hsqrt : Real.sqrt (W c) ≠ 0 := (Real.sqrt_pos.2 (hW c)).ne'
  have htail (a : ℕ) (ha : 2 ≤ a) :
      branchOf δ (branchLabel
        (joinMatrix δ fun c i j => Real.sqrt (W c) * distMatrix (z c) i j) c.val a) = c := by
    rw [branchLabel_join_two_le δ W hW z hz hδ' c a ha, branchOf_add_three]
    exact Nat.nth_mem_of_infinite (colour_infinite δ hδ' c) _
  by_cases ha0 : a = 0
  · subst a
    by_cases hb0 : b = 0
    · subst b
      simp [distMatrix_self]
    by_cases hb1 : b = 1
    · subst b
      simpa [branchLabel_one, branchRadius_join, branchOf_fin δ c, rankOf_fin δ c,
        distMatrix_comm] using mul_div_cancel_left₀ (distMatrix (z c) 0 1) hsqrt
    have hb : 2 ≤ b := by omega
    simp only [↓reduceIte, hb0]
    rw [branchRadius_join, htail b hb, rank_branchLabel_join δ W hW z hz hδ' c b hb,
      distMatrix_comm]
    exact mul_div_cancel_left₀ _ hsqrt
  by_cases ha1 : a = 1
  · subst a
    by_cases hb0 : b = 0
    · subst b
      simpa [branchLabel_one, branchRadius_join, branchOf_fin δ c, rankOf_fin δ c] using
        mul_div_cancel_left₀ (distMatrix (z c) 1 0) hsqrt
    by_cases hb1 : b = 1
    · subst b
      simp [branchLabel_one, joinMatrix, branchOf_fin δ c, rankOf_fin δ c, distMatrix_self]
    have hb : 2 ≤ b := by omega
    simp only [Nat.one_ne_zero, ↓reduceIte, hb0, branchLabel_one, joinMatrix,
      htail b hb, branchOf_fin δ c, rankOf_fin δ c,
      rank_branchLabel_join δ W hW z hz hδ' c b hb]
    exact mul_div_cancel_left₀ _ hsqrt
  have ha : 2 ≤ a := by omega
  by_cases hb0 : b = 0
  · subst b
    simp only [ha0, ↓reduceIte]
    rw [branchRadius_join, htail a ha, rank_branchLabel_join δ W hW z hz hδ' c a ha,
      distMatrix_comm]
    exact mul_div_cancel_left₀ _ hsqrt
  by_cases hb1 : b = 1
  · subst b
    simp only [ha0, Nat.one_ne_zero, ↓reduceIte, joinMatrix, branchLabel_one,
      htail a ha, branchOf_fin δ c, rank_branchLabel_join δ W hW z hz hδ' c a ha,
      rankOf_fin δ c]
    exact mul_div_cancel_left₀ _ hsqrt
  have hb : 2 ≤ b := by omega
  simp only [ha0, hb0, ↓reduceIte, joinMatrix, htail a ha, htail b hb,
    rank_branchLabel_join δ W hW z hz hδ' c a ha,
    rank_branchLabel_join δ W hW z hz hδ' c b hb]
  exact mul_div_cancel_left₀ _ hsqrt

end PreferentialAttachmentSeed.Splitting
