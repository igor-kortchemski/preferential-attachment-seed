/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Corners.Graft
public import PreferentialAttachmentSeed.Proofs.Splitting.Urn

/-!
# The seeded attachment law

The urn clocks applied to independent planted trajectories give the seeded attachment law, as a
process and at each fixed time (Proposition 14).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner BigOperators Classical

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass

namespace PreferentialAttachmentSeed

open Splitting

local instance seedCornerMeasurableSpace (S : PlaneTree) : MeasurableSpace (LpamCorner S) := ⊤

local instance seedCornerMeasurableSingleton (S : PlaneTree) :
    MeasurableSingletonClass (LpamCorner S) := ⟨fun _ => trivial⟩

private lemma seed_count_congr {C : Type*} {d e : ℕ → C} {k : ℕ}
    (h : ∀ j < k, d j = e j) (c : C) : colourCount d k c = colourCount e k c :=
  le_antisymm (Nat.count_mono_left fun j hj h' => (h j hj).symm.trans h')
    (Nat.count_mono_left fun j hj h' => (h j hj).trans h')

private lemma seed_count_succ {C : Type*} (d : ℕ → C) (k : ℕ) (c : C) :
    colourCount d (k + 1) c = colourCount d k c + if d k = c then 1 else 0 :=
  Nat.count_succ (fun j => d j = c) k

private lemma seed_count_total {C : Type*} [Fintype C] (d : ℕ → C) (k : ℕ) :
    ∑ c, colourCount d k c = k := by
  induction k with
  | zero => simp [colourCount]
  | succ k ih => simp [seed_count_succ, Finset.sum_add_distrib, ih]

private lemma seed_count_le {C : Type*} (d : ℕ → C) (k : ℕ) (c : C) :
    colourCount d k c ≤ k :=
  Nat.count_le _

private lemma measurable_seed_eval {A : Type*} [MeasurableSpace A]
    {f : A → ℕ → PlaneTree} {i : A → ℕ} (hf : Measurable f) (hi : Measurable i) :
    Measurable (fun x => f x (i x)) := by
  have hm : Measurable (fun w : (ℕ → PlaneTree) × ℕ => w.1 w.2) :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  exact hm.comp (hf.prodMk hi)

private lemma plane_eval_law (k : ℕ) :
    planeProcessLaw.map (fun ω => ω k) = (planeLaw k).toMeasure := by
  rw [← planeHistoryLaw_map_last, ← PMF.toMeasure_map (p := planeHistoryLaw k) (hf := measurable_pi_apply (Fin.last k)),
    ← planeProcessLaw_map_history, Measure.map_map (measurable_pi_apply _) (measurable_planeHistory k)]
  rfl

private lemma plane_ae_size (k : ℕ) :
    ∀ᵐ ω ∂planeProcessLaw, (ω k).size = k + 1 := by
  refine ae_of_ae_map (f := fun ω : ℕ → PlaneTree => ω k)
    (measurable_pi_apply k).aemeasurable (p := fun t => t.size = k + 1) ?_
  rw [plane_eval_law, ae_iff, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
  exact Set.disjoint_left.mpr fun _ ht h => h (size_of_mem_support_planeLaw ht)

private lemma plane_ae_leaf : ∀ᵐ ω ∂planeProcessLaw, ω 0 = PlaneTree.leaf := by
  refine ae_of_ae_map (f := fun ω : ℕ → PlaneTree => ω 0)
    (measurable_pi_apply 0).aemeasurable (p := fun t => t = PlaneTree.leaf) ?_
  rw [plane_eval_law, planeLaw, PMF.toMeasure_pure]
  simp

private lemma seed_step_mass (S : PlaneTree) (hS : 2 ≤ S.size) (k : ℕ)
    (N : LpamCorner S → ℕ) (hN : ∑ c, N c = k) (p : LpamCorner S → PlaneTree)
    (hp : ∀ c, (p c).size = N c + 1) (t : PlaneTree) :
    lpamStep (glueCorners S p) t =
      ∑ c : LpamCorner S,
        ((2 * N c + 1 : ℕ) : ℝ≥0∞) / ((2 * k + Fintype.card (LpamCorner S) : ℕ) : ℝ≥0∞) *
          ((planeStep (p c)).map (fun s => glueCorners S (Function.update p c s))) t := by
  classical
  have hg : (glueCorners S p).size = S.size + k := by
    rw [size_glueCorners S hS]
    simp [hp, hN]
  have hcard : Fintype.card (LpamCorner (glueCorners S p)) =
      2 * k + Fintype.card (LpamCorner S) := by
    rw [card_lpamCorner, card_lpamCorner, hg]
    omega
  have hpos : Nonempty (LpamCorner (glueCorners S p)) :=
    Fintype.card_pos_iff.mp (by rw [hcard, card_lpamCorner]; omega)
  -- Each pair of a piece and a corner of that piece has the same mass.
  obtain ⟨e, _, _, he⟩ := exists_cornerEquiv S hS p
  rw [lpamStep, dite_eq_left hpos, PMF.map_apply, tsum_fintype]
  simp only [PMF.ofFintype_apply]
  rw [← e.sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  rw [planeStep, PMF.map_comp, PMF.map_apply, tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  dsimp only [Function.comp_apply]
  rw [he c q, hcard, PMF.ofFintype_apply, card_planeCorner, hp,
    show 2 * (N c + 1) - 1 = 2 * N c + 1 by omega]
  split_ifs with h
  · rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel, one_mul]
    · exact Nat.cast_ne_zero.mpr (by omega)
    · exact ENNReal.natCast_ne_top _
  · rw [mul_zero]

private abbrev SeedPaths (S : PlaneTree) := LpamCorner S → ℕ → PlaneTree

private abbrev SeedGrowthSample (S : PlaneTree) := (ℕ → LpamCorner S) × SeedPaths S

private def seedPieces {S : PlaneTree} (w : SeedGrowthSample S) (k : ℕ) (c : LpamCorner S) :
    PlaneTree := w.2 c (colourCount w.1 k c)

private def seedAtom {S : PlaneTree} (k : ℕ) (d : ℕ → LpamCorner S) (h : SeedPaths S) :
    Set (SeedGrowthSample S) :=
  {w | (∀ j < k, w.1 j = d j) ∧ ∀ c, ∀ i ≤ colourCount d k c, w.2 c i = h c i}

private lemma measurable_seed_atom {S : PlaneTree} (k : ℕ) (d : ℕ → LpamCorner S)
    (h : SeedPaths S) : MeasurableSet (seedAtom k d h) := by
  change MeasurableSet ({w | ∀ j < k, w.1 j = d j} ∩
    {w : SeedGrowthSample S | ∀ c, ∀ i ≤ colourCount d k c, w.2 c i = h c i})
  simp only [Set.ofPred_forall]
  refine .inter (.iInter fun j => .iInter fun _ => ?_)
    (.iInter fun c => .iInter fun i => .iInter fun _ => ?_)
  · exact measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst) measurable_const
  · exact measurableSet_eq_fun
      ((measurable_pi_apply i).comp ((measurable_pi_apply c).comp measurable_snd)) measurable_const

private lemma seed_next {S : PlaneTree} (k : ℕ) (d : ℕ → LpamCorner S) (h : SeedPaths S)
    {w : SeedGrowthSample S} (hw : w ∈ seedAtom k d h) :
    seedPieces w (k + 1) =
      Function.update (fun c => h c (colourCount d k c)) (w.1 k)
        (w.2 (w.1 k) (colourCount d k (w.1 k) + 1)) := by
  funext c
  rw [seedPieces, seed_count_succ, seed_count_congr hw.1 c]
  by_cases hc : w.1 k = c
  · subst c
    simp
  · simpa [hc, Function.update_of_ne (Ne.symm hc)] using hw.2 c _ le_rfl

private lemma seed_atom_step (S : PlaneTree) (hS : 2 ≤ S.size)
    (Q : Measure (ℕ → LpamCorner S)) [IsProbabilityMeasure Q]
    (hQ : ∀ (k : ℕ) (d : ℕ → LpamCorner S) (c : LpamCorner S),
      Q {δ | (∀ j < k, δ j = d j) ∧ δ k = c} =
        Q {δ | ∀ j < k, δ j = d j} *
          (((2 * colourCount d k c + 1 : ℕ) : ℝ≥0∞) /
            ((2 * k + Fintype.card (LpamCorner S) : ℕ) : ℝ≥0∞)))
    (k : ℕ) (d : ℕ → LpamCorner S) (h : SeedPaths S) (t : PlaneTree)
    (hs : ∀ c, (h c (colourCount d k c)).size = colourCount d k c + 1) :
    let P := Q.prod (Measure.pi fun _ : LpamCorner S => planeProcessLaw)
    P (seedAtom k d h ∩ {w | glueCorners S (seedPieces w (k + 1)) = t}) =
      P (seedAtom k d h) * lpamStep (glueCorners S (fun c => h c (colourCount d k c))) t := by
  let P := Q.prod (Measure.pi fun _ : LpamCorner S => planeProcessLaw)
  let N := colourCount d k
  let p := fun c => h c (N c)
  let b (c : LpamCorner S) : ℝ≥0∞ :=
    ((2 * N c + 1 : ℕ) : ℝ≥0∞) / ((2 * k + Fintype.card (LpamCorner S) : ℕ) : ℝ≥0∞)
  let A := seedAtom k d h
  let F (c : LpamCorner S) (s : PlaneTree) := glueCorners S (Function.update p c s)
  let B (c : LpamCorner S) (s : PlaneTree) : Set (SeedGrowthSample S) :=
    A ∩ {w | w.1 k = c ∧ w.2 c (N c + 1) = s}
  have hB (c : LpamCorner S) (s : PlaneTree) : MeasurableSet (B c s) :=
    (measurable_seed_atom k d h).inter
      ((measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst) measurable_const).inter
        (measurableSet_eq_fun
          ((measurable_pi_apply (N c + 1)).comp ((measurable_pi_apply c).comp measurable_snd))
          measurable_const))
  have hA : P A = Q {δ | ∀ j < k, δ j = d j} *
      ∏ c : LpamCorner S, planeProcessLaw {ω | ∀ i ≤ N c, ω i = h c i} := by
    rw [show A = {δ | ∀ j < k, δ j = d j} ×ˢ Set.pi Set.univ
      (fun c => {ω | ∀ i ≤ N c, ω i = h c i}) by
      ext w
      simp [A, seedAtom, N, Set.mem_pi]]
    exact (Measure.prod_prod _ _).trans (by rw [Measure.pi_pi])
  have hmass (c : LpamCorner S) (s : PlaneTree) :
      P (B c s) = P A * b c * planeStep (p c) s := by
    have hc := clock_step (E := fun (_ : LpamCorner S) (_ : ℕ) => PlaneTree)
      (fun _ => planeStepKernel) (fun _ => PlaneTree.leaf) Q k d h c s
    change P (B c s) = _ at hc
    rw [hc, hQ, hA, planeStepKernel_apply, PMF.toMeasure_apply_singleton _ _
      (measurableSet_singleton _)]
    dsimp only [b, p, N, planeProcessLaw]
    ac_rfl
  change P (A ∩ _) = P A * lpamStep (glueCorners S p) t
  rw [seed_step_mass S hS k N (seed_count_total d k) p hs, Finset.mul_sum]
  have hset : A ∩ {w | glueCorners S (seedPieces w (k + 1)) = t} =
      ⋃ i : LpamCorner S × PlaneTree, if t = F i.1 i.2 then B i.1 i.2 else ∅ := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Prod.exists]
    constructor
    · rintro ⟨hw, ht⟩
      have he := seed_next k d h hw
      rw [he] at ht
      exact ⟨w.1 k, w.2 (w.1 k) (N (w.1 k) + 1), by
        rw [ite_eq_left ht.symm]
        exact ⟨hw, rfl, rfl⟩⟩
    · rintro ⟨c, s, hw⟩
      split_ifs at hw with ht
      · rcases hw with ⟨hw, hc, htree⟩
        refine ⟨hw, ?_⟩
        rw [seed_next k d h hw, hc, htree]
        exact ht.symm
      · exact hw.elim
  rw [hset, measure_iUnion, ENNReal.tsum_prod', tsum_fintype]
  · apply Finset.sum_congr rfl
    intro c _
    rw [PMF.map_apply, ← mul_assoc, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro s
    split_ifs
    · exact hmass c s
    · simp
  · intro i j hij
    dsimp only [Function.onFun]
    split_ifs
    all_goals try simp
    refine Set.disjoint_left.mpr fun w hi hj => hij (Prod.ext (hi.2.1.symm.trans hj.2.1) ?_)
    have he : i.1 = j.1 := hi.2.1.symm.trans hj.2.1
    exact (hi.2.2.symm.trans (by simpa only [he] using hj.2.2))
  · intro i
    split_ifs
    · exact hB _ _
    · exact MeasurableSet.empty

private lemma measurable_seed_count {C : Type*} [MeasurableSpace C] [Countable C]
    [MeasurableSingletonClass C] (k : ℕ) (c : C) :
    Measurable (fun d : ℕ → C => colourCount d k c) := by
  induction k with
  | zero => simp [colourCount]
  | succ k ih =>
    simp only [seed_count_succ]
    exact (measurable_of_countable (fun x : ℕ × C => x.1 + if x.2 = c then 1 else 0)).comp
      (ih.prodMk (measurable_pi_apply k))

private lemma seed_paths_ae {S : PlaneTree} (Q : Measure (ℕ → LpamCorner S))
    {c : LpamCorner S} {p : (ℕ → PlaneTree) → Prop}
    (hp : ∀ᵐ ω ∂planeProcessLaw, p ω) :
    ∀ᵐ w ∂(Q.prod (Measure.pi fun _ : LpamCorner S => planeProcessLaw)), p (w.2 c) := by
  have hm : MeasurePreserving (Function.eval c)
      (Measure.pi fun _ : LpamCorner S => planeProcessLaw) planeProcessLaw :=
    measurePreserving_eval (fun _ : LpamCorner S => planeProcessLaw) c
  exact (hm.quasiMeasurePreserving.comp Measure.quasiMeasurePreserving_snd).ae hp

private lemma seed_colour_law (S : PlaneTree) (hS : 2 ≤ S.size)
    [Nonempty (LpamCorner S)] (Q : Measure (ℕ → LpamCorner S)) [IsProbabilityMeasure Q]
    (hQ : ∀ (k : ℕ) (d : ℕ → LpamCorner S) (c : LpamCorner S),
      Q {δ | (∀ j < k, δ j = d j) ∧ δ k = c} =
        Q {δ | ∀ j < k, δ j = d j} *
          (((2 * colourCount d k c + 1 : ℕ) : ℝ≥0∞) /
            ((2 * k + Fintype.card (LpamCorner S) : ℕ) : ℝ≥0∞))) :
    (Q.prod (Measure.pi fun _ : LpamCorner S => planeProcessLaw)).map
      (fun w k => glueCorners S (seedPieces w k)) = seededLpamLaw S := by
  let P := Q.prod (Measure.pi fun _ : LpamCorner S => planeProcessLaw)
  -- Repeat each stopped chain's last state to put all histories in the same finite product.
  let F (k : ℕ) := (Fin k → LpamCorner S) × (LpamCorner S → Fin (k + 1) → PlaneTree)
  let H (k : ℕ) (w : SeedGrowthSample S) : F k :=
    (fun j => w.1 j, fun c j => w.2 c (min j.val (colourCount w.1 k c)))
  let d (k : ℕ) (f : F k) (j : ℕ) : LpamCorner S :=
    if hj : j < k then f.1 ⟨j, hj⟩ else Classical.choice inferInstance
  let X (k : ℕ) (w : SeedGrowthSample S) := glueCorners S (seedPieces w k)
  let obs (k : ℕ) (f : F k) (i : Finset.Iic k) :=
    glueCorners S (fun c => f.2 c
      ⟨colourCount (d k f) i c, by
        have hle := seed_count_le (d k f) i c
        have hi := Finset.mem_Iic.mp i.property
        omega⟩)
  have hH (k : ℕ) : Measurable (H k) := by
    refine (Measurable.of_eval fun j => (measurable_pi_apply j.val).comp measurable_fst).prodMk ?_
    refine Measurable.of_eval fun c => Measurable.of_eval fun j => measurable_seed_eval
      ((measurable_pi_apply c).comp measurable_snd) ?_
    exact (measurable_of_countable (min j.val)).comp
      ((measurable_seed_count k c).comp measurable_fst)
  have hd (k : ℕ) (w : SeedGrowthSample S) (f : F k)
      (hf : (H k w).1 = f.1) (j : ℕ) (hj : j < k) : w.1 j = d k f j := by
    simpa [d, hj, H] using congrFun hf ⟨j, hj⟩
  have hobs (k : ℕ) (w : SeedGrowthSample S) (i : Finset.Iic k) : obs k (H k w) i = X i w := by
    apply congrArg (glueCorners S)
    funext c
    have hi := Finset.mem_Iic.mp i.property
    have he := seed_count_congr (fun j hj => hd k w (H k w) rfl j (hj.trans_le hi)) c
    have hmono : colourCount w.1 i c ≤ colourCount w.1 k c :=
      Nat.count_monotone (p := fun j => w.1 j = c) hi
    change w.2 c (min (colourCount (d k (H k w)) i c) (colourCount w.1 k c)) =
      w.2 c (colourCount w.1 i c)
    rw [← he, min_eq_left hmono]
  have hX (k : ℕ) : Measurable (X k) := by
    rw [show X k = (fun f => obs k f ⟨k, by simp⟩) ∘ H k from
      funext fun w => (hobs k w ⟨k, by simp⟩).symm]
    exact (measurable_of_countable _).comp (hH k)
  have h0 : ∀ᵐ w ∂P, X 0 w = S := by
    have hleaf : ∀ᵐ w ∂P, ∀ c : LpamCorner S, w.2 c 0 = PlaneTree.leaf :=
      ae_all_iff.mpr fun c => seed_paths_ae Q (c := c) plane_ae_leaf
    filter_upwards [hleaf] with w hw
    change glueCorners S (seedPieces w 0) = S
    rw [show seedPieces w 0 = fun _ => PlaneTree.leaf from funext fun c => by
      simpa only [seedPieces, colourCount, Nat.count_zero] using hw c]
    exact glueCorners_leaf S
  apply map_eq_trajMeasure_of_enriched lpamStepKernel S P X hX H hH obs
    (fun k => ae_of_all _ (hobs k)) h0
  intro k f t
  by_cases hex : ∃ w, H k w = f
  · obtain ⟨w₀, hw₀⟩ := hex
    let D := d k f
    let h := w₀.2
    let N := colourCount D k
    have hpref (w : SeedGrowthSample S) : (H k w).1 = f.1 ↔ ∀ j < k, w.1 j = D j := by
      refine ⟨hd k w f, fun hw => ?_⟩
      funext j
      simpa [D, d, H, j.isLt] using hw j j.isLt
    have ha (w : SeedGrowthSample S) : H k w = f ↔ w ∈ seedAtom k D h := by
      have hw₀' : ∀ j < k, w₀.1 j = D j := (hpref w₀).mp (congrArg Prod.fst hw₀)
      constructor
      · intro hw
        have hw' := (hpref w).mp (congrArg Prod.fst hw)
        refine ⟨hw', fun c i hi => ?_⟩
        have hie : i < k + 1 := Nat.lt_succ_of_le (hi.trans (seed_count_le D k c))
        have hh := congrFun (congrFun (congrArg Prod.snd (hw.trans hw₀.symm)) c) (⟨i, hie⟩ : Fin (k + 1))
        change w.2 c (min i (colourCount w.1 k c)) = w₀.2 c (min i (colourCount w₀.1 k c)) at hh
        simpa [seed_count_congr hw' c, seed_count_congr hw₀' c, min_eq_left hi, h, N] using hh
      · intro hw
        rw [← hw₀]
        refine Prod.ext ((hpref w).mpr hw.1 |>.trans (congrArg Prod.fst hw₀).symm) ?_
        funext c j
        change w.2 c (min j.val (colourCount w.1 k c)) =
          w₀.2 c (min j.val (colourCount w₀.1 k c))
        rw [seed_count_congr hw.1 c, seed_count_congr hw₀' c]
        exact hw.2 c _ (min_le_right _ _)
    have hlast : obs k f ⟨k, by simp⟩ = glueCorners S (fun c => h c (N c)) := by
      rw [← hw₀, hobs]
      apply congrArg (glueCorners S)
      funext c
      change w₀.2 c (colourCount w₀.1 k c) = w₀.2 c (colourCount D k c)
      exact congrArg (w₀.2 c) (seed_count_congr ((hpref w₀).mp (congrArg Prod.fst hw₀)) c)
    simp only [Set.ofPred_and, hlast, lpamStepKernel_apply,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rw [show {w | H k w = f} = seedAtom k D h from Set.ext ha]
    by_cases hs : ∀ c, (h c (N c)).size = N c + 1
    · exact seed_atom_step S hS Q hQ k D h t hs
    · push Not at hs
      obtain ⟨c, hc⟩ := hs
      have hn : P (seedAtom k D h) = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [seed_paths_ae Q (c := c) (plane_ae_size (N c))] with w hw hmem
        exact hc (by simpa only [← hmem.2 c (N c) le_rfl] using hw)
      rw [hn, zero_mul]
      exact measure_mono_null Set.inter_subset_left hn
  · have he : {w | H k w = f} = ∅ := by
      ext w
      exact iff_of_false (fun hw => hex ⟨w, hw⟩) (by simp)
    simp [Set.ofPred_and, he]

/-- Proposition 14. The urn clocks applied to independent planted trajectories give the seeded
attachment law, both as a process and at each fixed time. -/
theorem proposition14_proof (S : PlaneTree) (hS : 2 ≤ S.size) :
    ((urnProcessLaw (LpamCorner S)).prod (Measure.pi fun _ : LpamCorner S => planeProcessLaw)).map
        (fun w k => glueCorners S fun c => w.2 c ((w.1 k c + 1) / 2 - 1)) = seededLpamLaw S ∧
    ∀ n, S.size ≤ n →
      ((urnLaw (LpamCorner S) (n - S.size)).toMeasure.prod
        (Measure.pi fun _ : LpamCorner S => planeProcessLaw)).map
          (fun w => glueCorners S fun c => w.2 c ((w.1 c + 1) / 2 - 1)) =
        (seededLpamLaw S).map fun ω => ω (n - S.size) := by
  let C := LpamCorner S
  let copies := Measure.pi fun _ : C => planeProcessLaw
  let cornerNonempty : Nonempty C :=
    Fintype.card_pos_iff.mp (by change 0 < Fintype.card (LpamCorner S); rw [card_lpamCorner]; omega)
  let G := (gammaLaw C).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))
  let gammaProbability : IsProbabilityMeasure (gammaLaw C) := isProbabilityMeasure_gammaLaw C
  let gProbability : IsProbabilityMeasure G := by
    dsimp [G]
    infer_instance
  obtain ⟨δ, hδ, hurn, hpred, _⟩ := exists_urnColour C
  let Q := G.map δ
  let qProbability : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hδ.aemeasurable).mpr gProbability
  have hQ (k : ℕ) (d : ℕ → C) (c : C) :
      Q {e | (∀ j < k, e j = d j) ∧ e k = c} =
        Q {e | ∀ j < k, e j = d j} *
          (((2 * colourCount d k c + 1 : ℕ) : ℝ≥0∞) /
            ((2 * k + Fintype.card C : ℕ) : ℝ≥0∞)) := by
    have hm : MeasurableSet {e : ℕ → C | ∀ j < k, e j = d j} := by
      simp only [Set.ofPred_forall]
      exact .iInter fun j => .iInter fun _ =>
        measurableSet_eq_fun (measurable_pi_apply j) measurable_const
    have hm' : MeasurableSet {e : ℕ → C | (∀ j < k, e j = d j) ∧ e k = c} :=
      hm.inter (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)
    rw [Measure.map_apply hδ hm', Measure.map_apply hδ hm]
    exact hpred k d c
  let U (d : ℕ → C) (k : ℕ) (c : C) := 1 + 2 * colourCount d k c
  have hU : Measurable U := by
    refine .of_eval fun k => .of_eval fun c => ?_
    exact (measurable_of_countable (fun n : ℕ => 1 + 2 * n)).comp (measurable_seed_count k c)
  have hmap : Q.map U = urnProcessLaw C := by
    rw [Measure.map_map hU hδ]
    exact hurn
  let glue (w : (C → ℕ) × SeedPaths S) := glueCorners S (fun c => w.2 c ((w.1 c + 1) / 2 - 1))
  have hglue : Measurable glue := by
    refine (measurable_of_countable (glueCorners S)).comp (Measurable.of_eval fun c =>
      measurable_seed_eval ((measurable_pi_apply c).comp measurable_snd) ?_)
    exact (measurable_of_countable (fun n : ℕ => (n + 1) / 2 - 1)).comp
      ((measurable_pi_apply c).comp measurable_fst)
  let Graft (w : (ℕ → C → ℕ) × SeedPaths S) (k : ℕ) := glue (w.1 k, w.2)
  have hGraft : Measurable Graft :=
    .of_eval fun k => hglue.comp (((measurable_pi_apply k).comp measurable_fst).prodMk measurable_snd)
  have hprocess : ((urnProcessLaw C).prod copies).map Graft = seededLpamLaw S := by
    rw [← hmap, ← Measure.map_id (μ := copies),
      Measure.map_prod_map Q copies hU measurable_id,
      Measure.map_map hGraft (hU.prodMap measurable_id)]
    rw [show Graft ∘ Prod.map U id = (fun w k => glueCorners S (seedPieces w k)) by
      funext w k
      change glueCorners S (fun c => w.2 c ((1 + 2 * colourCount w.1 k c + 1) / 2 - 1)) = _
      apply congrArg (glueCorners S)
      funext c
      exact congrArg (w.2 c) (show (1 + 2 * colourCount w.1 k c + 1) / 2 - 1 =
        colourCount w.1 k c by omega)]
    exact seed_colour_law S hS Q hQ
  refine ⟨hprocess, fun n _ => ?_⟩
  let k := n - S.size
  have hev : Measurable (fun u : ℕ → C → ℕ => u k) := measurable_pi_apply k
  change (((urnLaw C k).toMeasure).prod copies).map glue =
    (seededLpamLaw S).map (fun ω => ω k)
  rw [← map_urnProcessLaw_eval C k, ← Measure.map_id (μ := copies),
    Measure.map_prod_map (urnProcessLaw C) copies hev measurable_id,
    Measure.map_map hglue (hev.prodMap measurable_id), ← hprocess,
    Measure.map_map (measurable_pi_apply k) hGraft]
  rfl

end PreferentialAttachmentSeed
