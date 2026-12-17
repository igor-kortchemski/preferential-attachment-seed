/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Laws of trajectories on countable spaces

Probabilities of finite histories under trajectory laws, their characterization of the law, and the
law of independent chains run on separate clocks.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Set
open scoped ENNReal NNReal BigOperators

namespace PreferentialAttachmentSeed.Splitting

private lemma history_eq_preimage {E : ℕ → Type*} (n : ℕ) (z : (i : ℕ) → E i) :
    {ω | ∀ i ≤ n, ω i = z i} =
      Preorder.frestrictLe n ⁻¹' {fun i : Finset.Iic n => z i} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h
    funext i
    exact h i (Finset.mem_Iic.mp i.property)
  · intro h i hi
    exact congrFun h ⟨i, Finset.mem_Iic.mpr hi⟩

private lemma history_succ_eq_preimage_pair {E : ℕ → Type*} (n : ℕ) (z : (i : ℕ) → E i) :
    {ω | ∀ i ≤ n + 1, ω i = z i} =
      (fun ω => (Preorder.frestrictLe n ω, ω (n + 1))) ⁻¹'
        ({fun i : Finset.Iic n => z i} ×ˢ {z (n + 1)}) := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff]
  constructor
  · intro h
    refine ⟨?_, h (n + 1) le_rfl⟩
    funext i
    exact h i ((Finset.mem_Iic.mp i.property).trans (Nat.le_succ n))
  · rintro ⟨h, hlast⟩ i hi
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · exact congrFun h ⟨i, Finset.mem_Iic.mpr (Nat.le_of_lt_succ hi)⟩
    · exact hlast

private lemma map_frestrictLe_zero_trajMeasure {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)]
    (μ : Measure (E 0)) [IsProbabilityMeasure μ]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, E i) (E (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure μ κ).map (Preorder.frestrictLe 0) =
      μ.map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 => E i)).symm := by
  rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_zero,
    Measure.deterministic_comp_eq_map,
    Measure.map_map (Preorder.measurable_frestrictLe₂ _) (by fun_prop)]
  congr 1

/-- The probability of a finite history under the law of a trajectory on countable spaces. -/
theorem trajMeasure_history {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)] [∀ n, Countable (E n)]
    [∀ n, MeasurableSingletonClass (E n)]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, E i) (E (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    (a : E 0) (n : ℕ) (z : (i : ℕ) → E i) :
    Kernel.trajMeasure (Measure.dirac a) κ {ω | ∀ i ≤ n, ω i = z i} =
      Measure.dirac a {z 0} * ∏ j ∈ Finset.range n, κ j (fun i => z i) {z (j + 1)} := by
  induction n with
  | zero =>
      rw [history_eq_preimage, ← Measure.map_apply (Preorder.measurable_frestrictLe 0)
        (measurableSet_singleton _), map_frestrictLe_zero_trajMeasure,
        Measure.map_dirac' (by fun_prop)]
      let zh : (i : Finset.Iic 0) → E i := fun i => z i
      have heq : uniqueElim (α := fun i : Finset.Iic 0 => E i) a =
          (fun i : Finset.Iic 0 => z i) ↔ a = z 0 := by
        constructor
        · intro h
          have hi := congrFun h default
          change a = z (default : Finset.Iic 0) at hi
          have hd : (default : Finset.Iic 0) = ⟨0, by simp⟩ := Subsingleton.elim _ _
          cases hd
          exact hi
        · intro h
          funext i
          cases Unique.eq_default i
          change a = z (default : Finset.Iic 0)
          have hd : (default : Finset.Iic 0) = ⟨0, by simp⟩ := Subsingleton.elim _ _
          cases hd
          exact h
      have heq' : (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 => E i)).symm a =
          (fun i : Finset.Iic 0 => z i) ↔ a = z 0 := by
        simpa only [MeasurableEquiv.piUnique_symm_apply] using heq
      by_cases h : a = z 0
      · rw [Measure.dirac_apply_of_mem
          (s := ({zh} : Set ((i : Finset.Iic 0) → E i))) (heq'.mpr h),
          Measure.dirac_apply_of_mem (show a ∈ {z 0} from h)]
        simp
      · have h' : uniqueElim (α := fun i : Finset.Iic 0 => E i) a ≠
            (fun i : Finset.Iic 0 => z i) := by
          intro hm
          exact h (heq.mp hm)
        rw [Measure.dirac_apply, Measure.dirac_apply]
        simp [Set.indicator, h, h']
  | succ n ih =>
      rw [history_succ_eq_preimage_pair, ← Measure.map_apply (by fun_prop)
        ((measurableSet_singleton _).prod (measurableSet_singleton _)),
        ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
        lintegral_singleton,
        Measure.map_apply (Preorder.measurable_frestrictLe n) (measurableSet_singleton _),
        ← history_eq_preimage, ih, Finset.prod_range_succ]
      ac_rfl

/-- The probabilities of the finite histories characterize the law of a trajectory. -/
theorem eq_trajMeasure_of_history {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)]
    [∀ n, Countable (E n)] [∀ n, MeasurableSingletonClass (E n)]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, E i) (E (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    (a : E 0) (μ : Measure ((i : ℕ) → E i)) [IsProbabilityMeasure μ]
    (h : ∀ (n : ℕ) (z : (i : ℕ) → E i), μ {ω | ∀ i ≤ n, ω i = z i} =
      Measure.dirac a {z 0} * ∏ j ∈ Finset.range n, κ j (fun i => z i) {z (j + 1)}) :
    μ = Kernel.trajMeasure (Measure.dirac a) κ := by
  classical
  have hne : Nonempty ((i : ℕ) → E i) := by
    by_contra hn
    have hempty : IsEmpty ((i : ℕ) → E i) := not_nonempty_iff.mp hn
    exact IsProbabilityMeasure.ne_zero μ (@Measure.eq_zero_of_isEmpty ((i : ℕ) → E i) _ hempty μ)
  let zbase := Classical.choice hne
  have hmaps (n : ℕ) : μ.map (Preorder.frestrictLe n) =
      (Kernel.trajMeasure (Measure.dirac a) κ).map (Preorder.frestrictLe n) := by
    apply Measure.ext_of_singleton
    intro zh
    let z : (i : ℕ) → E i := fun i =>
      if hi : i ≤ n then zh ⟨i, Finset.mem_Iic.mpr hi⟩ else zbase i
    have hz : Preorder.frestrictLe n z = zh := by
      funext i
      simp [z, Finset.mem_Iic.mp i.property]
    rw [Measure.map_apply (Preorder.measurable_frestrictLe n) (measurableSet_singleton _),
      Measure.map_apply (Preorder.measurable_frestrictLe n) (measurableSet_singleton _)]
    rw [show Preorder.frestrictLe n ⁻¹' {zh} = {ω | ∀ i ≤ n, ω i = z i} by
      rw [history_eq_preimage, ← hz]
      rfl]
    rw [h n z, trajMeasure_history]
  apply ext_of_generate_finite (measurableCylinders E)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro s hs
    simp only [measurableCylinders_nat, Set.mem_iUnion] at hs
    obtain ⟨n, S, hS, rfl⟩ := hs
    change μ (Preorder.frestrictLe n ⁻¹' S) =
      Kernel.trajMeasure (Measure.dirac a) κ (Preorder.frestrictLe n ⁻¹' S)
    rw [← Measure.map_apply (Preorder.measurable_frestrictLe n) hS,
      ← Measure.map_apply (Preorder.measurable_frestrictLe n) hS, hmaps]
  · simp

/-- Independent chains run on separate clocks: given the first `k` colours and the history of each
chain up to its clock, the next colour has its own conditional law, and the chain of that colour makes
a step with its own transition law. -/
theorem clock_step {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C]
    [MeasurableSingletonClass C] {E : C → ℕ → Type*} [∀ c n, MeasurableSpace (E c n)]
    [∀ c n, Countable (E c n)] [∀ c n, MeasurableSingletonClass (E c n)]
    (κ : (c : C) → (n : ℕ) → Kernel (Π i : Finset.Iic n, E c i) (E c (n + 1)))
    [∀ c n, IsMarkovKernel (κ c n)] (a : (c : C) → E c 0) (Q : Measure (ℕ → C))
    [IsProbabilityMeasure Q] (k : ℕ) (d : ℕ → C) (h : (c : C) → (n : ℕ) → E c n) (c : C)
    (t : E c (Nat.count (fun j => d j = c) k + 1)) :
    (Q.prod (Measure.pi fun c => Kernel.trajMeasure (Measure.dirac (a c)) (κ c)))
        {w | ((∀ j < k, w.1 j = d j) ∧
            ∀ c', ∀ i ≤ Nat.count (fun j => d j = c') k, w.2 c' i = h c' i) ∧
          w.1 k = c ∧ w.2 c (Nat.count (fun j => d j = c) k + 1) = t} =
      Q {δ | (∀ j < k, δ j = d j) ∧ δ k = c} *
        (∏ c', Kernel.trajMeasure (Measure.dirac (a c')) (κ c')
          {ω | ∀ i ≤ Nat.count (fun j => d j = c') k, ω i = h c' i}) *
        κ c (Nat.count (fun j => d j = c) k) (fun i => h c i) {t} := by
  classical
  let N (c' : C) := Nat.count (fun j => d j = c') k
  let A : Set (ℕ → C) := {δ | (∀ j < k, δ j = d j) ∧ δ k = c}
  let S : (c' : C) → Set ((n : ℕ) → E c' n) := fun c' =>
    if hc' : c' = c then by
      subst c'
      exact {ω | (∀ i ≤ N c, ω i = h c i) ∧ ω (N c + 1) = t}
    else {ω | ∀ i ≤ N c', ω i = h c' i}
  have hset : {w | ((∀ j < k, w.1 j = d j) ∧
            ∀ c', ∀ i ≤ Nat.count (fun j => d j = c') k, w.2 c' i = h c' i) ∧
          w.1 k = c ∧ w.2 c (Nat.count (fun j => d j = c) k + 1) = t} =
      A ×ˢ Set.pi Set.univ S := by
    ext w
    constructor
    · rintro ⟨⟨hcol, hhist⟩, hnext, ht⟩
      refine ⟨⟨hcol, hnext⟩, fun c' _ => ?_⟩
      by_cases hc' : c' = c
      · subst c'
        simpa [S, Set.mem_ofPred_eq] using And.intro (hhist c) ht
      · simpa [S, hc', Set.mem_ofPred_eq] using hhist c'
    · rintro ⟨hA, hS⟩
      have hSc := hS c (Set.mem_univ c)
      have hc : (∀ i ≤ N c, w.2 c i = h c i) ∧ w.2 c (N c + 1) = t := by
        simpa [S, Set.mem_ofPred_eq] using hSc
      have hhist : ∀ c', ∀ i ≤ N c', w.2 c' i = h c' i := by
        intro c'
        by_cases hc' : c' = c
        · subst c'
          exact hc.1
        · simpa [S, hc', Set.mem_ofPred_eq] using hS c' (Set.mem_univ c')
      exact ⟨⟨hA.1, hhist⟩, hA.2, hc.2⟩
  change (Q.prod (Measure.pi fun c' => Kernel.trajMeasure (Measure.dirac (a c')) (κ c'))) _ = _
  rw [hset, Measure.prod_prod, Measure.pi_pi]
  let zc := Function.update (h c) (N c + 1) t
  have hSc : S c = {ω | ∀ i ≤ N c + 1, ω i = zc i} := by
    simp only [S, dite_eq_left rfl]
    ext ω
    constructor
    · rintro ⟨hh, ht⟩ i hi
      by_cases hiN : i = N c + 1
      · subst i
        simpa [zc] using ht
      · have hi' : i ≤ N c := by omega
        simpa [zc, Function.update_of_ne hiN] using hh i hi'
    · intro hh
      constructor
      · intro i hi
        have hiN : i ≠ N c + 1 := by omega
        simpa [zc, Function.update_of_ne hiN] using hh i (hi.trans (Nat.le_succ _))
      · simpa [zc] using hh (N c + 1) le_rfl
  have hmeasure (c' : C) : Kernel.trajMeasure (Measure.dirac (a c')) (κ c') (S c') =
      if c' = c then
        Kernel.trajMeasure (Measure.dirac (a c)) (κ c)
            {ω | ∀ i ≤ N c, ω i = h c i} * κ c (N c) (fun i => h c i) {t}
      else Kernel.trajMeasure (Measure.dirac (a c')) (κ c')
          {ω | ∀ i ≤ N c', ω i = h c' i} := by
    by_cases hc' : c' = c
    · subst c'
      rw [ite_eq_left rfl, hSc, trajMeasure_history, trajMeasure_history, Finset.prod_range_succ]
      have hz (i : ℕ) (hi : i ≤ N c) : zc i = h c i := by
        simp [zc, Function.update_of_ne (show i ≠ N c + 1 by omega)]
      have hzero : zc 0 = h c 0 := hz 0 (Nat.zero_le _)
      have hlast : (fun i : Finset.Iic (N c) => zc i) = (fun i : Finset.Iic (N c) => h c i) := by
        funext i
        exact hz i (Finset.mem_Iic.mp i.property)
      have hprod : (∏ j ∈ Finset.range (N c), κ c j (fun i => zc i) {zc (j + 1)}) =
          ∏ j ∈ Finset.range (N c), κ c j (fun i => h c i) {h c (j + 1)} := by
        apply Finset.prod_congr rfl
        intro j hj
        have hj' : j + 1 ≤ N c := Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hj)
        rw [show (fun i : Finset.Iic j => zc i) = (fun i : Finset.Iic j => h c i) by
          funext i
          exact hz i (by have hi := Finset.mem_Iic.mp i.property; omega),
          hz (j + 1) hj']
      rw [hzero, hlast, hprod]
      simp [zc, mul_assoc]
    · rw [ite_eq_right hc']
      simp only [S, dite_eq_right hc']
  simp_rw [hmeasure]
  calc
    Q A * ∏ c', (if c' = c then
        Kernel.trajMeasure (Measure.dirac (a c)) (κ c)
            {ω | ∀ i ≤ N c, ω i = h c i} * κ c (N c) (fun i => h c i) {t}
      else Kernel.trajMeasure (Measure.dirac (a c')) (κ c')
          {ω | ∀ i ≤ N c', ω i = h c' i}) =
        Q A * ((∏ c', Kernel.trajMeasure (Measure.dirac (a c')) (κ c')
          {ω | ∀ i ≤ N c', ω i = h c' i}) * κ c (N c) (fun i => h c i) {t}) := by
      congr 1
      calc
        _ = ∏ c', Kernel.trajMeasure (Measure.dirac (a c')) (κ c')
              {ω | ∀ i ≤ N c', ω i = h c' i} *
            (if c' = c then κ c (N c) (fun i => h c i) {t} else 1) := by
          apply Finset.prod_congr rfl
          intro c' _
          by_cases hc' : c' = c
          · subst c'
            simp
          · simp [hc']
        _ = _ := by rw [Finset.prod_mul_distrib]; simp
    _ = _ := by simp [A, N, mul_assoc]

/-- A process observed from a larger countable history `H n`, whose next state has the transition law
`κ n` given the larger history, is the trajectory with these transitions. -/
theorem map_eq_trajMeasure_of_enriched {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)]
    [∀ n, Countable (E n)] [∀ n, MeasurableSingletonClass (E n)]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, E i) (E (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    (a : E 0) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {F : ℕ → Type*} [∀ n, MeasurableSpace (F n)] [∀ n, Countable (F n)]
    [∀ n, MeasurableSingletonClass (F n)]
    (X : (n : ℕ) → Ω → E n) (hX : ∀ n, Measurable (X n))
    (H : (n : ℕ) → Ω → F n) (hH : ∀ n, Measurable (H n))
    (obs : (n : ℕ) → F n → Π i : Finset.Iic n, E i)
    (hobs : ∀ n, ∀ᵐ ω ∂P, ∀ i : Finset.Iic n, obs n (H n ω) i = X i ω)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = a)
    (hstep : ∀ (n : ℕ) (f : F n) (t : E (n + 1)), P {ω | H n ω = f ∧ X (n + 1) ω = t} =
      P {ω | H n ω = f} * κ n (obs n f) {t}) :
    P.map (fun ω n => X n ω) = Kernel.trajMeasure (Measure.dirac a) κ := by
  classical
  apply eq_trajMeasure_of_history κ a
  intro n z
  rw [history_eq_preimage, Measure.map_apply (measurable_pi_iff.mpr hX)
    ((Preorder.measurable_frestrictLe n) (measurableSet_singleton _))]
  rw [show (fun ω n => X n ω) ⁻¹' (Preorder.frestrictLe n ⁻¹'
      {fun i : Finset.Iic n => z i}) = {ω | ∀ i ≤ n, X i ω = z i} by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro hh i hi
      exact congrFun hh ⟨i, Finset.mem_Iic.mpr hi⟩
    · intro hh
      funext i
      exact hh i (Finset.mem_Iic.mp i.property)]
  let good (m : ℕ) (f : F m) : Prop := ∀ i : Finset.Iic m, obs m f i = z i
  have hsum (m : ℕ) (A : Set Ω) : P A =
      ∑' f : F m, P ({ω | H m ω = f} ∩ A) := by
    let η := (P.restrict A).map (H m)
    calc
      P A = η Set.univ := by
        simp [η, Measure.map_apply (hH m) MeasurableSet.univ]
      _ = ∑' f : F m, η {f} := by
        simpa using (Measure.tsum_indicator_apply_singleton η Set.univ MeasurableSet.univ).symm
      _ = ∑' f : F m, P ({ω | H m ω = f} ∩ A) := by
        apply tsum_congr
        intro f
        simp [η, Measure.map_apply (hH m) (measurableSet_singleton f),
          Measure.restrict_apply ((hH m) (measurableSet_singleton f))]
        rfl
  have hgood (m : ℕ) (f : F m) (hf : good m f) (B : Set Ω) :
      P ({ω | H m ω = f} ∩ ({ω | ∀ i ≤ m, X i ω = z i} ∩ B)) = P ({ω | H m ω = f} ∩ B) := by
    apply measure_congr
    filter_upwards [hobs m] with ω hω
    apply propext
    constructor
    · rintro ⟨h₁, _, h₂⟩
      exact ⟨h₁, h₂⟩
    · rintro ⟨h₁, h₂⟩
      refine ⟨h₁, fun i hi => ?_, h₂⟩
      have h₃ : H m ω = f := h₁
      have h₄ := hω ⟨i, Finset.mem_Iic.mpr hi⟩
      rw [h₃, hf] at h₄
      exact h₄.symm
  have hbad (m : ℕ) (f : F m) (hf : ¬good m f) (B : Set Ω) :
      P ({ω | H m ω = f} ∩ ({ω | ∀ i ≤ m, X i ω = z i} ∩ B)) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hobs m] with ω hω
    rintro ⟨h₁, h₂, _⟩
    have h₃ : H m ω = f := h₁
    apply hf
    intro i
    rw [← h₃, hω i]
    exact h₂ i (Finset.mem_Iic.mp i.property)
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty, mul_one,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases ha : a = z 0
    · rw [Set.indicator_of_mem (show a ∈ ({z 0} : Set (E 0)) from ha), Pi.one_apply]
      rw [← measure_univ (μ := P)]
      apply measure_congr
      filter_upwards [h0] with ω hω
      apply propext
      refine ⟨fun _ => trivial, fun _ i hi => ?_⟩
      obtain rfl := Nat.le_zero.mp hi
      exact hω.trans ha
    · rw [Set.indicator_of_notMem (show a ∉ ({z 0} : Set (E 0)) from ha),
        measure_eq_zero_iff_ae_notMem]
      filter_upwards [h0] with ω hω h
      exact ha (hω.symm.trans (h 0 le_rfl))
  | succ m ih =>
    have hset : {ω | ∀ i ≤ m + 1, X i ω = z i} =
        {ω | ∀ i ≤ m, X i ω = z i} ∩ {ω | X (m + 1) ω = z (m + 1)} := by
      ext ω
      constructor
      · intro h
        exact ⟨fun i hi => h i (hi.trans (Nat.le_succ _)), h _ le_rfl⟩
      · rintro ⟨h₁, h₂⟩ i hi
        rcases Nat.lt_or_eq_of_le hi with hi | rfl
        · exact h₁ i (Nat.lt_succ_iff.mp hi)
        · exact h₂
    have hfactor (f : F m) : P ({ω | H m ω = f} ∩
        ({ω | ∀ i ≤ m, X i ω = z i} ∩ {ω | X (m + 1) ω = z (m + 1)})) =
        P ({ω | H m ω = f} ∩ {ω | ∀ i ≤ m, X i ω = z i}) *
          κ m (fun i => z i) {z (m + 1)} := by
      by_cases hf : good m f
      · have h₁ := hgood m f hf Set.univ
        rw [Set.inter_univ, Set.inter_univ] at h₁
        have h₂ := hstep m f (z (m + 1))
        rw [show obs m f = fun i : Finset.Iic m => z i from funext hf] at h₂
        rw [hgood m f hf, h₁]
        exact h₂
      · have h₁ := hbad m f hf Set.univ
        rw [Set.inter_univ] at h₁
        rw [hbad m f hf, h₁, zero_mul]
    rw [hset, hsum m, tsum_congr hfactor, ENNReal.tsum_mul_right, ← hsum m, ih,
      Finset.prod_range_succ, mul_assoc]

/-- A measurable choice of the limit of a sequence, wherever it converges. -/
theorem exists_measurable_limit {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E] [Nonempty E] (f : ℕ → Ω → E)
    (hf : ∀ n, Measurable (f n)) :
    ∃ g : Ω → E, Measurable g ∧
      ∀ ω, (∃ l, Tendsto (fun n => f n ω) atTop (𝓝 l)) → Tendsto (fun n => f n ω) atTop (𝓝 (g ω)) := by
  refine ⟨fun ω => limUnder atTop (fun n => f n ω),
    (StronglyMeasurable.limUnder (l := atTop) (fun n => (hf n).stronglyMeasurable)).measurable, ?_⟩
  rintro ω ⟨l, hl⟩
  change Tendsto (fun n => f n ω) atTop (𝓝 (limUnder atTop (fun n => f n ω)))
  rwa [hl.limUnder_eq]

/-- An arbitrary property that holds almost surely at a continuous image holds almost surely for the
image measure. -/
theorem ae_map_of_continuous {D E : Type*} [TopologicalSpace D] [PolishSpace D] [MeasurableSpace D]
    [BorelSpace D] [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    (η : Measure D) [IsFiniteMeasure η] {f : D → E} (hf : Continuous f) {P : E → Prop}
    (hP : ∀ᵐ d ∂η, P (f d)) : ∀ᵐ e ∂(η.map f), P e := by
  classical
  obtain ⟨N, hbadN, hN, hN0⟩ := exists_measurable_superset_of_null (μ := η)
    (s := {d | ¬ P (f d)}) (ae_iff.mp hP)
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨K, hKN, hK, hKε⟩ := hN.compl.exists_isCompact_sdiff_lt (ε := ε)
    (measure_ne_top η _) (by exact_mod_cast hε.ne')
  have hKf : MeasurableSet (f '' K) := (hK.image hf).isClosed.measurableSet
  have hsub : {e | ¬ P e} ⊆ (f '' K)ᶜ := by
    rintro e he ⟨d, hdK, rfl⟩
    exact he (not_not.mp (fun hbad => hKN hdK (hbadN hbad)))
  calc
    η.map f {e | ¬ P e} ≤ η.map f (f '' K)ᶜ := measure_mono hsub
    _ = η (f ⁻¹' (f '' K)ᶜ) := Measure.map_apply hf.measurable hKf.compl
    _ ≤ η (N ∪ (Nᶜ \ K)) := measure_mono (by
      rintro d hd
      by_cases hdN : d ∈ N
      · exact Or.inl hdN
      · exact Or.inr ⟨hdN, fun hdK => hd ⟨d, hdK, rfl⟩⟩)
    _ ≤ η N + η (Nᶜ \ K) := measure_union_le _ _
    _ ≤ 0 + ε := by simpa [hN0] using hKε.le

end PreferentialAttachmentSeed.Splitting
