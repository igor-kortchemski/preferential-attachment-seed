/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Splitting.Defs
public import PreferentialAttachmentSeed.Proofs.Splitting.GammaWeights
public import PreferentialAttachmentSeed.Proofs.Splitting.Trajectory
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw

/-!
# The Polya urn from uniform times and Gamma weights

The law of the urn trajectory at a fixed time, and the construction of the urn colours from
independent uniform draws and normalized Gamma weights.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner BigOperators

namespace PreferentialAttachmentSeed.Splitting

/-- The state at a fixed time in the urn trajectory has the law of the iterated urn step. -/
theorem map_urnProcessLaw_eval (C : Type) [Fintype C] (k : ℕ) :
    (urnProcessLaw C).map (fun U => U k) = (urnLaw C k).toMeasure := by
  induction k with
  | zero =>
    apply Measure.ext_of_singleton
    intro a
    rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton a)]
    rw [urnProcessLaw, urnLaw, Function.iterate_zero_apply]
    rw [show (fun U : ℕ → C → ℕ => U 0) ⁻¹' {a} =
        {U | ∀ i ≤ 0, U i = (fun _ : ℕ => a) i} by ext U; simp,
      trajMeasure_history, PMF.toMeasure_pure]
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]
  | succ k ih =>
    let P := urnProcessLaw C
    let last := fun h : Finset.Iic k → C → ℕ => h ⟨k, by simp⟩
    have hm : Measurable last := measurable_pi_apply _
    have hsplit : (P.map (Preorder.frestrictLe k)) ⊗ₘ urnKernel C k =
        P.map (fun x => (Preorder.frestrictLe k x, x (k + 1))) :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    have hlast : (P.map (Preorder.frestrictLe k)).map last = (urnLaw C k).toMeasure := by
      rw [Measure.map_map hm (Preorder.measurable_frestrictLe k)]
      exact ih
    have hev : Measurable (fun U : ℕ → C → ℕ => U (k + 1)) := measurable_pi_apply _
    ext s hs
    calc
      P.map (fun U => U (k + 1)) s =
          ((P.map (Preorder.frestrictLe k)) ⊗ₘ urnKernel C k) (univ ×ˢ s) := by
        rw [hsplit, Measure.map_apply (by fun_prop) (MeasurableSet.univ.prod hs),
          Measure.map_apply hev hs]
        congr 1
        ext U
        simp
      _ = ∫⁻ a, (urnStep a).toMeasure s ∂(urnLaw C k).toMeasure := by
        rw [Measure.compProd_apply_prod MeasurableSet.univ hs, setLIntegral_univ,
          ← hlast, lintegral_map (measurable_of_countable _) hm]
        rfl
      _ = (urnLaw C (k + 1)).toMeasure s := by
        have hrec : urnLaw C (k + 1) = (urnLaw C k).bind urnStep :=
          Function.iterate_succ_apply' (fun p : PMF (C → ℕ) => p.bind urnStep) k (PMF.pure fun _ => 1)
        rw [lintegral_countable', hrec, PMF.toMeasure_bind_apply _ _ _ hs]
        simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]

private def urnUniform : Measure (ℕ → unitInterval) :=
  Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)

private instance urnUniform_probability : IsProbabilityMeasure urnUniform := by
  unfold urnUniform
  infer_instance

private instance urnGamma_probability (C : Type) [Fintype C] :
    IsProbabilityMeasure (gammaLaw C) := isProbabilityMeasure_gammaLaw C

variable {C : Type} [Fintype C]

private def urnEnum : C ≃ Fin (Fintype.card C) := Fintype.equivFin C

private def urnPrefix (g : C → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, if h : j < Fintype.card C then
    gammaWeight g (urnEnum.symm ⟨j, h⟩) else 0

@[fun_prop] private lemma measurable_urnPrefix (n : ℕ) :
    Measurable (fun g : C → ℝ => urnPrefix g n) := by
  unfold urnPrefix
  apply Finset.measurable_sum
  intro j _
  split_ifs <;> fun_prop

private lemma urnPrefix_succ (g : C → ℝ) (c : C) :
    urnPrefix g ((urnEnum c).val + 1) = urnPrefix g (urnEnum c).val + gammaWeight g c := by
  simp [urnPrefix, Finset.sum_range_succ, (urnEnum c).isLt]

private lemma urnPrefix_total (g : C → ℝ) :
    urnPrefix g (Fintype.card C) = ∑ c, gammaWeight g c := by
  unfold urnPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  simpa using urnEnum.symm.sum_comp (gammaWeight g)

private lemma urnPrefix_mono (g : C → ℝ) (h : ∀ c, 0 ≤ gammaWeight g c) :
    Monotone (urnPrefix g) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold urnPrefix
  rw [Finset.sum_range_succ]
  apply le_add_of_nonneg_right
  split_ifs
  · exact h _
  · exact le_rfl

private def urnCell (c : C) (w : (C → ℝ) × unitInterval) : Prop :=
  urnPrefix w.1 (urnEnum c).val ≤ (w.2 : ℝ) ∧
    (w.2 : ℝ) < urnPrefix w.1 ((urnEnum c).val + 1)

private lemma measurableSet_urnCell (c : C) :
    MeasurableSet {w | urnCell c w} := by
  exact (measurableSet_le ((measurable_urnPrefix _).comp measurable_fst)
    (measurable_subtype_coe.comp measurable_snd)).inter
    (measurableSet_lt (measurable_subtype_coe.comp measurable_snd)
      ((measurable_urnPrefix _).comp measurable_fst))

private lemma urnCell_unique (g : C → ℝ) (u : unitInterval)
    (hp : ∀ c, 0 ≤ gammaWeight g c) (hs : ∑ c, gammaWeight g c = 1) (hu : (u : ℝ) < 1) :
    ∃! c, urnCell c (g, u) := by
  classical
  have hex : ∃ n, (u : ℝ) < urnPrefix g n :=
    ⟨Fintype.card C, by rwa [urnPrefix_total, hs]⟩
  let n := Nat.find hex
  have hn : (u : ℝ) < urnPrefix g n := Nat.find_spec hex
  have hm := Nat.find_min' hex (m := Fintype.card C) (by rwa [urnPrefix_total, hs])
  have hn0 : n ≠ 0 := by
    intro he
    have hu0 := u.property.1
    rw [he] at hn
    simp [urnPrefix, not_lt.mpr hu0] at hn
  let c : C := urnEnum.symm ⟨n - 1, by omega⟩
  have hc : (urnEnum c).val = n - 1 := by simp [c]
  have hcell : urnCell c (g, u) := by
    change urnPrefix g (urnEnum c).val ≤ (u : ℝ) ∧ _ < urnPrefix g ((urnEnum c).val + 1)
    rw [hc, show n - 1 + 1 = n by omega]
    exact ⟨le_of_not_gt (Nat.find_min hex (by omega)), hn⟩
  refine ⟨c, hcell, fun d hd => ?_⟩
  apply urnEnum.injective
  apply Fin.ext
  have hmono := urnPrefix_mono g hp
  rcases lt_trichotomy (urnEnum d).val (urnEnum c).val with h | h | h
  · exact False.elim ((not_lt_of_ge ((hmono (Nat.succ_le_of_lt h)).trans hcell.1)) hd.2)
  · exact h
  · exact False.elim ((not_lt_of_ge ((hmono (Nat.succ_le_of_lt h)).trans hd.1)) hcell.2)

variable [Nonempty C]

/-- Select the colour of the cumulative weight interval containing the uniform time,
using a fixed colour when there is no unique interval. -/
private def urnPick (w : (C → ℝ) × unitInterval) : C :=
  open Classical in
  if h : ∃! c, urnCell c w then h.exists.choose else Classical.choice inferInstance

private lemma urnPick_eq_iff {w : (C → ℝ) × unitInterval}
    (h : ∃! c, urnCell c w) (c : C) : urnPick w = c ↔ urnCell c w := by
  classical
  rw [urnPick, dite_eq_left h]
  exact ⟨fun he => he ▸ h.exists.choose_spec,
    fun hc => (h.unique hc h.exists.choose_spec).symm⟩

@[fun_prop] private lemma measurable_urnPick [MeasurableSpace C] [MeasurableSingletonClass C] :
    Measurable (urnPick : (C → ℝ) × unitInterval → C) := by
  classical
  apply measurable_to_countable'
  intro c
  have hu (d : C) : MeasurableSet {w : (C → ℝ) × unitInterval |
      urnCell d w ∧ ∀ e : C, urnCell e w → e = d} := by
    have hi (e : C) : MeasurableSet {w : (C → ℝ) × unitInterval | urnCell e w → e = d} := by
      by_cases h : e = d
      · simp [h]
      · rw [show {w : (C → ℝ) × unitInterval | urnCell e w → e = d} =
          {w | urnCell e w}ᶜ by ext w; simp [h]]
        exact (measurableSet_urnCell e).compl
    convert (measurableSet_urnCell d).inter (MeasurableSet.iInter hi) using 1
    ext w
    simp
  have hex : MeasurableSet {w : (C → ℝ) × unitInterval | ∃! d, urnCell d w} := by
    convert MeasurableSet.iUnion hu using 1
    ext w
    simp [ExistsUnique]
  convert (hex.inter (measurableSet_urnCell c)).union
    (hex.compl.inter (show MeasurableSet {w : (C → ℝ) × unitInterval |
      (Classical.choice (inferInstance : Nonempty C)) = c} from by
        by_cases h : Classical.choice (inferInstance : Nonempty C) = c <;> simp [h])) using 1
  ext w
  by_cases h : ∃! d, urnCell d w
  · simpa [h] using urnPick_eq_iff h c
  · simp [urnPick, h]

private lemma volume_urnPick [MeasurableSpace C] [MeasurableSingletonClass C]
    (g : C → ℝ) (hp : ∀ c, 0 ≤ gammaWeight g c) (hs : ∑ c, gammaWeight g c = 1) (c : C) :
    (volume : Measure unitInterval) {u | urnPick (g, u) = c} =
      ENNReal.ofReal (gammaWeight g c) := by
  let L := urnPrefix g (urnEnum c).val
  let R := urnPrefix g ((urnEnum c).val + 1)
  have hm := urnPrefix_mono g hp
  have hL : 0 ≤ L := by
    simpa [L, urnPrefix] using hm (Nat.zero_le (urnEnum c).val)
  have hLR : L ≤ R := hm (Nat.le_succ _)
  have hR : R ≤ 1 := by
    have h := hm (Nat.succ_le_of_lt (urnEnum c).isLt)
    rwa [urnPrefix_total, hs] at h
  let l : unitInterval := ⟨L, hL, hLR.trans hR⟩
  let r : unitInterval := ⟨R, hL.trans hLR, hR⟩
  calc
    (volume : Measure unitInterval) {u | urnPick (g, u) = c} = volume (Ico l r) := by
      apply measure_congr
      have h : ∀ᵐ u : unitInterval ∂volume, u ≠ 1 :=
        compl_mem_ae_iff.mpr (measure_singleton (1 : unitInterval))
      filter_upwards [h] with u hu
      have hu' : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 fun he => hu (Subtype.ext he)
      exact propext (urnPick_eq_iff (urnCell_unique g u hp hs hu') c)
    _ = _ := by
      rw [unitInterval.volume_Ico]
      change ENNReal.ofReal (R - L) = _
      simp [R, L, urnPrefix_succ]

variable [MeasurableSpace C] [MeasurableSingletonClass C]

private def urnColours (w : (C → ℝ) × (ℕ → unitInterval)) (n : ℕ) : C :=
  urnPick (w.1, w.2 n)

@[fun_prop] private lemma measurable_urnColours :
    Measurable (urnColours : (C → ℝ) × (ℕ → unitInterval) → ℕ → C) := by
  apply Measurable.of_eval
  intro n
  exact measurable_urnPick.comp (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd))

open scoped Classical in
omit [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private lemma colourCount_sum (d : ℕ → C) (k : ℕ) (c : C) :
    colourCount d k c = ∑ j ∈ Finset.range k, if d j = c then 1 else 0 := by
  induction k with
  | zero => simp [colourCount]
  | succ k ih =>
    rw [show colourCount d (k + 1) c = colourCount d k c + (if d k = c then 1 else 0) by
      exact Nat.count_succ (fun j => d j = c) k, Finset.sum_range_succ, ih]

omit [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private lemma colourCount_total (d : ℕ → C) (k : ℕ) : ∑ c, colourCount d k c = k := by
  classical
  simp_rw [colourCount_sum]
  rw [Finset.sum_comm]
  simp

omit [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private lemma prod_weight_count (p : C → ℝ) (d : ℕ → C) (k : ℕ) :
    (∏ j ∈ Finset.range k, p (d j)) = ∏ c, p c ^ colourCount d k c := by
  classical
  induction k with
  | zero => simp [colourCount]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    simp_rw [colourCount_sum, Finset.sum_range_succ, pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [← Fintype.prod_ite_eq (d k) p]
    apply Finset.prod_congr rfl
    intro c _
    by_cases h : d k = c <;> simp [h]

private lemma urnWord (S : Finset ℕ) (d : ℕ → C) :
    ((gammaLaw C).prod urnUniform) {w | ∀ j ∈ S, urnColours w j = d j} =
      ENNReal.ofReal (∫ g, ∏ j ∈ S, gammaWeight g (d j) ∂gammaLaw C) := by
  have hm (j : ℕ) : Measurable (fun w : (C → ℝ) × (ℕ → unitInterval) => urnColours w j) :=
    (measurable_pi_apply j).comp measurable_urnColours
  have hset : MeasurableSet {w : (C → ℝ) × (ℕ → unitInterval) |
      ∀ j ∈ S, urnColours w j = d j} := by
    convert MeasurableSet.iInter (fun j : S => (hm j) (measurableSet_singleton (d j))) using 1
    ext w
    simp
  rw [Measure.prod_apply hset]
  have hweight : ∀ᵐ g ∂gammaLaw C, ∀ c, gammaWeight g c ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [ae_gammaWeight C] with g hg c
    exact ⟨(hg.2.1 c).le, hg.2.2 ▸
      Finset.single_le_sum (f := gammaWeight g) (fun d _ => (hg.2.1 d).le) (Finset.mem_univ c)⟩
  have hprod : ∀ᵐ g ∂gammaLaw C, (∏ j ∈ S, gammaWeight g (d j)) ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hweight] with g hg
    exact ⟨Finset.prod_nonneg fun j _ => (hg (d j)).1,
      Finset.prod_le_one₀ (fun j _ => (hg (d j)).1) fun j _ => (hg (d j)).2⟩
  have hmeas : Measurable (fun g : C → ℝ => ∏ j ∈ S, gammaWeight g (d j)) := by fun_prop
  rw [ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_bound hmeas.aestronglyMeasurable 1 (by
      filter_upwards [hprod] with g hg
      exact (Real.norm_of_nonneg hg.1).trans_le hg.2))
    (hprod.mono fun g hg => hg.1)]
  apply lintegral_congr_ae
  filter_upwards [ae_gammaWeight C] with g hg
  let A (j : ℕ) : Set unitInterval := {u | urnPick (g, u) = d j}
  have he : Prod.mk g ⁻¹' {w | ∀ j ∈ S, urnColours w j = d j} = Set.pi (↑S) A := by
    ext u
    rfl
  change urnUniform (Prod.mk g ⁻¹' _) = _
  have hA (j : ℕ) : MeasurableSet (A j) :=
    (measurable_urnPick.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton _)
  rw [he, urnUniform, Measure.infinitePi_pi _ (fun j _ => hA j)]
  simp_rw [A, volume_urnPick g (fun c => (hg.2.1 c).le) hg.2.2]
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => (hg.2.1 (d j)).le)]

private def urnProb (d : ℕ → C) (k : ℕ) (c : C) : ℝ≥0∞ :=
  (((2 * colourCount d k c + 1 : ℕ) : ℝ≥0∞) / ((2 * k + Fintype.card C : ℕ) : ℝ≥0∞))

private lemma urnPrediction [DecidableEq C] (k : ℕ) (d : ℕ → C) (c : C) :
    ((gammaLaw C).prod urnUniform) {w | (∀ j < k, urnColours w j = d j) ∧ urnColours w k = c} =
      ((gammaLaw C).prod urnUniform) {w | ∀ j < k, urnColours w j = d j} * urnProb d k c := by
  let e := Function.update d k c
  have he : {w | (∀ j < k, urnColours w j = d j) ∧ urnColours w k = c} =
      {w | ∀ j ∈ insert k (Finset.range k), urnColours w j = e j} := by
    ext w
    simp only [mem_ofPred_eq, Finset.mem_insert, Finset.mem_range, or_imp, forall_and,
      forall_eq, e, Function.update_self]
    rw [and_comm]
    exact and_congr_right fun _ => forall_congr' fun j => by
      by_cases hj : j < k
      · simp [hj, Function.update_of_ne (ne_of_lt hj)]
      · simp [hj]
  rw [he, urnWord]
  simp_rw [Finset.prod_insert (Finset.notMem_range_self), show e k = c by simp [e]]
  have hp (g : C → ℝ) :
      (∏ j ∈ Finset.range k, gammaWeight g (e j)) = ∏ j ∈ Finset.range k, gammaWeight g (d j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [e, Function.update_of_ne (ne_of_lt (Finset.mem_range.mp hj))]
  simp_rw [hp, prod_weight_count (gammaWeight _) d k, integral_gammaWeight_succ, colourCount_total]
  have hright : {w | ∀ j < k, urnColours w j = d j} =
      {w | ∀ j ∈ Finset.range k, urnColours w j = d j} := by
    ext w
    simp
  rw [hright, urnWord]
  simp_rw [prod_weight_count (gammaWeight _) d k]
  rw [ENNReal.ofReal_mul (by positivity), mul_comm]
  congr 1
  have hr : ((colourCount d k c : ℝ) + 1 / 2) / ((k : ℝ) + (Fintype.card C : ℝ) / 2) =
      (↑(2 * colourCount d k c + 1 : ℕ) : ℝ) / (↑(2 * k + Fintype.card C : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [hr, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rfl

private lemma urnFrequencies :
    ∀ᵐ w ∂((gammaLaw C).prod urnUniform), ∀ c,
      Tendsto (fun k : ℕ => (colourCount (urnColours w) k c : ℝ) / k)
        atTop (𝓝 (gammaWeight w.1 c)) ∧
      Tendsto (fun k => colourCount (urnColours w) k c) atTop atTop := by
  classical
  have hlim (c : C) :
      ∀ᵐ w ∂((gammaLaw C).prod urnUniform),
        Tendsto (fun k : ℕ => (colourCount (urnColours w) k c : ℝ) / k)
          atTop (𝓝 (gammaWeight w.1 c)) := by
    have hm (k : ℕ) : Measurable (fun d : ℕ → C => colourCount d k c) := by
      let f : C → ℕ := fun a => if a = c then 1 else 0
      have hf : Measurable (fun d : ℕ → C => ∑ j ∈ Finset.range k, f (d j)) :=
        Finset.measurable_sum _ fun j _ => (measurable_of_countable f).comp (measurable_pi_apply j)
      convert hf using 1
      funext d
      exact colourCount_sum d k c
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun (fun k => ?_)
      ((measurable_gammaWeight c).comp measurable_fst))).mpr ?_
    · exact (measurable_of_countable (fun n : ℕ => (n : ℝ) / k)).comp
        ((hm k).comp measurable_urnColours)
    · filter_upwards [ae_gammaWeight C] with g hg
      let A : Set unitInterval := {u | urnPick (g, u) = c}
      have hA : MeasurableSet A :=
        (measurable_urnPick.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton _)
      let f := A.indicator (fun _ => (1 : ℝ))
      have hf : Measurable f := measurable_const.indicator hA
      let X (i : ℕ) (u : ℕ → unitInterval) := f (u i)
      have hX (i : ℕ) : Measurable (X i) := hf.comp (measurable_pi_apply i)
      have hmap (i : ℕ) : urnUniform.map (X i) = (volume : Measure unitInterval).map f := by
        rw [show X i = f ∘ (fun u : ℕ → unitInterval => u i) from rfl, ← Measure.map_map hf
          (measurable_pi_apply i), urnUniform, Measure.infinitePi_map_eval]
      have hident (i : ℕ) : IdentDistrib (X i) (X 0) urnUniform urnUniform :=
        ⟨(hX i).aemeasurable, (hX 0).aemeasurable, (hmap i).trans (hmap 0).symm⟩
      have hindep : iIndepFun X urnUniform := iIndepFun_infinitePi (fun _ => hf)
      have hint : Integrable (X 0) urnUniform :=
        Integrable.of_bound (hX 0).aestronglyMeasurable 1 (ae_of_all _ fun u => by
          by_cases h : u 0 ∈ A <;> simp [X, f, Set.indicator, h])
      have hmean : ∫ u, X 0 u ∂urnUniform = gammaWeight g c := by
        have hm₀ := measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) 0
        change (∫ u, f (u 0) ∂urnUniform) = _
        rw [← integral_map (μ := urnUniform) (f := f) hm₀.measurable.aemeasurable
          hf.aestronglyMeasurable, show urnUniform.map (Function.eval 0) = volume from hm₀.map_eq]
        change (∫ u, A.indicator (fun _ => (1 : ℝ)) u ∂volume) = _
        rw [integral_indicator_const 1 hA, smul_eq_mul, mul_one, measureReal_def]
        exact (congrArg ENNReal.toReal (volume_urnPick g (fun d => (hg.2.1 d).le) hg.2.2 c)).trans
          (ENNReal.toReal_ofReal (hg.2.1 c).le)
      filter_upwards [strong_law_ae_real X hint (fun _ _ h => hindep.indepFun h) hident] with u hu
      rw [hmean] at hu
      change Tendsto (fun k : ℕ => (colourCount (urnColours (g, u)) k c : ℝ) / k)
        atTop (𝓝 (gammaWeight g c))
      refine hu.congr fun k => ?_
      rw [colourCount_sum, Nat.cast_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : urnPick (g, u j) = c <;> simp [X, f, A, urnColours, Set.indicator, hj]
  have hpositive : ∀ᵐ w ∂((gammaLaw C).prod urnUniform), ∀ c, 0 < gammaWeight w.1 c :=
    (Measure.quasiMeasurePreserving_fst (μ := gammaLaw C) (ν := urnUniform)).ae
      ((ae_gammaWeight C).mono fun _ h => h.2.1)
  filter_upwards [ae_all_iff.mpr hlim, hpositive] with w hw hp c
  refine ⟨hw c, (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_⟩
  have ht := (hw c).pos_mul_atTop (hp c) (tendsto_natCast_atTop_atTop (R := ℝ))
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact div_mul_cancel₀ _ (by exact_mod_cast hk.ne')

omit [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private def urnState (d : ℕ → C) (k : ℕ) (c : C) : ℕ :=
  1 + 2 * colourCount d k c

omit [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private lemma urnState_congr {d e : ℕ → C} {k : ℕ} (h : ∀ j < k, d j = e j) :
    urnState d k = urnState e k := by
  funext c
  unfold urnState
  have hcount : colourCount d k c = colourCount e k c := by
    simp only [colourCount_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [h j (Finset.mem_range.mp hj)]
  rw [hcount]

open scoped Classical in
omit [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private lemma urnState_succ (d : ℕ → C) (k : ℕ) :
    urnState d (k + 1) = Function.update (urnState d k) (d k) (urnState d k (d k) + 2) := by
  funext c
  rw [urnState, colourCount_sum, Finset.sum_range_succ]
  by_cases h : c = d k
  · subst c
    rw [Function.update_self]
    simp [urnState, colourCount_sum]
    omega
  · rw [Function.update_of_ne h]
    simp [urnState, colourCount_sum, Ne.symm h]

open scoped Classical in
omit [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private lemma urnUpdate_injective (a : C → ℕ) :
    Function.Injective (fun c => Function.update a c (a c + 2)) := by
  intro c d h
  by_contra hn
  have he : Function.update a c (a c + 2) c = Function.update a d (a d + 2) c := congrFun h c
  rw [Function.update_self, Function.update_of_ne hn] at he
  omega

open scoped Classical in
omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private lemma urnStep_singleton (d : ℕ → C) (k : ℕ) (t : C → ℕ) :
    (urnStep (urnState d k)).toMeasure {t} =
      ∑ c, if t = Function.update (urnState d k) c (urnState d k c + 2) then urnProb d k c else 0 := by
  classical
  have hsum : (∑' c, (urnState d k c : ℝ≥0∞)) = ((2 * k + Fintype.card C : ℕ) : ℝ≥0∞) := by
    rw [tsum_fintype, ← Nat.cast_sum]
    congr 1
    simp only [urnState, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ, Nat.cast_id, ← Finset.mul_sum, colourCount_total]
    omega
  have hne : (∑' c, (urnState d k c : ℝ≥0∞)) ≠ 0 := by rw [hsum]; positivity
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), urnStep, dite_eq_left hne,
    PMF.map_apply, tsum_fintype]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : t = Function.update (urnState d k) c (urnState d k c + 2)
  · simp only [h, ite_true]
    rw [PMF.normalize_apply, hsum, urnProb, div_eq_mul_inv]
    congr 1
    simp [urnState, add_comm]
  · simp [h]

private lemma urnTrajectory :
    ((gammaLaw C).prod urnUniform).map (fun w k => urnState (urnColours w) k) = urnProcessLaw C := by
  classical
  let Ω := (C → ℝ) × (ℕ → unitInterval)
  let P := (gammaLaw C).prod urnUniform
  let X (k : ℕ) (w : Ω) := urnState (urnColours w) k
  let H (k : ℕ) (w : Ω) (j : Fin k) := urnColours w j
  let extend (k : ℕ) (f : Fin k → C) (j : ℕ) :=
    if hj : j < k then f ⟨j, hj⟩ else Classical.choice inferInstance
  let obs (k : ℕ) (f : Fin k → C) (i : Finset.Iic k) := urnState (extend k f) i
  have hH (k : ℕ) : Measurable (H k) :=
    Measurable.of_eval fun j => (measurable_pi_apply j.val).comp measurable_urnColours
  have hobs (k : ℕ) (w : Ω) (i : Finset.Iic k) : obs k (H k w) i = X i w := by
    apply urnState_congr
    intro j hj
    have hjk := hj.trans_le (Finset.mem_Iic.mp i.property)
    simp [extend, H, hjk]
  have hX (k : ℕ) : Measurable (X k) := by
    rw [show X k = (fun f => obs k f ⟨k, by simp⟩) ∘ H k from
      funext fun w => (hobs k w ⟨k, by simp⟩).symm]
    exact (measurable_of_countable _).comp (hH k)
  apply map_eq_trajMeasure_of_enriched (urnKernel C) (fun _ => 1) P X hX H hH obs
    (fun k => ae_of_all _ (hobs k)) (ae_of_all _ fun w => by funext c; simp [X, urnState, colourCount])
  intro k f t
  let d := extend k f
  have hpref (w : Ω) : H k w = f ↔ ∀ j < k, urnColours w j = d j := by
    constructor
    · intro h j hj
      simpa [d, extend, hj, H] using congrFun h ⟨j, hj⟩
    · intro h
      funext j
      simpa [d, extend, j.isLt, H] using h j j.isLt
  have hnext (w : Ω) (hw : H k w = f) :
      X (k + 1) w = Function.update (urnState d k) (urnColours w k) (urnState d k (urnColours w k) + 2) := by
    have hstate := urnState_congr (hpref w |>.mp hw)
    change urnState (urnColours w) (k + 1) = _
    rw [urnState_succ, hstate]
  change P {w | H k w = f ∧ X (k + 1) w = t} =
    P {w | H k w = f} * (urnStep (urnState d k)).toMeasure {t}
  rw [urnStep_singleton]
  let F (c : C) := Function.update (urnState d k) c (urnState d k c + 2)
  change _ = _ * ∑ c, if t = F c then urnProb d k c else 0
  by_cases ht : ∃ c, t = F c
  · obtain ⟨c, rfl⟩ := ht
    have hsum : (∑ b, if F c = F b then urnProb d k b else 0) = urnProb d k c := by
      simp [show ∀ b, F c = F b ↔ c = b from fun b => urnUpdate_injective _ |>.eq_iff]
    rw [hsum, show {w | H k w = f} = {w | ∀ j < k, urnColours w j = d j} from
      Set.ext hpref]
    rw [show {w | H k w = f ∧ X (k + 1) w = F c} =
      {w | (∀ j < k, urnColours w j = d j) ∧ urnColours w k = c} by
      ext w
      constructor
      · rintro ⟨hw, hnext'⟩
        exact ⟨(hpref w).mp hw,
          urnUpdate_injective _ ((hnext w hw).symm.trans hnext')⟩
      · rintro ⟨hw, hc⟩
        have h := (hpref w).mpr hw
        exact ⟨h, hc ▸ hnext w h⟩]
    exact urnPrediction k d c
  · push Not at ht
    simp_rw [ite_eq_right (ht _), Finset.sum_const_zero, mul_zero]
    rw [measure_eq_zero_iff_ae_notMem]
    exact ae_of_all _ fun w hw => ht (urnColours w k) (hw.2.symm.trans (hnext w hw.1))

/-- Independent uniform draws with normalized Gamma weights give the Pólya urn law and its
prediction rule. The colour proportions converge to the weights and each count tends to infinity. -/
theorem exists_urnColour (C : Type) [Fintype C] [Nonempty C] [DecidableEq C] [MeasurableSpace C]
    [MeasurableSingletonClass C] :
    ∃ δ : (C → ℝ) × (ℕ → unitInterval) → ℕ → C, Measurable δ ∧
      ((gammaLaw C).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))).map
        (fun w k c => 1 + 2 * colourCount (δ w) k c) = urnProcessLaw C ∧
      (∀ (k : ℕ) (d : ℕ → C) (c : C),
        ((gammaLaw C).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)))
            {w | (∀ j < k, δ w j = d j) ∧ δ w k = c} =
          ((gammaLaw C).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)))
            {w | ∀ j < k, δ w j = d j} *
            (((2 * colourCount d k c + 1 : ℕ) : ℝ≥0∞) / ((2 * k + Fintype.card C : ℕ) : ℝ≥0∞))) ∧
      ∀ᵐ w ∂((gammaLaw C).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))),
        ∀ c, Tendsto (fun k : ℕ => (colourCount (δ w) k c : ℝ) / k) atTop (𝓝 (gammaWeight w.1 c)) ∧
          Tendsto (fun k => colourCount (δ w) k c) atTop atTop :=
  ⟨urnColours, measurable_urnColours, urnTrajectory, urnPrediction, urnFrequencies⟩

end PreferentialAttachmentSeed.Splitting
