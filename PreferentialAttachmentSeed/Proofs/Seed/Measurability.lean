/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.LooptreeDefs
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Almost everywhere measurability after a measurable composition

The argument uses compact inner regularity after refining the source topology so that the
composition map is continuous.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

namespace PreferentialAttachmentSeed

/-- A full-measure Borel set in the source gives a Borel subset of its image with the expected
pushforward measure. -/
private lemma exists_measurable_image_subset_of_full_measure
    {D E : Type*} [MeasurableSpace D] [TopologicalSpace D] [PolishSpace D] [BorelSpace D]
    [MeasurableSpace E] [TopologicalSpace E] [T2Space E] [OpensMeasurableSpace E]
    (η : Measure D) [IsFiniteMeasure η] {F : D → E} (hF : Measurable F)
    (hFc : Continuous F) {S K : Set D} (hK : MeasurableSet K) (hKS : K ⊆ S)
    (hK_eq : K =ᵐ[η] S) (hSF : F ⁻¹' F '' S ⊆ S) :
    ∃ L : Set E, MeasurableSet L ∧ L ⊆ F '' S ∧ (η.map F) L = η S := by
  choose C hC_sub hC_compact hC using fun n : ℕ =>
    hK.exists_isCompact_lt_add (measure_ne_top η K)
      (by simp : (n : ℝ≥0∞)⁻¹ ≠ 0)
  let T : ℕ → Set D := Set.accumulate C
  have hT_sub (n : ℕ) : T n ⊆ K := by
    intro x hx
    obtain ⟨m, -, hm⟩ := Set.mem_accumulate.mp hx
    exact hC_sub m hm
  have hT_compact (n : ℕ) : IsCompact (T n) :=
    isCompact_accumulate hC_compact n
  have hKT (n : ℕ) : η K < η (T n) + (n : ℝ≥0∞)⁻¹ :=
    (hC n).trans_le <| add_le_add_left (measure_mono Set.subset_accumulate) _
  have hUT_sub : (⋃ n, T n) ⊆ K := iUnion_subset hT_sub
  have hUT_measure : η (⋃ n, T n) = η K := by
    apply le_antisymm (measure_mono hUT_sub)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := (ε : ℝ≥0∞)) (by exact_mod_cast hε.ne')
    calc
      η K ≤ η (T n) + (n : ℝ≥0∞)⁻¹ := (hKT n).le
      _ ≤ η (T n) + (ε : ℝ≥0∞) := add_le_add le_rfl hn.le
      _ ≤ η (⋃ n, T n) + (ε : ℝ≥0∞) :=
        add_le_add_left (measure_mono (subset_iUnion T n)) _
  have hUT_measurable : MeasurableSet (⋃ n, T n) :=
    .iUnion fun n ↦ (hT_compact n).isClosed.measurableSet
  have hUT_eq : (⋃ n, T n) =ᵐ[η] S :=
    (ae_eq_of_subset_of_measure_ge hUT_sub hUT_measure.ge hUT_measurable.nullMeasurableSet
      (measure_ne_top η K)).trans hK_eq
  refine ⟨F '' (⋃ n, T n), ?_, ?_, ?_⟩
  · rw [Set.image_iUnion]
    exact .iUnion fun n ↦ ((hT_compact n).image hFc).isClosed.measurableSet
  · exact Set.image_mono <| hUT_sub.trans hKS
  · rw [Measure.map_apply hF (by
      rw [Set.image_iUnion]
      exact .iUnion fun n ↦ ((hT_compact n).image hFc).isClosed.measurableSet)]
    apply le_antisymm
    · exact measure_mono <| (Set.preimage_mono <| Set.image_mono <| hUT_sub.trans hKS).trans hSF
    · rw [← measure_congr hUT_eq]
      exact measure_mono <| Set.subset_preimage_image F _

/-- Preimages under `h` are null-measurable when their composition with a continuous measurable
map is null-measurable. -/
private lemma nullMeasurableSet_preimage_of_continuous_comp
    {D E G : Type*} [MeasurableSpace D] [TopologicalSpace D] [PolishSpace D] [BorelSpace D]
    [MeasurableSpace E] [TopologicalSpace E] [T2Space E] [OpensMeasurableSpace E]
    [MeasurableSpace G] (η : Measure D) [IsFiniteMeasure η]
    {F : D → E} (hF : Measurable F) (hFc : Continuous F) {h : E → G} {B : Set G}
    (hcomp : NullMeasurableSet ((h ∘ F) ⁻¹' B) η) :
    NullMeasurableSet (h ⁻¹' B) (η.map F) := by
  have hFA : F '' ((h ∘ F) ⁻¹' B) ⊆ h ⁻¹' B := by
    rintro y ⟨x, hx, rfl⟩
    exact hx
  have hFAc : F '' ((h ∘ F) ⁻¹' B)ᶜ ⊆ (h ⁻¹' B)ᶜ := by
    rintro y ⟨x, hx, rfl⟩
    exact hx
  obtain ⟨K, hKS, hK, hK_eq⟩ := hcomp.exists_measurable_subset_ae_eq
  obtain ⟨L, hLm, hLA, hL_measure⟩ :=
    exists_measurable_image_subset_of_full_measure η hF hFc hK hKS hK_eq
      (Set.preimage_mono hFA)
  obtain ⟨Kc, hKcS, hKc, hKc_eq⟩ := hcomp.compl.exists_measurable_subset_ae_eq
  obtain ⟨M, hMm, hMAc, hM_measure⟩ :=
    exists_measurable_image_subset_of_full_measure η hF hFc hKc hKcS hKc_eq
      (Set.preimage_mono hFAc)
  have hM_sub : M ⊆ (h ⁻¹' B)ᶜ := hMAc.trans hFAc
  have hAM : h ⁻¹' B ⊆ Mᶜ := by
    simpa using compl_subset_compl.mpr hM_sub
  have hLM : L ⊆ Mᶜ := (hLA.trans hFA).trans hAM
  have hmap_univ : (η.map F) Set.univ = η Set.univ := by
    rw [Measure.map_apply hF .univ, Set.preimage_univ]
  have hMc_measure : (η.map F) Mᶜ = (η.map F) L := by
    rw [measure_compl hMm (measure_ne_top _ _), hmap_univ, hM_measure, hL_measure,
      ← measure_compl₀ hcomp.compl (measure_ne_top _ _)]
    simp only [compl_compl]
  have hL_eq : L =ᵐ[η.map F] Mᶜ :=
    ae_eq_of_subset_of_measure_ge hLM hMc_measure.le hLm.nullMeasurableSet
      (measure_ne_top _ _)
  have hL_eq_A : L =ᵐ[η.map F] h ⁻¹' B := by
    apply eventuallySubset_antisymm_iff.mpr
    refine ⟨(hLA.trans hFA).eventuallySubset, ?_⟩
    exact hAM.eventuallySubset.trans hL_eq.symm.subset
  exact hLm.nullMeasurableSet.congr hL_eq_A

set_option linter.style.haveILetI false in
/-- A function whose composition with a measurable map between standard Borel spaces is almost
everywhere measurable is almost everywhere measurable for the image measure. -/
theorem aemeasurable_of_comp {D E G : Type*} [MeasurableSpace D] [StandardBorelSpace D]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace G]
    [MeasurableSpace.CountablyGenerated G] [Nonempty G] (η : Measure D) [IsFiniteMeasure η] {F : D → E}
    (hF : Measurable F) {h : E → G} (hh : AEMeasurable (h ∘ F) η) : AEMeasurable h (η.map F) := by
  apply NullMeasurable.aemeasurable
  intro B hB
  letI nodeQUpgradeD := upgradeStandardBorel D
  letI nodeQUpgradeE := upgradeStandardBorel E
  obtain ⟨τ, hτ, hFc, hτp⟩ := hF.exists_continuous
  letI nodeQTopologyD : TopologicalSpace D := τ
  letI nodeQPolishD : PolishSpace D := hτp
  letI nodeQBorelD : BorelSpace D := ⟨by
    rw [eq_borel_upgradeStandardBorel D]
    exact (borel_eq_borel_of_le (t := τ) (t' := nodeQUpgradeD.toTopologicalSpace)
      hτp inferInstance hτ).symm⟩
  exact nullMeasurableSet_preimage_of_continuous_comp η hF hFc
    (hh.nullMeasurableSet_preimage hB)
