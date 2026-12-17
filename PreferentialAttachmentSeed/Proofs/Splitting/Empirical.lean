/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.LooptreeDefs
public import BGW.MetricMeasure.SampledReconstructionAuxProbability
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Empirical measures and measured similarity reconstruction

Almost-sure convergence for continuous functions restricted to continuity sets, and reconstruction
of a measured metric space from two sequences with proportional distance matrices.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open GromovHausdorff
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction
open scoped BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

namespace PreferentialAttachmentSeed

private noncomputable def uniformFin (n : ℕ) : ProbabilityMeasure (Fin (n + 1)) :=
  ⟨uniformOn Set.univ, inferInstance⟩

private noncomputable def empiricalLaw {X : Type*} [MeasurableSpace X]
    (n : ℕ) (v : Fin (n + 1) → X) : ProbabilityMeasure X :=
  (uniformFin n).map v

private theorem integral_empiricalLaw {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (n : ℕ) (v : Fin (n + 1) → X) (f : X → ℝ)
    (hf : Measurable f) :
    (∫ x, f x ∂(empiricalLaw n v : Measure X)) =
      ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i, f (v i) := by
  rw [empiricalLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_of_finite _).aemeasurable hf.aestronglyMeasurable]
  change (∫ i, f (v i) ∂(uniformOn Set.univ : Measure (Fin (n + 1)))) = _
  rw [integral_fintype Integrable.of_finite]
  have hweight (i : Fin (n + 1)) :
      (uniformOn Set.univ : Measure (Fin (n + 1))).real {i} = ((n + 1 : ℕ) : ℝ)⁻¹ := by
    rw [measureReal_def, uniformOn_univ]
    simp
    norm_cast
  simp only [hweight, smul_eq_mul]
  rw [← Finset.mul_sum]

private theorem integral_tendsto_iid {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) (f : X →ᵇ ℝ) :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ ↦ (μ : Measure X)),
      Tendsto (fun n ↦ ∫ x, f x ∂(empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X))
        atTop (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  let P : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ (μ : Measure X)
  let Y : ℕ → (ℕ → X) → ℝ := fun i v ↦ f (v i)
  have hint : Integrable (Y 0) P := by
    have hm := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (μ : Measure X)) 0
    exact hm.integrable_comp_of_integrable (f.integrable (μ : Measure X))
  have hindep : Pairwise ((· ⟂ᵢ[P] ·) on Y) := by
    intro i j hij
    exact (iIndepFun_infinitePi (P := fun _ : ℕ ↦ (μ : Measure X))
      (X := fun _ x ↦ f x) (fun _ ↦ f.continuous.measurable)).indepFun hij
  have hident (i : ℕ) : IdentDistrib (Y i) (Y 0) P P := by
    refine ⟨(by fun_prop), (by fun_prop), ?_⟩
    change P.map (f ∘ (fun v ↦ v i)) = P.map (f ∘ (fun v ↦ v 0))
    rw [← Measure.map_map f.continuous.measurable (measurable_pi_apply i),
      ← Measure.map_map f.continuous.measurable (measurable_pi_apply 0)]
    change (P.map (fun v ↦ v i)).map f = (P.map (fun v ↦ v 0)).map f
    rw [show P.map (fun v ↦ v i) = (μ : Measure X) from Measure.infinitePi_map_eval _ _,
      show P.map (fun v ↦ v 0) = (μ : Measure X) from Measure.infinitePi_map_eval _ _]
  have hs := strong_law_ae Y hint hindep hident
  have hint_eq : (∫ v, Y 0 v ∂P) = ∫ x, f x ∂(μ : Measure X) := by
    have hm := integral_map (μ := P) (φ := fun v ↦ v 0)
      (measurable_pi_apply 0).aemeasurable f.continuous.measurable.aestronglyMeasurable
    rw [Measure.infinitePi_map_eval] at hm
    exact hm.symm
  filter_upwards [hs] with v hv
  have hsucc := hv.comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹ •
    ∑ i ∈ Finset.range (n + 1), f (v i))) atTop _ at hsucc
  rw [hint_eq] at hsucc
  refine hsucc.congr' (Eventually.of_forall fun n ↦ ?_)
  change (((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (n + 1), f (v i)) =
    ∫ x, f x ∂(empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X)
  rw [integral_empiricalLaw _ _ _ f.continuous.measurable, ← Fin.sum_univ_eq_sum_range]

private theorem weak_tendsto_empirical_of_dense {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X)
    {s : Set (X →ᵇ ℝ)} (hs : Dense s) (v : ℕ → X)
    (hv : ∀ g ∈ s, Tendsto
      (fun n ↦ ∫ x, g x ∂(empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X))
      atTop (𝓝 (∫ x, g x ∂(μ : Measure X)))) :
    Tendsto (fun n ↦ empiricalLaw n (fun i : Fin (n + 1) ↦ v i)) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg, hgf⟩ := hs.exists_dist_lt f (show 0 < ε / 3 by positivity)
  have hbound (ν : ProbabilityMeasure X) (a b : X →ᵇ ℝ) :
      dist (∫ x, a x ∂(ν : Measure X)) (∫ x, b x ∂(ν : Measure X)) ≤ dist a b := by
    rw [dist_eq_norm, ← integral_sub (a.integrable _) (b.integrable _)]
    simpa only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, dist_eq_norm] using
      (a - b).norm_integral_le_norm (ν : Measure X)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hv g hg) (ε / 3) (by positivity)
  refine ⟨N, fun n hnN ↦ ?_⟩
  have hn := hN n hnN
  have htri := dist_triangle4
    (∫ x, f x ∂(empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X))
    (∫ x, g x ∂(empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X))
    (∫ x, g x ∂(μ : Measure X)) (∫ x, f x ∂(μ : Measure X))
  have h₁ := hbound (empiricalLaw n (fun i : Fin (n + 1) ↦ v i)) f g
  have h₂ := hbound μ g f
  change dist (∫ x, f x ∂(empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X))
    (∫ x, f x ∂(μ : Measure X)) < ε
  have hgf' : dist g f < ε / 3 := by rwa [dist_comm]
  change dist (∫ x, g x ∂(empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X))
    (∫ x, g x ∂(μ : Measure X)) < ε / 3 at hn
  linarith

private theorem ae_weak_tendsto_empirical {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ ↦ (μ : Measure X)),
      Tendsto (fun n ↦ empiricalLaw n (fun i : Fin (n + 1) ↦ v i)) atTop (𝓝 μ) := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense C(X, ℝ)
  let S : Set (X →ᵇ ℝ) := BoundedContinuousFunction.mkOfCompact '' s
  have hS : Dense S := by
    intro f
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨g, hg, hgf⟩ := hsd.exists_dist_lt f.toContinuousMap hε
    refine ⟨BoundedContinuousFunction.mkOfCompact g, ⟨⟨g, hg, rfl⟩, ?_⟩⟩
    have hf : BoundedContinuousFunction.mkOfCompact f.toContinuousMap = f := by
      ext x
      rfl
    rw [← hf, BoundedContinuousFunction.dist_mkOfCompact]
    exact hgf
  let countableS : Countable ↥S := (hsc.image _).to_subtype
  filter_upwards [ae_all_iff.2 fun g : ↥S ↦ integral_tendsto_iid μ g.1] with v hv
  exact weak_tendsto_empirical_of_dense μ hS v (fun g hg ↦ hv ⟨g, hg⟩)

private noncomputable def continuousDensity {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) (f : C(X, ℝ≥0)) :
    FiniteMeasure X :=
  ⟨(μ : Measure X).withDensity (fun x => (f x : ℝ≥0∞)),
    isFiniteMeasure_withDensity (by
      simpa using (BoundedContinuousFunction.lintegral_lt_top_of_nnreal (μ : Measure X)
        (BoundedContinuousFunction.mkOfCompact f)).ne)⟩

private theorem tendsto_continuousDensity {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) (f : C(X, ℝ≥0)) :
    Tendsto (fun n => continuousDensity (μs n) f) atTop (𝓝 (continuousDensity μ f)) := by
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro g
  have hdensity (ν : ProbabilityMeasure X) :
      (∫ x, g x ∂(continuousDensity ν f : Measure X)) =
        ∫ x, (f x : ℝ) * g x ∂(ν : Measure X) := by
    change (∫ x, g x ∂(ν : Measure X).withDensity (fun x => (f x : ℝ≥0∞))) = _
    rw [integral_withDensity_eq_integral_smul f.continuous.measurable]
    apply integral_congr_ae
    filter_upwards with x
    simp only [NNReal.smul_def, smul_eq_mul]
  let fr : C(X, ℝ) := ⟨fun x => (f x : ℝ), NNReal.continuous_coe.comp f.continuous⟩
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ)
    (BoundedContinuousFunction.mkOfCompact (fr * g.toContinuousMap))
  simpa only [hdensity, ContinuousMap.mul_apply, ContinuousMap.coe_mk,
    BoundedContinuousFunction.mkOfCompact_apply, fr,
    BoundedContinuousFunction.coe_toContinuousMap] using h

private theorem tendsto_continuousDensity_apply {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) [Nonempty X] (f : C(X, ℝ≥0)) {A : Set X}
    (hA : (μ : Measure X) (frontier A) = 0) :
    Tendsto (fun n => continuousDensity (μs n) f A) atTop
      (𝓝 (continuousDensity μ f A)) := by
  have hlim := tendsto_continuousDensity hμ f
  by_cases hzero : continuousDensity μ f = 0
  · simp only [hzero, FiniteMeasure.coeFn_zero, Pi.zero_apply]
    have hmass : Tendsto (fun n => (continuousDensity (μs n) f).mass) atTop (𝓝 0) := by
      simpa only [hzero, FiniteMeasure.zero_mass] using hlim.mass
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmass
      (fun n => bot_le) (fun n => FiniteMeasure.apply_le_mass _ _)
  · have hnull : ((continuousDensity μ f).normalize : Measure X) (frontier A) = 0 := by
      rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero (continuousDensity μ f) hzero]
      have hac := withDensity_absolutelyContinuous (μ : Measure X) (fun x => (f x : ℝ≥0∞))
      change (((continuousDensity μ f).mass⁻¹ : ℝ≥0) • (μ : Measure X).withDensity
        (fun x => (f x : ℝ≥0∞))) (frontier A) = 0
      rw [Measure.smul_apply, hac hA, smul_zero]
    have hnorm := FiniteMeasure.tendsto_normalize_of_tendsto hlim hzero
    have hnull' : (continuousDensity μ f).normalize (frontier A) = 0 := by
      change (((continuousDensity μ f).normalize : Measure X) (frontier A)).toNNReal = 0
      rw [hnull]
      rfl
    have hset := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hnorm hnull'
    have hmul := hlim.mass.mul hset
    simpa only [FiniteMeasure.self_eq_mass_mul_normalize] using hmul

private theorem tendsto_setIntegral_nn {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) [Nonempty X] (f : C(X, ℝ≥0)) {A : Set X} (hAmeas : MeasurableSet A)
    (hA : (μ : Measure X) (frontier A) = 0) :
    Tendsto (fun n => ∫ x in A, (f x : ℝ) ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x in A, (f x : ℝ) ∂(μ : Measure X))) := by
  have hlim := NNReal.tendsto_coe.2 (tendsto_continuousDensity_apply hμ f hA)
  have heq (ν : ProbabilityMeasure X) :
      (((continuousDensity ν f A : ℝ≥0) : ℝ)) = ∫ x in A, (f x : ℝ) ∂(ν : Measure X) := by
    change (continuousDensity ν f : Measure X).real A = _
    rw [← setIntegral_one_eq_measureReal]
    change (∫ _ in A, (1 : ℝ) ∂(ν : Measure X).withDensity (fun x => (f x : ℝ≥0∞))) = _
    rw [setIntegral_withDensity_eq_setIntegral_smul f.continuous.measurable (fun _ => (1 : ℝ))
      hAmeas]
    simp only [NNReal.smul_def, smul_eq_mul, mul_one]
  simpa only [heq] using hlim

private theorem tendsto_integral_indicator_of_tendsto {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) [Nonempty X] (f : C(X, ℝ)) {A : Set X} (hAmeas : MeasurableSet A)
    (hA : (μ : Measure X) (frontier A) = 0) :
    Tendsto (fun n => ∫ x, A.indicator f x ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x, A.indicator f x ∂(μ : Measure X))) := by
  let fp : C(X, ℝ≥0) := ⟨fun x => Real.toNNReal (f x), continuous_real_toNNReal.comp f.continuous⟩
  let fn : C(X, ℝ≥0) :=
    ⟨fun x => Real.toNNReal (-f x), continuous_real_toNNReal.comp f.continuous.neg⟩
  have hp := tendsto_setIntegral_nn hμ fp hAmeas hA
  have hn := tendsto_setIntegral_nn hμ fn hAmeas hA
  have hsub := hp.sub hn
  have heq (ν : ProbabilityMeasure X) :
      (∫ x in A, (fp x : ℝ) ∂(ν : Measure X)) - ∫ x in A, (fn x : ℝ) ∂(ν : Measure X) =
        ∫ x in A, f x ∂(ν : Measure X) := by
    have hfp : Integrable (fun x => (fp x : ℝ)) ((ν : Measure X).restrict A) :=
      (BoundedContinuousFunction.mkOfCompact
        ⟨fun x => (fp x : ℝ), NNReal.continuous_coe.comp fp.continuous⟩).integrable _
    have hfn : Integrable (fun x => (fn x : ℝ)) ((ν : Measure X).restrict A) :=
      (BoundedContinuousFunction.mkOfCompact
        ⟨fun x => (fn x : ℝ), NNReal.continuous_coe.comp fn.continuous⟩).integrable _
    rw [← integral_sub hfp hfn]
    apply integral_congr_ae
    filter_upwards with x
    simpa only [fp, fn, ContinuousMap.coe_mk, Real.coe_toNNReal'] using
      max_zero_sub_max_neg_zero_eq_self (f x)
  simpa only [heq, integral_indicator hAmeas] using hsub

/-- Almost surely, the averages of a sequence of independent uniform times converge to the integral,
simultaneously for all continuous functions restricted to a set with negligible boundary. -/
theorem ae_tendsto_empirical :
    ∀ᵐ u ∂(Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)),
      ∀ A : Set unitInterval, MeasurableSet A → volume (frontier A) = 0 →
        ∀ f : C(unitInterval, ℝ),
          Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, A.indicator f (u j)) / n) atTop
            (𝓝 (∫ t in A, f t)) := by
  let V : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
  filter_upwards [ae_weak_tendsto_empirical V] with u hu
  intro A hA hfront f
  have hlim := tendsto_integral_indicator_of_tendsto hu f hA hfront
  have hsum (n : ℕ) :
      (∫ x, A.indicator f x ∂(empiricalLaw n
        (fun i : Fin (n + 1) => u i) : Measure unitInterval)) =
        (∑ j ∈ Finset.range (n + 1), A.indicator f (u j)) / (n + 1 : ℕ) := by
    rw [integral_empiricalLaw n _ _ (f.continuous.measurable.indicator hA)]
    rw [show (∑ i : Fin (n + 1), A.indicator f (u i)) =
      ∑ j ∈ Finset.range (n + 1), A.indicator f (u j) from Fin.sum_univ_eq_sum_range (fun j : ℕ => A.indicator f (u j)) (n + 1)]
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_comm]
  have hlim' : Tendsto (fun n => ∫ x, A.indicator f x ∂(empiricalLaw n
      (fun i : Fin (n + 1) => u i) : Measure unitInterval)) atTop (𝓝 (∫ t in A, f t)) := by
    simpa only [integral_indicator hA, V, ProbabilityMeasure.coe_mk] using hlim
  apply (tendsto_add_atTop_iff_nat (f := fun n : ℕ =>
    (∑ j ∈ Finset.range n, A.indicator f (u j)) / n) 1).mp
  exact hlim'.congr' (Eventually.of_forall fun n => (hsum n))

private noncomputable def denseIndex {X : Type*} (u : ℕ → X) (x : range u) : ℕ :=
  Classical.choose x.property

private theorem denseIndex_spec {X : Type*} (u : ℕ → X) (x : range u) :
    u (denseIndex u x) = x := Classical.choose_spec x.property

private noncomputable def denseValues {X Y : Type*} (u : ℕ → X) (v : ℕ → Y) (x : range u) : Y :=
  v (denseIndex u x)

private theorem uniformContinuous_denseValues {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (u : ℕ → X) (v : ℕ → Y) {a : ℝ} (ha : 0 < a)
    (hd : ∀ j k, dist (v j) (v k) = a * dist (u j) (u k)) :
    UniformContinuous (denseValues u v) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε / a, div_pos hε ha, ?_⟩
  intro x y hxy
  change dist (v (denseIndex u x)) (v (denseIndex u y)) < ε
  rw [hd, denseIndex_spec u x, denseIndex_spec u y]
  change a * dist x y < ε
  calc
    a * dist x y < a * (ε / a) := mul_lt_mul_of_pos_left hxy ha
    _ = ε := by field_simp

private noncomputable def denseSimilarity {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace Y] (u : ℕ → X) (v : ℕ → Y) (hu : DenseRange u) {a : ℝ} (_ha : 0 < a)
    (_hd : ∀ j k, dist (v j) (v k) = a * dist (u j) (u k)) : X → Y :=
  (show Dense (range u) from hu).extend (denseValues u v)

private theorem denseSimilarity_apply {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace Y] (u : ℕ → X) (v : ℕ → Y) (hu : DenseRange u) {a : ℝ} (ha : 0 < a)
    (hd : ∀ j k, dist (v j) (v k) = a * dist (u j) (u k)) (j : ℕ) :
    denseSimilarity u v hu ha hd (u j) = v j := by
  let x : range u := ⟨u j, ⟨j, rfl⟩⟩
  have hext := Dense.extend_of_ind (show Dense (range u) from hu)
    (uniformContinuous_denseValues u v ha hd) x
  change (show Dense (range u) from hu).extend (denseValues u v) (x : X) = v j
  rw [hext]
  change v (denseIndex u x) = v j
  apply dist_eq_zero.mp
  rw [hd, denseIndex_spec u x]
  change a * dist (u j) (u j) = 0
  simp

private theorem continuous_denseSimilarity {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace Y] (u : ℕ → X) (v : ℕ → Y) (hu : DenseRange u) {a : ℝ} (ha : 0 < a)
    (hd : ∀ j k, dist (v j) (v k) = a * dist (u j) (u k)) :
    Continuous (denseSimilarity u v hu ha hd) := by
  exact (Dense.uniformContinuous_extend (show Dense (range u) from hu)
    (uniformContinuous_denseValues u v ha hd)).continuous

/-- Reconstruction of a compact space with a measure from the distances between the points of a
sequence whose empirical measures converge: after the first `m` terms, which are only marks. -/
theorem exists_similarity_of_sequences {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {T : Set Y} (hT : IsClosed T) (u : ℕ → X) (v : ℕ → Y) (hu : DenseRange u)
    (hv : ∀ j, v j ∈ T) (hv' : T ⊆ closure (range v)) {a : ℝ} (ha : 0 < a)
    (hd : ∀ j k, dist (v j) (v k) = a * dist (u j) (u k)) (ν : Measure X) [IsFiniteMeasure ν]
    (η : Measure Y) [IsFiniteMeasure η] (m : ℕ)
    (hν : ∀ g : C(X, ℝ), Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, g (u (j + m))) / n) atTop
      (𝓝 (∫ x, g x ∂ν)))
    (hη : ∀ g : C(Y, ℝ), (∃ C, ∀ y, |g y| ≤ C) →
      Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, g (v (j + m))) / n) atTop (𝓝 (∫ y, g y ∂η))) :
    ∃ f : X → Y, Continuous f ∧ (∀ j, f (u j) = v j) ∧ range f = T ∧
      (∀ x x', dist (f x) (f x') = a * dist x x') ∧ ν.map f = η := by
  let f := denseSimilarity u v hu ha hd
  have hf : Continuous f := continuous_denseSimilarity u v hu ha hd
  have hfu (j : ℕ) : f (u j) = v j := denseSimilarity_apply u v hu ha hd j
  have hrange : range f = T := by
    have hclosure : closure (range v) = T :=
      Subset.antisymm (closure_minimal (range_subset_iff.2 hv) hT) hv'
    apply Subset.antisymm
    · have hsub := hf.range_subset_closure_image_dense hu
      have himage : f '' range u = range v := by
        apply Subset.antisymm
        · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          exact ⟨j, (hfu j).symm⟩
        · rintro _ ⟨j, rfl⟩
          exact ⟨u j, ⟨j, rfl⟩, hfu j⟩
      rwa [himage, hclosure] at hsub
    · have hclosed : IsClosed (range f) := (isCompact_range hf).isClosed
      rw [← hclosed.closure_eq]
      refine hv'.trans (closure_mono ?_)
      rintro _ ⟨j, rfl⟩
      exact ⟨u j, hfu j⟩
  have hdist : ∀ x x', dist (f x) (f x') = a * dist x x' := by
    refine isClosed_property2 hu (p := fun x x' => dist (f x) (f x') = a * dist x x') ?_ ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro j k
      rw [hfu, hfu, hd]
  refine ⟨f, hf, hfu, hrange, hdist, ?_⟩
  refine @ext_of_forall_integral_eq_of_IsFiniteMeasure Y _ _ _ _ (ν.map f) η
    (ν.isFiniteMeasure_map f) inferInstance ?_
  intro g
  rw [integral_map hf.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  apply tendsto_nhds_unique (l := (atTop : Filter ℕ))
  · have h := hν (g.compContinuous ⟨f, hf⟩)
    simpa only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, hfu] using h
  · have h := hη g.toContinuousMap ⟨‖g‖, fun y => g.norm_coe_le_norm y⟩
    change Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, g (v (j + m))) / n) atTop
      (𝓝 (∫ y, g y ∂η)) at h
    simpa only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, hfu] using h

end PreferentialAttachmentSeed
