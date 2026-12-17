/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Model
public import PreferentialAttachmentSeed.LooptreeDefs
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Martingale.Convergence

/-!
# Poisson boundary of a layered chain

Layer laws of a layered chain converge in total variation to the boundary distance, and the
trajectory laws on the tail sigma-field form a Poisson boundary (Proposition 18).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.graphIsoClassMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSpace

namespace PreferentialAttachmentSeed

variable {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]

private theorem bounded_integrable {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ a, |f a| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun a => by
    simpa only [Real.norm_eq_abs] using hb a)

private theorem prob_variation_bound {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove (range fun A : {A : Set E // MeasurableSet A} => |μ.real A - ν.real A|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨A, rfl⟩
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
    (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

private theorem abs_integral_sub_le_variation {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : E → ℝ} (hf : Measurable f) (hb : ∀ a, f a ∈ Icc 0 1) :
    |(∫ a, f a ∂μ) - ∫ a, f a ∂ν| ≤ measureTvDist μ ν := by
  let G (ρ : Measure E) (t : ℝ) := ρ.real {a | t ≤ f a}
  have gm (ρ : Measure E) : Measurable (G ρ) :=
    (show Antitone (fun t : ℝ => ρ {a | t ≤ f a}) from
      fun _ _ ht => measure_mono fun _ ha => ht.trans ha).measurable.ennreal_toReal
  have gi (ρ : Measure E) [IsProbabilityMeasure ρ] :
      Integrable (G ρ) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
      ⟨by simp [Measure.restrict_apply]⟩
    exact bounded_integrable (gm ρ) fun t => by
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have layer (ρ : Measure E) [IsProbabilityMeasure ρ] :
      (∫ a, f a ∂ρ) = ∫ t in Ioc (0 : ℝ) 1, G ρ t :=
    (bounded_integrable hf fun a => (abs_of_nonneg (hb a).1).trans_le (hb a).2)
      |>.integral_eq_integral_Ioc_meas_le (ae_of_all _ fun a => (hb a).1)
        (ae_of_all _ fun a => (hb a).2)
  rw [layer μ, layer ν, ← integral_sub (gi μ) (gi ν), ← Real.norm_eq_abs]
  calc
    ‖∫ t in Ioc (0 : ℝ) 1, G μ t - G ν t‖ ≤
        ∫ t in Ioc (0 : ℝ) 1, ‖G μ t - G ν t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioc (0 : ℝ) 1, measureTvDist μ ν := by
      apply integral_mono ((gi μ).sub (gi ν)).norm
        (integrableOn_const (by simp : volume (Ioc (0 : ℝ) 1) ≠ ∞))
      intro t
      change ‖G μ t - G ν t‖ ≤ _
      rw [Real.norm_eq_abs]
      exact le_ciSup (prob_variation_bound μ ν) ⟨_, measurableSet_le measurable_const hf⟩
    _ = _ := by simp

private theorem pmf_variation (p q : PMF V) :
    tvDist p q = measureTvDist p.toMeasure q.toMeasure := by
  unfold tvDist measureTvDist
  simp only [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure]
  exact (Equiv.subtypeUnivEquiv (fun _ : Set V => MeasurableSet.of_discrete)).symm.iSup_congr fun _ => rfl

omit [Countable V] [DiscreteMeasurableSpace V] in
private theorem bind_measure (p : PMF V) (q : V → PMF V) :
    (p.bind q).toMeasure = Measure.sum fun a => p a • (q a).toMeasure := by
  ext s hs
  rw [PMF.toMeasure_bind_apply p q s hs, Measure.sum_apply _ hs]
  simp

private theorem integral_bind_pmf (p : PMF V) (q : V → PMF V) (f : V → ℝ)
    {M : ℝ} (hb : ∀ a, |f a| ≤ M) :
    (∫ a, f a ∂(p.bind q).toMeasure) = ∫ a, (∫ b, f b ∂(q a).toMeasure) ∂p.toMeasure := by
  have hi := bounded_integrable (μ := (p.bind q).toMeasure) Measurable.of_discrete hb
  have hj : ∀ a, |∫ b, f b ∂(q a).toMeasure| ≤ M := fun a => by
    rw [← Real.norm_eq_abs]
    simpa using
      (norm_integral_le_of_norm_le_const (μ := (q a).toMeasure) (f := f) (ae_of_all _ fun b => by
        simpa only [Real.norm_eq_abs] using hb b))
  have hk := bounded_integrable (μ := p.toMeasure) Measurable.of_discrete hj
  rw [bind_measure] at hi ⊢
  rw [integral_sum_measure hi, PMF.integral_eq_tsum p _ hk]
  simp only [integral_smul_measure]

private theorem integral_prob_mem {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {f : E → ℝ} (hf : Measurable f)
    (hb : ∀ a, f a ∈ Icc 0 1) : (∫ a, f a ∂μ) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun a => (hb a).1, ?_⟩
  have hi := bounded_integrable (μ := μ) hf
    (fun a => (abs_of_nonneg (hb a).1).trans_le (hb a).2)
  simpa using integral_mono hi (integrable_const (1 : ℝ)) fun a => (hb a).2

private theorem integral_pmf_harmonic (Q : LayeredChain V) (h : V → ℝ) {M : ℝ}
    (hb : ∀ a, |h a| ≤ M) :
    Q.IsHarmonic h ↔ ∀ a, h a = ∫ b, h b ∂(Q.step a).toMeasure := by
  simp only [LayeredChain.IsHarmonic, PMF.integral_eq_tsum _ _
    (bounded_integrable Measurable.of_discrete hb), smul_eq_mul]

omit [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
private theorem law_succ (Q : LayeredChain V) (x : V) {n : ℕ} (hn : Q.layer x ≤ n) :
    Q.lawAt x (n + 1) = (Q.lawAt x n).bind Q.step := by
  unfold LayeredChain.lawAt
  rw [show n + 1 - Q.layer x = (n - Q.layer x) + 1 by omega, Function.iterate_succ_apply']

omit [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
private theorem iterate_bind_first (Q : LayeredChain V) (p : PMF V) (n : ℕ) :
    (fun r => r.bind Q.step)^[n] p =
      p.bind (fun x => (fun r => r.bind Q.step)^[n] (PMF.pure x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, PMF.bind_bind]

omit [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
private theorem law_first (Q : LayeredChain V) (x : V) {n : ℕ} (hn : Q.layer x < n) :
    Q.lawAt x n = (Q.step x).bind (fun y => Q.lawAt y n) := by
  unfold LayeredChain.lawAt
  rw [show n - Q.layer x = (n - (Q.layer x + 1)) + 1 by omega,
    Function.iterate_succ_apply, PMF.pure_bind, iterate_bind_first]
  ext z
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro y
  by_cases hy : y ∈ (Q.step x).support
  · rw [Q.layer_step x y hy]
  · have hz : Q.step x y = 0 := by simpa [PMF.mem_support_iff] using hy
    simp [hz]

private theorem law_preserves (Q : LayeredChain V) {h : V → ℝ} {M : ℝ}
    (hb : ∀ a, |h a| ≤ M) (hh : Q.IsHarmonic h) (x : V) (n : ℕ) :
    (∫ a, h a ∂(Q.lawAt x n).toMeasure) = h x := by
  have he := (integral_pmf_harmonic Q h hb).mp hh
  unfold LayeredChain.lawAt
  generalize n - Q.layer x = k
  induction k with
  | zero =>
    simp [PMF.toMeasure_pure, integral_dirac]
  | succ k ih =>
    rw [Function.iterate_succ_apply', integral_bind_pmf _ _ _ hb, ← ih]
    exact integral_congr_ae (ae_of_all _ fun a => (he a).symm)

private theorem bind_contracts (p q : PMF V) (K : V → PMF V) :
    tvDist (p.bind K) (q.bind K) ≤ tvDist p q := by
  rw [pmf_variation p q, pmf_variation]
  apply ciSup_le
  intro A
  let f : V → ℝ := A.1.indicator 1
  have hb (a : V) : f a ∈ Icc 0 1 := by
    by_cases ha : a ∈ A.1 <;> simp [f, ha]
  have hi (r : PMF V) : (∫ a, f a ∂r.toMeasure) = r.toMeasure.real A :=
    integral_indicator_one A.2
  rw [← hi, ← hi, integral_bind_pmf _ _ _ (fun a => (abs_of_nonneg (hb a).1).trans_le (hb a).2),
    integral_bind_pmf _ _ _ (fun a => (abs_of_nonneg (hb a).1).trans_le (hb a).2)]
  exact abs_integral_sub_le_variation _ _ Measurable.of_discrete
    (fun a => integral_prob_mem _ Measurable.of_discrete hb)

omit [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
private theorem toReal_weighted (p : PMF V) (f : V → ℝ≥0∞) (hf : ∀ a, f a ≤ 1) :
    (∑' a, p a * f a).toReal = ∑' a, (p a).toReal * (f a).toReal := by
  rw [ENNReal.tsum_toReal_eq (fun a => ENNReal.mul_ne_top (p.apply_ne_top a)
    (ne_of_lt ((hf a).trans_lt ENNReal.one_lt_top)))]
  simp only [ENNReal.toReal_mul]

omit [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
private theorem boundary_measure_harmonic {E : Type*} [MeasurableSpace E]
    (Q : LayeredChain V) (ν : V → Measure E) (hν : Q.IsPoissonBoundary ν)
    (A : Set E) (hA : MeasurableSet A) : Q.IsHarmonic (fun x => (ν x).real A) := by
  have (x : V) : IsProbabilityMeasure (ν x) := hν.prob x
  intro x
  simp only [Measure.real]
  rw [hν.harmonic A hA x, toReal_weighted _ _ (fun _ => prob_le_one)]

private theorem approx_variation (p q : PMF V) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set V, tvDist p q - ε < |p.toMeasure.real A - q.toMeasure.real A| ∧
      |p.toMeasure.real A - q.toMeasure.real A| ≤ tvDist p q := by
  rw [pmf_variation]
  obtain ⟨A, hA⟩ := exists_lt_of_lt_ciSup
    (sub_lt_self (measureTvDist p.toMeasure q.toMeasure) hε)
  exact ⟨A, hA, le_ciSup (prob_variation_bound p.toMeasure q.toMeasure) A⟩

private theorem centered_harmonic (Q : LayeredChain V) (h : V → ℝ)
    (hb : ∀ a, h a ∈ Icc 0 1) (hh : Q.IsHarmonic h) :
    Q.IsHarmonic (fun a => 2 * h a - 1) := by
  have hc (a : V) : |2 * h a - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hb a).1],
    by linarith [(hb a).2]⟩
  have hb' (a : V) : |h a| ≤ 1 := (abs_of_nonneg (hb a).1).trans_le (hb a).2
  rw [integral_pmf_harmonic Q _ hc]
  intro a
  rw [integral_sub ((bounded_integrable (μ := (Q.step a).toMeasure)
    Measurable.of_discrete hb').const_mul 2) (integrable_const (1 : ℝ)), integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [← (integral_pmf_harmonic Q h hb').mp hh a]

private theorem boundary_limit {E : Type*} [MeasurableSpace E]
    (Q : LayeredChain V) (ν : V → Measure E) (hν : Q.IsPoissonBoundary ν) (x y : V) :
    Tendsto (fun n => tvDist (Q.lawAt x n) (Q.lawAt y n)) atTop
      (𝓝 (measureTvDist (ν x) (ν y))) := by
  classical
  have (z : V) : IsProbabilityMeasure (ν z) := hν.prob z
  let d (n : ℕ) := tvDist (Q.lawAt x n) (Q.lawAt y n)
  let N := max (Q.layer x) (Q.layer y)
  have hd0 (n : ℕ) : 0 ≤ d n := by
    rw [show d n = _ from pmf_variation _ _]
    exact (abs_nonneg _).trans (le_ciSup (prob_variation_bound _ _) ⟨∅, MeasurableSet.empty⟩)
  have hm : Antitone (fun n => d (n + N)) := by
    apply antitone_nat_of_succ_le
    intro n
    have hx : Q.layer x ≤ n + N := (le_max_left _ _).trans (Nat.le_add_left _ _)
    have hy : Q.layer y ≤ n + N := (le_max_right _ _).trans (Nat.le_add_left _ _)
    simpa only [d, Nat.succ_add, law_succ Q x hx, law_succ Q y hy] using
      bind_contracts (Q.lawAt x (n + N)) (Q.lawAt y (n + N)) Q.step
  let L := ⨅ n, d (n + N)
  have hd : Tendsto d atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciInf hm ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact hd0 _⟩)
  have hlow : measureTvDist (ν x) (ν y) ≤ L := by
    apply ciSup_le
    intro A
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hd
    intro n
    let f (z : V) := (ν z).real A
    have hb (z : V) : f z ∈ Icc 0 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have hpres (z : V) := law_preserves Q (fun a => (abs_of_nonneg (hb a).1).trans_le (hb a).2)
      (boundary_measure_harmonic Q ν hν A A.2) z n
    rw [show d n = _ from pmf_variation _ _]
    change |f x - f y| ≤ _
    rw [← hpres x, ← hpres y]
    exact abs_integral_sub_le_variation _ _ Measurable.of_discrete hb
  let ε (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  choose A hA using fun n => approx_variation (Q.lawAt x n) (Q.lawAt y n)
    (ε := ε n) (by dsimp [ε]; positivity)
  let F (n : ℕ) (z : V) := (Q.lawAt z n).toMeasure.real (A n)
  have hF (n : ℕ) (z : V) : F n z ∈ Icc 0 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hgap : Tendsto (fun n => |F n x - F n y|) atTop (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hd.sub hε) hd (fun n => (hA n).1.le) (fun n => (hA n).2)
  obtain ⟨u, φ, hφ, hu⟩ := CompactSpace.tendsto_subseq
    (fun (n : ℕ) (z : V) => (⟨F n z, hF n z⟩ : Icc (0 : ℝ) 1))
  let h (z : V) := (u z : ℝ)
  have hb (z : V) : h z ∈ Icc 0 1 := (u z).2
  have hpoint (z : V) : Tendsto (fun n => F (φ n) z) atTop (𝓝 (h z)) :=
    continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hu) z)
  have hh : Q.IsHarmonic h := by
    rw [integral_pmf_harmonic Q h (fun a => (abs_of_nonneg (hb a).1).trans_le (hb a).2)]
    intro z
    have hint := tendsto_integral_of_dominated_convergence (μ := (Q.step z).toMeasure)
      (F := fun n => F (φ n)) (f := h) (fun _ => (1 : ℝ))
      (fun _ => Measurable.of_discrete.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun a => (Real.norm_of_nonneg (hF (φ n) a).1).trans_le (hF (φ n) a).2)
      (ae_of_all _ hpoint)
    refine tendsto_nhds_unique (hpoint z) (hint.congr' ?_)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop (Q.layer z))] with n hn
    simp only [F, law_first Q z hn]
    rw [Measure.real, PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete,
      toReal_weighted _ _ (fun _ => prob_le_one),
      PMF.integral_eq_tsum _ _ (bounded_integrable Measurable.of_discrete
        (fun a => (abs_of_nonneg (hF (φ n) a).1).trans_le (hF (φ n) a).2))]
    rfl
  have hEq : |h x - h y| = L :=
    tendsto_nhds_unique ((hpoint x).sub (hpoint y)).abs (hgap.comp hφ.tendsto_atTop)
  obtain ⟨H, hH, hHb, hrep⟩ := hν.representation (fun a => 2 * h a - 1) 1
    (centered_harmonic Q h hb hh) (fun z => abs_le.mpr
      ⟨by linarith [(hb z).1], by linarith [(hb z).2]⟩)
  let g (ξ : E) := (H ξ + 1) / 2
  have hg : Measurable g := (hH.add_const 1).div_const 2
  have hgb (ξ : E) : g ξ ∈ Icc 0 1 := by
    obtain ⟨hl, hr⟩ := abs_le.mp (hHb ξ)
    exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
  have hgint (z : V) : (∫ ξ, g ξ ∂ν z) = h z := by
    have hi := bounded_integrable (μ := ν z) hH hHb
    simp only [g, integral_div, integral_add hi (integrable_const (1 : ℝ)), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    linarith [hrep z]
  have hupp : L ≤ measureTvDist (ν x) (ν y) := by
    rw [← hEq, ← hgint x, ← hgint y]
    exact abs_integral_sub_le_variation _ _ hg hgb
  rwa [le_antisymm hupp hlow] at hd

open Preorder

private abbrev Prefix (V : Type*) (a : ℕ) := (i : Finset.Iic a) → V

private def last (a : ℕ) (u : Prefix V a) : V :=
  u ⟨a, Finset.mem_Iic.mpr le_rfl⟩

private noncomputable def transition (Q : LayeredChain V) (a : ℕ) :
    Kernel (Prefix V a) V where
  toFun u := (Q.step (last a u)).toMeasure
  measurable' := (Measurable.of_discrete : Measurable fun u : Prefix V a =>
    (Q.step (last a u)).toMeasure)

private instance (Q : LayeredChain V) (a : ℕ) : IsMarkovKernel (transition Q a) :=
  ⟨fun _ => PMF.toMeasure.isProbabilityMeasure _⟩

private noncomputable def pathLaw (Q : LayeredChain V) (x : V) : Measure (ℕ → V) :=
  Kernel.traj (X := fun _ => V) (transition Q) (Q.layer x) (fun _ => x)

private instance (Q : LayeredChain V) (x : V) : IsProbabilityMeasure (pathLaw Q x) := by
  unfold pathLaw
  infer_instance

private theorem traj_last_ae (Q : LayeredChain V) (a : ℕ) (u : Prefix V a) :
    ∀ᵐ ω ∂Kernel.traj (X := fun _ => V) (transition Q) a u, ω a = last a u := by
  have hm := Kernel.traj_map_frestrictLe_apply (X := fun _ => V) (κ := transition Q) a a u
  rw [Kernel.partialTraj_self, Kernel.id_apply] at hm
  have h : ∀ᵐ v ∂(Kernel.traj (X := fun _ => V) (transition Q) a u).map
      (frestrictLe a), v = u := by
    rw [hm]
    simp [ae_dirac_eq]
  have hg : Measurable (frestrictLe (π := fun _ => V) a) := measurable_frestrictLe a
  have hp : MeasurableSet {v : Prefix V a | v = u} := MeasurableSet.singleton u
  filter_upwards [(ae_map_iff hg.aemeasurable hp).mp h] with ω hω
  exact congrArg (last a) hω

private theorem partial_integral_last (Q : LayeredChain V) (a : ℕ) (u : Prefix V a)
    {f : V → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v, f (last (a + 1) v) ∂Kernel.partialTraj (X := fun _ => V) (transition Q) a (a + 1) u) =
      ∫⁻ y, f y ∂(Q.step (last a u)).toMeasure := by
  have hm := Kernel.map_partialTraj_succ_self (X := fun _ => V) (κ := transition Q) a
  change (Kernel.partialTraj (X := fun _ => V) (transition Q) a (a + 1)).map
    (last (a + 1)) = _ at hm
  have hm' : Measurable (last (a + 1) : Prefix V (a + 1) → V) := measurable_pi_apply _
  rw [← lintegral_map hf hm', ← Kernel.map_apply _ hm', hm]
  rfl

private theorem lintegral_pmf (p : PMF V) (f : V → ℝ≥0∞) :
    (∫⁻ y, f y ∂p.toMeasure) = ∑' y, p y * f y := by
  rw [lintegral_countable']
  simp [PMF.toMeasure_apply_singleton, mul_comm]

private def block (a n : ℕ) (A : ℕ → Set V) : Set (ℕ → V) :=
  {ω | ∀ k ≤ n, ω (a + k) ∈ A k}

omit [Countable V] in
private theorem measurable_block (a n : ℕ) (A : ℕ → Set V) :
    MeasurableSet (block a n A) := by
  change MeasurableSet {ω : ℕ → V | ∀ k ≤ n, ω (a + k) ∈ A k}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ : k ≤ n =>
    measurable_pi_apply (a + k) (MeasurableSet.of_discrete (s := A k))

omit [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
private theorem block_succ (a n : ℕ) (A : ℕ → Set V) :
    block a (n + 1) A =
      {ω | ω a ∈ A 0} ∩ block (a + 1) n (fun k => A (k + 1)) := by
  ext ω
  constructor
  · intro h
    exact ⟨by simpa using h 0 (Nat.zero_le _), fun k hk => by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h (k + 1) (Nat.succ_le_succ hk)⟩
  · rintro ⟨h0, hn⟩ (k | k) hk
    · simpa using h0
    · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hn k (Nat.le_of_succ_le_succ hk)

private theorem traj_block (Q : LayeredChain V) (a : ℕ) (u : Prefix V a)
    (n : ℕ) (A : ℕ → Set V) :
    Kernel.traj (X := fun _ => V) (transition Q) a u (block a n A) =
      Q.pathMass (last a u) n A := by
  classical
  induction n generalizing a A with
  | zero =>
    have he : block a 0 A = {ω | ω a ∈ A 0} := by
      ext ω
      simp [block]
    rw [he, LayeredChain.pathMass]
    have hm : MeasurableSet {ω : ℕ → V | ω a ∈ A 0} :=
      measurable_pi_apply a (MeasurableSet.of_discrete (s := A 0))
    rw [← lintegral_indicator_one hm]
    calc
      _ = ∫⁻ _ : ℕ → V, (A 0).indicator 1 (last a u) ∂Kernel.traj (transition Q) a u := by
        apply lintegral_congr_ae
        filter_upwards [traj_last_ae Q a u] with ω hω
        simp [indicator_apply, hω]
      _ = _ := by simp
  | succ n ih =>
    rw [block_succ, LayeredChain.pathMass]
    have hm := measurable_block (a + 1) n (fun k => A (k + 1))
    have hsplit : Kernel.traj (transition Q) a u
          ({ω : ℕ → V | ω a ∈ A 0} ∩ block (a + 1) n (fun k => A (k + 1))) =
        (A 0).indicator 1 (last a u) * Kernel.traj (transition Q) a u
          (block (a + 1) n (fun k => A (k + 1))) := by
      have hstart : MeasurableSet {ω : ℕ → V | ω a ∈ A 0} :=
        measurable_pi_apply a (MeasurableSet.of_discrete (s := A 0))
      have hi : Measurable (fun ω : ℕ → V =>
          (block (a + 1) n (fun k => A (k + 1))).indicator (1 : (ℕ → V) → ℝ≥0∞) ω) :=
        measurable_const.indicator hm
      rw [← lintegral_indicator_one (hstart.inter hm), ← lintegral_indicator_one hm,
        ← lintegral_const_mul _ hi]
      apply lintegral_congr_ae
      filter_upwards [traj_last_ae Q a u] with ω hω
      by_cases h : last a u ∈ A 0 <;> simp [indicator_apply, hω, h]
    rw [hsplit]
    congr 1
    rw [← Kernel.traj_comp_partialTraj (Nat.le_succ a), Kernel.comp_apply' _ _ _ hm]
    simp_rw [ih]
    rw [partial_integral_last Q a u (f := fun y => Q.pathMass y n (fun k => A (k + 1)))
      Measurable.of_discrete, lintegral_pmf]

private def suffix (a : ℕ) (ω : ℕ → V) (k : ℕ) : V := ω (a + k)

omit [Countable V] [DiscreteMeasurableSpace V] in
private theorem measurable_suffix (a : ℕ) : Measurable (suffix (V := V) a) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem traj_suffix_eq (Q : LayeredChain V) {a b : ℕ}
    (u : Prefix V a) (v : Prefix V b) (h : last a u = last b v) :
    (Kernel.traj (X := fun _ => V) (transition Q) a u).map (suffix a) =
      (Kernel.traj (X := fun _ => V) (transition Q) b v).map (suffix b) := by
  classical
  let C := squareCylinders (fun _ : ℕ => {A : Set V | MeasurableSet A})
  apply Measure.ext_of_generateFrom_of_cover (T := {univ}) (S := C)
    generateFrom_squareCylinders.symm (countable_singleton _)
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp))
    (by simp)
  · simp
  · rintro _ rfl _ ⟨s, A, hA, rfl⟩
    rw [inter_univ]
    let B (i : ℕ) := if i ∈ s then A i else univ
    have hs (c : ℕ) : suffix c ⁻¹' ((s : Set ℕ).pi A) = block c (s.sup id) B := by
      ext ω
      constructor
      · intro hω k hk
        by_cases hks : k ∈ s
        · change suffix c ω k ∈ B k
          rw [show B k = A k from ite_eq_left hks]
          exact hω k hks
        · simp [B, hks]
      · intro hω k hk
        exact (show B k = A k from ite_eq_left (show k ∈ s from hk)) ▸
          hω k (Finset.le_sup (f := id) hk)
    rw [Measure.map_apply (measurable_suffix a), Measure.map_apply (measurable_suffix b),
      hs a, hs b, traj_block, traj_block, h]
    all_goals exact MeasurableSet.pi (Finset.countable_toSet s) (fun _ _ => MeasurableSet.of_discrete)
  · intro t ht
    have : t = univ := ht
    simp [this, Measure.map_apply (measurable_suffix a) MeasurableSet.univ,
      Measure.map_apply (measurable_suffix b) MeasurableSet.univ]

omit [Countable V] [DiscreteMeasurableSpace V] in
private theorem tail_le_suffix (a : ℕ) :
    tailField V ≤ MeasurableSpace.comap (suffix (V := V) a) inferInstance := by
  refine (iInf_le _ a).trans (iSup₂_le fun k hk => ?_)
  rw [show (fun ω : ℕ → V => ω k) = (fun ω => ω (k - a)) ∘ suffix a by
    funext ω; simp [suffix, Nat.add_sub_of_le hk], ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

private theorem path_boundary_harmonic (Q : LayeredChain V) (A : Set (ℕ → V))
    (hA : @MeasurableSet _ (tailField V) A) (x : V) :
    pathLaw Q x A = ∑' y, Q.step x y * pathLaw Q y A := by
  let a := Q.layer x
  obtain ⟨B, hB, hAB⟩ := tail_le_suffix (V := V) (a + 1) A hA
  have hA' := tailField_le V A hA
  have he (v : Prefix V (a + 1)) :
      Kernel.traj (transition Q) (a + 1) v A =
        Kernel.traj (transition Q) (a + 1) (fun _ => last (a + 1) v) A := by
    rw [← hAB, ← Measure.map_apply (measurable_suffix _) hB,
      ← Measure.map_apply (measurable_suffix _) hB]
    exact congrArg (fun (μ : Measure (ℕ → V)) => μ B) (traj_suffix_eq Q v _ rfl)
  unfold pathLaw
  rw [← Kernel.traj_comp_partialTraj (Nat.le_succ a), Kernel.comp_apply' _ _ _ hA']
  trans ∫⁻ v : Prefix V (a + 1), Kernel.traj (transition Q) (a + 1) (fun _ => last (a + 1) v) A
    ∂Kernel.partialTraj (X := fun _ => V) (transition Q) a (a + 1) (fun _ => x)
  · exact lintegral_congr he
  rw [partial_integral_last Q a (fun _ => x)
    (f := fun y => Kernel.traj (transition Q) (a + 1) (fun _ => y) A)
    Measurable.of_discrete, lintegral_pmf]
  apply tsum_congr
  intro y
  by_cases hy : y ∈ (Q.step x).support
  · rw [Q.layer_step x y hy]
    rfl
  · have hz : Q.step x y = 0 := by simpa [PMF.mem_support_iff] using hy
    simp [last, hz]

private theorem path_representation (Q : LayeredChain V) (h : V → ℝ) (M : ℝ)
    (hh : Q.IsHarmonic h) (hb : ∀ a, |h a| ≤ M) :
    ∃ H : (ℕ → V) → ℝ, @Measurable _ _ (tailField V) _ H ∧
      (∀ ω, |H ω| ≤ M) ∧ ∀ x, h x = ∫ ω, H ω ∂(pathLaw Q x).trim (tailField_le V) := by
  let H (ω : ℕ → V) := min M (max (-M) (limsup (fun n => h (ω n)) atTop))
  have hs (a : ℕ) (ω : ℕ → V) :
      limsup (fun n => h (ω (a + n))) atTop = limsup (fun n => h (ω n)) atTop := by
    simpa only [Function.comp_def, Nat.add_comm] using
      (limsup_comp (fun n => h (ω n)) (fun n => n + a) atTop).trans
        (congrArg (limsup (fun n => h (ω n))) (map_add_atTop_eq_nat a))
  have hH : @Measurable _ _ (tailField V) _ H := by
    intro A hA
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro a
    have hm (n : ℕ) : @Measurable _ _
        (⨆ k ≥ a, MeasurableSpace.comap (fun ω : ℕ → V => ω k) inferInstance) _
        (fun ω => h (ω (a + n))) :=
      Measurable.of_discrete.comp (Measurable.of_comap_le
        (le_iSup₂ (f := fun k (_ : a ≤ k) =>
          MeasurableSpace.comap (fun ω : ℕ → V => ω k) inferInstance)
          (a + n) (Nat.le_add_right a n)))
    have he (ω : ℕ → V) :
        H ω = min M (max (-M) (limsup (fun n => h (ω (a + n))) atTop)) := by
      rw [hs]
    rw [funext he]
    exact (measurable_const.min (measurable_const.max (Measurable.limsup hm))) hA
  refine ⟨H, hH, fun ω => ?_, fun x => ?_⟩
  · have hM : 0 ≤ M := (abs_nonneg _).trans (hb (ω 0))
    exact abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  rw [← integral_trim (tailField_le V) hH.stronglyMeasurable]
  let a := Q.layer x
  let μ := pathLaw Q x
  change h x = ∫ ω, H ω ∂μ
  have hμ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (pathLaw Q x))
  let F (n : ℕ) (ω : ℕ → V) := h (ω (a + n))
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → V)) :=
    ⟨fun n => Filtration.piLE (X := fun _ => V) (a + n),
      fun _ _ hnm => Filtration.piLE.mono (Nat.add_le_add_left hnm _),
      fun n => Filtration.piLE.le (a + n)⟩
  have hm (n : ℕ) : Measurable (F n) := Measurable.of_discrete.comp (measurable_pi_apply _)
  have hi (n : ℕ) : Integrable (F n) μ := bounded_integrable (hm n) fun ω => hb _
  have had : StronglyAdapted ℱ F := by
    intro n
    apply Measurable.stronglyMeasurable
    change Measurable[Filtration.piLE (X := fun _ => V) (a + n)] (F n)
    rw [Filtration.piLE_eq_comap_frestrictLe]
    have hm' : Measurable (last (a + n) : Prefix V (a + n) → V) := measurable_pi_apply _
    exact (Measurable.of_discrete : Measurable h).comp
      (hm'.comp (comap_measurable (frestrictLe (π := fun _ => V) (a + n))))
  have hmart : Martingale F ℱ μ := by
    refine martingale_nat had hi fun n => ?_
    have he := Kernel.condExp_traj (X := fun _ => V) (κ := transition Q) (a := a) (b := a + n)
      (Nat.le_add_right a n) (x₀ := fun _ => x) (hi (n + 1))
    refine Filter.EventuallyEq.trans ?_ he.symm
    apply ae_of_all
    intro ω
    have hmarg : (Kernel.traj (transition Q) (a + n) (frestrictLe (a + n) ω)).map
        (fun ψ => ψ (a + n + 1)) = (Q.step (ω (a + n))).toMeasure := by
      rw [← Kernel.map_apply _ (measurable_pi_apply _)]
      exact congrArg (fun K : Kernel (Prefix V (a + n)) V => K (frestrictLe (a + n) ω))
        (Kernel.map_traj_succ_self (X := fun _ => V) (κ := transition Q) (a := a + n))
    change h (ω (a + n)) = ∫ ψ, h (ψ (a + n + 1))
      ∂Kernel.traj (transition Q) (a + n) (frestrictLe (a + n) ω)
    have hm' : Measurable (fun ψ : ℕ → V => ψ (a + n + 1)) := measurable_pi_apply _
    rw [← integral_map (f := h) hm'.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, hmarg]
    exact (integral_pmf_harmonic Q h hb).mp hh _
  have hlim := hmart.submartingale.exists_ae_tendsto_of_bdd (R := M.toNNReal)
    (fun n => by
      simpa only [measure_univ, ENNReal.one_rpow, one_mul, ENNReal.ofReal] using
        eLpNorm_le_of_ae_bound (p := 1) (hi n).aestronglyMeasurable
          (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hb (ω (a + n)))))
  have hc : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (H ω)) := by
    filter_upwards [hlim] with ω hω
    obtain ⟨c, hc⟩ := hω
    have hmem : c ∈ Icc (-M) M := isClosed_Icc.mem_of_tendsto hc
      (Eventually.of_forall fun n => abs_le.mp (hb (ω (a + n))))
    have he : H ω = c := by
      dsimp only [H]
      rw [← hs a ω, hc.limsup_eq, max_eq_right hmem.1, min_eq_right hmem.2]
    rwa [he]
  have hconv := tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (hi n).aestronglyMeasurable) (integrable_const M)
    (fun n => ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hb (ω (a + n)))) hc
  have h0 : (∫ ω, F 0 ω ∂μ) = h x := by
    calc
      _ = ∫ _ : ℕ → V, h x ∂μ := by
        apply integral_congr_ae
        filter_upwards [traj_last_ae Q a (fun _ => x)] with ω hω
        simp only [F, add_zero, hω, last]
      _ = _ := by simp
  have hmean (n : ℕ) : (∫ ω, F n ω ∂μ) = h x := by
    rw [← h0, ← integral_condExp (ℱ.le 0)]
    exact integral_congr_ae (hmart.2 0 n (Nat.zero_le _))
  exact tendsto_nhds_unique
    (show Tendsto (fun n => ∫ ω, F n ω ∂μ) atTop (𝓝 (h x)) from
      by simpa only [hmean] using tendsto_const_nhds) hconv

/-- The layer laws converge in total variation distance to the boundary distance, and the
trajectory laws on the tail sigma-field form a Poisson boundary, as in Proposition 18. -/
theorem proposition18_proof {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (Q : LayeredChain V) :
    (∀ (E : Type*) [MeasurableSpace E] (ν : V → Measure E), Q.IsPoissonBoundary ν → ∀ x y,
      Tendsto (fun n => tvDist (Q.lawAt x n) (Q.lawAt y n)) atTop (𝓝 (measureTvDist (ν x) (ν y)))) ∧
    ∃ P : V → Measure (ℕ → V),
      (∀ x (n : ℕ) (A : ℕ → Set V),
        P x {ω | ∀ k ≤ n, ω (Q.layer x + k) ∈ A k} = Q.pathMass x n A) ∧
      @LayeredChain.IsPoissonBoundary V Q (ℕ → V) (tailField V)
        fun x => (P x).trim (tailField_le V) := by
  refine ⟨fun E _ ν hν => boundary_limit Q ν hν, pathLaw Q, ?_, ?_⟩
  · exact fun x n A => traj_block Q (Q.layer x) (fun _ => x) n A
  · refine @LayeredChain.IsPoissonBoundary.mk V Q (ℕ → V) (tailField V) _ ?_ ?_ ?_
    · intro x
      exact ⟨by rw [trim_measurableSet_eq (tailField_le V) MeasurableSet.univ,
        measure_univ]⟩
    · intro A hA x
      simp only [trim_measurableSet_eq (tailField_le V) hA]
      exact path_boundary_harmonic Q A hA x
    · exact path_representation Q

end PreferentialAttachmentSeed
