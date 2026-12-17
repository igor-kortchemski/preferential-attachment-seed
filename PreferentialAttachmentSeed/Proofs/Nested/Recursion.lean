/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Nested.Geometry
public import PreferentialAttachmentSeed.Proofs.Splitting.Defs
public import PreferentialAttachmentSeed.Proofs.Splitting.Empirical

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner Classical

namespace PreferentialAttachmentSeed

/-! ### Reindexing independent coding times -/

private noncomputable abbrev vol : Measure unitInterval := volume
private noncomputable abbrev timesLaw := Measure.infinitePi fun _ : ℕ => vol
private noncomputable abbrev excursionLaw : Measure C(unitInterval, ℝ) := VervaatBridge.law

private def prepend (w : (ℕ → unitInterval) × unitInterval) : ℕ → unitInterval
  | 0 => w.2
  | n + 1 => w.1 n

private theorem measurable_prepend : Measurable prepend := by
  apply Measurable.of_eval
  intro n
  cases n with
  | zero => exact measurable_snd
  | succ n => exact (measurable_pi_apply n).comp measurable_fst

private theorem map_prepend : (timesLaw.prod vol).map prepend = timesLaw := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  let e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  let r := s.preimage Nat.succ Nat.succ_injective.injOn
  have hr (n : ℕ) : n ∈ r ↔ n + 1 ∈ s := Finset.mem_preimage
  have hmap : r.map e = s.erase 0 := by
    ext n
    cases n with
    | zero => simp [e]
    | succ n => simp [e, hr]
  have hpre : prepend ⁻¹' Set.pi (↑s : Set ℕ) t =
      Set.pi (↑r : Set ℕ) (fun n => t (n + 1)) ×ˢ (if 0 ∈ s then t 0 else univ) := by
    ext w
    simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, hr]
    constructor
    · intro h
      refine ⟨fun n hn => h (n + 1) hn, ?_⟩
      split_ifs with h0
      · exact h 0 h0
      · trivial
    · rintro ⟨h, h0⟩ n hn
      cases n with
      | zero => simpa only [prepend, ite_eq_left hn] using h0
      | succ n => exact h n hn
  rw [Measure.map_apply measurable_prepend (.pi (Finset.countable_toSet s) (fun i _ => ht i)),
    hpre, Measure.prod_prod, Measure.infinitePi_pi]
  · have hprod : (∏ i ∈ r, vol (t (i + 1))) = ∏ i ∈ s.erase 0, vol (t i) := by
      rw [← hmap, Finset.prod_map]
      rfl
    rw [hprod]
    by_cases h0 : 0 ∈ s
    · rw [ite_eq_left h0, mul_comm]
      exact Finset.mul_prod_erase s (fun i => vol (t i)) h0
    · rw [ite_eq_right h0, measure_univ, mul_one, Finset.erase_eq_of_notMem h0]
  · exact fun i _ => ht (i + 1)

private def swapTimes : (ℕ → unitInterval) ≃ᵐ (ℕ → unitInterval) :=
  MeasurableEquiv.piCongrLeft (fun _ : ℕ => unitInterval) (Equiv.swap 0 1)

private theorem measurable_reindex_eq :
    PointedTreeSample.reindex = Prod.map id (swapTimes ∘ prepend) ∘
      MeasurableEquiv.prodAssoc := by
  funext y
  refine Prod.ext (show y.reindex.1 = _ from rfl) ?_
  funext n
  rcases n with _ | _ | n
  · rfl
  · rfl
  · change y.1.2 (n + 1) = prepend (y.1.2, y.2) ((Equiv.swap 0 1) (n + 2))
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    rfl

/-- Inserting the independent mark into the sequence of coding times is measurable. -/
theorem measurable_reindex : Measurable PointedTreeSample.reindex := by
  rw [measurable_reindex_eq]
  exact (measurable_id.prodMap (swapTimes.measurable.comp measurable_prepend)).comp
    MeasurableEquiv.prodAssoc.measurable

/-- Inserting the independent mark preserves the Brownian sample law. -/
theorem map_reindex : pointedSampleLaw.map PointedTreeSample.reindex = brownianSampleLaw := by
  rw [measurable_reindex_eq, ← Measure.map_map
    (measurable_id.prodMap (swapTimes.measurable.comp measurable_prepend))
    MeasurableEquiv.prodAssoc.measurable]
  change (((excursionLaw.prod timesLaw).prod vol).map MeasurableEquiv.prodAssoc).map _ =
    excursionLaw.prod timesLaw
  rw [Measure.prodAssoc_prod, ← Measure.map_prod_map excursionLaw (timesLaw.prod vol)
    measurable_id (swapTimes.measurable.comp measurable_prepend),
    Measure.map_id, ← Measure.map_map swapTimes.measurable measurable_prepend, map_prepend]
  congr 1
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => vol) (Equiv.swap 0 1)

local notation "gp" => Metric.gromovProduct
local notation "seg" => BGW.ContinuumTrees.RealTree.segment

/-! ### Distances and cuts along a segment -/

section Tree

variable {X : Type*} [MetricSpace X]

private theorem product_eq_min_of_ne (h4 : FourPoint X) {o Y x q : X}
    (h : gp o Y x < gp o Y q) : gp o x q = gp o Y x := by
  have h₁ := gromovProduct_ge_min h4 o x q Y
  rw [Metric.gromovProduct_comm o x Y, min_eq_left h.le] at h₁
  refine le_antisymm ?_ h₁
  by_contra! h₂
  have h₃ := gromovProduct_ge_min h4 o Y x q
  rw [Metric.gromovProduct_comm o q x] at h₃
  exact (not_lt_of_ge h₃) (lt_min h h₂)

private theorem dist_spine (h4 : FourPoint X) {o Y p : X}
    (hp : p ∈ seg o Y) (x : X) :
    dist p x = dist o p + dist o x - 2 * min (dist o p) (gp o Y x) := by
  have hprod : gp o Y p = dist o p := by
    rw [Metric.gromovProduct_eq, dist_comm Y p]
    linarith [mem_segment_iff.mp hp]
  have hmin : gp o p x = min (dist o p) (gp o Y x) := by
    by_cases h : gp o Y x < dist o p
    · rw [min_eq_right h.le, Metric.gromovProduct_comm o p x]
      exact product_eq_min_of_ne h4 (hprod.symm ▸ h)
    · have hl := gromovProduct_ge_min h4 o p x Y
      rw [Metric.gromovProduct_comm o p Y, hprod, min_eq_left (le_of_not_gt h)] at hl
      rw [min_eq_left (le_of_not_gt h)]
      exact le_antisymm (Metric.gromovProduct_le_dist_left o p x) hl
  rw [Metric.gromovProduct_eq] at hmin
  linarith

private theorem product_spine (h4 : FourPoint X) {o Y p : X}
    (hp : p ∈ seg o Y) (x : X) :
    gp p Y x = max (gp o Y x - dist o p) 0 := by
  have hd := dist_spine h4 hp x
  have hh := Metric.gromovProduct_eq o Y x
  rw [Metric.gromovProduct_eq]
  rcases le_total (gp o Y x) (dist o p) with h | h
  · rw [min_eq_right h] at hd
    rw [max_eq_right (sub_nonpos.mpr h)]
    linarith [mem_segment_iff.mp hp, dist_comm Y x]
  · rw [min_eq_left h] at hd
    rw [max_eq_left (sub_nonneg.mpr h)]
    linarith [mem_segment_iff.mp hp, dist_comm Y x]

private theorem spine_height {o Y p : X} (hp : p ∈ seg o Y) :
    gp o Y p = dist o p := by
  rw [Metric.gromovProduct_eq, dist_comm Y p]
  linarith [mem_segment_iff.mp hp]

end Tree

section Nested

variable (y : PointedTreeSample)

local notation "o" => TreeSample.point (Prod.fst y) 0
local notation "Y" => PointedTreeSample.extra y
local notation "H" => gp o Y
local notation "a" => (fun i => dist o (PointedTreeSample.root y i))
local notation "four" => Coding.fourPoint (Prod.fst (Prod.fst y))

private theorem cut_eq (geom : NestedGeometry y) {i : ℕ} (hi : 1 ≤ i) :
    y.subtree i = insert (y.root i) {x | a i < H x} := by
  simpa only [Metric.gromovProduct_eq, dist_comm Y, add_comm (dist o Y)] using geom.subtree_eq i hi

private theorem cut_step (geom : NestedGeometry y) {i : ℕ} (hi : 1 ≤ i) :
    a i < a (i + 1) ∧ a (i + 1) = H (y.1.point (y.index i)) ∧ a (i + 1) < dist o Y := by
  have h := geom.height_step i hi
  change 0 ≤ a i ∧ a i < a (i + 1) ∧ a (i + 1) =
    (dist o (y.1.point (y.index i)) + dist o Y - dist (y.1.point (y.index i)) Y) / 2 ∧
    (dist o (y.1.point (y.index i)) + dist o Y - dist (y.1.point (y.index i)) Y) / 2 < dist o Y at h
  have hh : a (i + 1) = H (y.1.point (y.index i)) := by
    rw [Metric.gromovProduct_eq, dist_comm Y, add_comm (dist o Y)]
    exact h.2.2.1
  exact ⟨h.2.1, hh, h.2.2.1.symm ▸ h.2.2.2⟩

private theorem cut_lt (geom : NestedGeometry y) {i : ℕ} (hi : 1 ≤ i) :
    a i < dist o Y :=
  (cut_step y geom hi).1.trans (cut_step y geom hi).2.2

private theorem above_open (i : ℕ) : IsOpen {x | a i < H x} :=
  isOpen_lt continuous_const (continuous_gromovProduct o Y)

private theorem extra_above (geom : NestedGeometry y) {i : ℕ} (hi : 1 ≤ i) : a i < H Y := by
  rw [Metric.gromovProduct_self]
  exact cut_lt y geom hi

private theorem subtree_closed (geom : NestedGeometry y) {i : ℕ} (hi : 1 ≤ i) :
    IsClosed (y.subtree i) := by
  rw [← isOpen_compl_iff]
  convert isOpen_gromovProduct_eq_zero four (y.root i) Y using 1
  rw [cut_eq y geom hi]
  ext x
  simp [product_spine four (geom.root_mem i hi)]

private theorem frontier_subtree (geom : NestedGeometry y) {i : ℕ} (hi : 1 ≤ i) :
    frontier (y.subtree i) ⊆ {y.root i} := by
  intro x hx
  rw [frontier, (subtree_closed y geom hi).closure_eq] at hx
  have hm := hx.1
  rw [cut_eq y geom hi, mem_insert_iff] at hm
  rcases hm with he | h
  · exact he
  · exact (hx.2 (interior_maximal
      (by rw [cut_eq y geom hi]; exact subset_insert _ _) (above_open y i) h)).elim

private theorem subtree_nested (geom : NestedGeometry y) {i : ℕ} (hi : 1 ≤ i) :
    y.subtree (i + 1) ⊆ y.subtree i := by
  rw [cut_eq y geom hi, cut_eq y geom (show 1 ≤ i + 1 by omega)]
  intro x hx
  apply mem_insert_of_mem
  rcases mem_insert_iff.mp hx with rfl | hx
  · rw [mem_ofPred_eq, spine_height (geom.root_mem (i + 1) (by omega))]
    exact (cut_step y geom hi).1
  · exact (cut_step y geom hi).1.trans hx

/-! ### Empirical limits along the hits of a subtree -/

private theorem times_preserving : MeasurePreserving
    (fun z : PointedTreeSample => z.1.2) pointedSampleLaw timesLaw :=
  (measurePreserving_snd (μ := excursionLaw) (ν := timesLaw)).comp measurePreserving_fst

private theorem excursion_preserving : MeasurePreserving
    (fun z : PointedTreeSample => z.1.1) pointedSampleLaw excursionLaw :=
  (measurePreserving_fst (μ := excursionLaw) (ν := timesLaw)).comp measurePreserving_fst

private theorem shift_preserving (k : ℕ) : MeasurePreserving
    (fun u : ℕ → unitInterval => fun j : ℕ => u (j + k)) timesLaw timesLaw :=
  ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h => Nat.add_right_cancel h)⟩

private theorem ae_tailDense : ∀ᵐ y ∂pointedSampleLaw, ∀ k : ℕ,
    DenseRange (fun j => y.1.point (j + k + 1)) := by
  apply ae_all_iff.2
  intro k
  have ht := ((shift_preserving (k + 1)).comp times_preserving).quasiMeasurePreserving.ae
    (BrownianLooptreeGluing.ae_denseCodingTimes timesLaw ae_denseRange_iidMassSamples)
  filter_upwards [ht] with y hy
  exact (Coding.projection_surjective y.1.1).denseRange.comp hy (Coding.continuous_projection _)

private theorem ae_nullFibres : ∀ᵐ y ∂pointedSampleLaw,
    ∀ x : Coding.Space y.1.1, vol (Coding.projection y.1.1 ⁻¹' {x}) = 0 := by
  apply excursion_preserving.quasiMeasurePreserving.ae
    (p := fun e => ∀ x : Coding.Space e, vol (Coding.projection e ⁻¹' {x}) = 0)
  filter_upwards [Measure.ae_ae_of_ae_prod
    Coding.ae_degree_one_and_singleton_fibre_vervaatBridge] with e he
  intro x
  by_contra h
  obtain ⟨t, ht, htgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h (ae_restrict_of_ae he)
  apply h
  apply measure_mono_null (t := {t})
  · intro s hs
    apply htgood.2
    exact (mem_singleton_iff.mp hs).trans (mem_singleton_iff.mp ht).symm
  · exact measure_singleton t

private def accepts (i j : ℕ) : Prop := y.1.point (j + 1) ∈ y.subtree i

private theorem accepts_infinite (geom : NestedGeometry y)
    (hd : ∀ k : ℕ, DenseRange (fun j => y.1.point (j + k + 1))) {i : ℕ} (hi : 1 ≤ i) :
    (Set.ofPred (accepts y i)).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro k
  obtain ⟨j, hj⟩ := (hd (k + 1)).exists_mem_open (above_open y i) ⟨Y, extra_above y geom hi⟩
  refine ⟨j + (k + 1), ?_, by omega⟩
  change y.1.point _ ∈ y.subtree i
  rw [cut_eq y geom hi]
  exact mem_insert_of_mem _ hj

private theorem hit_eq_accepts (i : ℕ) (hinf : (Set.ofPred (accepts y i)).Infinite) (n : ℕ) :
    y.hit i n = Nat.nth (accepts y i) n + 1 := by
  let p := fun j => 1 ≤ j ∧ y.1.point j ∈ y.subtree i
  have hpre : (fun j => p (j + 1)) = accepts y i := by
    funext j
    simp [p, accepts]
  have hpi : (Set.ofPred p).Infinite := by
    have himg : (fun j : ℕ => j + 1) '' Set.ofPred (accepts y i) ⊆ Set.ofPred p := by
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨Nat.succ_pos _, hj⟩
    exact (hinf.image Nat.succ_injective.injOn).mono himg
  have h := Nat.nth_comp_of_strictMono (p := p) (n := n) (f := Nat.succ)
    (fun _ _ h => Nat.succ_lt_succ h)
    (fun j hj => ⟨j - 1, by have := hj.1; omega⟩) (fun hf => (hpi hf).elim)
  rw [hpre] at h
  exact h.symm

private theorem hit_mem (i : ℕ) (hinf : (Set.ofPred (accepts y i)).Infinite) (n : ℕ) :
    y.1.point (y.hit i n) ∈ y.subtree i := by
  rw [hit_eq_accepts y i hinf]
  exact Nat.nth_mem_of_infinite hinf n

private theorem hit_first (i : ℕ) : y.hit i 0 = y.index i :=
  Nat.nth_zero

private theorem subtree_points_mem (geom : NestedGeometry y) {i : ℕ} (hi : 1 ≤ i)
    (hinf : (Set.ofPred (accepts y i)).Infinite) (n : ℕ) :
    y.subtreePoint i n ∈ y.subtree i := by
  rcases n with _ | _ | n
  · rw [PointedTreeSample.subtreePoint, cut_eq y geom hi]
    exact mem_insert _ _
  · rw [PointedTreeSample.subtreePoint, cut_eq y geom hi]
    exact mem_insert_of_mem _ (extra_above y geom hi)
  · exact hit_mem y i hinf n

private theorem subtree_points_dense (geom : NestedGeometry y) {i : ℕ} (hi : 1 ≤ i)
    (hinf : (Set.ofPred (accepts y i)).Infinite)
    (hd : DenseRange (fun j => y.1.point (j + 1))) :
    y.subtree i ⊆ closure (range (y.subtreePoint i)) := by
  rw [cut_eq y geom hi]
  refine insert_subset (subset_closure ⟨0, rfl⟩) ?_
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨j, hj⟩ := hd.exists_mem_open ((above_open y i).inter Metric.isOpen_ball)
    ⟨x, hx, Metric.mem_ball_self hε⟩
  have hj' : accepts y i j := by
    unfold accepts
    rw [cut_eq y geom hi]
    exact mem_insert_of_mem _ hj.1
  let n := Nat.count (accepts y i) j
  have hjn : Nat.nth (accepts y i) n = j := Nat.nth_count hj'
  refine ⟨y.subtreePoint i (n + 2), ⟨n + 2, rfl⟩, ?_⟩
  rw [PointedTreeSample.subtreePoint, hit_eq_accepts y i hinf, hjn, dist_comm]
  exact Metric.mem_ball.mp hj.2

private def HasRestrictedLimits (y : PointedTreeSample) : Prop :=
  ∀ i ≥ 1, ∀ g : C(Coding.Space y.1.1, ℝ),
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n,
      if accepts y i j then g (y.1.point (j + 1)) else 0) / n) atTop
      (𝓝 (∫ x in y.subtree i, g x ∂(Coding.mass y.1.1 : Measure (Coding.Space y.1.1))))

private theorem ae_restrictedLimits : ∀ᵐ y ∂pointedSampleLaw, HasRestrictedLimits y := by
  have ht := ((shift_preserving 1).comp times_preserving).quasiMeasurePreserving.ae
    ae_tendsto_empirical
  filter_upwards [ht, ae_nestedGeometry, ae_nullFibres] with y hy geom hn
  intro i hi g
  let proj := Coding.projection y.1.1
  let A := proj ⁻¹' y.subtree i
  have hm := geom.measurableSet_subtree i hi
  have hA : MeasurableSet A := Coding.measurable_projection _ hm
  have hπ := Coding.continuous_projection y.1.1
  have hf : vol (frontier A) = 0 :=
    measure_mono_null ((hπ.frontier_preimage_subset _).trans
      (preimage_mono (frontier_subtree y geom hi))) (hn _)
  let f : C(unitInterval, ℝ) := g.comp ⟨proj, hπ⟩
  have hint : (∫ x in y.subtree i, g x ∂(Coding.mass y.1.1 : Measure (Coding.Space y.1.1))) = ∫ t in A, f t := by
    rw [Coding.coe_mass, Measure.restrict_map hπ.measurable hm,
      integral_map hπ.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    rfl
  rw [hint]
  exact (hy A hA hf f).congr' (Eventually.of_forall fun _ => rfl)

private theorem sum_hits {p : ℕ → Prop} (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, if p j then f j else 0) =
      ∑ j ∈ Finset.range (Nat.count p n), f (Nat.nth p j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.count_succ]
    by_cases hn : p n
    · simp [hn, Finset.sum_range_succ]
    · simp [hn]

private theorem sum_boole_hits (p : ℕ → Prop) (n : ℕ) :
    (∑ j ∈ Finset.range n, if p j then (1 : ℝ) else 0) = Nat.count p n := by
  rw [Finset.sum_boole, Nat.count_eq_card_filter_range]

private theorem count_tendsto {i : ℕ} (hi : 1 ≤ i) (hl : HasRestrictedLimits y) :
    Tendsto (fun n : ℕ => (Nat.count (accepts y i) n : ℝ) / n) atTop
      (𝓝 (y.subtreeMass i)) := by
  simpa only [ContinuousMap.one_apply, sum_boole_hits, setIntegral_one_eq_measureReal,
    PointedTreeSample.subtreeMass] using hl i hi (1 : C(Coding.Space y.1.1, ℝ))

private theorem tendsto_hit_average {p : ℕ → Prop} (hp : (Set.ofPred p).Infinite)
    (f : ℕ → ℝ) {m L : ℝ} (hm : m ≠ 0)
    (hc : Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 m))
    (hf : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, if p j then f j else 0) / n) atTop
      (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f (Nat.nth p j)) / n) atTop (𝓝 (L / m)) := by
  have ht := (Nat.nth_strictMono hp).tendsto_atTop
  refine ((hf.comp ht).div (hc.comp ht) hm).congr' ?_
  filter_upwards [ht.eventually (eventually_ne_atTop 0)] with n hn
  simp only [Pi.div_apply, Function.comp_apply]
  rw [sum_hits, Nat.count_nth_of_infinite hp, div_div_div_cancel_right₀ (by exact_mod_cast hn)]

/-- The sample points of a nested subtree are dense in it, and their empirical measures converge to
the normalized mass measure of the subtree. -/
theorem ae_subtree_empirical : ∀ᵐ y ∂pointedSampleLaw, ∀ i ≥ 1, IsClosed (y.subtree i) ∧
    (∀ n, y.subtreePoint i n ∈ y.subtree i) ∧ y.subtree i ⊆ closure (range (y.subtreePoint i)) ∧
    ∀ g : C(Coding.Space y.1.1, ℝ),
      Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, g (y.subtreePoint i (j + 2))) / n) atTop
        (𝓝 (∫ x, g x ∂(ProbabilityTheory.cond (Coding.mass y.1.1 : Measure (Coding.Space y.1.1))
          (y.subtree i)))) := by
  filter_upwards [ae_nestedGeometry, ae_tailDense, ae_restrictedLimits] with y geom hd hl
  intro i hi
  have hinf := accepts_infinite y geom hd hi
  refine ⟨subtree_closed y geom hi, subtree_points_mem y geom hi hinf,
    subtree_points_dense y geom hi hinf (hd 0), ?_⟩
  intro g
  have ht := tendsto_hit_average hinf (fun j => g (y.1.point (j + 1)))
    (geom.mass_pos i hi).ne' (count_tendsto y hi hl) (hl i hi g)
  have hc : (∫ x, g x ∂(ProbabilityTheory.cond
      (Coding.mass y.1.1 : Measure (Coding.Space y.1.1)) (y.subtree i))) =
      (∫ x in y.subtree i, g x ∂(Coding.mass y.1.1 : Measure (Coding.Space y.1.1))) /
        y.subtreeMass i := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      PointedTreeSample.subtreeMass, Measure.real, div_eq_inv_mul]
  simpa only [hc, PointedTreeSample.subtreePoint, hit_eq_accepts y i hinf] using ht

/-! ### Extracting the next subtree from the distance matrix -/

local notation "D" => PointedTreeSample.subtreeMatrix y
local notation "s" => (fun i => Real.sqrt (PointedTreeSample.subtreeMass y i))

private theorem ae_leafLabels : ∀ᵐ y ∂pointedSampleLaw, ∀ j, IsLeaf (y.1.point j) := by
  have ht : MeasurePreserving (Prod.fst : PointedTreeSample → TreeSample)
      pointedSampleLaw brownianSampleLaw := measurePreserving_fst
  filter_upwards [ht.quasiMeasurePreserving.ae ae_brownianSample_gluSeparated] with y hy
  have hinj : Function.Injective y.1.point := hy.1
  have hnon : Nontrivial (Coding.Space y.1.1) :=
    ⟨⟨y.1.point 0, y.1.point 1, fun h => Nat.zero_ne_one (hinj h)⟩⟩
  intro j
  exact (isLeaf_iff_degree_eq_one (Coding.fourPoint y.1.1) y.1.segments _).mpr (hy.2.1 j)

private theorem label_ne_next (geom : NestedGeometry y) (hleaf : ∀ j, IsLeaf (y.1.point j))
    {i : ℕ} (hi : 1 ≤ i) (j : ℕ) : y.1.point j ≠ y.root (i + 1) := by
  intro he
  have hh := cut_step y geom hi
  have hb := geom.root_mem (i + 1) (by omega)
  rw [← he] at hb
  rcases hleaf j _ _ hb with ho | hY
  · have hzero : dist o (y.root (i + 1)) = 0 := by rw [← he, ho, dist_self]
    linarith [dist_nonneg (x := o) (y := y.root i)]
  · have hdist : dist o (y.root (i + 1)) = dist o Y := by rw [← he, hY]
    exact hh.2.2.ne hdist

private theorem next_mem_iff (geom : NestedGeometry y) (hleaf : ∀ j, IsLeaf (y.1.point j))
    {i : ℕ} (hi : 1 ≤ i) (j : ℕ) :
    y.1.point j ∈ y.subtree (i + 1) ↔ a (i + 1) < H (y.1.point j) := by
  rw [cut_eq y geom (show 1 ≤ i + 1 by omega), mem_insert_iff,
    or_iff_right (label_ne_next y geom hleaf hi j)]
  rfl

private theorem matrix_height (geom : NestedGeometry y) {i : ℕ} (hi : 1 ≤ i) :
    Splitting.branchHeight (D i) = (a (i + 1) - a i) / s i := by
  let q := y.1.point (y.index i)
  have hh := cut_step y geom hi
  have hq := dist_spine four (geom.root_mem i hi) q
  rw [← hh.2.1, min_eq_left hh.1.le] at hq
  have hY := mem_segment_iff.mp (geom.root_mem i hi)
  have hprod := Metric.gromovProduct_eq o Y q
  rw [← hh.2.1, dist_comm Y q] at hprod
  have he : dist (y.root i) Y + dist (y.root i) q - dist Y q =
      2 * (a (i + 1) - a i) := by
    rw [dist_comm Y q]
    linarith
  unfold Splitting.branchHeight
  simp only [PointedTreeSample.subtreeMatrix, PointedTreeSample.subtreePoint, hit_first]
  change ((dist (y.root i) Y / s i + dist (y.root i) q / s i - dist Y q / s i) / 2) = _
  rw [← add_div, ← sub_div, he, mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem matrix_radius (geom : NestedGeometry y) {i : ℕ} (hi : 1 ≤ i)
    (hinf : (Set.ofPred (accepts y i)).Infinite) (n : ℕ) :
    Splitting.branchRadius (D i) n = dist (y.root (i + 1)) (y.subtreePoint i n) / s i := by
  let p := y.root i
  let b := y.root (i + 1)
  let x := y.subtreePoint i n
  have hsi : 0 < s i := Real.sqrt_pos.2 (geom.mass_pos i hi)
  have hpa : a i ≤ H x := by
    have hm := subtree_points_mem y geom hi hinf n
    change x ∈ y.subtree i at hm
    rw [cut_eq y geom hi, mem_insert_iff] at hm
    rcases hm with he | hh
    · rw [he, spine_height (geom.root_mem i hi)]
    · exact le_of_lt (show a i < H x from hh)
  have hp := dist_spine four (geom.root_mem i hi) x
  rw [min_eq_left hpa] at hp
  have hb := dist_spine four (geom.root_mem (i + 1) (by omega)) x
  have hY := mem_segment_iff.mp (geom.root_mem i hi)
  have hprod := Metric.gromovProduct_eq o Y x
  have hfirst : dist p x - (a (i + 1) - a i) = dist o x - a (i + 1) := by
    change dist (y.root i) x - _ = _
    linarith
  have hsecond : dist Y x - (dist p Y - (a (i + 1) - a i)) =
      a (i + 1) + dist o x - 2 * H x := by
    change dist Y x - (dist (y.root i) Y - _) = _
    linarith
  unfold Splitting.branchRadius
  rw [matrix_height y geom hi]
  change max (dist p x / s i - _ / s i) (dist Y x / s i - (dist p Y / s i - _ / s i)) =
    dist b x / s i
  rw [← sub_div, ← sub_div, ← sub_div, hfirst, hsecond, max_div_div_right hsi.le]
  congr 1
  rcases le_total (a (i + 1)) (H x) with h | h
  · rw [max_eq_left (by linarith), show b = y.root (i + 1) from rfl]
    rw [min_eq_left h] at hb
    linarith
  · rw [max_eq_right (by linarith), show b = y.root (i + 1) from rfl]
    rw [min_eq_right h] at hb
    exact hb.symm

private theorem matrix_branch_iff (geom : NestedGeometry y) {i : ℕ} (hi : 1 ≤ i)
    (hinf : (Set.ofPred (accepts y i)).Infinite) (n : ℕ) :
    Splitting.InBranch (D i) 1 n ↔ a (i + 1) < H (y.subtreePoint i n) := by
  unfold Splitting.InBranch
  rw [matrix_radius y geom hi hinf n, matrix_radius y geom hi hinf 1,
    PointedTreeSample.subtreeMatrix, ← add_div, div_lt_div_iff_of_pos_right (Real.sqrt_pos.2 (geom.mass_pos i hi))]
  change dist (y.subtreePoint i n) Y <
    dist (y.root (i + 1)) (y.subtreePoint i n) + dist (y.root (i + 1)) Y ↔ _
  have hh := product_spine four (geom.root_mem (i + 1) (by omega)) (y.subtreePoint i n)
  rw [Metric.gromovProduct_eq (y.root (i + 1)) Y _, dist_comm Y] at hh
  have hmax : (0 < max (H (y.subtreePoint i n) - a (i + 1)) 0) ↔
      a (i + 1) < H (y.subtreePoint i n) := by
    simp [lt_max_iff, sub_pos]
  rw [← hmax, ← hh]
  constructor <;> intro h <;> linarith

private theorem first_not_next (geom : NestedGeometry y) (hleaf : ∀ j, IsLeaf (y.1.point j))
    {i : ℕ} (hi : 1 ≤ i) (hinf : (Set.ofPred (accepts y i)).Infinite) :
    ¬ accepts y (i + 1) (Nat.nth (accepts y i) 0) := by
  change y.1.point (Nat.nth (accepts y i) 0 + 1) ∉ y.subtree (i + 1)
  rw [← hit_eq_accepts y i hinf, hit_first, next_mem_iff y geom hleaf hi,
    ← (cut_step y geom hi).2.1]
  exact lt_irrefl _

private theorem branch_tail_iff (geom : NestedGeometry y) (hleaf : ∀ j, IsLeaf (y.1.point j))
    {i : ℕ} (hi : 1 ≤ i) (hinf : (Set.ofPred (accepts y i)).Infinite) (j : ℕ) :
    Splitting.InBranch (D i) 1 (j + 3) ↔
      accepts y (i + 1) (Nat.nth (accepts y i) (j + 1)) := by
  rw [matrix_branch_iff y geom hi hinf, PointedTreeSample.subtreePoint,
    hit_eq_accepts y i hinf, ← next_mem_iff y geom hleaf hi]
  rfl

private theorem branch_weight (geom : NestedGeometry y) (hleaf : ∀ j, IsLeaf (y.1.point j))
    (hl : HasRestrictedLimits y) {i : ℕ} (hi : 1 ≤ i)
    (hinf : (Set.ofPred (accepts y i)).Infinite) :
    Splitting.branchWeight (D i) 1 = y.subtreeMass (i + 1) / y.subtreeMass i := by
  let p := accepts y i
  let q := accepts y (i + 1)
  let r := fun j => q (Nat.nth p j)
  let f := fun j => if q j then (1 : ℝ) else 0
  have hsub : ∀ j, q j → p j := fun j hj => subtree_nested y geom hi hj
  have hf : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, if p j then f j else 0) / n) atTop
      (𝓝 (y.subtreeMass (i + 1))) := by
    refine (count_tendsto y (show 1 ≤ i + 1 by omega) hl).congr'
      (Eventually.of_forall fun n => ?_)
    rw [← sum_boole_hits q]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : q j
    · simp [f, hj, hsub j hj]
    · simp [f, hj]
  have hlim : Tendsto (fun n : ℕ => (Nat.count r n : ℝ) / n) atTop
      (𝓝 (y.subtreeMass (i + 1) / y.subtreeMass i)) := by
    simpa only [f, ← sum_boole_hits r] using
      tendsto_hit_average hinf f (geom.mass_pos i hi).ne' (count_tendsto y hi hl) hf
  have hrat : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa only [inv_div, inv_one] using h
  have htail := ((tendsto_add_atTop_iff_nat 1).2 hlim).mul hrat
  rw [mul_one] at htail
  unfold Splitting.branchWeight
  apply Filter.Tendsto.limsup_eq
  refine htail.congr' (Eventually.of_forall fun n => ?_)
  have hpred : (fun j => Splitting.InBranch (D i) 1 (j + 3)) = fun j => r (j + 1) :=
    funext fun j => propext (branch_tail_iff y geom hleaf hi hinf j)
  have hcount := congrArg (fun p : ℕ → Prop => Nat.count p n) hpred
  have hzero : ¬ r 0 := first_not_next y geom hleaf hi hinf
  have hshift : Nat.count r (n + 1) = Nat.count (fun j => r (j + 1)) n := by
    rw [Nat.count_add' r n 1, Nat.count_one, ite_eq_right hzero, add_zero]
  change (_ : ℝ) = (Nat.count (fun j => Splitting.InBranch (D i) 1 (j + 3)) n : ℝ) / n
  rw [hcount, ← hshift, Nat.cast_add, Nat.cast_one, div_mul_div_cancel₀ (by positivity)]

private theorem branch_label (geom : NestedGeometry y) (hleaf : ∀ j, IsLeaf (y.1.point j))
    {i : ℕ} (hi : 1 ≤ i) (hp : (Set.ofPred (accepts y i)).Infinite)
    (hq : (Set.ofPred (accepts y (i + 1))).Infinite) (j : ℕ) :
    y.subtreePoint i (Splitting.branchLabel (D i) 1 (j + 1)) =
      y.subtreePoint (i + 1) (j + 1) := by
  cases j with
  | zero => rfl
  | succ j =>
    let p := accepts y i
    let q := accepts y (i + 1)
    let f := fun n => Nat.nth p (n + 1)
    let r := fun n => Splitting.InBranch (D i) 1 (n + 3)
    let b := fun n => 3 ≤ n ∧ Splitting.InBranch (D i) 1 n
    have hcover : Set.ofPred q ⊆ range f := by
      intro k hk
      have hp' : p k := subtree_nested y geom hi hk
      have hkn := Nat.nth_count hp'
      have hn : Nat.count p k ≠ 0 := by
        intro he
        rw [he] at hkn
        exact first_not_next y geom hleaf hi hp (hkn.symm ▸ hk)
      exact ⟨Nat.count p k - 1, by
        change Nat.nth p (Nat.count p k - 1 + 1) = k
        rwa [Nat.sub_add_cancel (by omega)]⟩
    have hr : r = fun n => q (f n) := funext fun n =>
      propext (branch_tail_iff y geom hleaf hi hp n)
    have hri : (Set.ofPred r).Infinite := by
      rw [hr]
      exact hq.preimage hcover
    have hbi : (Set.ofPred b).Infinite := by
      have hm : (fun n : ℕ => n + 3) '' Set.ofPred r ⊆ Set.ofPred b := by
        rintro _ ⟨n, hn, rfl⟩
        exact ⟨show 3 ≤ n + 3 by omega, hn⟩
      have hinj : Function.Injective (fun n : ℕ => n + 3) := fun _ _ h => Nat.add_right_cancel h
      exact (hri.image hinj.injOn).mono hm
    have hbpre : (fun n => b (n + 3)) = r := by
      funext n
      simp [b, r, show 3 ≤ n + 3 by omega]
    have hb : Splitting.branchIndex (D i) 1 j = Nat.nth r j + 3 := by
      have h := Nat.nth_comp_of_strictMono (p := b) (n := j) (f := fun n => n + 3)
        (fun _ _ h => Nat.add_lt_add_right h 3)
        (fun k hk => ⟨k - 3, Nat.sub_add_cancel hk.1⟩) (fun hf => (hbi hf).elim)
      rw [hbpre] at h
      exact h.symm
    have hq' := Nat.nth_comp_of_strictMono (p := q) (n := j) (f := f)
      ((Nat.nth_strictMono hp).comp (fun _ _ h => Nat.add_lt_add_right h 1))
      hcover (fun hf => (hq hf).elim)
    rw [← hr] at hq'
    rw [Splitting.branchLabel, ite_eq_right (show ¬ j + 1 + 1 ≤ 1 by omega),
      show j + 1 + 1 - 2 = j by omega, hb]
    change y.1.point (y.hit i (Nat.nth r j + 1)) = y.1.point (y.hit (i + 1) j)
    rw [hit_eq_accepts y i hp, hit_eq_accepts y (i + 1) hq]
    exact congrArg (fun n => y.1.point (n + 1)) hq'

private theorem matrix_one
    (hinf : (Set.ofPred (accepts y 1)).Infinite) :
    y.subtreeMass 1 = 1 ∧ D 1 = Splitting.distMatrix y.reindex := by
  have hm : y.subtreeMass 1 = 1 := by
    simp [PointedTreeSample.subtreeMass, PointedTreeSample.subtree, PointedTreeSample.nested,
      Measure.real]
  refine ⟨hm, ?_⟩
  have hu : accepts y 1 = fun _ => True := by
    funext j
    apply propext
    exact iff_true_intro (show y.1.point (j + 1) ∈ (univ : Set _) from mem_univ _)
  have hpt (j : ℕ) : y.subtreePoint 1 j = y.reindex.point j := by
    rcases j with _ | _ | j
    · rfl
    · rfl
    · rw [PointedTreeSample.subtreePoint, hit_eq_accepts y 1 hinf, hu, Nat.nth_true]
      rfl
  funext j k
  rw [PointedTreeSample.subtreeMatrix, hm, Real.sqrt_one, div_one, hpt, hpt]
  exact Coding.dist_projection _ _ _

private theorem matrix_step (geom : NestedGeometry y) (hleaf : ∀ j, IsLeaf (y.1.point j))
    {i : ℕ} (hi : 1 ≤ i) (hp : (Set.ofPred (accepts y i)).Infinite)
    (hq : (Set.ofPred (accepts y (i + 1))).Infinite)
    (hw : Splitting.branchWeight (D i) 1 = y.subtreeMass (i + 1) / y.subtreeMass i) :
    Splitting.branchMatrix (D i) 1 = D (i + 1) := by
  have hn : s i ≠ 0 := (Real.sqrt_pos.2 (geom.mass_pos i hi)).ne'
  have hdiv (x : ℝ) : x / s i / Real.sqrt (Splitting.branchWeight (D i) 1) =
      x / s (i + 1) := by
    rw [hw, Real.sqrt_div (geom.mass_pos (i + 1) (by omega)).le]
    change x / s i / (s (i + 1) / s i) = _
    rw [div_div_div_cancel_right₀ hn]
  funext j k
  rcases j with _ | j <;> rcases k with _ | k
  · simp [Splitting.branchMatrix, PointedTreeSample.subtreeMatrix]
  · simp only [Splitting.branchMatrix, eq_self, ite_true, Nat.succ_ne_zero, ite_false]
    rw [matrix_radius y geom hi hp, branch_label y geom hleaf hi hp hq, hdiv]
    rfl
  · simp only [Splitting.branchMatrix, Nat.succ_ne_zero, ite_false, eq_self, ite_true]
    rw [matrix_radius y geom hi hp, branch_label y geom hleaf hi hp hq, hdiv, dist_comm]
    rfl
  · simp only [Splitting.branchMatrix, Nat.succ_ne_zero, ite_false,
      PointedTreeSample.subtreeMatrix]
    rw [branch_label y geom hleaf hi hp hq, branch_label y geom hleaf hi hp hq, hdiv]

/-- The nested subtrees are obtained by iterating the extraction of one branch from the matrix of
the distances. -/
theorem ae_subtree_recursion : ∀ᵐ y ∂pointedSampleLaw,
    y.subtreeMass 1 = 1 ∧ y.subtreeMatrix 1 = Splitting.distMatrix y.reindex ∧ ∀ i ≥ 1,
      Splitting.branchWeight (y.subtreeMatrix i) 1 = y.subtreeMass (i + 1) / y.subtreeMass i ∧
      Splitting.branchMatrix (y.subtreeMatrix i) 1 = y.subtreeMatrix (i + 1) := by
  filter_upwards [ae_nestedGeometry, ae_tailDense, ae_restrictedLimits, ae_leafLabels]
    with y geom hd hl hleaf
  have h := matrix_one y (accepts_infinite y geom hd le_rfl)
  refine ⟨h.1, h.2, fun i hi => ?_⟩
  have hp := accepts_infinite y geom hd hi
  have hq := accepts_infinite y geom hd (show 1 ≤ i + 1 by omega)
  have hw := branch_weight y geom hleaf hl hi hp
  exact ⟨hw, matrix_step y geom hleaf hi hp hq hw⟩

end Nested

end PreferentialAttachmentSeed
