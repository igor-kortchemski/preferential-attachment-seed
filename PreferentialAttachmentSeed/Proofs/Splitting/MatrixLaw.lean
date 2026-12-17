/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Remy.Limit
public import PreferentialAttachmentSeed.Proofs.Remy.MatrixLaw
public import PreferentialAttachmentSeed.Proofs.Splitting.Branch
public import PreferentialAttachmentSeed.Proofs.Splitting.Tripod
public import PreferentialAttachmentSeed.Proofs.Splitting.Urn

/-!
# The splitting law of the Brownian distance matrix
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

attribute [local instance] BGW.RandomGrowth.remyStateMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSingletonClass

namespace PreferentialAttachmentSeed.Splitting

open BGW.StableTrees Remy

private abbrev Matrix := ℕ → ℕ → ℝ
private abbrev Trajectory := (n : ℕ) → Marchal.State (n + 1)
private abbrev UrnSample := (Fin 3 → ℝ) × (ℕ → unitInterval)

private noncomputable abbrev urnLaw : Measure UrnSample :=
  (gammaLaw (Fin 3)).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))

private local instance matrixLawUrnProbability : IsProbabilityMeasure urnLaw := by
  let gammaProbability := isProbabilityMeasure_gammaLaw (Fin 3)
  unfold urnLaw
  infer_instance

private local instance matrixLawBrownianProbability : IsProbabilityMeasure brownianSampleLaw := by
  unfold brownianSampleLaw
  infer_instance

private theorem measurable_apply_countable {Ω I E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace I] [MeasurableSpace E] [Countable I] [MeasurableSingletonClass I]
    {f : Ω → I → E} {i : Ω → I} (hf : ∀ j, Measurable fun x => f x j)
    (hi : Measurable i) : Measurable fun x => f x (i x) :=
  (measurable_from_prod_countable_left (f := fun p : Ω × I => f p.1 p.2) hf).comp
    (measurable_id.prodMk hi)

private theorem measurable_colourCount_fixed (k : ℕ) (c : Fin 3) :
    Measurable fun d : ℕ → Fin 3 => colourCount d k c := by
  unfold colourCount
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [Nat.count_succ]
    exact ih.add (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply k)
      measurable_const) measurable_const measurable_const)

private theorem measurable_branchOf_fixed (a : ℕ) :
    Measurable fun d : ℕ → Fin 3 => branchOf d a := by
  by_cases ha : a < 3
  · simpa only [branchOf, dite_eq_left ha] using
      (measurable_const (a := (⟨a, ha⟩ : Fin 3)) :
        Measurable fun _ : ℕ → Fin 3 => (⟨a, ha⟩ : Fin 3))
  · simpa only [branchOf, dite_eq_right ha] using
      (measurable_pi_apply (X := fun _ : ℕ => Fin 3) (a - 3))

private theorem measurable_rankOf_fixed (a : ℕ) :
    Measurable fun d : ℕ → Fin 3 => rankOf d a := by
  by_cases ha : a < 3
  · simp [rankOf, ha]
  · simp only [rankOf, ite_eq_right ha]
    exact measurable_const.add (measurable_apply_countable
      (fun c => measurable_colourCount_fixed (a - 3) c) (measurable_pi_apply (a - 3)))

private theorem measurable_matrixEntry (i j : ℕ) : Measurable fun M : Matrix => M i j :=
  (measurable_pi_apply (X := fun _ : ℕ => ℝ) j).comp
    (measurable_pi_apply (X := fun _ : ℕ => ℕ → ℝ) i)

private theorem measurable_joinMatrix :
    Measurable fun p : (ℕ → Fin 3) × (Fin 3 → Matrix) => joinMatrix p.1 p.2 := by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro b
  have hc (i : ℕ) := (measurable_branchOf_fixed i).comp
    (measurable_fst : Measurable (Prod.fst : (ℕ → Fin 3) × (Fin 3 → Matrix) → ℕ → Fin 3))
  have hr (i : ℕ) := (measurable_rankOf_fixed i).comp
    (measurable_fst : Measurable (Prod.fst : (ℕ → Fin 3) × (Fin 3 → Matrix) → ℕ → Fin 3))
  have hentry (i : ℕ) {j : ((ℕ → Fin 3) × (Fin 3 → Matrix)) → ℕ} (hj : Measurable j) :
      Measurable fun p : (ℕ → Fin 3) × (Fin 3 → Matrix) =>
        p.2 (branchOf p.1 i) (rankOf p.1 i) (j p) :=
    measurable_apply_countable
      (f := fun p (q : Fin 3 × ℕ × ℕ) => p.2 q.1 q.2.1 q.2.2)
      (fun q => ((measurable_matrixEntry q.2.1 q.2.2).comp
        (measurable_pi_apply (X := fun _ : Fin 3 => Matrix) q.1)).comp measurable_snd)
      ((hc i).prodMk ((hr i).prodMk hj))
  exact Measurable.ite (measurableSet_eq_fun (hc a) (hc b)) (hentry a (hr b))
    ((hentry a (measurable_const (a := 0))).add (hentry b (measurable_const (a := 0))))

private theorem joinMatrix_map {A B : Type*} [Add A] [Add B] (f : A → B)
    (hf : ∀ x y, f (x + y) = f x + f y) (d : ℕ → Fin 3) (M : Fin 3 → ℕ → ℕ → A)
    (a b : ℕ) : f (joinMatrix d M a b) = joinMatrix d (fun c i j => f (M c i j)) a b := by
  by_cases hab : branchOf d a = branchOf d b <;> simp [joinMatrix, hab, hf]

private theorem tendsto_shifted_frequency {N : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun k : ℕ => (N k : ℝ) / k) atTop (𝓝 w)) :
    Tendsto (fun k : ℕ => ((N k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 w) := by
  have hnum := h.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hden := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).add
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  have hq := hnum.div hden (by norm_num)
  simp only [add_zero, div_one] at hq
  apply hq.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk'' : (k : ℝ) + 2 ≠ 0 := by positivity
  dsimp
  field_simp [hk', hk'']

private theorem limit_joinMatrix (d : ℕ → Fin 3) (W : Fin 3 → ℝ)
    (v : Fin 3 → Trajectory) (g : Trajectory) (D : Trajectory → Matrix)
    (hfreq : ∀ c, Tendsto (fun k : ℕ => (colourCount d k c : ℝ) / k) atTop (𝓝 (W c)) ∧
      Tendsto (fun k => colourCount d k c) atTop atTop)
    (hg : ∀ i j, Tendsto (fun n => scaledDist g n i j) atTop (𝓝 (D g i j)))
    (hv : ∀ c i j, Tendsto (fun n => scaledDist (v c) n i j) atTop (𝓝 (D (v c) i j)))
    (hjoin : ∀ k a b, a ≤ k + 2 → b ≤ k + 2 → stateDist (g (k + 1)) a b =
      joinMatrix d (fun c => stateDist (v c (colourCount d k c))) a b) :
    D g = joinMatrix d (fun c i j => Real.sqrt (W c) * D (v c) i j) := by
  let M (k : ℕ) (c : Fin 3) (i j : ℕ) :=
    Real.sqrt (((colourCount d k c : ℝ) + 1) / ((k : ℝ) + 2)) *
      scaledDist (v c) (colourCount d k c) i j
  have hM (c : Fin 3) (i j : ℕ) : Tendsto (fun k => M k c i j) atTop
      (𝓝 (Real.sqrt (W c) * D (v c) i j)) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_shifted_frequency (hfreq c).1)).mul ((hv c i j).comp (hfreq c).2)
  funext a b
  have hlim : Tendsto (fun k => joinMatrix d (M k) a b) atTop
      (𝓝 (joinMatrix d (fun c i j => Real.sqrt (W c) * D (v c) i j) a b)) := by
    by_cases hab : branchOf d a = branchOf d b
    · simpa only [joinMatrix, ite_eq_left hab] using hM (branchOf d a) (rankOf d a) (rankOf d b)
    · simpa only [joinMatrix, ite_eq_right hab] using
        (hM (branchOf d a) (rankOf d a) 0).add (hM (branchOf d b) (rankOf d b) 0)
  apply tendsto_nhds_unique ((hg a b).comp (tendsto_add_atTop_nat 1))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (max a b)] with k hk
  change _ = scaledDist g (k + 1) a b
  have ha : a ≤ k + 2 := le_trans ((le_max_left a b).trans hk) (by omega)
  have hb : b ≤ k + 2 := le_trans ((le_max_right a b).trans hk) (by omega)
  have hentry (c : Fin 3) (i j : ℕ) : M k c i j =
      (stateDist (v c (colourCount d k c)) i j : ℝ) / Real.sqrt ((k : ℝ) + 2) := by
    unfold M scaledDist
    rw [Real.sqrt_div (by positivity)]
    have hs : Real.sqrt ((colourCount d k c : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  simp only [scaledDist, hjoin k a b ha hb, Nat.cast_add, Nat.cast_one, add_assoc,
    show (1 : ℝ) + 1 = 2 by norm_num]
  rw [joinMatrix_map (fun n : ℕ => (n : ℝ)) Nat.cast_add,
    joinMatrix_map (fun x : ℝ => x / Real.sqrt ((k : ℝ) + 2)) (fun _ _ => add_div ..)]
  simp only [← hentry]

private noncomputable def unscale (M : Matrix) : Matrix := fun i j => M i j / (2 * Real.sqrt 2)

private theorem measurable_unscale : Measurable unscale :=
  Measurable.of_eval fun i => Measurable.of_eval fun j => by
    change Measurable fun M : Matrix => M i j / (2 * Real.sqrt 2)
    exact (measurable_matrixEntry i j).div measurable_const

private theorem map_unscaled_limit (D : Trajectory → Matrix) (hD : Measurable D)
    (hlim : IsLimitMatrix D) :
    remyProcessLaw.map (unscale ∘ D) = brownianSampleLaw.map distMatrix := by
  rw [← Measure.map_map measurable_unscale hD, map_limitMatrix D hD hlim,
    Measure.map_map measurable_unscale measurable_sampleMatrix]
  congr 1
  funext z i j
  have hs : (2 : ℝ) * Real.sqrt 2 ≠ 0 := by positivity
  exact mul_div_cancel_left₀ (distMatrix z i j) hs

private noncomputable def weight (u : UrnSample) : Fin 3 → ℝ := gammaWeight u.1

private theorem measurable_weight : Measurable weight :=
  Measurable.of_eval fun c => (measurable_gammaWeight c).comp measurable_fst

private theorem map_weight : urnLaw.map weight = (gammaLaw (Fin 3)).map gammaWeight := by
  have hm : Measurable (gammaWeight (C := Fin 3)) :=
    Measurable.of_eval measurable_gammaWeight
  exact (Measure.map_map hm measurable_fst).symm.trans
    (congrArg (Measure.map gammaWeight)
      (measurePreserving_fst (μ := gammaLaw (Fin 3))
        (ν := Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))).map_eq)

private noncomputable def joined (d : UrnSample → ℕ → Fin 3) (x : UrnSample × (Fin 3 → Matrix)) :
    Matrix := joinMatrix (d x.1) (fun c i j => Real.sqrt (weight x.1 c) * x.2 c i j)

private theorem measurable_joined {d : UrnSample → ℕ → Fin 3} (hd : Measurable d) :
    Measurable (joined d) := by
  change Measurable ((fun p : (ℕ → Fin 3) × (Fin 3 → Matrix) => joinMatrix p.1 p.2) ∘
    fun x : UrnSample × (Fin 3 → Matrix) =>
      (d x.1, fun c i j => Real.sqrt (weight x.1 c) * x.2 c i j))
  refine measurable_joinMatrix.comp ?_
  refine (hd.comp measurable_fst).prodMk (Measurable.of_eval fun c =>
    Measurable.of_eval fun i => Measurable.of_eval fun j => ?_)
  exact ((Real.continuous_sqrt.measurable.comp
    ((measurable_pi_apply c).comp measurable_weight)).comp measurable_fst).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        ((measurable_pi_apply c).comp measurable_snd)))

private noncomputable def recovered (M : Matrix) : (Fin 3 → ℝ) × (Fin 3 → Matrix) :=
  (fun c => branchWeight M c, fun c => branchMatrix M c)

private theorem measurable_recovered : Measurable recovered :=
  (Measurable.of_eval fun c : Fin 3 => measurable_branchWeight c).prodMk
    (Measurable.of_eval fun c : Fin 3 => measurable_branchMatrix c)

/-- The splitting of the matrix of the distances: the three proportions are normalized Gamma
variables, and the three rescaled matrices are independent of them, independent of each other, and
have the law of the original matrix. -/
theorem map_branch : (brownianSampleLaw.map distMatrix).map
    (fun D => (fun c : Fin 3 => branchWeight D c, fun c : Fin 3 => branchMatrix D c)) =
      ((gammaLaw (Fin 3)).map gammaWeight).prod
        (Measure.pi fun _ : Fin 3 => brownianSampleLaw.map distMatrix) := by
  obtain ⟨d, hd, _, htransition, hfreq⟩ := exists_urnColour (Fin 3)
  let Q := urnLaw.map d
  let qProbability : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).2 inferInstance
  have hQ (k : ℕ) (e : ℕ → Fin 3) (c : Fin 3) :
      Q {δ | (∀ j < k, δ j = e j) ∧ δ k = c} =
        Q {δ | ∀ j < k, δ j = e j} *
          (((2 * colourCount e k c + 1 : ℕ) : ℝ≥0∞) / ((2 * k + 3 : ℕ) : ℝ≥0∞)) := by
    have hprefix : MeasurableSet {δ : ℕ → Fin 3 | ∀ j < k, δ j = e j} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun _ : j < k =>
          measurableSet_eq_fun (measurable_pi_apply j) measurable_const
    have hnext : MeasurableSet {δ : ℕ → Fin 3 | (∀ j < k, δ j = e j) ∧ δ k = c} :=
      hprefix.inter (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)
    dsimp only [Q]
    rw [Measure.map_apply hd hnext, Measure.map_apply hd hprefix]
    exact htransition k e c
  obtain ⟨G, hG, hGlaw, hdist⟩ := exists_tripod_coupling Q hQ
  obtain ⟨D, hD, hlim⟩ := exists_limitMatrix
  let r := Measure.pi fun _ : Fin 3 => remyProcessLaw
  let μ := urnLaw.prod r
  let liftColour : UrnSample × (Fin 3 → Trajectory) → _ := Prod.map d id
  have hLift : Measurable liftColour := hd.prodMap measurable_id
  have hLiftLaw : μ.map liftColour = Q.prod r := by
    rw [← Measure.map_prod_map urnLaw r hd measurable_id, Measure.map_id]
  have hGlobal : ∀ᵐ w ∂(Q.prod r), ∀ i j,
      0 ≤ D (G w) i j ∧ Tendsto (fun n => scaledDist (G w) n i j) atTop (𝓝 (D (G w) i j)) := by
    apply ae_of_ae_map hG.aemeasurable (p := fun v : Trajectory => ∀ i j,
      0 ≤ D v i j ∧ Tendsto (fun n => scaledDist v n i j) atTop (𝓝 (D v i j)))
    rw [hGlaw]
    exact hlim
  have hLocal : ∀ᵐ v ∂r, ∀ c i j, 0 ≤ D (v c) i j ∧
      Tendsto (fun n => scaledDist (v c) n i j) atTop (𝓝 (D (v c) i j)) := by
    apply ae_all_iff.mpr
    intro c
    exact (measurePreserving_eval (fun _ : Fin 3 => remyProcessLaw) c).quasiMeasurePreserving.ae hlim
  have hjoined : ∀ᵐ w ∂μ, unscale (D (G (liftColour w))) =
      joined d (w.1, fun c => unscale (D (w.2 c))) := by
    filter_upwards [ae_of_ae_map hLift.aemeasurable (hLiftLaw.symm ▸ hGlobal),
      ae_of_ae_map hLift.aemeasurable (hLiftLaw.symm ▸ hdist),
      Measure.quasiMeasurePreserving_fst.ae hfreq, Measure.quasiMeasurePreserving_snd.ae hLocal]
        with w hw hg hf hv
    have he := limit_joinMatrix (d w.1) (weight w.1) w.2 (G (liftColour w)) D hf
      (fun i j => (hw i j).2) (fun c i j => (hv c i j).2) hg
    rw [he]
    funext a b
    simp only [unscale, joined]
    rw [joinMatrix_map (fun x : ℝ => x / (2 * Real.sqrt 2)) (fun _ _ => add_div ..)]
    simp only [mul_div_assoc]
  let X : (Fin 3 → Trajectory) → Fin 3 → Matrix := fun v c => unscale (D (v c))
  let Y : (Fin 3 → TreeSample) → Fin 3 → Matrix := fun z c => distMatrix (z c)
  let s := Measure.pi fun _ : Fin 3 => brownianSampleLaw
  have hX : Measurable X :=
    Measurable.of_eval fun c => (measurable_unscale.comp hD).comp (measurable_pi_apply c)
  have hY : Measurable Y :=
    Measurable.of_eval fun c => measurable_distMatrix.comp (measurable_pi_apply c)
  have hXlaw : r.map X = Measure.pi fun _ : Fin 3 => brownianSampleLaw.map distMatrix := by
    change (Measure.pi fun _ : Fin 3 => remyProcessLaw).map
      (fun v c => (unscale ∘ D) (v c)) = _
    rw [Measure.pi_map_pi (fun _ => (measurable_unscale.comp hD).aemeasurable)]
    simp_rw [map_unscaled_limit D hD hlim]
  have hYlaw : s.map Y = Measure.pi fun _ : Fin 3 => brownianSampleLaw.map distMatrix :=
    Measure.pi_map_pi (fun _ => measurable_distMatrix.aemeasurable)
  have htransport : μ.map (Prod.map id X) = (urnLaw.prod s).map (Prod.map id Y) := by
    rw [← Measure.map_prod_map urnLaw r measurable_id hX,
      ← Measure.map_prod_map urnLaw s measurable_id hY, hXlaw, hYlaw]
  have hmatrix : brownianSampleLaw.map distMatrix =
      ((urnLaw.prod s).map (Prod.map id Y)).map (joined d) := by
    calc
      _ = remyProcessLaw.map (unscale ∘ D) := (map_unscaled_limit D hD hlim).symm
      _ = ((μ.map liftColour).map G).map (unscale ∘ D) := by rw [hLiftLaw, hGlaw]
      _ = μ.map (fun w => unscale (D (G (liftColour w)))) := by
        rw [Measure.map_map hG hLift,
          Measure.map_map (measurable_unscale.comp hD) (hG.comp hLift)]
        rfl
      _ = μ.map (fun w => joined d (w.1, fun c => unscale (D (w.2 c)))) :=
        Measure.map_congr hjoined
      _ = (μ.map (Prod.map id X)).map (joined d) :=
        (Measure.map_map (measurable_joined hd) (measurable_id.prodMap hX)).symm
      _ = _ := by rw [htransport]
  have hleaf : ∀ᵐ z ∂s, ∀ c, ∀ i ≥ 1, ∀ j ≥ 1,
      distMatrix (z c) i j < distMatrix (z c) i 0 + distMatrix (z c) j 0 := by
    apply ae_all_iff.mpr
    intro c
    exact (measurePreserving_eval (fun _ : Fin 3 => brownianSampleLaw) c).quasiMeasurePreserving.ae
      ae_distMatrix_lt
  have hpos : ∀ᵐ u ∂urnLaw, ∀ c, 0 < weight u c := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_gammaWeight (Fin 3))] with u hu
    exact hu.2.1
  have hrecover : ∀ᵐ w ∂(urnLaw.prod s),
      recovered (joined d (w.1, Y w.2)) = (weight w.1, Y w.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfreq,
      Measure.quasiMeasurePreserving_fst.ae hpos, Measure.quasiMeasurePreserving_snd.ae hleaf]
      with w hf hp hz
    have he c := branch_joinMatrix (d w.1) (weight w.1) hp w.2 hz
      (fun c => (hf c).1) (fun c => (hf c).2) c
    exact Prod.ext (funext fun c => (he c).1) (funext fun c => (he c).2)
  calc
    (brownianSampleLaw.map distMatrix).map recovered =
        (urnLaw.prod s).map (fun w => recovered (joined d (w.1, Y w.2))) := by
      conv_lhs => rw [hmatrix, Measure.map_map (measurable_joined hd) (measurable_id.prodMap hY),
        Measure.map_map measurable_recovered
          ((measurable_joined hd).comp (measurable_id.prodMap hY))]
      rfl
    _ = (urnLaw.prod s).map (Prod.map weight Y) := Measure.map_congr hrecover
    _ = _ := by rw [← Measure.map_prod_map urnLaw s measurable_weight hY, map_weight, hYlaw]

end PreferentialAttachmentSeed.Splitting
