/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Remy.Assembly
public import PreferentialAttachmentSeed.Proofs.Seed.Convergence
public import PreferentialAttachmentSeed.Proofs.Seed.CutGrowth
public import PreferentialAttachmentSeed.Proofs.Seed.Edges
public import PreferentialAttachmentSeed.Proofs.Seed.Measurability
public import PreferentialAttachmentSeed.Proofs.Seed.SeedGraph
public import PreferentialAttachmentSeed.Proofs.Splitting.SeedLaw
public import BGW.Looptrees.RemyGluQuotient

/-!
# Scaling limit of the looptree of a seeded preferential attachment tree

Assembly of the coupling with Rémy's chain and of the scaling limits of the pieces into the almost
sure convergence of the rescaled looptrees (Corollary 3).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.remyStateMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSingletonClass
  BGW.RandomGrowth.remyStateFinite

namespace PreferentialAttachmentSeed

open BGW.StableTrees Splitting

noncomputable local instance scalingLimitGHMeasurableSpace : MeasurableSpace GHSpace :=
  borel GHSpace

local instance scalingLimitGHBorelSpace : BorelSpace GHSpace := ⟨rfl⟩

local instance scalingCornerMeasurableSpace (S : PlaneTree) : MeasurableSpace (LpamCorner S) := ⊤

local instance scalingCornerMeasurableSingleton (S : PlaneTree) :
    MeasurableSingletonClass (LpamCorner S) := ⟨fun _ => trivial⟩

local instance scalingPlaneStandardBorel : StandardBorelSpace PlaneTree :=
  standardBorelSpace_of_discreteMeasurableSpace

private def scalingEnd (S : PlaneTree) (u : LpamCorner S × Bool) : List ℕ :=
  cond u.2 (rightEdge S u.1) (leftEdge S u.1)

private def scalingEndRel (S : PlaneTree) (u v : LpamCorner S × Bool) : Prop :=
  scalingEnd S u = scalingEnd S v

private theorem scalingEnd_iff {S : PlaneTree} {X : LpamCorner S → Type*}
    (x : ∀ c, ℕ → X c) (e : List ℕ) (a : Σ c, X c) :
    (a.2 = x a.1 0 ∧ leftEdge S a.1 = e ∨ a.2 = x a.1 1 ∧ rightEdge S a.1 = e) ↔
      ∃ u : LpamCorner S × Bool, scalingEnd S u = e ∧ a = ⟨u.1, x u.1 (cond u.2 1 0)⟩ := by
  constructor
  · rcases a with ⟨c, a⟩
    rintro (⟨ha, he⟩ | ⟨ha, he⟩)
    · exact ⟨(c, false), he, congrArg (Sigma.mk c) ha⟩
    · exact ⟨(c, true), he, congrArg (Sigma.mk c) ha⟩
  · rintro ⟨⟨c, b⟩, he, rfl⟩
    cases b
    · exact Or.inl ⟨rfl, he⟩
    · exact Or.inr ⟨rfl, he⟩

private theorem scalingEnds_iff {S : PlaneTree} {X : LpamCorner S → Type*}
    (x : ∀ c, ℕ → X c) (a b : Σ c, X c) :
    (∃ e, (∃ u : LpamCorner S × Bool, scalingEnd S u = e ∧
        a = ⟨u.1, x u.1 (cond u.2 1 0)⟩) ∧
      (∃ v : LpamCorner S × Bool, scalingEnd S v = e ∧
        b = ⟨v.1, x v.1 (cond v.2 1 0)⟩)) ↔
    ∃ u v, scalingEndRel S u v ∧ a = ⟨u.1, x u.1 (cond u.2 1 0)⟩ ∧
      b = ⟨v.1, x v.1 (cond v.2 1 0)⟩ := by
  constructor
  · rintro ⟨e, ⟨u, hu, ha⟩, ⟨v, hv, hb⟩⟩
    exact ⟨u, v, hu.trans hv.symm, ha, hb⟩
  · rintro ⟨u, v, huv, ha, hb⟩
    exact ⟨scalingEnd S v, ⟨u, huv, ha⟩, ⟨v, rfl, hb⟩⟩

private theorem scalingSampleRel {S : PlaneTree} (z : SeedSample S) :
    z.Rel = labelRel (fun c => (z c).2.point) (fun c => (z c).2.attachment)
      (fun _ => ⊤) (scalingEndRel S) := by
  funext a b
  apply propext
  unfold SeedSample.Rel labelRel
  apply or_congr
  · simp
  · simp_rw [SeedSample.IsEnd, scalingEnd_iff (fun c => (z c).2.point)]
    exact scalingEnds_iff (S := S) (fun c => (z c).2.point) a b

private theorem scalingLabel {n : ℕ} (T : Marchal.LTree n) (i : Fin (n + 1)) :
    remyLabels T i = T.labels i := dite_eq_left i.isLt

private theorem scalingDiscreteRel (S : PlaneTree) {n : LpamCorner S → ℕ}
    (T : ∀ c, Marchal.LTree (n c + 1)) :
    seedRel S T = labelRel (fun c => remyLabels (T c))
      (fun c => discreteAttachment (T c).G (remyLabels (T c)))
      (fun c => ((n c + 1 : ℕ) : ℕ∞)) (scalingEndRel S) := by
  funext a b
  apply propext
  unfold seedRel labelRel
  apply or_congr
  · constructor
    · rintro ⟨c, u, v, h, rfl, rfl⟩
      rcases h with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
      · exact ⟨c, i, hi, ENat.natCast_lt_natCast.mpr i.isLt, Or.inl
          ⟨congrArg (Sigma.mk c) (scalingLabel (T c) i.succ).symm,
            congrArg (Sigma.mk c)
              (discreteAttachment_remyProjection (T c) _ (scalingLabel (T c)) i).symm⟩⟩
      · exact ⟨c, i, hi, ENat.natCast_lt_natCast.mpr i.isLt, Or.inr
          ⟨congrArg (Sigma.mk c)
              (discreteAttachment_remyProjection (T c) _ (scalingLabel (T c)) i).symm,
            congrArg (Sigma.mk c) (scalingLabel (T c) i.succ).symm⟩⟩
    · rintro ⟨c, j, hj, hjN, h⟩
      let i : Fin (n c + 1) := ⟨j, ENat.natCast_lt_natCast.mp hjN⟩
      have hx : remyLabels (T c) (j + 1) = (T c).labels i.succ := scalingLabel (T c) i.succ
      have hp : discreteAttachment (T c).G (remyLabels (T c)) j = remyProjection (T c) i :=
        discreteAttachment_remyProjection (T c) _ (scalingLabel (T c)) i
      simp only [hx, hp] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨c, _, _, Or.inl ⟨i, hj, rfl, rfl⟩, rfl, rfl⟩
      · exact ⟨c, _, _, Or.inr ⟨i, hj, rfl, rfl⟩, rfl, rfl⟩
  · have h0 (c : LpamCorner S) : remyLabels (T c) 0 = (T c).labels 0 := by
      exact dite_eq_left (by omega)
    have h1 (c : LpamCorner S) : remyLabels (T c) 1 = (T c).labels 1 := by
      rw [remyLabels, dite_eq_left (by omega)]
      congr
    simp_rw [IsSeedEnd, ← h0, ← h1, scalingEnd_iff (fun c => remyLabels (T c))]
    exact scalingEnds_iff (S := S) (fun c => remyLabels (T c)) a b

private theorem scalingLabelRel_symm {C : Type*} {X : C → Type*} (x p : ∀ c, ℕ → X c)
    (N : C → ℕ∞) {ext : C × Bool → C × Bool → Prop} (he : ∀ ⦃u v⦄, ext u v → ext v u) :
    ∀ ⦃a b⦄, labelRel x p N ext a b → labelRel x p N ext b a := by
  intro a b h
  rcases h with ⟨c, i, hi, hN, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ | ⟨u, v, huv, ha, hb⟩
  · exact Or.inl ⟨c, i, hi, hN, Or.inr ⟨hb, ha⟩⟩
  · exact Or.inl ⟨c, i, hi, hN, Or.inl ⟨hb, ha⟩⟩
  · exact Or.inr ⟨v, u, he huv, hb, ha⟩

private theorem scalingConnected (S : PlaneTree) (hS : 2 ≤ S.size)
    {X : LpamCorner S → Type*} (x p : ∀ c, ℕ → X c) (N : LpamCorner S → ℕ∞)
    (c d : LpamCorner S) :
    Relation.EqvGen (fun i j => ∃ a b, labelRel x p N (scalingEndRel S) ⟨i, a⟩ ⟨j, b⟩) c d := by
  classical
  let R := fun i j => ∃ a b, labelRel x p N (scalingEndRel S) ⟨i, a⟩ ⟨j, b⟩
  let edgeCorner (e : List ℕ) : LpamCorner S :=
    if h : ∃ u, scalingEnd S u = e then h.choose.1 else c
  have join (u : LpamCorner S × Bool) : Relation.EqvGen R u.1 (edgeCorner (scalingEnd S u)) := by
    have hex : ∃ v, scalingEnd S v = scalingEnd S u := ⟨u, rfl⟩
    simp only [edgeCorner, dite_eq_left hex]
    exact .rel _ _ ⟨_, _, Or.inr ⟨u, hex.choose, hex.choose_spec.symm, rfl, rfl⟩⟩
  have walk {e e' : List ℕ} (h : Relation.EqvGen
      (fun e e' => ∃ c : LpamCorner S, e = leftEdge S c ∧ e' = rightEdge S c) e e') :
      Relation.EqvGen R (edgeCorner e) (edgeCorner e') := by
    induction h with
    | rel e e' h =>
      obtain ⟨i, rfl, rfl⟩ := h
      exact .trans _ _ _ (.symm _ _ (join (i, false))) (join (i, true))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  exact .trans _ _ _ (join (c, false)) <|
    .trans _ _ _ (walk (eqvGen_leftEdge S hS c d)) (.symm _ _ (join (d, false)))

private theorem scalingCornerNonempty (S : PlaneTree) (hS : 2 ≤ S.size) :
    Nonempty (LpamCorner S) :=
  Fintype.card_pos_iff.mp (by rw [card_lpamCorner]; omega)

private theorem scalingLimit_exists (S : PlaneTree) (hS : 2 ≤ S.size) (z : SeedSample S) :
    ∃ L : GHSpace, IsChainGluing (fun c => 2 * Real.sqrt 2 * Real.sqrt (z.weight c)) z.Rel L.Rep := by
  let sampleNonempty : Nonempty (Σ c : LpamCorner S, Coding.Space (z c).2.1) :=
    ⟨⟨(scalingCornerNonempty S hS).some, (z (scalingCornerNonempty S hS).some).2.point 0⟩⟩
  rw [scalingSampleRel]
  have hw (c : LpamCorner S) : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt (z.weight c) := by positivity
  have hr := scalingLabelRel_symm (fun c => (z c).2.point) (fun c => (z c).2.attachment)
    (fun _ => ⊤) (ext := scalingEndRel S) (fun _ _ h => Eq.symm h)
  exact exists_chainGluing hw hr (chainEDist_ne_top hw hr
    (scalingConnected S hS _ _ _))

private noncomputable def scalingFactor (n : ℕ) (hn : 0 < n) : Ioi (0 : ℝ) :=
  ⟨1 / Real.sqrt n, one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))⟩

private theorem scalingDiscreteGluing (S : PlaneTree) (hS : 2 ≤ S.size)
    (P : LpamCorner S → PlaneTree) {n : LpamCorner S → ℕ}
    (T : ∀ c, Marchal.LTree (n c + 1)) (hT : ∀ c, IsCut (P c) (T c)) (s : Ioi (0 : ℝ)) :
    letI _componentMetric : ∀ c, MetricSpace (Fin (T c).m) := fun c => (T c).tree.connected.metricSpace
    IsChainGluing (fun _ => (s : ℝ)) (seedRel S T) (ScaledMetric s (LoopPoint (glueCorners S P))) := by
  let componentMetric : ∀ c, MetricSpace (Fin (T c).m) :=
    fun c => (T c).tree.connected.metricSpace
  obtain ⟨f, hf, hker, hadj⟩ := exists_seed_projection S hS P T hT
  let F := ScaledMetric.toScaled s ∘ f
  refine ⟨F, (ScaledMetric.equiv s _).surjective.comp hf, fun a b => ?_⟩
  have hr : ∀ a b, seedRel S T a b → seedRel S T b a := by
    rw [scalingDiscreteRel]
    intro a b hab
    exact scalingLabelRel_symm _ _ _ (fun _ _ h => Eq.symm h) hab
  rw [chainEDist_eq_graph_dist (fun c => (T c).G) (fun c => (T c).tree.connected)
    (fun _ _ _ => rfl) _ (loopGraph_connected _) f hf _ hr hker hadj s.2.le]
  rw [edist_dist]
  exact congrArg ENNReal.ofReal (ScaledMetric.dist_toScaled s (f a) (f b))

private def scalingMarked (r : (n : ℕ) → Marchal.State (n + 1)) (y : TreeSample) : Prop :=
  ∀ k : ℕ, Tendsto (fun n =>
    letI _remyMetric := (remyRep (r n)).tree.connected.metricSpace
    markedGHDist k
      (fun i => ScaledMetric.toScaled (remyScale n) (remyLabels (remyRep (r n)) i))
      (fun i => ScaledMetric.toScaled brownianCRTScale (y.point i))) atTop (𝓝 0)

private theorem scalingCorrespondences (r : (n : ℕ) → Marchal.State (n + 1))
    (y : TreeSample) (h : scalingMarked r y) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (s : ℕ → Ioi (0 : ℝ)) (a : ℕ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (ha : Tendsto a atTop (𝓝 A)) (hs : ∀ m, (s m : ℝ) = a m * remyScale (N m))
    (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ m in atTop,
      let T := remyRep (r (N m))
      letI _remyMetric := T.tree.connected.metricSpace
      ∃ R : Fin T.m → Coding.Space y.1 → Prop,
        (∀ u, ∃ v, R u v) ∧ (∀ v, ∃ u, R u v) ∧
        (∀ j ≤ k, R (remyLabels T j) (y.point j)) ∧
        ∀ u v u' v', R u u' → R v v' →
          |(s m : ℝ) * dist u v - (brownianCRTScale * A) * dist u' v'| ≤ δ := by
  let D := (brownianCRTScale : ℝ) * Metric.diam (univ : Set (Coding.Space y.1))
  let η := δ / (4 * (A + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hD : 0 ≤ D := mul_nonneg brownianCRTScale.2.le Metric.diam_nonneg
  have hdistlim := (h k).comp hN
  have hscale := (ha.sub_const A).abs
  have hscale' : Tendsto (fun m => |a m - A|) atTop (𝓝 0) := by simpa using hscale
  filter_upwards [hdistlim.eventually_lt_const hη, ha.eventually_lt_const (show A < A + 1 by linarith),
    hscale'.eventually_lt_const (show 0 < δ / (2 * (D + 1)) by positivity)] with m hm ham hdiff
  let T := remyRep (r (N m))
  let remyMetric := T.tree.connected.metricSpace
  let vertexNonempty := T.tree.connected.nonempty
  let x := fun i => ScaledMetric.toScaled (remyScale (N m)) (remyLabels T i)
  let y' := fun i => ScaledMetric.toScaled brownianCRTScale (y.point i)
  obtain ⟨R, hleft, hright, hmarks, hdist⟩ :=
    exists_correspondence_of_markedGHDist k x y' hm
  let f := ScaledMetric.equiv (remyScale (N m)) (Fin T.m)
  let g := ScaledMetric.equiv brownianCRTScale (Coding.Space y.1)
  refine ⟨fun u v => R (f u) (g v), fun u => ?_, fun v => ?_, hmarks, ?_⟩
  · obtain ⟨v, hv⟩ := hleft (f u)
    exact ⟨g.symm v, by simpa only [g.apply_symm_apply] using hv⟩
  · obtain ⟨u, hu⟩ := hright (g v)
    exact ⟨f.symm u, by simpa only [f.apply_symm_apply] using hu⟩
  · intro u v u' v' hu hv
    have hab := hdist _ _ _ _ hu hv
    change |dist (ScaledMetric.toScaled (remyScale (N m)) u) (ScaledMetric.toScaled (remyScale (N m)) v) -
      dist (ScaledMetric.toScaled brownianCRTScale u') (ScaledMetric.toScaled brownianCRTScale v')| ≤ 2 * η at hab
    simp only [ScaledMetric.dist_toScaled] at hab
    have ha0 : 0 ≤ a m := by
      by_contra! hneg
      have hn := mul_neg_of_neg_of_pos hneg (remyScale (N m)).2
      rw [← hs m] at hn
      exact (s m).2.not_gt hn
    have hbound : (brownianCRTScale : ℝ) * dist u' v' ≤ D :=
      mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _))
        brownianCRTScale.2.le
    have h₁ : a m * |(remyScale (N m) : ℝ) * dist u v -
        (brownianCRTScale : ℝ) * dist u' v'| ≤ δ / 2 := by
      calc
        _ ≤ (A + 1) * (2 * η) := mul_le_mul ham.le hab (abs_nonneg _) (by linarith)
        _ = δ / 2 := by
          dsimp [η]
          field_simp
          ring
    have h₂ : |a m - A| * ((brownianCRTScale : ℝ) * dist u' v') ≤ δ / 2 := by
      have hb₀ : 0 ≤ (brownianCRTScale : ℝ) * dist u' v' :=
        mul_nonneg brownianCRTScale.2.le dist_nonneg
      calc
        _ ≤ (δ / (2 * (D + 1))) * (D + 1) :=
          mul_le_mul hdiff.le (hbound.trans (by linarith)) hb₀ (by positivity)
        _ = δ / 2 := by field_simp
    calc
      _ = |a m * ((remyScale (N m) : ℝ) * dist u v -
          (brownianCRTScale : ℝ) * dist u' v') +
          (a m - A) * ((brownianCRTScale : ℝ) * dist u' v')| := by rw [hs]; ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ δ := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha0,
          abs_of_nonneg (mul_nonneg brownianCRTScale.2.le dist_nonneg)]
        linarith

private theorem scalingRatio (N : ℕ → ℕ) (b : ℕ) (hb : 0 < b) (A : ℝ)
    (hN : Tendsto (fun m => (N m : ℝ) / m) atTop (𝓝 A)) :
    Tendsto (fun m => Real.sqrt (((N m : ℝ) + 1) / ((b : ℝ) + m))) atTop (𝓝 (Real.sqrt A)) := by
  have hi : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum := hN.add hi
  have hden := (hi.const_mul (b : ℝ)).const_add 1
  apply Real.continuous_sqrt.continuousAt.tendsto.comp
  have h := hnum.div hden (by simp)
  simp only [add_zero, mul_zero, div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  change ((N m : ℝ) / m + (m : ℝ)⁻¹) / (1 + b * (m : ℝ)⁻¹) = _
  have hbm : (b : ℝ) + m ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

private theorem scalingFactor_eq (n b : ℕ) (hb : 0 < b) :
    (scalingFactor b hb : ℝ) =
      Real.sqrt (((n : ℝ) + 1) / b) * (remyScale n : ℝ) := by
  change 1 / Real.sqrt b = Real.sqrt (((n : ℝ) + 1) / b) * (1 / Real.sqrt ((n : ℝ) + 1))
  rw [Real.sqrt_div (by positivity)]
  have hn : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

private theorem scalingConvergence (S : PlaneTree) (hS : 2 ≤ S.size) (z : SeedSample S)
    (L : GHSpace) (hL : IsChainGluing (fun c => 2 * Real.sqrt 2 * Real.sqrt (z.weight c)) z.Rel L.Rep)
    (P : LpamCorner S → ℕ → PlaneTree)
    (r : ∀ _ : LpamCorner S, (n : ℕ) → Marchal.State (n + 1))
    (N : ℕ → LpamCorner S → ℕ)
    (hcut : ∀ c n, IsCut (P c n) (remyRep (r c n)))
    (hmarked : ∀ c, scalingMarked (r c) (z c).2)
    (hdense : ∀ c, DenseRange (z c).2.2)
    (hw : ∀ c, 0 < z.weight c)
    (hN : ∀ c, Tendsto (fun m => N m c) atTop atTop)
    (hfreq : ∀ c, Tendsto (fun m => (N m c : ℝ) / m) atTop (𝓝 (z.weight c)))
    (hsize : ∀ m, (glueCorners S (fun c => P c (N m c))).size = S.size + m) :
    Tendsto (fun m => scaledLoopGH (glueCorners S (fun c => P c (N m c)))) atTop (𝓝 L) := by
  let T m c := remyRep (r c (N m c))
  let componentMetric : ∀ m c, MetricSpace (Fin (T m c).m) :=
    fun m c => (T m c).tree.connected.metricSpace
  let s (m : ℕ) := scalingFactor (S.size + m) (by have := S.size_pos; omega)
  let W (m : ℕ) := glueCorners S (fun c => P c (N m c))
  let x m c := remyLabels (T m c)
  let p m c := discreteAttachment (T m c).G (x m c)
  let y (c : LpamCorner S) := (z c).2.point
  let q (c : LpamCorner S) := (z c).2.attachment
  let weight (c : LpamCorner S) := 2 * Real.sqrt 2 * Real.sqrt (z.weight c)
  have hZ (m : ℕ) : IsChainGluing (fun _ => (s m : ℝ))
      (labelRel (x m) (p m) (fun c => ((N m c + 1 : ℕ) : ℕ∞)) (scalingEndRel S))
      (ScaledMetric (s m) (LoopPoint (W m))) := by
    rw [← scalingDiscreteRel S (T m)]
    exact scalingDiscreteGluing S hS _ _ (fun c => hcut c (N m c)) (s m)
  rw [scalingSampleRel] at hL
  have h := tendsto_ghDist_of_labelled (scalingEndRel S) (fun m _ => (s m : ℝ)) weight
    (fun m _ => (s m).2) (fun c => by dsimp [weight]; exact mul_pos brownianCRTScale.2 (Real.sqrt_pos.mpr (hw c)))
    x p y q (fun m c => ((N m c + 1 : ℕ) : ℕ∞)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hZ hL
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply h.congr
    intro m
    rw [ghDist, L.toGHSpace_rep]
    congr 1
    unfold scaledLoopGH
    exact (graphIsoClassGH_graphIsoClass (loopGraph (W m)) (loopGraph_connected _) _).symm.trans
      (congrArg (fun t => graphIsoClassGH t (graphIsoClass (loopGraph (W m))))
        (Subtype.ext (by dsimp [s, scalingFactor, W]; rw [hsize m])))
  · intro c k
    filter_upwards [(tendsto_atTop.1 (hN c)) k] with m hm
    exact ENat.natCast_lt_natCast.mpr (by omega)
  · intro m c i _
    exact isGate_discreteAttachment (T m c).tree (x m c) i
  · intro c i
    exact isGate_attachmentPoint (Coding.fourPoint (z c).2.1) (z c).2.segments (y c) i
  · intro m c k ε hnet
    obtain ⟨ρ, hρ, hd, hx, hp, htail⟩ :=
      exists_discrete_retraction (T m c).tree (x m c) k hnet
    exact ⟨ρ, fun a b => by
      change ((T m c).G.dist (ρ a) (ρ b) : ℝ) ≤ ((T m c).G.dist a b : ℝ)
      exact_mod_cast hρ a b, hd, hx,
      fun i hi _ => hp i hi, fun i hi _ => htail i hi⟩
  · intro c k ε hnet
    obtain ⟨ρ, hρ, hd, hy, hq, htail⟩ :=
      exists_retraction (Coding.fourPoint (z c).2.1) (z c).2.segments (y c) k hnet
    exact ⟨ρ, hρ, hd, hy, fun i hi _ => hq i hi, fun i hi _ => htail i hi⟩
  · intro c
    exact (Coding.projection_surjective _).denseRange.comp (hdense c) (Coding.continuous_projection _)
  · intro c k δ hδ
    exact scalingCorrespondences (r c) (z c).2 (hmarked c) (fun m => N m c) (hN c) s
      (fun m => Real.sqrt (((N m c : ℝ) + 1) / ((S.size : ℝ) + m))) (Real.sqrt (z.weight c))
      (Real.sqrt_nonneg _) (scalingRatio _ _ S.size_pos _ (hfreq c))
      (fun m => by simpa only [Nat.cast_add] using scalingFactor_eq (N m c) (S.size + m) (by have := S.size_pos; omega))
      k δ hδ

private abbrev ScalingRemyPath := (n : ℕ) → Marchal.State (n + 1)

private abbrev ScalingCornerSpace := ((ℕ → PlaneTree) × ScalingRemyPath) × (ScalingRemyPath × TreeSample)

private theorem scalingCornerCoupling :
    ∃ μ : Measure ScalingCornerSpace, IsProbabilityMeasure μ ∧
      μ.map (fun v => v.1.1) = planeProcessLaw ∧ μ.map (fun v => v.2.2) = brownianSampleLaw ∧
      ∀ᵐ v ∂μ, (∀ n, IsCut (v.1.1 n) (remyRep (v.1.2 n))) ∧
        scalingMarked v.1.2 v.2.2 ∧ DenseRange v.2.2.2 := by
  obtain ⟨μ₁, hμ₁, hplane, hr₁, hcut⟩ := exists_cut_coupling
  obtain ⟨μ₂, hμ₂, hr₂, hbrown, hmarked⟩ := Remy.exists_remyPointed
  obtain ⟨μ, hleft, hright, heq⟩ := BGW.Probability.exists_lift_of_map_eq
    ⟨μ₁, hμ₁⟩ ⟨μ₂, hμ₂⟩ measurable_snd measurable_fst (hr₁.trans hr₂.symm)
  change μ.val.map Prod.fst = μ₁ at hleft
  change μ.val.map Prod.snd = μ₂ at hright
  have hdense : ∀ᵐ y ∂brownianSampleLaw, DenseRange y.2 := by
    unfold brownianSampleLaw
    exact (Measure.ae_prod_iff_ae_ae
      (measurable_snd BrownianLooptreeGluing.measurableSet_denseCodingTimes)).2
      (Eventually.of_forall fun _ =>
        BrownianLooptreeGluing.ae_denseCodingTimes _ ae_denseRange_iidMassSamples)
  have hevery : ∀ᵐ v ∂μ₂, scalingMarked v.1 v.2 := ae_all_iff.mpr hmarked
  have hcut' := ae_of_ae_map measurable_fst.aemeasurable (hleft.symm ▸ hcut)
  have hevery' := ae_of_ae_map measurable_snd.aemeasurable (hright.symm ▸ hevery)
  have hdense' := ae_of_ae_map measurable_snd.aemeasurable (hbrown.symm ▸ hdense)
  have hdense'' := ae_of_ae_map measurable_snd.aemeasurable (hright.symm ▸ hdense')
  refine ⟨μ.val, μ.prop, ?_, ?_, ?_⟩
  · change μ.val.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst, hleft, hplane]
  · change μ.val.map (Prod.snd ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_snd measurable_snd, hright, hbrown]
  · filter_upwards [hcut', hevery', hdense'', heq] with v hc hm hd he
    exact ⟨hc, he ▸ hm, hd⟩

private theorem scalingPlaneSize :
    ∀ᵐ ω ∂planeProcessLaw, ∀ k, (ω k).size = k + 1 := by
  apply ae_all_iff.mpr
  intro k
  have hlaw : planeProcessLaw.map (fun ω => ω k) = (planeLaw k).toMeasure := by
    rw [← planeHistoryLaw_map_last,
      ← PMF.toMeasure_map (p := planeHistoryLaw k) (hf := measurable_pi_apply (Fin.last k)),
      ← planeProcessLaw_map_history, Measure.map_map (measurable_pi_apply _) (measurable_planeHistory k)]
    rfl
  refine ae_of_ae_map (f := fun ω : ℕ → PlaneTree => ω k)
    (measurable_pi_apply k).aemeasurable (p := fun t => t.size = k + 1) ?_
  rw [hlaw, ae_iff, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
  exact Set.disjoint_left.mpr fun _ ht h => h (size_of_mem_support_planeLaw ht)

private theorem scalingCountTotal {C : Type*} [Fintype C] (d : ℕ → C) (k : ℕ) :
    ∑ c, colourCount d k c = k := by
  classical
  have hstep (n : ℕ) (c : C) :
      colourCount d (n + 1) c = colourCount d n c + if d n = c then 1 else 0 :=
    Nat.count_succ (fun j => d j = c) n
  induction k with
  | zero => simp [colourCount]
  | succ k ih => simp [hstep, Finset.sum_add_distrib, ih]

private theorem scalingJoint (S : PlaneTree) (hS : 2 ≤ S.size) (h : SeedSample S → GHSpace)
    (hh : ∀ z, IsChainGluing (fun c => 2 * Real.sqrt 2 * Real.sqrt (z.weight c)) z.Rel (h z).Rep) :
    ∃ (μc : Measure ScalingCornerSpace) (μu : Measure ((LpamCorner S → ℝ) × (ℕ → unitInterval)))
      (ω : (((LpamCorner S → ℝ) × (ℕ → unitInterval)) × (LpamCorner S → ScalingCornerSpace)) →
        ℕ → PlaneTree) (z : (((LpamCorner S → ℝ) × (ℕ → unitInterval)) ×
          (LpamCorner S → ScalingCornerSpace)) → SeedSample S),
      IsProbabilityMeasure μc ∧ IsProbabilityMeasure μu ∧ Measurable ω ∧ Measurable z ∧
      (μu.prod (Measure.pi fun _ : LpamCorner S => μc)).map ω = seededLpamLaw S ∧
      (μu.prod (Measure.pi fun _ : LpamCorner S => μc)).map z = seedSampleLaw S ∧
      ∀ᵐ v ∂(μu.prod (Measure.pi fun _ : LpamCorner S => μc)),
        Tendsto (fun m => scaledLoopGH (ω v m)) atTop (𝓝 (h (z v))) := by
  classical
  let C := LpamCorner S
  let cornerNonempty := scalingCornerNonempty S hS
  let G := (gammaLaw C).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))
  let gammaProbability := isProbabilityMeasure_gammaLaw C
  have gProbability : IsProbabilityMeasure G := by dsimp [G]; infer_instance
  obtain ⟨d, hd, hu, _, hfreq⟩ := exists_urnColour C
  obtain ⟨μ, hμ, hplane, hbrown, hcorner⟩ := scalingCornerCoupling
  let copies := Measure.pi fun _ : C => μ
  let Q := G.prod copies
  let Ω := (((C → ℝ) × (ℕ → unitInterval)) × (C → ScalingCornerSpace))
  let P (v : C → ScalingCornerSpace) (c : C) := (v c).1.1
  let B (v : C → ScalingCornerSpace) (c : C) := (v c).2.2
  let U (v : (C → ℝ) × (ℕ → unitInterval)) (m : ℕ) (c : C) := 1 + 2 * colourCount (d v) m c
  let join (w : (ℕ → C → ℕ) × (C → ℕ → PlaneTree)) (m : ℕ) :=
    glueCorners S fun c => w.2 c ((w.1 m c + 1) / 2 - 1)
  let N (v : Ω) (m : ℕ) (c : C) := colourCount (d v.1) m c
  let ω (v : Ω) (m : ℕ) := glueCorners S fun c => P v.2 c (N v m c)
  let z (v : Ω) : SeedSample S := fun c => (v.1.1 c, B v.2 c)
  have hP : Measurable P := .of_eval fun c =>
    measurable_fst.comp (measurable_fst.comp (measurable_pi_apply c))
  have hB : Measurable B := .of_eval fun c =>
    measurable_snd.comp (measurable_snd.comp (measurable_pi_apply c))
  have hmCount (m : ℕ) (c : C) : Measurable fun v : ℕ → C => colourCount v m c := by
    unfold colourCount
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Nat.count_succ]
      exact ih.add (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply m)
        measurable_const) measurable_const measurable_const)
  have hU : Measurable U := .of_eval fun m => .of_eval fun c =>
    (measurable_of_countable (fun a : ℕ => 1 + 2 * a)).comp ((hmCount m c).comp hd)
  have hjoin : Measurable join := by
    refine .of_eval fun m => (measurable_of_countable (glueCorners S)).comp (.of_eval fun c => ?_)
    have heval : Measurable (fun u : (ℕ → PlaneTree) × ℕ => u.1 u.2) :=
      measurable_from_prod_countable_left fun k => measurable_pi_apply k
    have hp : Measurable (fun w : (ℕ → C → ℕ) × (C → ℕ → PlaneTree) => w.2 c) :=
      (measurable_pi_apply c).comp measurable_snd
    have hi : Measurable (fun w : (ℕ → C → ℕ) × (C → ℕ → PlaneTree) => w.1 m c) :=
      (measurable_pi_apply c).comp ((measurable_pi_apply m).comp measurable_fst)
    exact heval.comp (hp.prodMk ((measurable_of_countable (fun j : ℕ => (j + 1) / 2 - 1)).comp hi))
  have hωeq : ω = join ∘ Prod.map U P := by
    funext v m
    change glueCorners S (fun c => P v.2 c (N v m c)) =
      glueCorners S (fun c => P v.2 c ((U v.1 m c + 1) / 2 - 1))
    congr 1
    funext c
    dsimp [N, U]
    congr 1
    omega
  have hω : Measurable ω := hωeq ▸ hjoin.comp (hU.prodMap hP)
  have hz : Measurable z := .of_eval fun c =>
    ((measurable_pi_apply c).comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_pi_apply c).comp (hB.comp measurable_snd))
  have hplaw : copies.map P = Measure.pi fun _ : C => planeProcessLaw := by
    rw [Measure.pi_map_pi (f := fun _ : C => fun v : ScalingCornerSpace => v.1.1)
      (fun _ => (measurable_fst.comp measurable_fst).aemeasurable)]
    simp_rw [hplane]
  have hblaw : copies.map B = Measure.pi fun _ : C => brownianSampleLaw := by
    rw [Measure.pi_map_pi (f := fun _ : C => fun v : ScalingCornerSpace => v.2.2)
      (fun _ => (measurable_snd.comp measurable_snd).aemeasurable)]
    simp_rw [hbrown]
  have hglaw : G.map Prod.fst = gammaLaw C := by simp [G]
  have hωlaw : Q.map ω = seededLpamLaw S := by
    rw [hωeq, ← Measure.map_map hjoin (hU.prodMap hP), ← Measure.map_prod_map _ _ hU hP,
      hplaw, hu]
    exact (proposition14_proof S hS).1
  have hzlaw : Q.map z = seedSampleLaw S := by
    have gammaProbability : IsProbabilityMeasure (gammaMeasure (1 / 2) 1) :=
      isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
    have brownianProbability : IsProbabilityMeasure brownianSampleLaw := by
      unfold brownianSampleLaw
      infer_instance
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ TreeSample C
    have he := (measurePreserving_arrowProdEquivProdArrow ℝ TreeSample C
      (fun _ => gammaMeasure (1 / 2) 1) (fun _ => brownianSampleLaw)).symm e
    change Q.map (e.symm ∘ Prod.map Prod.fst B) = _
    rw [← Measure.map_map e.symm.measurable (measurable_fst.prodMap hB),
      ← Measure.map_prod_map _ _ measurable_fst hB, hglaw, hblaw]
    exact he.map_eq
  have hG : Q.map Prod.fst = G := by simp [Q, copies]
  have hcopies : Q.map Prod.snd = copies := by simp [Q]
  change ∀ᵐ w ∂G, _ at hfreq
  have hfreq' := ae_of_ae_map measurable_fst.aemeasurable (hG.symm ▸ hfreq)
  have hweights := ae_of_ae_map measurable_fst.aemeasurable (hglaw.symm ▸ ae_gammaWeight C)
  have hweights' := ae_of_ae_map measurable_fst.aemeasurable (hG.symm ▸ hweights)
  have liftCopies {p : ScalingCornerSpace → Prop} (hp : ∀ᵐ w ∂μ, p w) :
      ∀ᵐ v ∂Q, ∀ c : C, p (v.2 c) := by
    apply ae_of_ae_map measurable_snd.aemeasurable (p := fun w : C → ScalingCornerSpace => ∀ c, p (w c))
    rw [hcopies]
    change ∀ᵐ w ∂(Measure.pi fun _ : C => μ), ∀ c : C, p (w c)
    exact ae_all_iff.mpr fun c =>
      ae_of_ae_map (measurable_pi_apply c).aemeasurable
        ((measurePreserving_eval (fun _ : C => μ) c).map_eq.symm ▸ hp)
  have hall := liftCopies hcorner
  have hsz := liftCopies (ae_of_ae_map (measurable_fst.comp measurable_fst).aemeasurable
    (hplane.symm ▸ scalingPlaneSize))
  refine ⟨μ, G, ω, z, hμ, gProbability, hω, hz, hωlaw, hzlaw, ?_⟩
  filter_upwards [hfreq', hweights', hall, hsz] with v hv hw hc hszv
  apply scalingConvergence S hS (z v) (h (z v)) (hh (z v)) (P v.2)
    (fun c => (v.2 c).1.2) (N v) (fun c => (hc c).1) (fun c => (hc c).2.1)
    (fun c => (hc c).2.2) hw.2.1 (fun c => (hv c).2) (fun c => (hv c).1)
  intro m
  rw [size_glueCorners S hS]
  have hsize (c : C) : (P v.2 c (N v m c)).size - 1 = N v m c := by
    rw [show (P v.2 c (N v m c)).size = N v m c + 1 from hszv c (N v m c)]
    omega
  simp_rw [hsize]
  rw [scalingCountTotal]

/-- Proof of Corollary 3. The rescaled looptrees converge almost surely to a limit `Z`, which has the
law of the gluing `L` along `SeedSample.Rel` of the sampled Brownian trees of the corners, the
distances in the tree of the corner `c` being multiplied by `2√2 √α_c`, where `α_c` are the
normalized Gamma variables. -/
theorem corollary3_proof (S : PlaneTree) (hS : 2 ≤ S.size) :
    ∃ (Z : (ℕ → PlaneTree) → GHSpace) (L : SeedSample S → GHSpace),
      Measurable Z ∧ Measurable L ∧
      (∀ᵐ z ∂(seedSampleLaw S), IsChainGluing
        (fun c => 2 * Real.sqrt 2 * Real.sqrt (z.weight c)) z.Rel (L z).Rep) ∧
      (seededLpamLaw S).map Z = (seedSampleLaw S).map L ∧
      ∀ᵐ ω ∂(seededLpamLaw S), Tendsto (fun k => scaledLoopGH (ω k)) atTop (𝓝 (Z ω)) := by
  classical
  choose h hh using scalingLimit_exists S hS
  obtain ⟨μc, μu, ω, z, hμc, hμu, hω, hz, hωlaw, hzlaw, hlim⟩ := scalingJoint S hS h hh
  let Q := μu.prod (Measure.pi fun _ : LpamCorner S => μc)
  let f (k : ℕ) (v : ℕ → PlaneTree) := scaledLoopGH (v k)
  have hf (k : ℕ) : Measurable (f k) :=
    (measurable_of_countable scaledLoopGH).comp (measurable_pi_apply k)
  obtain ⟨Z, hZ, hZlim⟩ := exists_measurable_limit f hf
  have hlimZ : ∀ᵐ v ∂Q, Tendsto (fun k => f k (ω v)) atTop (𝓝 (Z (ω v))) :=
    hlim.mono fun v hv => hZlim (ω v) ⟨h (z v), hv⟩
  have heq : Z ∘ ω =ᵐ[Q] h ∘ z :=
    (hlimZ.and hlim).mono fun _ hv => tendsto_nhds_unique hv.1 hv.2
  have hhAE : AEMeasurable h (seedSampleLaw S) := by
    rw [← hzlaw]
    have cornerCountable : Countable (LpamCorner S) := inferInstance
    have cornerStandard : StandardBorelSpace ScalingCornerSpace := by
      change StandardBorelSpace (((ℕ → PlaneTree) × ScalingRemyPath) × (ScalingRemyPath × TreeSample))
      infer_instance
    have sampleStandard : StandardBorelSpace (SeedSample S) := by
      have coordinateStandard : StandardBorelSpace (ℝ × TreeSample) := StandardBorelSpace.prod
      exact StandardBorelSpace.pi_countable (ι := LpamCorner S) (α := fun _ => ℝ × TreeSample)
    exact aemeasurable_of_comp Q hz ((hZ.comp hω).aemeasurable.congr heq)
  let L := hhAE.mk h
  have hL : Measurable L := hhAE.measurable_mk
  have hL_eq : ∀ᵐ a ∂(seedSampleLaw S), h a = L a := hhAE.ae_eq_mk
  have hL_eq' := ae_of_ae_map hz.aemeasurable (hzlaw.symm ▸ hL_eq)
  refine ⟨Z, L, hZ, hL, hL_eq.mono (fun a ha => ha ▸ hh a), ?_, ?_⟩
  · rw [← hωlaw, ← hzlaw, Measure.map_map hZ hω, Measure.map_map hL hz]
    exact Measure.map_congr (heq.trans hL_eq')
  · rw [← hωlaw]
    exact (ae_map_iff hω.aemeasurable (measurableSet_tendsto_fun hf hZ)).mpr hlimZ

end PreferentialAttachmentSeed
