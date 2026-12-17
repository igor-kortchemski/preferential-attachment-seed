/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PreferentialAttachmentSeed.Proofs.Seed.Attachment
public import PreferentialAttachmentSeed.Proofs.Seed.FiniteChains
public import PreferentialAttachmentSeed.Proofs.Seed.Gluings

/-!
# Convergence of gluings of labelled spaces

Gluing identifications for families of labelled spaces, finite nets of labels with retractions, and
convergence of the gluings of finitely many labelled spaces from the convergence of the spaces.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.Looptrees BGW.RandomGrowth BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure GromovHausdorff
open scoped ENNReal NNReal BGW.RandomGrowth BGW.RandomGrowth.LpamCorner

namespace PreferentialAttachmentSeed

/-- The identifications in a family of spaces with labels `x c i` and points `p c i`: the label
`x c (i + 1)` with `p c i` for `1 ≤ i < N c`, and the labels `0` and `1`, written `false` and `true`, of
different spaces according to `ext`. -/
def labelRel {C : Type*} {X : C → Type*} (x p : ∀ c, ℕ → X c) (N : C → ℕ∞)
    (ext : C × Bool → C × Bool → Prop) (a b : Σ c, X c) : Prop :=
  (∃ (c : C) (i : ℕ), 1 ≤ i ∧ (i : ℕ∞) < N c ∧
    ((a = ⟨c, x c (i + 1)⟩ ∧ b = ⟨c, p c i⟩) ∨ (a = ⟨c, p c i⟩ ∧ b = ⟨c, x c (i + 1)⟩))) ∨
  ∃ u v, ext u v ∧ a = ⟨u.1, x u.1 (cond u.2 1 0)⟩ ∧ b = ⟨v.1, x v.1 (cond v.2 1 0)⟩

/-- For every finite net of labels there is a contraction to the part spanned by these labels. -/
def HasRetractions {X : Type*} [PseudoMetricSpace X] (x p : ℕ → X) (N : ℕ∞) : Prop :=
  ∀ (k : ℕ) (ε : ℝ), (∀ z, ∃ j ≤ k, dist z (x j) ≤ ε) →
    ∃ ρ : X → X, (∀ a b, dist (ρ a) (ρ b) ≤ dist a b) ∧ (∀ z, dist z (ρ z) ≤ ε) ∧
      (∀ j ≤ k, ρ (x j) = x j) ∧ (∀ i < k, (i : ℕ∞) < N → ρ (p i) = p i) ∧
      ∀ i, k ≤ i → (i : ℕ∞) < N → ρ (x (i + 1)) = ρ (p i)

private theorem labelIndex_le {k : ℕ} (hk : 1 ≤ k) (b : Bool) : cond b 1 0 ≤ k := by
  cases b
  · exact Nat.zero_le _
  · exact hk

private theorem prefixRel_le {C : Type*} {X : C → Type*} (x p : ∀ c, ℕ → X c)
    {k : ℕ} {N : C → ℕ∞} (hN : ∀ c, (k : ℕ∞) ≤ N c)
    (ext : C × Bool → C × Bool → Prop) {a b : Σ c, X c}
    (h : labelRel x p (fun _ => ↑k) ext a b) : labelRel x p N ext a b := by
  rcases h with ⟨c, i, hi, hik, h⟩ | h
  · exact Or.inl ⟨c, i, hi, hik.trans_le (hN c), h⟩
  · exact Or.inr h

private theorem prefix_distance_le {C : Type*} {X : C → Type*} [∀ c, PseudoMetricSpace (X c)]
    {w : C → ℝ} (hw : ∀ c, 0 < w c) (x p : ∀ c, ℕ → X c) (N : C → ℕ∞)
    (ext : C × Bool → C × Bool → Prop) {k : ℕ} (hk : 1 ≤ k)
    (hret : ∀ c, HasRetractions (x c) (p c) (N c)) {r : ℝ}
    (hnet : ∀ c z, ∃ j ≤ k, w c * dist z (x c j) ≤ r) (a b : Σ c, X c) :
    chainEDist w (labelRel x p (fun _ => ↑k) ext) a b ≤
      chainEDist w (labelRel x p N ext) a b + ENNReal.ofReal (2 * r) := by
  have hn c z : ∃ j ≤ k, dist z (x c j) ≤ r / w c := by
    obtain ⟨j, hj, hz⟩ := hnet c z
    exact ⟨j, hj, (le_div_iff₀ (hw c)).2 (by simpa only [mul_comm] using hz)⟩
  choose ρ hρ hmove hlabel hpoint hcollapse using fun c => hret c k (r / w c) (hn c)
  apply chainEDist_le_of_retraction (fun c => (hw c).le) ρ hρ
  · intro c z
    rw [mul_comm]
    exact (le_div_iff₀ (hw c)).1 (hmove c z)
  · suffices ∀ u v : Σ c, X c, labelRel x p N ext u v →
        labelRel x p (fun _ => ↑k) ext ⟨u.1, ρ u.1 u.2⟩ ⟨v.1, ρ v.1 v.2⟩ ∨
          (⟨u.1, ρ u.1 u.2⟩ : Σ c, X c) = ⟨v.1, ρ v.1 v.2⟩ from
      fun c d u v => this ⟨c, u⟩ ⟨d, v⟩
    intro u v huv
    rcases huv with ⟨c, i, hi, hiN, huv⟩ | ⟨s, t, hst, rfl, rfl⟩
    · by_cases hik : i < k
      · have hx := hlabel c (i + 1) (Nat.succ_le_of_lt hik)
        have hp := hpoint c i hik hiN
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inl ⟨c, i, hi, ENat.natCast_lt_natCast.2 hik,
            Or.inl ⟨congrArg (Sigma.mk c) hx, congrArg (Sigma.mk c) hp⟩⟩)
        · exact Or.inl (Or.inl ⟨c, i, hi, ENat.natCast_lt_natCast.2 hik,
            Or.inr ⟨congrArg (Sigma.mk c) hp, congrArg (Sigma.mk c) hx⟩⟩)
      · have heq := congrArg (Sigma.mk c) (hcollapse c i (Nat.le_of_not_gt hik) hiN)
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr heq
        · exact Or.inr heq.symm
    · exact Or.inl (Or.inr ⟨s, t, hst,
        congrArg (Sigma.mk s.1) (hlabel s.1 _ (labelIndex_le hk s.2)),
        congrArg (Sigma.mk t.1) (hlabel t.1 _ (labelIndex_le hk t.2))⟩)

private abbrev PrefixJump (C : Type*) (k : ℕ) (ext : C × Bool → C × Bool → Prop) :=
  (C × {i : Fin k // 1 ≤ i.val} × Bool) ⊕ {uv : (C × Bool) × (C × Bool) // ext uv.1 uv.2}

private def jumpEnds {C : Type*} {X : C → Type*} {k : ℕ}
    {ext : C × Bool → C × Bool → Prop} (x p : ∀ c, ℕ → X c) :
    PrefixJump C k ext → (Σ c, X c) × (Σ c, X c)
  | .inl (c, i, false) => (⟨c, x c (i.val.val + 1)⟩, ⟨c, p c i.val.val⟩)
  | .inl (c, i, true) => (⟨c, p c i.val.val⟩, ⟨c, x c (i.val.val + 1)⟩)
  | .inr ⟨(u, v), _⟩ => (⟨u.1, x u.1 (cond u.2 1 0)⟩, ⟨v.1, x v.1 (cond v.2 1 0)⟩)

private theorem prefixRel_eq {C : Type*} {X : C → Type*} (x p : ∀ c, ℕ → X c)
    (k : ℕ) (ext : C × Bool → C × Bool → Prop) :
    labelRel x p (fun _ => ↑k) ext = fun a b =>
      ∃ j : PrefixJump C k ext, a = (jumpEnds x p j).1 ∧ b = (jumpEnds x p j).2 := by
  funext a b
  apply propext
  constructor
  · rintro (⟨c, i, hi, hik, h⟩ | ⟨u, v, huv, ha, hb⟩)
    · let j : {i : Fin k // 1 ≤ i.val} := ⟨⟨i, ENat.natCast_lt_natCast.1 hik⟩, hi⟩
      rcases h with h | h
      · exact ⟨.inl (c, j, false), h⟩
      · exact ⟨.inl (c, j, true), h⟩
    · exact ⟨.inr ⟨(u, v), huv⟩, ha, hb⟩
  · rintro ⟨j, h⟩
    rcases j with ⟨c, i, t⟩ | ⟨⟨u, v⟩, huv⟩
    · exact Or.inl ⟨c, i.val.val, i.property, ENat.natCast_lt_natCast.2 i.val.isLt,
        by
          cases t
          · exact Or.inl h
          · exact Or.inr h⟩
    · exact Or.inr ⟨u, v, huv, h⟩

private def withGates {C : Type*} {X Y : C → Type*} (R : ∀ c, X c → Y c → Prop)
    (p : ∀ c, ℕ → X c) (q : ∀ c, ℕ → Y c) (k : ℕ) (c : C) (a : X c) (b : Y c) : Prop :=
  R c a b ∨ ∃ i < k, a = p c i ∧ b = q c i

private theorem related_jumpEnds {C : Type*} {X Y : C → Type*} (R : ∀ c, X c → Y c → Prop)
    (x p : ∀ c, ℕ → X c) (y q : ∀ c, ℕ → Y c) {k : ℕ} (hk : 1 ≤ k)
    (hR : ∀ c j, j ≤ k → R c (x c j) (y c j)) {ext : C × Bool → C × Bool → Prop}
    (j : PrefixJump C k ext) :
    UnionRel (withGates R p q k) (jumpEnds x p j).1 (jumpEnds y q j).1 ∧
      UnionRel (withGates R p q k) (jumpEnds x p j).2 (jumpEnds y q j).2 := by
  have hlabel c i (hi : i ≤ k) :
      UnionRel (withGates R p q k) ⟨c, x c i⟩ ⟨c, y c i⟩ :=
    ⟨c, _, _, rfl, rfl, Or.inl (hR c i hi)⟩
  have hgate c i (hi : i < k) :
      UnionRel (withGates R p q k) ⟨c, p c i⟩ ⟨c, q c i⟩ :=
    ⟨c, _, _, rfl, rfl, Or.inr ⟨i, hi, rfl, rfl⟩⟩
  rcases j with ⟨c, i, t⟩ | ⟨⟨u, v⟩, _⟩
  · have hx := hlabel c (i.val.val + 1) i.val.isLt
    have hp := hgate c i.val.val i.val.isLt
    cases t
    · exact ⟨hx, hp⟩
    · exact ⟨hp, hx⟩
  · exact ⟨hlabel u.1 _ (labelIndex_le hk u.2), hlabel v.1 _ (labelIndex_le hk v.2)⟩

private theorem unionRel_flip {C : Type*} {X Y : C → Type*} {R : ∀ c, X c → Y c → Prop}
    {a : Σ c, X c} {b : Σ c, Y c} (h : UnionRel R a b) :
    UnionRel (fun c y x => R c x y) b a := by
  obtain ⟨c, x, y, ha, hb, hxy⟩ := h
  exact ⟨c, y, x, hb, ha, hxy⟩

private theorem exists_label_net {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (y : ℕ → Y) (hy : DenseRange y) {r : ℝ} (hr : 0 < r) :
    ∃ k, ∀ z, ∃ j ≤ k, dist z (y j) ≤ r := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun j => Metric.ball (y j) r)
    (fun _ => Metric.isOpen_ball) (by
      intro z _
      obtain ⟨j, hj⟩ := Metric.denseRange_iff.1 hy z r hr
      exact mem_iUnion.2 ⟨j, hj⟩)
  refine ⟨s.sup id, fun z => ?_⟩
  obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 (hs (mem_univ z))
  exact ⟨j, Finset.le_sup (f := id) hj, (Metric.mem_ball.1 hz).le⟩

/-- Convergence of gluings of finitely many labelled spaces, from the convergence of the spaces with
any finite number of labels. -/
theorem tendsto_ghDist_of_labelled {C : Type*} [Finite C] (ext : C × Bool → C × Bool → Prop)
    {X : ℕ → C → Type*} [∀ m c, MetricSpace (X m c)] {Y : C → Type*} [∀ c, MetricSpace (Y c)]
    [∀ c, CompactSpace (Y c)] (w : ℕ → C → ℝ) (w' : C → ℝ) (hw : ∀ m c, 0 < w m c)
    (hw' : ∀ c, 0 < w' c) (x p : ∀ m c, ℕ → X m c) (y q : ∀ c, ℕ → Y c) (N : ℕ → C → ℕ∞)
    (hN : ∀ (c : C) (k : ℕ), ∀ᶠ m in atTop, (k : ℕ∞) < N m c)
    (hp : ∀ m c (i : ℕ), (i : ℕ∞) < N m c → IsGate (x m c) i (p m c i))
    (hq : ∀ c i, IsGate (y c) i (q c i)) (hX : ∀ m c, HasRetractions (x m c) (p m c) (N m c))
    (hY : ∀ c, HasRetractions (y c) (q c) ⊤) (hdense : ∀ c, DenseRange (y c))
    (hcorr : ∀ (c : C) (k : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ m in atTop, ∃ R : X m c → Y c → Prop,
      (∀ a, ∃ b, R a b) ∧ (∀ b, ∃ a, R a b) ∧ (∀ j ≤ k, R (x m c j) (y c j)) ∧
        ∀ a b a' b', R a a' → R b b' → |w m c * dist a b - w' c * dist a' b'| ≤ δ)
    {Z : ℕ → Type*} [∀ m, MetricSpace (Z m)] [∀ m, CompactSpace (Z m)] [∀ m, Nonempty (Z m)]
    {Z' : Type*} [MetricSpace Z'] [CompactSpace Z'] [Nonempty Z']
    (hZ : ∀ m, IsChainGluing (w m) (labelRel (x m) (p m) (N m) ext) (Z m))
    (hZ' : IsChainGluing w' (labelRel y q (fun _ => ⊤) ext) Z') :
    Tendsto (fun m => ghDist (Z m) Z') atTop (𝓝 0) := by
  classical
  let componentFintype : Fintype C := Fintype.ofFinite C
  apply tendsto_order.2
  refine ⟨fun a ha => Eventually.of_forall (fun _ => ha.trans_le dist_nonneg), ?_⟩
  intro ε hε
  let r : ℝ := ε / 32
  have hr : 0 < r := by dsimp [r]; positivity
  choose cut hcut using fun c => exists_label_net (y c) (hdense c) (div_pos hr (hw' c))
  let k := max 1 (Finset.univ.sup cut)
  have hk : 1 ≤ k := le_max_left _ _
  have hnetY c z : ∃ j ≤ k, w' c * dist z (y c j) ≤ r := by
    obtain ⟨j, hj, hz⟩ := hcut c z
    have hck : cut c ≤ k := (Finset.le_sup (Finset.mem_univ c)).trans (le_max_right _ _)
    exact ⟨j, hj.trans hck, by
      rw [mul_comm]
      exact (le_div_iff₀ (hw' c)).1 hz⟩
  let jumpFintype : Fintype (PrefixJump C k ext) := Fintype.ofFinite _
  let J := Fintype.card (PrefixJump C k ext)
  let B : ℝ := 6 * (J + 1 : ℝ) + 2
  have hB : 0 < B := by dsimp [B]; positivity
  let δ : ℝ := (ε / 16) / B
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hbudget : B * δ = ε / 16 := by
    rw [mul_comm, div_mul_cancel₀ _ hB.ne']
  filter_upwards [eventually_all.2 (fun c => hN c k),
    eventually_all.2 (fun c => hcorr c k δ hδ)] with m hNm hRm
  choose R hleft hright hmarked hdist using hRm
  have hnetX c z : ∃ j ≤ k, w m c * dist z (x m c j) ≤ r + δ := by
    obtain ⟨z', hz'⟩ := hleft c z
    obtain ⟨j, hj, hzj⟩ := hnetY c z'
    have h := (abs_le.mp (hdist c z (x m c j) z' (y c j) hz' (hmarked c j hj))).2
    exact ⟨j, hj, by linarith⟩
  let S := withGates R (p m) q k
  have hS c (a b : X m c) (a' b' : Y c) (ha : S c a a') (hb : S c b b') :
      |w m c * dist a b - w' c * dist a' b'| ≤ 6 * δ :=
    abs_sub_le_of_gates (hw m c).le (hw' c).le (R c) (hdist c) (x m c) (p m c) (y c) (q c)
      k (hmarked c) (fun i hi => hp m c i ((ENat.natCast_lt_natCast.2 hi).trans (hNm c)))
      (fun i _ => hq c i) ha hb
  have hEnds := related_jumpEnds R (x m) (p m) y q hk hmarked (ext := ext)
  have hstep : (J + 1 : ℝ≥0∞) * ENNReal.ofReal (6 * δ) =
      ENNReal.ofReal ((J + 1 : ℝ) * (6 * δ)) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (J + 1 : ℝ))]
    norm_cast
  let η : ℝ := ε / 4
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have herrorX : ENNReal.ofReal (2 * (r + δ)) + ENNReal.ofReal ((J + 1 : ℝ) * (6 * δ)) ≤
      ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have heq : 2 * (r + δ) + (J + 1 : ℝ) * (6 * δ) = 2 * r + B * δ := by
      dsimp only [B]
      ring
    rw [heq, hbudget]
    dsimp [r, η]
    linarith
  have herrorY : ENNReal.ofReal (2 * r) + ENNReal.ofReal ((J + 1 : ℝ) * (6 * δ)) ≤
      ENNReal.ofReal η := by
    calc
      _ ≤ ENNReal.ofReal (2 * (r + δ)) + ENNReal.ofReal ((J + 1 : ℝ) * (6 * δ)) :=
        add_le_add (ENNReal.ofReal_le_ofReal (by linarith [hδ.le])) le_rfl
      _ ≤ _ := herrorX
  refine (ghDist_le_of_chainGluing (hZ m) hZ' S ?_ ?_ hη ?_).trans_lt ?_
  · intro c a
    obtain ⟨b, hb⟩ := hleft c a
    exact ⟨b, Or.inl hb⟩
  · intro c b
    obtain ⟨a, ha⟩ := hright c b
    exact ⟨a, Or.inl ha⟩
  · intro a b a' b' ha hb
    have hforward := chainEDist_le_of_finite (fun c => (hw m c).le) (fun c => (hw' c).le) S (δ := 6 * δ)
      (fun c u v u' v' hu hv => by linarith [(abs_le.mp (hS c u v u' v' hu hv)).1])
      (fun j => (jumpEnds (x m) (p m) j).1) (fun j => (jumpEnds (x m) (p m) j).2)
      (fun j => (jumpEnds y q j).1) (fun j => (jumpEnds y q j).2)
      (fun j => (hEnds j).1) (fun j => (hEnds j).2) ha hb
    have hbackward := chainEDist_le_of_finite (fun c => (hw' c).le) (fun c => (hw m c).le)
      (fun c v u => S c u v) (δ := 6 * δ)
      (fun c u v u' v' hu hv => by linarith [(abs_le.mp (hS c u' v' u v hu hv)).2])
      (fun j => (jumpEnds y q j).1) (fun j => (jumpEnds y q j).2)
      (fun j => (jumpEnds (x m) (p m) j).1) (fun j => (jumpEnds (x m) (p m) j).2)
      (fun j => unionRel_flip (hEnds j).1) (fun j => unionRel_flip (hEnds j).2)
      (unionRel_flip ha) (unionRel_flip hb)
    rw [← prefixRel_eq (x m) (p m) k ext, ← prefixRel_eq y q k ext] at hforward hbackward
    rw [hstep] at hforward hbackward
    have htailX := prefix_distance_le (hw m) (x m) (p m) (N m) ext hk (hX m) hnetX a b
    have htailY := prefix_distance_le hw' y q (fun _ => ⊤) ext hk hY hnetY a' b'
    constructor
    · refine (chainEDist_anti w' (fun _ _ => prefixRel_le y q (fun _ => le_top) ext) a' b').trans
        (hforward.trans ?_)
      have h := add_le_add htailX (le_refl (ENNReal.ofReal ((J + 1 : ℝ) * (6 * δ))))
      rw [add_assoc] at h
      exact h.trans (add_le_add le_rfl herrorX)
    · refine (chainEDist_anti (w m)
        (fun _ _ => prefixRel_le (x m) (p m) (fun c => (hNm c).le) ext) a b).trans
        (hbackward.trans ?_)
      have h := add_le_add htailY (le_refl (ENNReal.ofReal ((J + 1 : ℝ) * (6 * δ))))
      rw [add_assoc] at h
      exact h.trans (add_le_add le_rfl herrorY)
  · dsimp [η]
    linarith

end PreferentialAttachmentSeed
