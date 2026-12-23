import IGBlueprint.Lib.N27_5FinCross
import IGBlueprint.Lib.N27_4FinClosed
import IGBlueprint.Lib.N27_3FinComp
import InteractingSLE.Spec.Restart.RetEndReal

/-!
# Node 27.5: the facts about two gate lines

`GateFacts k g h`: the two passages of the gate experiment ride on their paths, their contacts occur in
one order when the signed height is above `-πχ`, contacts with positive signed height are one-sided,
equal heights give a common incoming piece at every contact after the first one, and for a
negative height no contact after the first one is a crossing. `ae_gateFacts`: these hold almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_4Fin
open InteractingSLE
open InteractingSLE.Restart (IsPathGood)

/-- The contacts of two passages occur in one order. -/
def OneOrder (a b : Passage) : Prop :=
  ∀ p ∈ a.gateContacts b, ∀ q ∈ a.gateContacts b, p.1 ≤ q.1 ↔ p.2 ≤ q.2

/-- A gate passage: rides on a path from its root in the closed half-plane. -/
def GoodLine (a : Passage) (x : ℝ) : Prop :=
  (∃ (Γ : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (τ : ℝ → ℝ≥0), Rides a Γ ζ τ) ∧ a.pos 0 = x ∧
    ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ (a.pos u).im

structure GateFacts (k : ℝ) (g : GatePair) (h : HField) : Prop where
  line₁ : GoodLine (g.first k h) g.x
  line₂ : GoodLine (g.second k h) g.y
  order : ∀ e : Side, 0 < e.sign * (g.y - g.x) → -π * chi k < e.sign * g.height k →
    OneOrder (g.first k h) (g.second k h)
  pos : ∀ e : Side, g.ordered k e → ∀ p ∈ (g.first k h).gateContacts (g.second k h),
    (g.first k h).onSide (g.second k h) p.1 p.2 e ∧
      (g.first k h).signed (g.second k h) k p.1 p.2 e (g.height k) ∧
      (g.first k h).noCommonNear (g.second k h) p.1 p.2
  zero : g.height k = 0 → ∀ p ∈ (g.first k h).gateContacts (g.second k h),
    ∀ q ∈ (g.first k h).gateContacts (g.second k h), p.1 < q.1 →
      (g.first k h).sameIn (g.second k h) q.1 q.2
  neg : ∀ e : Side, 0 < e.sign * (g.y - g.x) → -π * chi k < e.sign * g.height k →
    e.sign * g.height k < 0 → ∀ p ∈ (g.first k h).gateContacts (g.second k h),
      ∀ q ∈ (g.first k h).gateContacts (g.second k h), p.1 < q.1 →
        ∀ e' : Side, ¬ (g.first k h).crossesAt (g.second k h) q.1 q.2 e'

/-! ### Equal heights -/

theorem agree_symm {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} {s t : ℝ≥0}
    (h : AgreeAsCurvesAfter η₁ ζ₁ s η₂ ζ₂ t) : AgreeAsCurvesAfter η₂ ζ₂ t η₁ ζ₁ s := by
  obtain ⟨a, c, h1, h2, h3, h4, h5, e, he⟩ := h
  exact ⟨c, a, h3, h4, h1, h2, h5.symm, e.symm, fun r => by
    have := he (e.symm r)
    rwa [e.apply_symm_apply, eq_comm] at this⟩

/-- After a contact with agreement, a later interior contact is reached along the common part. -/
theorem agree_reaches {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} {s t s' t' : ℝ≥0}
    (hi₂ : InjOn η₂ {r | (r : ℝ≥0∞) ≤ ζ₂}) (hend : ζ₂ ≠ ⊤ → (η₂ ζ₂.toNNReal).im = 0)
    (h : AgreeAsCurvesAfter η₁ ζ₁ s η₂ ζ₂ t) (hss : s < s') (hs' : (s' : ℝ≥0∞) < ζ₁)
    (ht' : (t' : ℝ≥0∞) < ζ₂) (hH : ∀ r, s ≤ r → r ≤ s' → η₁ r ∈ H) (he' : η₁ s' = η₂ t') :
    t < t' ∧ ∀ r, s ≤ r → r ≤ s' → ∃ q, t ≤ q ∧ q ≤ t' ∧ η₂ q = η₁ r := by
  obtain ⟨a, c, hsa, haζ, htc, hcζ, hor, e, he⟩ := h
  have key : (s' : ℝ≥0∞) ≤ a := by
    by_contra! hlt
    have hca : c = ζ₂ := by
      rcases hor with h1 | h1
      · rw [h1] at hlt; exact absurd hs' (not_lt.2 hlt.le)
      · exact h1
    obtain ⟨a', rfl⟩ : ∃ a' : ℝ≥0, a = a' :=
      ⟨a.toNNReal, (ENNReal.coe_toNNReal (hlt.trans ENNReal.coe_lt_top).ne).symm⟩
    let A : {r : ℝ≥0 // s ≤ r ∧ (r : ℝ≥0∞) ≤ (a' : ℝ≥0∞)} := ⟨a', ENNReal.coe_le_coe.1 hsa, le_rfl⟩
    have htop : ∀ y : {r : ℝ≥0 // t ≤ r ∧ (r : ℝ≥0∞) ≤ c}, y ≤ e A := fun y => by
      rw [← e.symm_apply_le]
      exact ENNReal.coe_le_coe.1 (e.symm y).2.2
    have hc : (((e A).1 : ℝ≥0) : ℝ≥0∞) = c := by
      refine le_antisymm (e A).2.2 ?_
      by_contra! h1
      obtain ⟨r, h2, h3⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h1
      have h4 := htop ⟨r, (e A).2.1.trans (ENNReal.coe_lt_coe.1 h2).le, h3.le⟩
      exact absurd (ENNReal.coe_lt_coe.1 h2) (not_lt.2 h4)
    have h5 : ζ₂ = (((e A).1 : ℝ≥0) : ℝ≥0∞) := by rw [hc, hca]
    have h6 := hend (by rw [h5]; exact ENNReal.coe_ne_top)
    rw [h5, ENNReal.toNNReal_coe, he A] at h6
    have h7 : 0 < (η₁ a').im := hH a' (ENNReal.coe_le_coe.1 hsa) (ENNReal.coe_lt_coe.1 hlt).le
    exact h7.ne' h6
  let S : {r : ℝ≥0 // s ≤ r ∧ (r : ℝ≥0∞) ≤ a} := ⟨s, le_rfl, hsa⟩
  let S' : {r : ℝ≥0 // s ≤ r ∧ (r : ℝ≥0∞) ≤ a} := ⟨s', hss.le, key⟩
  have h1 : (e S').1 = t' := hi₂ ((e S').2.2.trans hcζ) ht'.le ((he S').trans he')
  have h2 : e S < e S' := e.lt_iff_lt.2 (show s < s' from hss)
  refine ⟨by rw [← h1]; exact (e S).2.1.trans_lt h2, fun r hr hr' => ?_⟩
  let R : {r : ℝ≥0 // s ≤ r ∧ (r : ℝ≥0∞) ≤ a} := ⟨r, hr, (ENNReal.coe_le_coe.2 hr').trans key⟩
  refine ⟨(e R).1, (e R).2.1, ?_, he R⟩
  rw [← h1]
  exact e.monotone (show R ≤ S' from hr')

section Merge

variable {a b : Passage} {Γ Δ : ℝ≥0 → ℂ} {ζ ξ : ℝ≥0∞} {τ ρ : ℝ → ℝ≥0}

/-- A gate time is before the lifetime. -/
theorem gate_up (ha : Rides a Γ ζ τ) {s : ℝ} (hs : a.gateArc s) {r : ℝ≥0} (h0 : 0 < r) (hr : r ≤ τ s) :
    Γ r ∈ H := by
  obtain ⟨h1, h2⟩ := ha.gate_lt hs
  obtain ⟨u, hu, rfl⟩ := ha.surj r ((ENNReal.coe_le_coe.2 hr).trans_lt h2)
  have hu0 : 0 < u := by
    by_contra! h
    have : u = 0 := le_antisymm h hu.1
    rw [this, ha.zero] at h0; exact lt_irrefl _ h0
  rw [← ha.pos u hu]
  exact hs.2.2.2 ⟨hu0, (ha.mono.le_iff_le hu ⟨h1.1.le, h1.2⟩).1 hr⟩

theorem clock_pos (ha : Rides a Γ ζ τ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < τ s := by
  rw [← ha.zero]; exact ha.mono ⟨le_rfl, one_pos⟩ ⟨hs.1.le, hs.2⟩ hs.1

/-- **Agreement after a contact gives a common incoming piece at each later contact.** -/
theorem merge_later (ha : Rides a Γ ζ τ) (hb : Rides b Δ ξ ρ) (hi : InjOn Δ {r | (r : ℝ≥0∞) ≤ ξ})
    (hend : ξ ≠ ⊤ → (Δ ξ.toNNReal).im = 0)
    (hag : ∀ s t : ℝ≥0, IsInteriorAvailableContact Γ ζ Δ ξ s t → AgreeAsCurvesAfter Γ ζ s Δ ξ t)
    {p q : ℝ × ℝ} (hp : p ∈ a.gateContacts b) (hq : q ∈ a.gateContacts b) (hpq : p.1 < q.1) :
    p.2 < q.2 ∧ a.sameIn b q.1 q.2 := by
  obtain ⟨hp1, hp1'⟩ := ha.gate_lt hp.1
  obtain ⟨hp2, hp2'⟩ := hb.gate_lt hp.2.1
  obtain ⟨hq1, hq1'⟩ := ha.gate_lt hq.1
  obtain ⟨hq2, hq2'⟩ := hb.gate_lt hq.2.1
  have i1 : p.1 ∈ Ico (0 : ℝ) 1 := ⟨hp1.1.le, hp1.2⟩
  have i2 : q.1 ∈ Ico (0 : ℝ) 1 := ⟨hq1.1.le, hq1.2⟩
  have i3 : p.2 ∈ Ico (0 : ℝ) 1 := ⟨hp2.1.le, hp2.2⟩
  have i4 : q.2 ∈ Ico (0 : ℝ) 1 := ⟨hq2.1.le, hq2.2⟩
  have e1 : Γ (τ p.1) = Δ (ρ p.2) := by rw [← ha.pos _ i1, ← hb.pos _ i3]; exact hp.2.2
  have e2 : Γ (τ q.1) = Δ (ρ q.2) := by rw [← ha.pos _ i2, ← hb.pos _ i4]; exact hq.2.2
  have hH : Γ (τ p.1) ∈ H := gate_up ha hp.1 (clock_pos ha hp1) le_rfl
  obtain ⟨h1, h2⟩ := agree_reaches hi hend (hag _ _ ⟨hp1', hp2', e1, hH⟩) (ha.mono i1 i2 hpq) hq1' hq2'
    (fun r hr hr' => gate_up ha hq.1 ((clock_pos ha hp1).trans_le hr) hr') e2
  have h3 : p.2 < q.2 := (hb.mono.lt_iff_lt i3 i4).1 h1
  refine ⟨h3, p.1, by rw [ha.I]; exact hp1, p.2, by rw [hb.I]; exact hp2, hpq, h3, ?_⟩
  have j1 : Icc p.1 q.1 ⊆ Ico (0 : ℝ) 1 := fun u hu => ⟨hp1.1.le.trans hu.1, hu.2.trans_lt hq1.2⟩
  have j2 : Icc p.2 q.2 ⊆ Ico (0 : ℝ) 1 := fun u hu => ⟨hp2.1.le.trans hu.1, hu.2.trans_lt hq2.2⟩
  have ca := ha.posCont.mono j1
  have cb := hb.posCont.mono j2
  have ia := ha.posInj.mono j1
  have ib := hb.posInj.mono j2
  obtain ⟨v, hv, hF⟩ := follow_of_image hpq ca ia cb ib hp.2.2 (fun r hr => by
    have hr' : r ∈ Ico (0 : ℝ) 1 := ⟨hp1.1.le.trans hr.1, hr.2.trans_lt hq1.2⟩
    obtain ⟨w, h4, h5, h6⟩ := h2 (τ r) ((ha.mono.le_iff_le i1 hr').2 hr.1)
      ((ha.mono.le_iff_le hr' i2).2 hr.2)
    obtain ⟨y, hy, rfl⟩ := hb.surj w ((ENNReal.coe_le_coe.2 h5).trans_lt hq2')
    exact ⟨y, ⟨(hb.mono.le_iff_le i3 hy).1 h4, (hb.mono.le_iff_le hy i4).1 h5⟩, by
      rw [hb.pos y hy, h6, ha.pos r hr']⟩)
  have h7 : v = q.2 := by
    obtain ⟨σ, -, -, -, h8, h9⟩ := hF
    refine ib ⟨hv.1.le, hv.2⟩ ⟨h3.le, le_rfl⟩ ?_
    rw [← h8, h9 _ ⟨hpq.le, le_rfl⟩]; exact hq.2.2
  subst h7
  exact piece_of_follow hpq ca cb hF

/-- One order from one implication. -/
theorem order_of_lt (hb : Rides b Δ ξ ρ)
    (h : ∀ p ∈ a.gateContacts b, ∀ q ∈ a.gateContacts b, p.1 < q.1 → p.2 < q.2) : OneOrder a b := by
  intro p hp q hq
  constructor
  · intro h1
    rcases h1.lt_or_eq with h2 | h2
    · exact (h p hp q hq h2).le
    · refine (hb.posInj ⟨hp.2.1.1.le, hp.2.1.2.1⟩ ⟨hq.2.1.1.le, hq.2.1.2.1⟩ ?_).le
      rw [← hp.2.2, ← hq.2.2, h2]
  · intro h1
    by_contra! h2
    exact absurd (h q hq p hp h2) (not_lt.2 h1)

/-! ### Negative heights -/

/-- The window data of a ride at an interior time after a first contact. -/
theorem ride_window (ha : Rides a Γ ζ τ) {q₀ p₀ : ℝ} (hq : a.gateArc q₀) (hp : 0 < p₀) (hpq : p₀ < q₀)
    {r₀ : ℝ≥0} (hr : r₀ ≤ τ p₀) (hcont : ContinuousAt a.pos q₀) (hH : a.pos q₀ ∈ H) :
    ∃ d₀ > 0, ∀ u ∈ Icc (q₀ - d₀) (q₀ + d₀), u ∈ Ico (0 : ℝ) 1 ∧ a.pos u = Γ (τ u) ∧ a.pos u ∈ H ∧
      r₀ < τ u ∧ (τ u : ℝ≥0∞) < ζ := by
  have h1 : ∀ᶠ u in 𝓝 q₀, a.pos u ∈ H := hcont.eventually (isOpen_H.mem_nhds hH)
  have h2 : Ioo p₀ 1 ∈ 𝓝 q₀ := Ioo_mem_nhds hpq hq.2.1
  obtain ⟨d, hd, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem h1 h2)
  refine ⟨d, hd, fun u hu => ?_⟩
  rw [← Real.closedBall_eq_Icc] at hu
  obtain ⟨h3, h4⟩ := hsub hu
  have h5 : u ∈ Ico (0 : ℝ) 1 := ⟨hp.le.trans h4.1.le, h4.2⟩
  exact ⟨h5, ha.pos u h5, h3, hr.trans_lt (ha.mono ⟨hp.le, hpq.trans hq.2.1⟩ h5 h4.1), ha.lt u h5⟩

end Merge

end IGBlueprint.Lib.N27_5Fin
