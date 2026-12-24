import IGBlueprint.Lib.N79_1CovJoi
import IGBlueprint.Lib.N79_1CovHit
import IGBlueprint.Lib.N5_2StrictRealRead
import IGBlueprint.Lib.N5_2FlowCompletion

/-!
# Two lines of one field, from a contact on

`Good b k θ y`: near `y` the data are a constant between the critical heights. `line_facts`: a ready line is simple, its completion data, and it does not end at a
good point. `pair_join`: after a contact the second line runs along the first as long as the first meets the real line at good points only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Cov

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79Edges IGBlueprint.Lib.N62_6Fin IGBlueprint.Lib.N62_6Fin.Qk InteractingSLE
open IGBlueprint.Lib.N5_2Fin (limL limR)
open InteractingSLE.PiecewiseConstantBoundaryData InteractingSLE.Theorem14.SB

variable {k : ℝ} {b : Steps} {x x' θ : ℝ}

/-- Near `y` the data are a constant between the critical heights. -/
def Good (b : Steps) (k θ y : ℝ) : Prop := ∃ C₁, |C₁ + θ * chi k| < lam k ∧ ∀ᶠ y' in 𝓝[≠] y, b.value y' = C₁

theorem good_lims {y : ℝ} (h : Good b k θ y) : ∃ C₁, |C₁ + θ * chi k| < lam k ∧ limL b.value y = C₁ ∧ limR b.value y = C₁ := by
  obtain ⟨C₁, h1, h2⟩ := h
  exact ⟨C₁, h1, N5_2Fin.limL_eq (nhdsWithin_mono _ (fun z hz => (ne_of_lt hz)) h2), N5_2Fin.limR_eq (nhdsWithin_mono _ (fun z hz => (ne_of_gt hz)) h2)⟩

/-- The curve `B` runs along `A` after a contact. -/
def Joins (b : Steps) (k θ : ℝ) (A B : Curve) : Prop := ∀ r t τ : ℝ, 0 ≤ r → r < τ → τ < 1 → 0 ≤ t → t < 1 → A.run r = B.run t →
  (∀ u ∈ Icc r τ, ∀ y : ℝ, A.run u = realPt y → Good b k θ y) → ∃ ρ ∈ Ioc τ 1, ∀ r' ∈ Ioo τ ρ, ∃ t' ∈ Ioo t 1, A.part r r' = B.part t t'

theorem gff (hb : b.valid) : IsGFFWithBoundaryData b.law id b.value b.changes :=
  N42_1WordField.gffLaw_boundary b.changes.finite_toSet (N42_1WordField.steps_mean_spec hb)

/-- **One line.** -/
theorem line_facts (hk : flowing k) (hb : b.valid) (hw : (b.word k x θ).ready) : ∃ (η : HField → ℝ≥0 → ℂ) (ζ : HField → ℝ≥0∞),
    IsFlowLine k b.value b.changes x θ b.law id η ζ ∧ ∀ᵐ h ∂b.law, b.line k x θ h = completedTrace (η h) (ζ h) ∧ N5_2.Regular (η h) (ζ h) ∧
      (b.line k x θ h).Simple ∧ ((b.line k x θ h).run 1 = pole ∨ ∃ y : ℝ, (b.line k x θ h).run 1 = realPt y ∧ ¬ Good b k θ y) ∧
      (chd b k x θ h).Simple ∧ (chd b k x θ h).run 0 = pt 0 ∧ N5_2.CompletionData (chd b k x θ h) ∧
      (∀ u ∈ Ico (0:ℝ) 1, (chd b k x θ h).run u ≠ pole) ∧ (chd b k x θ h).trace ⊆ closure half := by
  have hP : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  obtain ⟨η, ζ, hF, he⟩ := N27_3.ae_line_flow hk hb x θ
  refine ⟨η, ζ, hF, ?_⟩
  filter_upwards [he, N5_2.ae_flow_completion hk hw hF, N5_2.ae_real_reading hk hb (gff hb) hF] with h he hc hrd
  obtain ⟨hr, hi, hz0, h0, hs, hst, htr, him, hcd⟩ := hc
  have hr' : N5_2.Regular (η h) (ζ h) := by
    have := N5_2.regular_sub_any hr (-x)
    simpa using this
  have hi' : InjOn (η h) {t | (t:ℝ≥0∞) ≤ ζ h} := fun s hs t ht e => hi hs ht (by show η h s - x = η h t - x; rw [e])
  have hsim : (completedTrace (η h) (ζ h)).Simple := N5_2.ct_simple hr' hi' (N5_2.ct_capacity_positive hr' hi' hz0)
  have hchd : chd b k x θ h = completedTrace (fun t => η h t - x) (ζ h) := by
    rw [← N5_2.map_translate_ct hr', ← he, line_chd, N61_1.map_comp_curve (N5_2.continuous_translate _) (N5_2.continuous_translate _),
      show translate (-(x:ℂ)) ∘ translate (x:ℂ) = id from funext fun q => trn_back _ q]
    exact (N1_1.map_id _).symm
  refine ⟨he, hr', he ▸ hsim, ?_, hchd ▸ hs, hchd ▸ hst, hchd ▸ hcd, ?_, hchd ▸ htr⟩
  swap
  · rw [hchd]
    obtain ⟨ψ, -, -, s₁, r₁⟩ := exists_clock hr ⟨0, 1, fun he => zero_ne_one (hs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ he)⟩
    intro u hu he
    obtain ⟨σ, hσ⟩ := s₁ u hu.1 hu.2
    have := r₁ σ
    rw [hσ, he] at this
    exact OnePoint.infty_ne_coe _ this
  rw [he]
  rcases eq_or_ne (ζ h) ⊤ with hz | hz
  · left; rw [hz] at hr' ⊢; exact N5_2.ct_run_one hr'
  right
  have h1 : ((η h (ζ h).toNNReal) - x).im = 0 := him hz
  have h2 : (η h (ζ h).toNNReal) = ((η h (ζ h).toNNReal).re : ℂ) := by
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im]; simpa using h1
  set y := (η h (ζ h).toNNReal).re with hy
  refine ⟨y, (N27_3.finish_completed hr' hz).trans (congrArg pt h2), fun hg => ?_⟩
  obtain ⟨C₁, hC, hL, hR⟩ := good_lims hg
  obtain ⟨g1, g2⟩ := hrd.2 hz0 hz y h2
  have hl : 0 < lam k := (abs_nonneg _).trans_lt hC
  obtain ⟨c1, c2⟩ := abs_lt.1 hC
  have hc0 : (ζ h).toNNReal ≠ 0 := (ENNReal.toNNReal_pos hz0.ne' hz).ne'
  have hyx : y ≠ x := by
    intro e
    refine hc0 (hi (show (ζ h).toNNReal ∈ {t : ℝ≥0 | (t:ℝ≥0∞) ≤ ζ h} from ENNReal.coe_toNNReal_le_self) (show (0:ℝ≥0) ∈ {t : ℝ≥0 | (t:ℝ≥0∞) ≤ ζ h} by simp) ?_)
    show η h _ - x = _
    rw [h2, e, sub_self]; exact h0.symm
  rcases lt_or_gt_of_ne hyx with e | e
  · have h3 : -(limL b.value y + θ * chi k) / lam k - 1 ≤ -2 := g1 e
    rw [hL] at h3
    have h4 : -(C₁ + θ * chi k) / lam k ≤ -1 := by linarith
    rw [div_le_iff₀ hl] at h4; linarith
  · have h3 : (limR b.value y + θ * chi k) / lam k - 1 ≤ -2 := g2 e
    rw [hR] at h3
    have h4 : (C₁ + θ * chi k) / lam k ≤ -1 := by linarith
    rw [div_le_iff₀ hl] at h4; linarith

/-- **Two lines.** -/
theorem pair_join (hk : flowing k) (hb : b.valid) (hw : (b.word k x θ).ready) (hw' : (b.word k x' θ).ready) :
    ∀ᵐ h ∂b.law, Joins b k θ (b.line k x θ h) (b.line k x' θ h) := by
  have hP : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  obtain ⟨η₁, ζ₁, F₁, e₁⟩ := line_facts hk hb hw
  obtain ⟨η₂, ζ₂, F₂, e₂⟩ := line_facts hk hb hw'
  filter_upwards [e₁, e₂, N5_2.ae_agree hk hb (gff hb) F₁ F₂] with h ⟨a1, a2, a3, _⟩ ⟨b1, b2, b3, b4, _⟩ hag
  have hne : ∀ c : Curve, c.Simple → ∃ a b : ℝ, c.run a ≠ c.run b := fun c hc =>
    ⟨0, 1, fun he => zero_ne_one (hc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ he)⟩
  obtain ⟨ψ₁, m₁, bd₁, s₁, r₁⟩ := exists_clock a2 (a1 ▸ hne _ a3)
  obtain ⟨ψ₂, m₂, bd₂, s₂, r₂⟩ := exists_clock b2 (b1 ▸ hne _ b3)
  rw [← a1] at r₁
  rw [← b1] at r₂
  intro r t τ h1 h2 h3 h4 h5 h6 h7
  refine follow_on m₁ bd₁ s₁ r₁ m₂ bd₂ s₂ r₂ hag a3 b3 h1 h2 h3 h4 h5 h6 fun u hu he => ?_
  rcases b4 with hp | ⟨y, hy, hng⟩
  · obtain ⟨σ, hσ⟩ := s₁ u (h1.trans hu.1) (hu.2.trans_lt h3)
    have := r₁ σ
    rw [hσ, he, hp] at this
    exact OnePoint.infty_ne_coe _ this
  · exact hng (h7 u hu y (he.trans hy))

end IGBlueprint.Lib.N79_1Cov
