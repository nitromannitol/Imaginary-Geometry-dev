import IGBlueprint.Lib.N11_1FinDec
import IGBlueprint.Lib.N11_1FinPole
import IGBlueprint.Lib.N4_1CorrA

/-! # Node 11.1: a small harmonic function vanishing on the rails -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric InnerProductSpace
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)
open IGBlueprint.Lib.N11_1FinRail (turn turn_im turn_re turn_turn)

namespace IGBlueprint.Lib.N11_1FinDec

/-- The part of the rectangle where the function is controlled. -/
def mb : Set ℂ := box (Ioo (-(17 / 5)) (17 / 5)) 0 1

theorem isOpen_mb : IsOpen mb := isOpen_box isOpen_Ioo 0 1

/-- A harmonic function on the rectangle, small, and zero at the rails. -/
structure Van (η : ℝ) (u : ℂ → ℝ) : Prop where
  harm : HarmonicOnNhd u mb
  le : ∀ z ∈ mb, |u z| ≤ η
  rail : ∀ p : ℂ, |p.re| < 17 / 5 → (p.im = 0 ∨ p.im = 1) → Tendsto u (𝓝[mb] p) (𝓝 0)

variable {η : ℝ} {u : ℂ → ℝ}

theorem Van.neg (h : Van η u) : Van η (fun z => -u z) where
  harm z hz := (h.harm z hz).neg
  le z hz := by rw [abs_neg]; exact h.le z hz
  rail p hp hp' := by simpa using (h.rail p hp hp').neg

theorem turn_mb {z : ℂ} (hz : z ∈ mb) : turn z ∈ mb := by
  refine ⟨?_, ?_⟩
  · rw [turn_re]
    exact ⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩
  · rw [turn_im]
    exact ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩

theorem Van.flip (h : Van η u) : Van η (fun z => u (turn z)) where
  harm z hz := IGBlueprint.Lib.N4_1.harmonicAt_comp (f := turn) (h.harm _ (turn_mb hz))
    (analyticAt_const.sub analyticAt_id)
  le z hz := h.le _ (turn_mb hz)
  rail p hp hp' := by
    refine (h.rail (turn p) (by rw [turn_re, abs_neg]; exact hp) ?_).comp ?_
    · rw [turn_im]
      rcases hp' with h | h <;> simp [h]
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_const.sub continuous_id).tendsto p).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact turn_mb hz

theorem hb_mb {x : ℝ} (hx : |x| ≤ 167 / 50) : hb x (1 / 20) ⊆ mb := fun z hz => by
  have h1 : ‖z - x‖ < 1 / 20 := by simpa [dist_eq_norm] using hz.1
  have h2 := (Complex.abs_re_le_norm _).trans_lt h1
  have h3 := (Complex.abs_im_le_norm _).trans_lt h1
  have h4 : 0 < z.im := hz.2
  rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h2
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_lt] at h3
  rw [abs_le] at hx
  exact ⟨⟨by linarith, by linarith⟩, h4, by linarith⟩

theorem Van.nonneg (h : Van η u) : 0 ≤ η := by
  have : (Complex.I / 2 : ℂ) ∈ mb := by
    constructor
    · simp
    · constructor <;> norm_num
  exact (abs_nonneg _).trans (h.le _ this)

theorem Van.one_side (h : Van η u) {z : ℂ} (hx : |z.re| ≤ 167 / 50) (hz : z.im ∈ Ioo 0 1) :
    u z ≤ 80 * η * z.im := by
  have h0 := h.nonneg
  have hzm : z ∈ mb := by
    rw [abs_le] at hx
    exact ⟨⟨by linarith, by linarith⟩, hz⟩
  rcases lt_or_ge z.im (1 / 20) with hy | hy
  · have h1 := decay (x := z.re) (r := 1 / 20) (by norm_num) h0
      (fun w hw => h.harm w (hb_mb hx hw)) (fun w hw => (le_abs_self _).trans (h.le w (hb_mb hx hw)))
      (fun t ht => (h.rail t (by
        rw [Complex.ofReal_re]
        rw [abs_le] at ht hx
        rw [abs_lt]
        constructor <;> linarith [ht.1, ht.2, hx.1, hx.2]) (Or.inl (by simp))).mono_left (nhdsWithin_mono _ (hb_mb hx)))
      hz.1 hy
    rw [Complex.re_add_im] at h1
    refine h1.trans_eq ?_
    ring
  · refine ((le_abs_self _).trans (h.le z hzm)).trans ?_
    nlinarith

/-- **Linear decay at both rails.** -/
theorem Van.small (h : Van η u) {z : ℂ} (hx : |z.re| ≤ 167 / 50) (hz : z.im ∈ Ioo 0 1) :
    |u z| ≤ 80 * η * min z.im (1 - z.im) := by
  have h0 := h.nonneg
  have hx' : |(turn z).re| ≤ 167 / 50 := by rw [turn_re, abs_neg]; exact hx
  have hz' : (turn z).im ∈ Ioo 0 1 := by
    rw [turn_im]
    exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have e1 := h.one_side hx hz
  have e2 := h.neg.one_side hx hz
  have e3 := h.flip.one_side hx' hz'
  have e4 := h.flip.neg.one_side hx' hz'
  rw [turn_turn, turn_im] at e3 e4
  rw [mul_min_of_nonneg _ _ (by positivity), le_min_iff, abs_le, abs_le]
  exact ⟨⟨by linarith, e1⟩, by linarith, e3⟩

/-- **The gradient is small.** -/
theorem Van.grad (h : Van η u) (hη : 0 < η) {z : ℂ} (hx : |z.re| ≤ 33 / 10) (hz : z.im ∈ Ioo 0 1) :
    ‖fderiv ℝ u z‖ ≤ 13440 * η := by
  set m := min z.im (1 - z.im) with hm
  have hm0 : 0 < m := lt_min hz.1 (sub_pos.2 hz.2)
  have hm1 : m ≤ 1 / 2 := by
    rcases le_total z.im (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have h1 : ∀ w ∈ ball z (m / 20), |w.re| ≤ 167 / 50 ∧ w.im ∈ Ioo 0 1 ∧
      min w.im (1 - w.im) ≤ 21 / 20 * m := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    have e1 := (Complex.abs_re_le_norm _).trans_lt hw
    have e2 := (Complex.abs_im_le_norm _).trans_lt hw
    rw [Complex.sub_re, abs_lt] at e1
    rw [Complex.sub_im, abs_lt] at e2
    rw [abs_le] at hx
    have e3 : m ≤ z.im := min_le_left _ _
    have e4 : m ≤ 1 - z.im := min_le_right _ _
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
    rcases min_choice z.im (1 - z.im) with h | h <;> rw [← hm] at h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have hmb : ball z (m / 20) ⊆ mb := fun w hw => by
    obtain ⟨e1, e2, -⟩ := h1 w hw
    rw [abs_le] at e1
    exact ⟨⟨by linarith, by linarith⟩, e2⟩
  have h2 := grad_ball (B := 84 * η * m) (r := m / 20) (by positivity) (by positivity)
    (fun w hw => h.harm w (hmb hw)) fun w hw => by
      obtain ⟨e1, e2, e3⟩ := h1 w hw
      refine (h.small e1 e2).trans ?_
      calc 80 * η * min w.im (1 - w.im) ≤ 80 * η * (21 / 20 * m) := by gcongr
        _ = _ := by ring
  refine h2.trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_pos hη hm0]

end IGBlueprint.Lib.N11_1FinDec
