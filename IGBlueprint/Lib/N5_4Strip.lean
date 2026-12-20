import IGBlueprint.Lib.N30_1Arc

/-! A thin disk strip is obtained by a vertical rescaling homeomorphism
which fixes the diameter and fixes a neighborhood of both ends. -/
set_option autoImplicit false
noncomputable section

open Set Topology Metric Complex

namespace IGBlueprint.Lib.N5_4

/-- Vertical rescaling inside the disk; the parameter is a positive strip height. -/
def stripScale (ε x : ℝ) : ℝ := ε / max ε (Real.sqrt (1-x^2))

theorem continuous_stripScale (ε : ℝ) (hε : 0 < ε) : Continuous (stripScale ε) := by
  unfold stripScale
  exact continuous_const.div (continuous_const.max ((continuous_const.sub (continuous_id.pow 2)).sqrt))
    (fun x => (hε.trans_le (le_max_left _ _)).ne')

theorem stripScale_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < stripScale ε x :=
  div_pos hε (hε.trans_le (le_max_left _ _))

/-- The vertical rescaling is a plane homeomorphism, preserving the real coordinate. -/
def stripHomeo (ε : ℝ) (hε : 0 < ε) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re, stripScale ε z.re*z.im⟩
  invFun z := ⟨z.re, z.im/stripScale ε z.re⟩
  left_inv z := by
    apply Complex.ext
    · rfl
    · change stripScale ε z.re*z.im/stripScale ε z.re = z.im
      field_simp [(stripScale_pos hε z.re).ne']
  right_inv z := by
    apply Complex.ext
    · rfl
    · change stripScale ε z.re*(z.im/stripScale ε z.re) = z.im
      field_simp [(stripScale_pos hε z.re).ne']
  continuous_toFun := by
    have h := ((continuous_stripScale ε hε).comp Complex.continuous_re).mul Complex.continuous_im
    convert ((Complex.continuous_ofReal.comp Complex.continuous_re).add ((Complex.continuous_ofReal.comp h).mul (continuous_const : Continuous (fun _ : ℂ => Complex.I)))) using 1
    funext z
    apply Complex.ext <;> simp
  continuous_invFun := by
    have h := Complex.continuous_im.div ((continuous_stripScale ε hε).comp Complex.continuous_re)
      (fun z => (stripScale_pos hε _).ne')
    convert ((Complex.continuous_ofReal.comp Complex.continuous_re).add ((Complex.continuous_ofReal.comp h).mul (continuous_const : Continuous (fun _ : ℂ => Complex.I)))) using 1
    funext z
    apply Complex.ext <;> simp

theorem stripHomeo_re (ε : ℝ) (hε : 0 < ε) (z : ℂ) : (stripHomeo ε hε z).re = z.re := rfl

theorem stripHomeo_real (ε : ℝ) (hε : 0 < ε) (x : ℝ) : stripHomeo ε hε (x : ℂ) = x := by
  apply Complex.ext <;> simp [stripHomeo]

theorem stripHomeo_scale_le_one {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    stripScale ε x ≤ 1 := (div_le_one (hε.trans_le (le_max_left _ _))).2 (le_max_left _ _)

theorem stripHomeo_mem_closedBall {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ closedBall 0 1) :
    stripHomeo ε hε z ∈ closedBall 0 1 ∧ |(stripHomeo ε hε z).im| ≤ ε := by
  have hn := mem_closedBall_zero_iff.1 hz
  have hs : z.re^2 + z.im^2 ≤ 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [sq_nonneg z.re,sq_nonneg z.im,norm_nonneg z]
  have hs0 : 0 ≤ 1-z.re^2 := by nlinarith [sq_nonneg z.im]
  have him : |z.im| ≤ Real.sqrt (1-z.re^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hc := stripScale_pos hε z.re
  have hle := stripHomeo_scale_le_one hε z.re
  have him' : |(stripHomeo ε hε z).im| ≤ |z.im| := by
    change |stripScale ε z.re*z.im| ≤ |z.im|
    rw [abs_mul,abs_of_pos hc]
    exact mul_le_of_le_one_left (abs_nonneg _) hle
  have hn' : ‖stripHomeo ε hε z‖ ≤ 1 := by
    have h := Complex.sq_norm (stripHomeo ε hε z)
    rw [Complex.normSq_apply,stripHomeo_re] at h
    have hs' := pow_le_pow_left₀ (abs_nonneg _) him' 2
    simp only [sq_abs] at hs'
    nlinarith [norm_nonneg (stripHomeo ε hε z)]
  refine ⟨mem_closedBall_zero_iff.2 hn',?_⟩
  change |stripScale ε z.re*z.im| ≤ ε
  rw [abs_mul,abs_of_pos hc,stripScale,div_mul_eq_mul_div,div_le_iff₀ (hε.trans_le (le_max_left _ _))]
  exact mul_le_mul_of_nonneg_left (him.trans (le_max_right _ _)) hε.le

theorem stripHomeo_mem_ball {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ ball 0 1) :
    stripHomeo ε hε z ∈ ball 0 1 := by
  have hn := mem_ball_zero_iff.1 hz
  have hs : z.re^2 + z.im^2 < 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [sq_nonneg z.re,sq_nonneg z.im,norm_nonneg z]
  have hc := stripScale_pos hε z.re
  have hle := stripHomeo_scale_le_one hε z.re
  have him : |(stripHomeo ε hε z).im| ≤ |z.im| := by
    change |stripScale ε z.re*z.im| ≤ |z.im|
    rw [abs_mul,abs_of_pos hc]
    exact mul_le_of_le_one_left (abs_nonneg _) hle
  have hn' : ‖stripHomeo ε hε z‖ < 1 := by
    have h := Complex.sq_norm (stripHomeo ε hε z)
    rw [Complex.normSq_apply,stripHomeo_re] at h
    have hs' := pow_le_pow_left₀ (abs_nonneg _) him 2
    simp only [sq_abs] at hs'
    nlinarith [norm_nonneg (stripHomeo ε hε z)]
  exact mem_ball_zero_iff.2 hn'

/-- Near either end of the model diameter the vertical rescaling is identity. -/
theorem stripHomeo_eventually_eq {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x = -1 ∨ x = 1) :
    ∀ᶠ z in 𝓝 (x : ℂ), stripHomeo ε hε z = z := by
  have hcx : Real.sqrt (1-x^2) < ε := by rcases hx with rfl | rfl <;> simpa using hε
  have hc : Continuous fun z : ℂ => Real.sqrt (1-z.re^2) :=
    (continuous_const.sub (Complex.continuous_re.pow 2)).sqrt
  filter_upwards [(hc.continuousAt.tendsto.eventually (eventually_lt_nhds hcx))] with z hz
  apply Complex.ext
  · rfl
  · change stripScale ε z.re * z.im = z.im
    rw [stripScale,max_eq_left hz.le,div_self hε.ne',one_mul]

end IGBlueprint.Lib.N5_4
