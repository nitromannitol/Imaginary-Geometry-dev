import IGBlueprint.Geometry

/-!
# Node 28.2, the landing chart: the normalizing Moebius maps

`yy ω`: the disc without the boundary point `ω` to the closed half-plane. `mv x c d`: the real Moebius map
`ζ ↦ (ζ - x) / (d + c (ζ - x))`. `mm ω x c d`: the inverse of `mv x c d ∘ yy ω`, from the closed half-plane to the
closed disc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2P5

open IGBlueprint

/-- The chart of the disc in the half-plane with the pole `ω`. -/
def yy (ω z : ℂ) : ℂ := Complex.I * (ω + z) / (ω - z)

/-- A real Moebius map with `x ↦ 0`. -/
def mv (x c d : ℝ) (ζ : ℂ) : ℂ := (ζ - x) / (d + c * (ζ - x))

def mA (c : ℝ) (w : ℂ) : ℂ := 1 - c * w
def mN (x c d : ℝ) (w : ℂ) : ℂ := x * (1 - c * w) + d * w

/-- The normalizing map from the half-plane to the disc. -/
def mm (ω : ℂ) (x c d : ℝ) (w : ℂ) : ℂ := ω * (mN x c d w - Complex.I * mA c w) / (mN x c d w + Complex.I * mA c w)

variable {ω : ℂ} {x c d : ℝ}

theorem mm_sq (w : ℂ) : Complex.normSq (mN x c d w - Complex.I * mA c w) =
    Complex.normSq (mN x c d w + Complex.I * mA c w) - 4 * d * w.im := by
  simp only [Complex.normSq_apply, mN, mA, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im]
  ring

theorem mm_den (hd : 0 < d) {w : ℂ} (hw : 0 ≤ w.im) : mN x c d w + Complex.I * mA c w ≠ 0 := by
  intro h
  have h1 := mm_sq (x := x) (c := c) (d := d) w
  rw [h, Complex.normSq_zero, zero_sub] at h1
  have h2 := Complex.normSq_nonneg (mN x c d w - Complex.I * mA c w)
  have h3 : 0 ≤ d * w.im := mul_nonneg hd.le hw
  have h4 : mN x c d w - Complex.I * mA c w = 0 := Complex.normSq_eq_zero.1 (by linarith)
  have h5 : mA c w = 0 := by
    have : Complex.I * mA c w = 0 := by linear_combination (h - h4) / 2
    exact (mul_eq_zero.1 this).resolve_left Complex.I_ne_zero
  have h6 : mN x c d w = 0 := by linear_combination h - Complex.I * h5
  have h7 : (d : ℂ) * w = 0 := by
    have e : mN x c d w = x * mA c w + d * w := rfl
    rw [e, h5] at h6
    simpa using h6
  have h8 : w = 0 := (mul_eq_zero.1 h7).resolve_left (by exact_mod_cast hd.ne')
  rw [h8] at h5
  simp [mA] at h5

theorem norm_mm (hω : ‖ω‖ = 1) (w : ℂ) : ‖mm ω x c d w‖ =
    ‖mN x c d w - Complex.I * mA c w‖ / ‖mN x c d w + Complex.I * mA c w‖ := by
  rw [mm, norm_div, norm_mul, hω, one_mul]

theorem mm_ball (hω : ‖ω‖ = 1) (hd : 0 < d) {w : ℂ} (hw : 0 < w.im) : mm ω x c d w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mm hω, div_lt_one (norm_pos_iff.2 (mm_den hd hw.le))]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, mm_sq]
  nlinarith [mul_pos hd hw]

theorem mm_sphere (hω : ‖ω‖ = 1) (hd : 0 < d) {w : ℂ} (hw : w.im = 0) : mm ω x c d w ∈ sphere (0 : ℂ) 1 := by
  have h1 := mm_sq (x := x) (c := c) (d := d) w
  rw [hw, mul_zero, sub_zero, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h1
  rw [mem_sphere_zero_iff_norm, norm_mm hω, (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1]
  exact div_self (norm_ne_zero_iff.2 (mm_den hd hw.ge))

theorem mm_diff (hd : 0 < d) {w : ℂ} (hw : 0 ≤ w.im) : DifferentiableAt ℂ (mm ω x c d) w := by
  unfold mm
  refine DifferentiableAt.div ?_ ?_ (mm_den hd hw) <;> unfold mN mA <;> fun_prop

theorem mm_inj (hω : ‖ω‖ = 1) (hd : 0 < d) : InjOn (mm ω x c d) {w | 0 ≤ w.im} := by
  intro w hw w' hw' he
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.1 (by rw [hω]; exact one_ne_zero)
  unfold mm at he
  rw [div_eq_div_iff (mm_den hd hw) (mm_den hd hw')] at he
  have h1 : ω * (2 * Complex.I * d) * (w - w') = 0 := by
    unfold mN mA at he
    linear_combination he
  have h2 : ω * (2 * Complex.I * d) ≠ 0 :=
    mul_ne_zero hω0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by exact_mod_cast hd.ne'))
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h2)

theorem yy_im (hω : ‖ω‖ = 1) (z : ℂ) : (yy ω z).im = (1 - ‖z‖ ^ 2) / Complex.normSq (ω - z) := by
  have h1 : Complex.normSq ω = 1 := by rw [Complex.normSq_eq_norm_sq, hω, one_pow]
  rw [Complex.normSq_apply] at h1
  rw [yy, Complex.div_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply z]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  rw [← sub_div]
  congr 1
  linear_combination h1

theorem yy_pos (hω : ‖ω‖ = 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < (yy ω z).im := by
  rw [mem_ball_zero_iff] at hz
  rw [yy_im hω]
  refine div_pos (by nlinarith [norm_nonneg z]) (Complex.normSq_pos.2 fun h => ?_)
  rw [← sub_eq_zero.1 h, hω] at hz
  exact lt_irrefl _ hz

theorem yy_real (hω : ‖ω‖ = 1) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : yy ω z = ((yy ω z).re : ℂ) := by
  rw [mem_sphere_zero_iff_norm] at hz
  exact Complex.ext rfl (by rw [yy_im hω, hz]; simp)

theorem yy_cont : ContinuousOn (yy ω) {ω}ᶜ := by
  unfold yy
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz h => hz (sub_eq_zero.1 h).symm

/-- The disc point of a half-plane point. -/
theorem cay_yy {z : ℂ} (hω : ω ≠ 0) (hz : z ≠ ω) : ω * (yy ω z - Complex.I) / (yy ω z + Complex.I) = z := by
  have h1 : ω - z ≠ 0 := sub_ne_zero.2 hz.symm
  have h2 : yy ω z + Complex.I = 2 * Complex.I * ω / (ω - z) := by unfold yy; field_simp; ring
  have h3 : yy ω z - Complex.I = 2 * Complex.I * z / (ω - z) := by unfold yy; field_simp; ring
  have h4 := Complex.I_ne_zero
  rw [h2, h3]
  field_simp

theorem mm_mv {ζ : ℂ} (hd : 0 < d) (h : (d : ℂ) + c * (ζ - x) ≠ 0) :
    mm ω x c d (mv x c d ζ) = ω * (ζ - Complex.I) / (ζ + Complex.I) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : mA c (mv x c d ζ) = d / (d + c * (ζ - x)) := by unfold mA mv; field_simp; ring
  have h2 : mN x c d (mv x c d ζ) = d * ζ / (d + c * (ζ - x)) := by
    have e : mN x c d (mv x c d ζ) = x * mA c (mv x c d ζ) + d * mv x c d ζ := rfl
    rw [e, h1]; unfold mv; field_simp; ring
  rw [mm, h1, h2, show ω * (d * ζ / (d + c * (ζ - x)) - Complex.I * (d / (d + c * (ζ - x)))) =
    (d / (d + c * (ζ - x))) * (ω * (ζ - Complex.I)) by ring,
    show d * ζ / (d + c * (ζ - x)) + Complex.I * (d / (d + c * (ζ - x))) =
    (d / (d + c * (ζ - x))) * (ζ + Complex.I) by ring]
  exact mul_div_mul_left _ _ (div_ne_zero hd' h)

theorem mv_den {ζ : ℂ} (hd : 0 < d) (h : 0 < ζ.im) : (d : ℂ) + c * (ζ - x) ≠ 0 := by
  intro h1
  have h2 := congrArg Complex.im h1
  simp at h2
  have h3 := congrArg Complex.re h1
  rcases h2 with h2 | h2
  · rw [h2] at h3; simp at h3; exact hd.ne' h3
  · exact h.ne' h2

theorem mv_im (ζ : ℂ) : (mv x c d ζ).im = d * ζ.im / Complex.normSq (d + c * (ζ - x)) := by
  rw [mv, Complex.div_im, ← sub_div]
  congr 1
  simp
  ring

theorem mv_real (s : ℝ) : mv x c d ((x + s : ℝ) : ℂ) = ((s / (d + c * s) : ℝ) : ℂ) := by
  unfold mv; push_cast; ring_nf

theorem mv_cont {ζ : ℂ} (h : (d : ℂ) + c * (ζ - x) ≠ 0) : ContinuousAt (mv x c d) ζ := by
  unfold mv
  exact ContinuousAt.div (by fun_prop) (by fun_prop) h

/-- The normalizing map is a bijection of the half-plane onto the disc. -/
theorem mm_bij (hω : ‖ω‖ = 1) (hd : 0 < d) : BijOn (mm ω x c d) H (ball 0 1) := by
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.1 (by rw [hω]; exact one_ne_zero)
  refine ⟨fun w hw => mm_ball hω hd hw, (mm_inj hω hd).mono fun w (hw : 0 < w.im) => show 0 ≤ w.im from hw.le, fun z hz => ?_⟩
  have h1 := yy_pos hω hz
  have h2 := mv_den (x := x) (c := c) hd h1
  refine ⟨mv x c d (yy ω z), ?_, ?_⟩
  · change 0 < (mv x c d (yy ω z)).im
    rw [mv_im]
    exact div_pos (mul_pos hd h1) (Complex.normSq_pos.2 h2)
  · have hz1 : z ≠ ω := fun h => by
      rw [mem_ball_zero_iff, h, hω] at hz
      exact lt_irrefl _ hz
    change mm ω x c d (mv x c d (yy ω z)) = z
    rw [mm_mv hd h2, cay_yy hω0 hz1]

end IGBlueprint.Lib.N28_2P5
