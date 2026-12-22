import IGBlueprint.Lib.N27_5ExitFamily
import IGBlueprint.Lib.N5_4ShearedPrefix
import IGBlueprint.Lib.N1_2Axis
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N37_3MushParams

/-!
# A cap nest around a simple arc from the origin

A simple arc leaving `0` into the half-plane, inside an open set, is the
beginning of an arc of a mapped sheared cap nest whose outer cap stays in the
open set.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology Complex
open scoped ComplexConjugate
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib N5_4 N37_3Mu N4_3Rep

/-- The cut plane on which the square root of the half disk map is holomorphic. -/
def famDom : Set ℂ := (fun z : ℂ => 1+z) ⁻¹' slitPlane

/-- The outer cap of the nest with rational parameters `p`. -/
def famCap (p : ℚ × ℚ × ℕ × ℕ) : Cap :=
  tCap (p.1 : ℝ) ((p.2.1 : ℝ) / p.2.2.1) (p.2.2.2 : ℝ) ((p.2.2.1 : ℝ) + 2)

/-- The square root on the closed upper half-plane, continuous everywhere. -/
def upSqrt (w : ℂ) : ℂ := ⟨Real.sqrt ((‖w‖ + w.re)/2), Real.sqrt ((‖w‖ - w.re)/2)⟩

theorem continuous_upSqrt : Continuous upSqrt := by
  have e : upSqrt = fun w => (Real.sqrt ((‖w‖ + w.re)/2) : ℂ) +
      (Real.sqrt ((‖w‖ - w.re)/2) : ℂ) * I := by
    funext w
    exact Complex.ext (by simp [upSqrt]) (by simp [upSqrt])
  rw [e]
  fun_prop

theorem upSqrt_norm_sq (w : ℂ) : normSq (upSqrt w) = ‖w‖ := by
  have h := abs_le.1 (abs_re_le_norm w)
  rw [normSq_apply]
  simp only [upSqrt]
  rw [Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt (by linarith)]
  ring

theorem upSqrt_sq {w : ℂ} (hw : 0 ≤ w.im) : upSqrt w ^ 2 = w := by
  have h := abs_le.1 (abs_re_le_norm w)
  have h1 : 0 ≤ (‖w‖ + w.re)/2 := by linarith
  have h2 : 0 ≤ (‖w‖ - w.re)/2 := by linarith
  have h3 : Real.sqrt ((‖w‖ + w.re)/2) * Real.sqrt ((‖w‖ - w.re)/2) = w.im/2 := by
    rw [← Real.sqrt_mul h1, Real.sqrt_eq_iff_mul_self_eq (mul_nonneg h1 h2) (by linarith)]
    have h4 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]; ring
    linear_combination (1/4 : ℝ) * h4
  rw [sq]
  apply Complex.ext
  · rw [mul_re]
    simp only [upSqrt]
    rw [Real.mul_self_sqrt h1, Real.mul_self_sqrt h2]
    ring
  · rw [mul_im]
    simp only [upSqrt]
    rw [mul_comm (Real.sqrt ((‖w‖ - w.re)/2)), h3]
    ring

theorem upSqrt_re_nonneg (w : ℂ) : 0 ≤ (upSqrt w).re := Real.sqrt_nonneg _

theorem upSqrt_add_one_ne (w : ℂ) : upSqrt w + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [add_re, one_re, zero_re] at this
  linarith [upSqrt_re_nonneg w]

/-- The map of the half-plane onto the upper half disk, through `upSqrt`. -/
def halfDiskMap (z : ℂ) : ℂ := (upSqrt (1+z) - 1) / (upSqrt (1+z) + 1)

theorem continuous_halfDiskMap : Continuous halfDiskMap :=
  ((continuous_upSqrt.comp (continuous_const.add continuous_id)).sub continuous_const).div
    ((continuous_upSqrt.comp (continuous_const.add continuous_id)).add continuous_const)
    fun _ => upSqrt_add_one_ne _

theorem halfDiskMap_zero : halfDiskMap 0 = 0 := by
  have h : upSqrt 1 = 1 := by
    apply Complex.ext <;> norm_num [upSqrt]
  simp [halfDiskMap, h]

theorem halfDiskMap_tendsto : Tendsto halfDiskMap (cocompact ℂ) (𝓝 1) := by
  have e : halfDiskMap = fun z => 1 - 2 * (upSqrt (1+z) + 1)⁻¹ := by
    funext z
    have h := upSqrt_add_one_ne (1+z)
    unfold halfDiskMap
    field_simp
    ring
  have h1 : Tendsto (fun z : ℂ => ‖upSqrt (1+z) + 1‖) (cocompact ℂ) atTop := by
    have h2 : Tendsto (fun z : ℂ => Real.sqrt (‖z‖ - 1) - 1) (cocompact ℂ) atTop := by
      refine tendsto_atTop_add_const_right _ _ (Real.tendsto_sqrt_atTop.comp ?_)
      exact tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop
    refine tendsto_atTop_mono (fun z => ?_) h2
    have h3 : ‖upSqrt (1+z)‖ = Real.sqrt ‖1+z‖ := by
      rw [← upSqrt_norm_sq (1+z), Complex.norm_def]
    have h4 : ‖z‖ - 1 ≤ ‖1+z‖ := by
      have := norm_sub_le (1+z) 1
      rw [add_sub_cancel_left, norm_one] at this
      linarith
    have h5 : ‖upSqrt (1+z)‖ - 1 ≤ ‖upSqrt (1+z) + 1‖ := by
      have := norm_sub_le (upSqrt (1+z) + 1) 1
      rw [add_sub_cancel_right, norm_one] at this
      linarith
    exact le_trans (by rw [h3]; linarith [Real.sqrt_le_sqrt h4]) h5
  have h6 : Tendsto (fun z : ℂ => (upSqrt (1+z) + 1)⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_inv]
    exact h1.inv_tendsto_atTop
  rw [e]
  simpa using tendsto_const_nhds.sub (h6.const_mul 2)

theorem halfDiskMap_inj : InjOn halfDiskMap {z | 0 ≤ z.im} := by
  intro x hx y hy h
  have hx' : 0 ≤ (1+x).im := by simpa using hx
  have hy' : 0 ≤ (1+y).im := by simpa using hy
  have h1 : upSqrt (1+x) = upSqrt (1+y) := by
    unfold halfDiskMap at h
    rw [div_eq_div_iff (upSqrt_add_one_ne _) (upSqrt_add_one_ne _)] at h
    linear_combination (1/2 : ℂ) * h
  have h2 := congrArg (· ^ 2) h1
  simp only [upSqrt_sq hx', upSqrt_sq hy'] at h2
  exact add_left_cancel h2

theorem halfDiskMap_ne_one (z : ℂ) : halfDiskMap z ≠ 1 := by
  intro h
  unfold halfDiskMap at h
  rw [div_eq_one_iff_eq (upSqrt_add_one_ne _)] at h
  have h2 : (-1:ℂ) = 1 := by linear_combination h
  norm_num at h2

/-- The holomorphic version on the slit plane. -/
def slitMap (z : ℂ) : ℂ := ((1+z) ^ (2⁻¹:ℂ) - 1) / ((1+z) ^ (2⁻¹:ℂ) + 1)

theorem root_sq (w : ℂ) : (w ^ (2⁻¹:ℂ)) ^ 2 = w := by
  simpa using Complex.cpow_nat_inv_pow w (n := 2) two_ne_zero

theorem root_re {w : ℂ} (hw : w ∈ slitPlane) : 0 < (w ^ (2⁻¹:ℂ)).re := by
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  rw [cpow_def_of_ne_zero hw0, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h1 := neg_pi_lt_arg w
  have h2 : w.arg < Real.pi := lt_of_le_of_ne (arg_le_pi w) (slitPlane_arg_ne_pi hw)
  have e : (log w * 2⁻¹).im = w.arg / 2 := by
    rw [show (2⁻¹:ℂ) = ((2⁻¹:ℝ):ℂ) by push_cast; ring, mul_comm, im_ofReal_mul, log_im]
    ring
  rw [e]
  constructor <;> linarith

theorem root_im {w : ℂ} (hw : 0 ≤ w.im) : 0 ≤ (w ^ (2⁻¹:ℂ)).im := by
  by_cases hw0 : w = 0
  · rw [hw0, zero_cpow (by norm_num)]; simp
  rw [cpow_def_of_ne_zero hw0, exp_im]
  have h1 := arg_nonneg_iff.2 hw
  have h2 := arg_le_pi w
  have e : (log w * 2⁻¹).im = w.arg / 2 := by
    rw [show (2⁻¹:ℂ) = ((2⁻¹:ℝ):ℂ) by push_cast; ring, mul_comm, im_ofReal_mul, log_im]
    ring
  rw [e]
  exact mul_nonneg (Real.exp_pos _).le
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))

theorem root_re_nonneg (w : ℂ) : 0 ≤ (w ^ (2⁻¹:ℂ)).re := by
  by_cases hw0 : w = 0
  · rw [hw0, zero_cpow (by norm_num)]; simp
  rw [cpow_def_of_ne_zero hw0, exp_re]
  have h1 := neg_pi_lt_arg w
  have h2 := arg_le_pi w
  have e : (log w * 2⁻¹).im = w.arg / 2 := by
    rw [show (2⁻¹:ℂ) = ((2⁻¹:ℝ):ℂ) by push_cast; ring, mul_comm, im_ofReal_mul, log_im]
    ring
  rw [e]
  exact mul_nonneg (Real.exp_pos _).le
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)

theorem root_eq_upSqrt {w : ℂ} (hw : 0 ≤ w.im) : w ^ (2⁻¹:ℂ) = upSqrt w := by
  have h : (w ^ (2⁻¹:ℂ) - upSqrt w) * (w ^ (2⁻¹:ℂ) + upSqrt w) = 0 := by
    linear_combination root_sq w - upSqrt_sq hw
  rcases mul_eq_zero.1 h with h | h
  · exact sub_eq_zero.1 h
  · have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    rw [add_re, zero_re] at hr
    rw [add_im, zero_im] at hi
    have h1 := root_re_nonneg w
    have h2 := upSqrt_re_nonneg w
    have h3 := root_im hw
    have h4 : 0 ≤ (upSqrt w).im := Real.sqrt_nonneg _
    exact Complex.ext (by linarith) (by linarith)

theorem slitMap_eq {z : ℂ} (hz : 0 ≤ z.im) : slitMap z = halfDiskMap z := by
  unfold slitMap halfDiskMap
  rw [root_eq_upSqrt (by simpa using hz)]

theorem root_add_one_ne (w : ℂ) : w ^ (2⁻¹:ℂ) + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [add_re, one_re, zero_re] at this
  linarith [root_re_nonneg w]

theorem slitMap_mem_ball {z : ℂ} (hz : 1+z ∈ slitPlane) : slitMap z ∈ ball (0:ℂ) 1 := by
  set c := (1+z) ^ (2⁻¹:ℂ) with hc
  have hre : 0 < c.re := root_re hz
  have hne : c + 1 ≠ 0 := root_add_one_ne _
  rw [mem_ball_zero_iff]
  change ‖(c - 1) / (c + 1)‖ < 1
  rw [norm_div, div_lt_one (norm_pos_iff.2 hne), Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_lt_sqrt (normSq_nonneg _) ?_
  simp only [normSq_apply, sub_re, add_re, one_re, sub_im, add_im, one_im]
  nlinarith

theorem slitMap_im (z : ℂ) : (slitMap z).im =
    2 * ((1+z) ^ (2⁻¹:ℂ)).im / normSq ((1+z) ^ (2⁻¹:ℂ) + 1) := by
  unfold slitMap
  rw [div_im]
  simp only [sub_re, add_re, one_re, sub_im, add_im, one_im]
  ring

def slitLog (z : ℂ) : ℂ := -(log (1+z) / 2) - 2 * log ((1+z) ^ (2⁻¹:ℂ) + 1)

/-- The chart of the nests over the domain `F`. -/
def famQ (F : FamIndex) : ℂ → ℂ := famPsi F ∘ slitMap

/-- The argument of the derivative of that chart. -/
def famA (F : FamIndex) : ℂ → ℝ := fun z => (famLog F (slitMap z) + slitLog z).im

theorem hasDerivAt_slitMap {z : ℂ} (hz : 1+z ∈ slitPlane) :
    HasDerivAt slitMap (exp (slitLog z)) z := by
  have hz0 : 1+z ≠ 0 := slitPlane_ne_zero hz
  set c := (1+z) ^ (2⁻¹:ℂ) with hc
  have hc2 : c^2 = 1+z := root_sq _
  have hc0 : c ≠ 0 := fun h => by rw [h] at hc2; exact hz0 (by simpa using hc2.symm)
  have hc1 : c + 1 ≠ 0 := root_add_one_ne _
  have hcd : HasDerivAt (fun x => (1+x) ^ (2⁻¹:ℂ)) (1/(2*c)) z := by
    have h := ((hasDerivAt_id z).const_add 1).cpow_const (c := (2⁻¹:ℂ)) hz
    have e : (2⁻¹:ℂ) * (1 + id z) ^ ((2⁻¹:ℂ) - 1) * 1 = 1/(2*c) := by
      rw [id_eq, cpow_sub _ _ hz0, cpow_one, ← hc]
      field_simp
      linear_combination hc2
    rw [e] at h
    exact h
  have h := (hcd.sub_const 1).div (hcd.add_const 1) hc1
  have e : exp (slitLog z) = (1/(2*c) * (c+1) - (c-1) * (1/(2*c))) / (c+1)^2 := by
    have h1 : exp (log (1+z) / 2) = c := by
      rw [hc, cpow_def_of_ne_zero hz0, div_eq_mul_inv]
    have h2 : exp (2 * log (c+1)) = (c+1)^2 := by
      rw [two_mul, exp_add, exp_log hc1, sq]
    unfold slitLog
    rw [← hc, exp_sub, exp_neg, h1, h2]
    field_simp
    ring
  rw [e]
  exact h

theorem continuousAt_slitLog {z : ℂ} (hz : 1+z ∈ slitPlane) : ContinuousAt slitLog z := by
  have h1 : ContinuousAt (fun x : ℂ => 1+x) z := by fun_prop
  have h2 : ContinuousAt (fun x : ℂ => (1+x) ^ (2⁻¹:ℂ) + 1) z :=
    (h1.cpow continuousAt_const hz).add continuousAt_const
  have h3 : (1+z) ^ (2⁻¹:ℂ) + 1 ∈ slitPlane := by
    refine Or.inl ?_
    rw [add_re, one_re]
    linarith [root_re_nonneg (1+z)]
  exact ((h1.clog hz).div_const 2).neg.sub (continuousAt_const.mul (h2.clog h3))

def upperDisk : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}

/-- The sphere version of `halfDiskMap`. -/
def halfDiskSphere : SphereMap := fun p => p.elim (pt 1) (fun z => pt (halfDiskMap z))

theorem continuous_halfDiskSphere : Continuous halfDiskSphere := by
  have hc : Continuous fun z => pt (halfDiskMap z) :=
    OnePoint.continuous_coe.comp continuous_halfDiskMap
  have ht : Tendsto (fun z => pt (halfDiskMap z)) (coclosedCompact ℂ) (𝓝 (pt 1)) := by
    rw [coclosedCompact_eq_cocompact]
    exact (OnePoint.continuous_coe.tendsto 1).comp halfDiskMap_tendsto
  exact (OnePoint.continuousMapMk ⟨_, hc⟩ (pt 1) ht).continuous

theorem closure_half_cases {x : Sph} (hx : x ∈ closure half) :
    x = pole ∨ ∃ z : ℂ, 0 ≤ z.im ∧ x = pt z := by
  induction x using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z =>
    refine Or.inr ⟨z, ?_, rfl⟩
    have h : z ∈ closure H := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      exact hx
    exact closure_minimal (s := H) (t := {z : ℂ | 0 ≤ z.im})
      (fun w (hw : 0 < w.im) => hw.le) (isClosed_le continuous_const continuous_im) h

theorem halfDiskSphere_inj : InjOn halfDiskSphere (closure half) := by
  intro x hx y hy h
  rcases closure_half_cases hx with rfl | ⟨a, ha, rfl⟩ <;>
    rcases closure_half_cases hy with rfl | ⟨b, hb, rfl⟩
  · rfl
  · exact absurd (OnePoint.coe_injective h).symm (halfDiskMap_ne_one b)
  · exact absurd (OnePoint.coe_injective h) (halfDiskMap_ne_one a)
  · rw [halfDiskMap_inj ha hb (OnePoint.coe_injective h)]

theorem isConformal_halfDisk :
    IsConformalBijection (localCoord halfDiskSphere) H upperDisk := by
  have e : localCoord halfDiskSphere = halfDiskMap := rfl
  rw [e]
  have hH : ∀ z ∈ H, 1+z ∈ slitPlane := fun z (hz : 0 < z.im) =>
    Or.inr (by simpa using hz.ne')
  have hmaps : ∀ z ∈ H, halfDiskMap z ∈ upperDisk := by
    intro z (hz : 0 < z.im)
    rw [← slitMap_eq hz.le]
    refine ⟨mem_ball_zero_iff.1 (slitMap_mem_ball (hH z hz)), ?_⟩
    rw [slitMap_im]
    have h1 := root_im (w := 1+z) (by simpa using hz.le)
    have h2 : ((1+z) ^ (2⁻¹:ℂ)).im ≠ 0 := by
      intro h
      have h3 := congrArg Complex.im (root_sq (1+z))
      rw [sq, mul_im, h] at h3
      simp at h3
      exact hz.ne' h3.symm
    exact div_pos (by linarith [lt_of_le_of_ne h1 h2.symm])
      (normSq_pos.2 (root_add_one_ne _))
  refine ⟨?_, hmaps, halfDiskMap_inj.mono fun z (hz : 0 < z.im) => hz.le, ?_⟩
  · intro z hz
    refine (hasDerivAt_slitMap (hH z hz)).differentiableAt.differentiableWithinAt.congr
      (fun w (hw : 0 < w.im) => (slitMap_eq hw.le).symm) (slitMap_eq (le_of_lt hz)).symm
  · rintro w ⟨hw1, hw2⟩
    have hw1' : (1:ℂ) - w ≠ 0 := by
      intro h
      rw [← sub_eq_zero.1 h, norm_one] at hw1
      exact lt_irrefl _ hw1
    set s := (1+w)/(1-w) with hs
    have hN : 0 < normSq (1-w) := normSq_pos.2 hw1'
    have hlt : normSq w < 1 := by
      rw [normSq_eq_norm_sq]
      nlinarith [norm_nonneg w]
    have hsre : 0 < s.re := by
      rw [hs, div_re, ← add_div]
      refine div_pos ?_ hN
      simp only [add_re, sub_re, one_re, add_im, sub_im, one_im]
      rw [normSq_apply] at hlt
      nlinarith
    have hsim : 0 < s.im := by
      rw [hs, div_im, div_sub_div_same]
      refine div_pos ?_ hN
      simp only [add_re, sub_re, one_re, add_im, sub_im, one_im]
      nlinarith
    have hz : 0 < (s^2 - 1).im := by
      rw [sub_im, one_im, sub_zero, sq, mul_im]
      nlinarith [mul_pos hsre hsim]
    refine ⟨s^2 - 1, hz, ?_⟩
    have h1 : (1:ℂ) + (s^2 - 1) = s^2 := by ring
    have h2 : upSqrt (s^2) = s := by
      have h3 : 0 ≤ (s^2).im := by
        rw [sq, mul_im]; nlinarith [mul_pos hsre hsim]
      have h4 : (upSqrt (s^2) - s) * (upSqrt (s^2) + s) = 0 := by
        linear_combination upSqrt_sq h3
      rcases mul_eq_zero.1 h4 with h | h
      · exact sub_eq_zero.1 h
      · have h5 := congrArg Complex.re h
        rw [add_re, zero_re] at h5
        linarith [upSqrt_re_nonneg (s^2)]
    unfold halfDiskMap
    rw [h1, h2, hs]
    field_simp
    ring

theorem halfDiskSphere_image :
    halfDiskSphere '' closure half = pt '' closure upperDisk := by
  have h1 : halfDiskSphere '' half = pt '' upperDisk := by
    have h2 := isConformal_halfDisk.2.image_eq
    rw [← h2, half, image_image, image_image]
    rfl
  have hc : IsClosedMap halfDiskSphere := continuous_halfDiskSphere.isClosedMap
  rw [← hc.closure_image_eq_of_continuous continuous_halfDiskSphere, h1]
  have hV : IsCompact (closure upperDisk) := by
    refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
    have h : upperDisk ⊆ ball (0:ℂ) 1 := fun z hz => mem_ball_zero_iff.2 hz.1
    exact (isBounded_ball.subset h).closure
  refine Subset.antisymm (closure_minimal (image_mono subset_closure)
    (hV.image OnePoint.continuous_coe).isClosed) ?_
  exact image_closure_subset_closure_image OnePoint.continuous_coe

/-- The nest around the arc. -/
theorem exists_arc_nest {γ : ℝ → ℂ} {T u : ℝ} (hγc : ContinuousOn γ (Icc 0 T))
    (hγi : InjOn γ (Icc 0 T)) (h0 : γ 0 = 0) (hH : ∀ t ∈ Ioc 0 T, γ t ∈ H)
    (hu : 0 ≤ u) (huT : u < T) {O : Set ℂ} (hO : IsOpen O) (hγO : ∀ t ∈ Icc 0 T, γ t ∈ O) :
    ∃ (F : FamIndex) (p : ℚ × ℚ × ℕ × ℕ), (0:ℂ) ∈ famU F ∧ (pNest p).valid ∧
      0 < (p.2.1 : ℝ) / p.2.2.1 ∧ (0:ℝ) < p.2.2.1 ∧
      |(p.1 : ℝ)| < (p.2.1 : ℝ) / p.2.2.1 * p.2.2.1 ∧ DifferentiableOn ℂ (famQ F) famDom ∧
      closure (points (famCap p).inside) ⊆ famDom ∧
      InjOn (famQ F) (closure (points (famCap p).inside)) ∧
      MapsTo (famQ F) H H ∧ famQ F 0 = 0 ∧
      (∀ t ∈ (famCap p).flat, (famQ F t).im = 0) ∧
      StrictMonoOn (fun t : ℝ => (famQ F t).re) (famCap p).flat ∧
      (∀ t ∈ (famCap p).flat, ∃ c : ℝ, 0 < c ∧ deriv (famQ F) t = (c:ℂ)) ∧
      (∀ z ∈ closure (points (famCap p).inside), famQ F z ∈ O) ∧
      Lift H (famQ F) (famA F) ∧
      (∀ t ∈ (famCap p).flat, Tendsto (famA F) (𝓝[H] (t:ℂ)) (𝓝 0)) ∧
      (famCap p).flat ⊆ Ioo (-(1/2)) (1/2) ∧
      ∀ t ∈ Icc 0 u, pt (γ t) ∉ atInfinity (famQ F) '' (pNest p).inner.edge.trace := by
  have hT : 0 < T := hu.trans_lt huT
  have him : ∀ t ∈ Icc 0 T, 0 ≤ (γ t).im := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · rw [h0]; simp
    · exact (show 0 < (γ t).im from hH t ⟨h, ht.2⟩).le
  -- the doubled arc
  set g : ℝ → ℂ := fun x => if 0 ≤ x then γ x else conj (γ (-x)) with hg
  have hgp : ∀ x, 0 ≤ x → g x = γ x := fun x hx => if_pos hx
  have hgn : ∀ x, x ≤ 0 → g x = conj (γ (-x)) := by
    intro x hx
    rcases hx.eq_or_lt with rfl | h
    · rw [hgp 0 le_rfl, neg_zero, h0, map_zero]
    · exact if_neg (not_le.2 h)
  have hgc : ContinuousOn g (Icc (-T) T) := by
    rw [← Icc_union_Icc_eq_Icc (neg_nonpos.2 hT.le) hT.le]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine ContinuousOn.congr (f := fun x => conj (γ (-x))) ?_ fun x hx => hgn x hx.2
      exact continuous_conj.comp_continuousOn (hγc.comp continuous_neg.continuousOn
        fun x hx => ⟨neg_nonneg.2 hx.2, by linarith [hx.1]⟩)
    · exact (hγc.congr fun x hx => hgp x hx.1)
  have hgim : ∀ x ∈ Icc (-T) T, (0 < x → 0 < (g x).im) ∧ (x < 0 → (g x).im < 0) ∧
      (x = 0 → g x = 0) := by
    intro x hx
    refine ⟨fun h => ?_, fun h => ?_, fun h => by rw [h, hgp 0 le_rfl, h0]⟩
    · rw [hgp x h.le]
      exact hH x ⟨h, hx.2⟩
    · rw [hgn x h.le, conj_im, neg_neg_iff_pos]
      exact hH (-x) ⟨neg_pos.2 h, by linarith [hx.1]⟩
  have hgi : InjOn g (Icc (-T) T) := by
    intro x hx y hy h
    have hsign : ∀ x ∈ Icc (-T) T, ∀ y ∈ Icc (-T) T, g x = g y → 0 ≤ x → 0 ≤ y := by
      intro x hx y hy h hx0
      by_contra! hy0
      have h1 := (hgim y hy).2.1 hy0
      rw [← h, hgp x hx0] at h1
      exact absurd (him x ⟨hx0, hx.2⟩) (not_le.2 h1)
    by_cases hx0 : 0 ≤ x
    · have hy0 := hsign x hx y hy h hx0
      rw [hgp x hx0, hgp y hy0] at h
      exact hγi ⟨hx0, hx.2⟩ ⟨hy0, hy.2⟩ h
    · have hy0 : ¬ 0 ≤ y := fun hy0 => hx0 (hsign y hy x hx h.symm hy0)
      rw [hgn x (not_le.1 hx0).le, hgn y (not_le.1 hy0).le] at h
      have h' := hγi ⟨by linarith [not_le.1 hx0], by linarith [hx.1]⟩
        ⟨by linarith [not_le.1 hy0], by linarith [hy.1]⟩ (star_injective h)
      linarith
  set w : ℝ → ℂ := fun τ => g ((2*τ - 1) * T) with hw
  have hmapw : ∀ τ ∈ Icc (0:ℝ) 1, (2*τ - 1) * T ∈ Icc (-T) T := by
    intro τ hτ
    constructor <;> nlinarith [hτ.1, hτ.2]
  have hwc : ContinuousOn w (Icc 0 1) := hgc.comp (by fun_prop : Continuous _).continuousOn hmapw
  have hwi : InjOn w (Icc 0 1) := by
    intro x hx y hy h
    have h' := mul_right_cancel₀ hT.ne' (hgi (hmapw x hx) (hmapw y hy) h)
    linarith
  set T1 := (u + T)/2 with hT1
  have hT10 : 0 < T1 := by rw [hT1]; linarith
  have huT1 : u ≤ T1 := by rw [hT1]; linarith
  have hT1T : T1 < T := by rw [hT1]; linarith
  set K := g '' Icc (-T1) T1 with hK
  have hsub : Icc (-T1) T1 ⊆ Icc (-T) T := Icc_subset_Icc (by linarith) hT1T.le
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn (hgc.mono hsub)
  have hKp : IsPreconnected K := isPreconnected_Icc.image _ (hgc.mono hsub)
  have hK0 : (0:ℂ) ∈ K := ⟨0, ⟨by linarith, hT10.le⟩, by rw [hgp 0 le_rfl, h0]⟩
  have hKw : K ⊆ arcInt w := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(x/T + 1)/2, ?_, ?_⟩
    · have h1 : -1 < x/T := by rw [lt_div_iff₀ hT]; linarith [hx.1]
      have h2 : x/T < 1 := by rw [div_lt_one hT]; linarith [hx.2]
      constructor <;> linarith
    · change g _ = g x
      congr 1
      field_simp
      ring
  have hKs : ∀ z ∈ K, conj z ∈ K := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
    rcases le_total 0 x with h | h
    · rw [hgn (-x) (neg_nonpos.2 h), neg_neg, hgp x h]
    · rw [hgp (-x) (neg_nonneg.2 h), hgn x h, Complex.conj_conj]
  set O' : Set ℂ := (fun z : ℂ => (z.re : ℂ) + (|z.im| : ℝ) * I) ⁻¹' O with hO'
  have hO'o : IsOpen O' := hO.preimage (by fun_prop)
  have hfold : ∀ z : ℂ, 0 ≤ z.im → (z.re : ℂ) + (|z.im| : ℝ) * I = z := fun z hz => by
    rw [abs_of_nonneg hz, re_add_im]
  have hKO : K ⊆ O' := by
    rintro _ ⟨x, hx, rfl⟩
    have hxT := hsub hx
    rcases le_total 0 x with h | h
    · rw [hO', mem_preimage, hgp x h, hfold _ (him x ⟨h, hxT.2⟩)]
      exact hγO x ⟨h, hxT.2⟩
    · have hmem : -x ∈ Icc 0 T := ⟨neg_nonneg.2 h, by linarith [hxT.1]⟩
      rw [hO', mem_preimage, hgn x h, conj_re, conj_im, abs_neg, abs_of_nonneg (him _ hmem),
        re_add_im]
      exact hγO _ hmem
  obtain ⟨Ω0, hΩ0o, -, -, hKΩ0, hΩ0O, -, hΩ0s, hΩ0e⟩ :=
    exists_symm_sc_nbhd hwc hwi hKc hKp hK0 hKw hKs hO'o hKO
  obtain ⟨F, hF0, hKΩ, hFΩ⟩ := exists_fam hΩ0o hΩ0e hΩ0s hKc hKp hK0 hKs hKΩ0
  have hΩO : famSet F ⊆ O' := hFΩ.trans hΩ0O
  set Ω := famSet F with hΩdef
  obtain ⟨φ, hφ⟩ := famChart_famPsi hF0
  set ψ := famPsi F with hψdef
  obtain ⟨hψd, hψb, hφc, hφm, hψφ, hφψ, hψ0, hre, hdim, hψs⟩ := hφ
  obtain ⟨hreal, hmono, hup, hLd, hL, hLr⟩ := fam_real hF0
  set L := famLog F with hLdef
  -- the arc in the upper half disk
  have hγK : ∀ t ∈ Icc 0 T1, γ t ∈ Ω := fun t ht =>
    hKΩ ⟨t, ⟨by linarith [ht.1], ht.2⟩, hgp t ht.1⟩
  have hφ0 : φ 0 = 0 := by
    have h := hφψ 0 (mem_ball_self one_pos)
    rwa [hψ0] at h
  have hball : ∀ z ∈ ball (0:ℂ) 1, conj z ∈ ball (0:ℂ) 1 := fun z hz => by simpa using hz
  have hφup : ∀ t ∈ Ioc 0 T1, φ (γ t) ∈ upperDisk := by
    intro t ht
    have htT : t ∈ Ioc 0 T := ⟨ht.1, ht.2.trans hT1T.le⟩
    have hz := hγK t ⟨ht.1.le, ht.2⟩
    have hm := hφm hz
    refine ⟨mem_ball_zero_iff.1 hm, ?_⟩
    have hγim : 0 < (γ t).im := hH t htT
    have hψz := hψφ _ hz
    rcases lt_trichotomy (φ (γ t)).im 0 with h | h | h
    · have h1 := hup _ (hball _ hm) (by rw [conj_im]; linarith)
      change 0 < (ψ (conj (φ (γ t)))).im at h1
      rw [hψs _ hm, hψz, conj_im] at h1
      linarith
    · have h1 : conj (φ (γ t)) = φ (γ t) := Complex.conj_eq_iff_im.2 h
      have h2 := hψs _ hm
      rw [h1, hψz] at h2
      have h3 := Complex.conj_eq_iff_im.1 h2.symm
      linarith
    · exact h
  set γ' : ℝ → Sph := fun s => pt (φ (γ (T1 * s))) with hγ'
  have hmapT : ∀ s ∈ unitInterval, T1 * s ∈ Icc 0 T1 := fun s hs =>
    ⟨mul_nonneg hT10.le hs.1, mul_le_of_le_one_right hT10.le hs.2⟩
  have hsubT : Icc 0 T1 ⊆ Icc 0 T := Icc_subset_Icc_right hT1T.le
  have hγ'c : ContinuousOn γ' unitInterval := by
    refine OnePoint.continuous_coe.comp_continuousOn (hφc.comp ?_ fun s hs => hγK _ (hmapT s hs))
    exact (hγc.mono hsubT).comp (by fun_prop : Continuous _).continuousOn hmapT
  have hγ'i : InjOn γ' unitInterval := by
    intro x hx y hy h
    have h1 := congrArg ψ (OnePoint.coe_injective h)
    rw [hψφ _ (hγK _ (hmapT x hx)), hψφ _ (hγK _ (hmapT y hy))] at h1
    exact mul_left_cancel₀ hT10.ne' (hγi (hsubT (hmapT x hx)) (hsubT (hmapT y hy)) h1)
  set c := Curve.ofFun γ' with hcdef
  set P := N5_2.rawOf γ' with hPdef
  have hPi : Function.Injective P := fun x y h => Subtype.ext (hγ'i x.2 y.2
    (by rw [← N1_2.ofFun_spec hγ'c x, ← N1_2.ofFun_spec hγ'c y]; exact h))
  have hL0 := N4_5B.clock_pos hPi
  have hc : c = Curve.ofRaw P := N1_2.ofFun_eq_ofRaw (N1_2.ofFun_spec hγ'c)
  have hrun (x : unitInterval) : c.run (Phi P x) = γ' x := by
    rw [hc, N4_5B.run_Phi hPi]
    exact N1_2.ofFun_spec hγ'c x
  have hPhim : StrictMono (Phi P) := (Phi_mono P).strictMono_of_injective (N4_5B.Phi_inj hPi)
  have hfrac : ∀ t ∈ Icc 0 u, t/T1 ∈ unitInterval := fun t ht =>
    ⟨div_nonneg ht.1 hT10.le, (div_le_one hT10).2 (ht.2.trans huT1)⟩
  set A : unitInterval := ⟨u/T1, hfrac u ⟨hu, le_rfl⟩⟩ with hA
  set s : ℝ := (Phi P A : ℝ) with hs
  have hc0 : c.start = pt 0 := by
    rw [Curve.start, ← show (Phi P 0 : ℝ) = 0 from congrArg Subtype.val (Phi_zero P hL0), hrun]
    change pt (φ (γ (T1 * 0))) = pt 0
    rw [mul_zero, h0, hφ0]
  have hpre : ∀ x ∈ Ioc 0 s, c.run x ∈ pt '' upperDisk := by
    intro x hx
    have hx1 : x ∈ unitInterval := ⟨hx.1.le, hx.2.trans (Phi P A).2.2⟩
    obtain ⟨y, hy⟩ := Phi_surj P hL0 (⟨x, hx1⟩ : unitInterval)
    have hy0 : 0 < (y:ℝ) := by
      by_contra! h
      have h0y : y = 0 := Subtype.ext (le_antisymm h y.2.1)
      rw [h0y, Phi_zero P hL0] at hy
      exact hx.1.ne (congrArg Subtype.val hy)
    have hyA : y ≤ A := by
      rw [← hPhim.le_iff_le, hy]
      exact hx.2
    rw [show x = (Phi P y : ℝ) from (congrArg Subtype.val hy).symm, hrun]
    refine ⟨_, hφup (T1 * y) ⟨mul_pos hT10 hy0, ?_⟩, rfl⟩
    exact mul_le_of_le_one_right hT10.le y.2.2
  obtain ⟨p, hp, hAvoid⟩ := exists_sheared_prefix (G := halfDiskSphere) (V := upperDisk)
    (c := c) (s := s) (d := 1/2)
    (by change pt (halfDiskMap 0) = pt 0; rw [halfDiskMap_zero])
    continuous_halfDiskSphere.continuousOn halfDiskSphere_inj halfDiskSphere_image
    isConformal_halfDisk hc0 (Phi P A).2.1 (by norm_num) hpre (Phi P A).2.2
  obtain ⟨hNv, hflat⟩ := pNest_valid (I := Ioo (-(1/2 : ℝ)) (1/2)) (p := p)
    (by convert hp using 2 <;> norm_num)
  obtain ⟨hs0, hR, hm, -⟩ := hp
  set m : ℝ := (p.1 : ℝ) with hmdef
  set ε : ℝ := (p.2.1 : ℝ) / p.2.2.1 with hεdef
  set v : ℝ := (p.2.2.2 : ℝ) with hvdef
  set ρ : ℝ := (p.2.2.1 : ℝ) with hρdef
  have hρ : 0 < ρ := Nat.cast_pos.2 hR
  have hε : 0 < ε := div_pos hs0 hρ
  have hmε : |m| < ε * ρ := by rw [hεdef, div_mul_cancel₀ _ hρ.ne']; exact hm
  have hN : (tNest m ε v ρ).valid := hNv
  have hflat' : (tCap m ε v (ρ+2)).flat ⊆ Ioo (-(1/2)) (1/2) := hflat
  have hcl : ∀ z ∈ closure (points (tCap m ε v (ρ+2)).inside),
      0 < z.im ∨ z.im = 0 ∧ z.re ∈ (tCap m ε v (ρ+2)).flat := by
    intro z hz
    refine N37_3Mu.closure_pt (B := tCap m ε v (ρ+2)) hN.2.2.1 ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  set U : Set ℂ := (fun z => 1+z) ⁻¹' slitPlane with hUdef
  have hUo : IsOpen U := isOpen_slitPlane.preimage (by fun_prop)
  have hHU : H ⊆ U := fun z (hz : 0 < z.im) => Or.inr (by simpa using hz.ne')
  have hflatU : ∀ t ∈ (tCap m ε v (ρ+2)).flat, (t:ℂ) ∈ U := by
    intro t ht
    refine Or.inl ?_
    rw [add_re, one_re, ofReal_re]
    linarith [(hflat' ht).1]
  have hclU : closure (points (tCap m ε v (ρ+2)).inside) ⊆ U := by
    intro z hz
    rcases hcl z hz with h | ⟨h, hr⟩
    · exact hHU h
    · rw [show z = (z.re:ℂ) from Complex.ext (by simp) (by simp [h])]
      exact hflatU _ hr
  have hclim : ∀ z ∈ closure (points (tCap m ε v (ρ+2)).inside), 0 ≤ z.im := fun z hz => by
    rcases hcl z hz with h | ⟨h, -⟩
    exacts [h.le, h.ge]
  set q : ℂ → ℂ := ψ ∘ slitMap with hq
  have hqd1 : ∀ z ∈ U, HasDerivAt q (exp (L (slitMap z) + slitLog z)) z := by
    intro z hz
    have hb := slitMap_mem_ball hz
    have h1 := (hψd.differentiableAt (isOpen_ball.mem_nhds hb)).hasDerivAt
    have h2 := h1.comp z (hasDerivAt_slitMap hz)
    rwa [← hL _ hb, ← exp_add] at h2
  have hqd : DifferentiableOn ℂ q U := fun z hz =>
    (hqd1 z hz).differentiableAt.differentiableWithinAt
  have hsc : ContinuousOn slitMap U := fun z hz =>
    (hasDerivAt_slitMap hz).continuousAt.continuousWithinAt
  have hqH : MapsTo q H H := by
    intro z (hz : 0 < z.im)
    have h1 : slitMap z ∈ upperDisk := by
      rw [slitMap_eq hz.le]
      exact isConformal_halfDisk.2.mapsTo hz
    exact hup _ (mem_ball_zero_iff.2 h1.1) h1.2
  have hslit0 : slitMap 0 = 0 := by
    rw [slitMap_eq (by simp), halfDiskMap_zero]
  have hflatS : ∀ t ∈ (tCap m ε v (ρ+2)).flat,
      ∃ r ∈ Ioo (-1:ℝ) 1, slitMap t = (r:ℂ) := by
    intro t ht
    have hb := slitMap_mem_ball (hflatU t ht)
    have him0 : (slitMap t).im = 0 := by
      rw [slitMap_im]
      have h1 : ((1+(t:ℂ)) ^ (2⁻¹:ℂ)).im = 0 := by
        have h2 : (1:ℂ)+(t:ℂ) = ((1+t : ℝ) : ℂ) := by push_cast; ring
        have h3 : 0 ≤ 1+t := by linarith [(hflat' ht).1]
        rw [h2, show (2⁻¹:ℂ) = ((2⁻¹:ℝ):ℂ) by push_cast; ring, ← ofReal_cpow h3, ofReal_im]
      rw [h1, mul_zero, zero_div]
    have e : slitMap t = ((slitMap t).re : ℂ) := Complex.ext (by simp) (by simp [him0])
    refine ⟨(slitMap t).re, ?_, e⟩
    have h := mem_ball_zero_iff.1 hb
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h
    exact h
  have hslitmono : StrictMonoOn (fun t : ℝ => (slitMap t).re) (tCap m ε v (ρ+2)).flat := by
    intro x hx y hy hxy
    have e : ∀ t ∈ (tCap m ε v (ρ+2)).flat,
        (slitMap t).re = (Real.sqrt (1+t) - 1)/(Real.sqrt (1+t) + 1) := by
      intro t ht
      have h2 : (1:ℂ)+(t:ℂ) = ((1+t : ℝ) : ℂ) := by push_cast; ring
      have h3 : 0 ≤ 1+t := by linarith [(hflat' ht).1]
      have h4 : slitMap t = (((Real.sqrt (1+t) - 1)/(Real.sqrt (1+t) + 1) : ℝ) : ℂ) := by
        unfold slitMap
        rw [h2, show (2⁻¹:ℂ) = ((2⁻¹:ℝ):ℂ) by push_cast; ring, ← ofReal_cpow h3,
          Real.sqrt_eq_rpow, one_div]
        push_cast
        ring
      rw [h4, ofReal_re]
    change (slitMap x).re < (slitMap y).re
    rw [e x hx, e y hy]
    have h1 : Real.sqrt (1+x) < Real.sqrt (1+y) :=
      Real.sqrt_lt_sqrt (by linarith [(hflat' hx).1]) (by linarith)
    have h2 := Real.sqrt_nonneg (1+x)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hqflat : ∀ t ∈ (tCap m ε v (ρ+2)).flat, (q t).im = 0 := by
    intro t ht
    obtain ⟨r, hr, e⟩ := hflatS t ht
    change (ψ (slitMap t)).im = 0
    rw [e]
    exact (hreal r hr).1
  have hslitinj : InjOn q (closure (points (tCap m ε v (ρ+2)).inside)) := by
    intro x hx y hy h
    have h1 := hψb.injOn (slitMap_mem_ball (hclU hx)) (slitMap_mem_ball (hclU hy)) h
    rw [slitMap_eq (hclim x hx), slitMap_eq (hclim y hy)] at h1
    exact halfDiskMap_inj (hclim x hx) (hclim y hy) h1
  have hqO : ∀ z ∈ closure (points (tCap m ε v (ρ+2)).inside), q z ∈ O := by
    intro z hz
    have hb := slitMap_mem_ball (hclU hz)
    have hΩz : q z ∈ Ω := hψb.mapsTo hb
    have him0 : 0 ≤ (q z).im := by
      rcases hcl z hz with h | ⟨h, hr⟩
      · exact (show 0 < (q z).im from hqH h).le
      · rw [show z = (z.re:ℂ) from Complex.ext (by simp) (by simp [h]), hqflat _ hr]
    have h := hΩO hΩz
    rwa [hO', mem_preimage, hfold _ him0] at h
  set a : ℂ → ℝ := fun z => (L (slitMap z) + slitLog z).im with ha
  have hac : ∀ z ∈ U, ContinuousAt a z := by
    intro z hz
    have hb := slitMap_mem_ball hz
    exact continuous_im.continuousAt.comp (((hLd.differentiableAt
      (isOpen_ball.mem_nhds hb)).continuousAt.comp (hasDerivAt_slitMap hz).continuousAt).add
      (continuousAt_slitLog hz))
  have hlift : Lift H q a := by
    refine ⟨fun z hz => (hac z (hHU hz)).continuousWithinAt, fun z hz => ?_⟩
    rw [(hqd1 z (hHU hz)).deriv]
    refine ⟨exp_ne_zero _, ?_⟩
    unfold cis
    rw [norm_exp, ofReal_exp, ← exp_add, re_add_im]
  have haflat : ∀ t ∈ (tCap m ε v (ρ+2)).flat, a t = 0 := by
    intro t ht
    obtain ⟨r, hr, e⟩ := hflatS t ht
    have h1 : (L (slitMap t)).im = 0 := by rw [e]; exact hLr r hr
    have h3 : 0 ≤ 1+t := by linarith [(hflat' ht).1]
    have h2 : (1:ℂ)+(t:ℂ) = ((1+t : ℝ) : ℂ) := by push_cast; ring
    have h4 : (slitLog t).im = 0 := by
      have h5 : (1+(t:ℂ)) ^ (2⁻¹:ℂ) + 1 = (((1+t) ^ (2⁻¹:ℝ) + 1 : ℝ) : ℂ) := by
        rw [h2, show (2⁻¹:ℂ) = ((2⁻¹:ℝ):ℂ) by push_cast; ring, ← ofReal_cpow h3]
        push_cast
        ring
      have h6 : 0 ≤ (1+t) ^ (2⁻¹:ℝ) + 1 := by
        have := Real.rpow_nonneg h3 (2⁻¹:ℝ)
        linarith
      unfold slitLog
      rw [h5, h2, ← ofReal_log h3, ← ofReal_log h6]
      simp [Complex.div_im]
    change (L (slitMap t) + slitLog t).im = 0
    rw [add_im, h1, h4, add_zero]
  refine ⟨F, p, hF0, hN, hε, hρ, hmε, hqd, hclU, hslitinj, hqH, ?_, hqflat, ?_,
    ?_, hqO, hlift, ?_, hflat', ?_⟩
  · change ψ (slitMap 0) = 0
    rw [hslit0, hψ0]
  · intro x hx y hy hxy
    obtain ⟨r, hr, e⟩ := hflatS x hx
    obtain ⟨r', hr', e'⟩ := hflatS y hy
    have h := hslitmono hx hy hxy
    change (ψ (slitMap x)).re < (ψ (slitMap y)).re
    change (slitMap x).re < (slitMap y).re at h
    rw [e, e', ofReal_re, ofReal_re] at h
    rw [e, e']
    exact hmono hr hr' h
  · intro t ht
    obtain ⟨r, hr, e⟩ := hflatS t ht
    have hd1 := hqd1 t (hflatU t ht)
    have hb := slitMap_mem_ball (hflatU t ht)
    have e1 : exp (L (slitMap t) + slitLog t) = (Real.exp (L (slitMap t) + slitLog t).re : ℂ) := by
      have h := haflat t ht
      change (L (slitMap t) + slitLog t).im = 0 at h
      rw [ofReal_exp]
      congr 1
      exact Complex.ext (by simp) (by rw [ofReal_im]; exact h)
    exact ⟨_, Real.exp_pos _, hd1.deriv.trans e1⟩
  · intro t ht
    have h := (hac t (hflatU t ht)).tendsto
    rw [haflat t ht] at h
    exact h.mono_left nhdsWithin_le_nhds
  · intro t ht ⟨x, hx, hxe⟩
    have htu : t ∈ Icc 0 T1 := ⟨ht.1, ht.2.trans huT1⟩
    -- the edge point is a finite point of the closed half-plane
    have hxH : x ∈ closure half := by
      have hin := hN.1
      have hfr := hin.2.2.2.2.2.2.1
      have h1 : x ∈ frontier (onSphere (tNest m ε v ρ).inner.inside) := by
        rw [hfr]; exact Or.inl hx
      have h2 : onSphere (tNest m ε v ρ).inner.inside ⊆ half := by
        obtain ⟨z0, -, hz0⟩ := hin.2.2.2.2.2.1
        rw [hz0]
        exact (connectedComponentIn_subset _ _).trans sdiff_subset
      exact closure_mono h2 (frontier_subset_closure h1)
    have hx2 : x ∈ closure (onSphere (tCap m ε v (ρ+2)).inside) := by
      have h1 : x ∈ closure (onSphere (tNest m ε v ρ).inner.inside) := by
        have hfr := hN.1.2.2.2.2.2.2.1
        exact frontier_subset_closure (by rw [hfr]; exact Or.inl hx)
      have h2 : onSphere (tNest m ε v ρ).inner.inside ⊆
          onSphere (tCap m ε v (ρ+2)).inside :=
        hN.2.2.2.1.2.2.1.trans hN.2.2.2.2.2.2.1
      exact closure_mono h2 h1
    rcases closure_half_cases hxH with rfl | ⟨z, hz, rfl⟩
    · exact hN.2.2.1.2.2.2.2.2.2.2 hx2
    have hzq : q z = γ t := OnePoint.coe_injective hxe
    have hzU : 1+z ∈ slitPlane := by
      refine hclU ?_
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      exact hx2
    have h1 : slitMap z = φ (γ t) := by
      have h2 := hφψ _ (slitMap_mem_ball hzU)
      rw [show ψ (slitMap z) = γ t from hzq] at h2
      exact h2.symm
    have h3 : (Phi P ⟨t/T1, hfrac t ht⟩ : ℝ) ∈ Icc 0 s := by
      refine ⟨(Phi P _).2.1, ?_⟩
      exact hPhim.monotone (show (⟨t/T1, hfrac t ht⟩ : unitInterval) ≤ A from
        div_le_div_of_nonneg_right ht.2 hT10.le)
    refine hAvoid _ h3 ⟨pt z, hx, ?_⟩
    rw [hrun]
    change pt (halfDiskMap z) = pt (φ (γ (T1 * (t/T1))))
    rw [mul_div_cancel₀ _ hT10.ne', ← slitMap_eq hz, h1]

end IGBlueprint.Lib.N27_5
