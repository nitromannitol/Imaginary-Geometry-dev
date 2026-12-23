import IGBlueprint.PlaneGrowth
import IGBlueprint.Lib.N24_3RadialAssembly
import IGBlueprint.Lib.KoebeChartUnique
import IGBlueprint.Lib.SphereTopology

/-!
The straight ray, a plane ray in closed form. With constant driving the radial Loewner maps
are conjugates of a dilation by the Koebe map `z ↦ z / (1+z)^2`, and the exterior maps of the
segments `[0, 4 e^s]` are `u ↦ e^s (1+u)^2 / u`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N78Ray
open IGBlueprint

/-! ### The Koebe map and its inverse -/

def kb (z : ℂ) : ℂ := z / (1+z)^2
def rt (x : ℂ) : ℂ := x ^ (2⁻¹ : ℂ)
def kinv (w : ℂ) : ℂ := (1 - rt (1-4*w)) / (1 + rt (1-4*w))

theorem rt_sq (x : ℂ) : rt x ^ 2 = x := Complex.cpow_nat_inv_pow x two_ne_zero

theorem rt_one : rt 1 = 1 := Complex.one_cpow _

theorem rt_re_pos {x : ℂ} (hx : x ∈ Complex.slitPlane) : 0 < (rt x).re := by
  have h0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  have h1 := Complex.neg_pi_lt_arg x
  have h2 : x.arg < π := lt_of_le_of_ne (Complex.arg_le_pi x) (Complex.slitPlane_arg_ne_pi hx)
  unfold rt
  rw [Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h3 : (Complex.log x * 2⁻¹).im = x.arg/2 := by
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.im_mul_ofReal, Complex.log_im]
    ring
  rw [h3]; exact ⟨by linarith, by linarith⟩

theorem rt_eq_of_sq {x y : ℂ} (hx : x ∈ Complex.slitPlane) (hy : 0 < y.re) (h : y^2 = x) :
    rt x = y := by
  have h1 : (rt x - y) * (rt x + y) = 0 := by linear_combination rt_sq x - h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact sub_eq_zero.1 h2
  · have := rt_re_pos hx
    have h3 : (rt x + y).re = 0 := by rw [h2]; rfl
    rw [Complex.add_re] at h3; linarith

theorem one_add_ne {z : ℂ} (hz : z ∈ D) : 1 + z ≠ 0 := by
  intro h
  have : z = -1 := by linear_combination h
  rw [this] at hz
  simp [D, mem_ball] at hz

theorem cayley_re_pos {z : ℂ} (hz : z ∈ D) : 0 < ((1-z)/(1+z)).re := by
  have h0 := one_add_ne hz
  have h1 : Complex.normSq z < 1 := by
    have : ‖z‖ < 1 := by simpa [D, mem_ball] using hz
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have h2 : 0 < Complex.normSq (1+z) := Complex.normSq_pos.2 h0
  rw [Complex.div_re, ← add_div]
  refine div_pos ?_ h2
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.sub_im, Complex.one_im,
    Complex.add_im, zero_sub, zero_add]
  rw [Complex.normSq_apply] at h1
  nlinarith

theorem sq_mem_slit {y : ℂ} (hy : 0 < y.re) : y^2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : y.im = 0
  · left
    rw [sq, Complex.mul_re, h]; nlinarith
  · right
    rw [sq, Complex.mul_im]
    intro h'
    have : y.re * y.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact h h1

theorem one_sub_kb {z : ℂ} (hz : z ∈ D) : 1 - 4 * kb z = ((1-z)/(1+z))^2 := by
  have := one_add_ne hz
  unfold kb; field_simp; ring

theorem slit_kb {z : ℂ} (hz : z ∈ D) : 1 - 4 * kb z ∈ Complex.slitPlane := by
  rw [one_sub_kb hz]; exact sq_mem_slit (cayley_re_pos hz)

theorem kinv_kb {z : ℂ} (hz : z ∈ D) : kinv (kb z) = z := by
  have h0 := one_add_ne hz
  have h : rt (1 - 4 * kb z) = (1-z)/(1+z) :=
    rt_eq_of_sq (slit_kb hz) (cayley_re_pos hz) (one_sub_kb hz).symm
  unfold kinv; rw [h]; field_simp; ring

theorem one_add_rt {x : ℂ} (hx : x ∈ Complex.slitPlane) : 1 + rt x ≠ 0 := by
  intro h
  have h1 := rt_re_pos hx
  have h2 : (1 + rt x).re = 0 := by rw [h]; rfl
  rw [Complex.add_re, Complex.one_re] at h2; linarith

theorem kinv_mem {w : ℂ} (hw : 1 - 4*w ∈ Complex.slitPlane) : kinv w ∈ D := by
  have h1 := rt_re_pos hw
  have h2 : 0 < ‖1 + rt (1-4*w)‖ := norm_pos_iff.2 (one_add_rt hw)
  rw [D, mem_ball_zero_iff, kinv, norm_div, div_lt_one h2,
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.sub_im, Complex.one_im,
    Complex.add_im, zero_sub, zero_add]
  nlinarith

theorem kb_kinv {w : ℂ} (hw : 1 - 4*w ∈ Complex.slitPlane) : kb (kinv w) = w := by
  have h0 := one_add_rt hw
  have hr := rt_sq (1-4*w)
  have h1 : 1 + kinv w = 2 / (1 + rt (1-4*w)) := by unfold kinv; field_simp; ring
  unfold kb; rw [h1]; unfold kinv
  field_simp
  linear_combination -hr

/-! ### The radial maps with constant driving -/

/-- The inverse radial map, continuous on the closed disk; `a = e^{-t}`. -/
def om (a : ℝ) : ℂ := ⟨2*a-1, Real.sqrt (1 - (2*a-1)^2)⟩
def sq2 (a : ℝ) (z : ℂ) : ℂ := rt (1 - z * conj (om a)) * rt (1 - z * om a)
def fm (a : ℝ) (z : ℂ) : ℂ := (1 + z - sq2 a z) / (1 + z + sq2 a z)

variable {a : ℝ}

theorem om_sq (h0 : 0 ≤ a) (h1 : a ≤ 1) : (2*a-1)^2 + Real.sqrt (1 - (2*a-1)^2) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by nlinarith)]; ring

theorem norm_om (h0 : 0 ≤ a) (h1 : a ≤ 1) : ‖om a‖ = 1 := by
  have h : Complex.normSq (om a) = 1 := by
    rw [Complex.normSq_apply]; simp only [om]; nlinarith [om_sq h0 h1]
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (om a)]

theorem sq2_sq (h0 : 0 ≤ a) (h1 : a ≤ 1) (z : ℂ) : sq2 a z ^ 2 = (1+z)^2 - 4*a*z := by
  have hs : om a + conj (om a) = 2*(2*(a:ℂ)-1) := by
    rw [Complex.add_conj]; simp only [om]; push_cast; ring
  have hp : om a * conj (om a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_om h0 h1]; simp
  unfold sq2
  rw [mul_pow, rt_sq, rt_sq]
  linear_combination -z * hs + z^2 * hp

theorem sq2_zero : sq2 a 0 = 1 := by simp [sq2, rt_one]

theorem fm_den (h0 : 0 < a) (h1 : a ≤ 1) (z : ℂ) : 1 + z + sq2 a z ≠ 0 := by
  intro h
  have h2 := sq2_sq h0.le h1 z
  have hs : sq2 a z = -(1+z) := by linear_combination h
  rw [hs] at h2
  have h3 : (4:ℂ)*a*z = 0 := by linear_combination h2
  have ha : (a:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hz : z = 0 := (mul_eq_zero.1 h3).resolve_left (mul_ne_zero (by norm_num) ha)
  rw [hz, sq2_zero] at h
  norm_num at h

theorem one_sub_om_re {w : ℂ} (hw : ‖w‖ = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ (1 - z*w).re := by
  have h : (z*w).re ≤ 1 := (Complex.re_le_norm _).trans (by rw [norm_mul, hw, mul_one]; exact hz)
  rw [Complex.sub_re, Complex.one_re]; linarith

theorem one_sub_om_slit {w : ℂ} (hw : ‖w‖ = 1) {z : ℂ} (hz : ‖z‖ < 1) :
    1 - z*w ∈ Complex.slitPlane := by
  have h : (z*w).re < 1 := (Complex.re_le_norm _).trans_lt (by rw [norm_mul, hw, mul_one]; exact hz)
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  rw [Complex.sub_re, Complex.one_re]; linarith

theorem continuousOn_rt_om {w : ℂ} (hw : ‖w‖ = 1) :
    ContinuousOn (fun z => rt (1 - z*w)) (closedBall 0 1) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have h1 := one_sub_om_re hw (mem_closedBall_zero_iff.1 hz)
  have h2 : ContinuousAt (fun x => x ^ (2⁻¹ : ℂ)) (1 - z*w) :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl h1) (by norm_num)
  exact ContinuousAt.comp (g := fun x => x ^ (2⁻¹ : ℂ)) (f := fun y => 1 - y*w) h2 (by fun_prop)

theorem norm_conj_om (h0 : 0 ≤ a) (h1 : a ≤ 1) : ‖conj (om a)‖ = 1 := by
  rw [RCLike.norm_conj, norm_om h0 h1]

theorem continuousOn_sq2 (h0 : 0 ≤ a) (h1 : a ≤ 1) : ContinuousOn (sq2 a) (closedBall 0 1) :=
  (continuousOn_rt_om (norm_conj_om h0 h1)).mul (continuousOn_rt_om (norm_om h0 h1))

theorem continuousOn_fm (h0 : 0 < a) (h1 : a ≤ 1) : ContinuousOn (fm a) (closedBall 0 1) := by
  have hs := continuousOn_sq2 h0.le h1
  have hz : ContinuousOn (fun z : ℂ => 1 + z) (closedBall 0 1) := by fun_prop
  exact (hz.sub hs).div (hz.add hs) fun z _ => fm_den h0 h1 z

theorem differentiableOn_sq2 (h0 : 0 ≤ a) (h1 : a ≤ 1) : DifferentiableOn ℂ (sq2 a) D := by
  have key : ∀ w : ℂ, ‖w‖ = 1 → DifferentiableOn ℂ (fun z => rt (1 - z*w)) D := by
    intro w hw z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    exact DifferentiableAt.cpow_const (by fun_prop)
      (one_sub_om_slit hw (mem_ball_zero_iff.1 hz))
  exact (key _ (norm_conj_om h0 h1)).mul (key _ (norm_om h0 h1))

theorem differentiableOn_fm (h0 : 0 < a) (h1 : a ≤ 1) : DifferentiableOn ℂ (fm a) D := by
  have hs := differentiableOn_sq2 h0.le h1
  have hz : DifferentiableOn ℂ (fun z : ℂ => 1 + z) D := by fun_prop
  exact (hz.sub hs).div (hz.add hs) fun z _ => fm_den h0 h1 z

theorem slit_scaled (h0 : 0 < a) (h1 : a ≤ 1) {z : ℂ} (hz : z ∈ D) :
    1 - 4*((a:ℂ) * kb z) ∈ Complex.slitPlane := by
  by_contra h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  obtain ⟨hre, him⟩ := h
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
    neg_eq_zero, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, Complex.re_ofNat, Complex.im_ofNat] at hre him
  have hk : (kb z).im = 0 := by
    have : a * (kb z).im = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h0.ne'
  have h2 := slit_kb hz
  rw [Complex.mem_slitPlane_iff] at h2
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
    Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    add_zero, hk, mul_zero, neg_zero, ne_eq, not_true_eq_false, or_false] at h2
  nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ (kb z).re by nlinarith)]

theorem fm_eq (h0 : 0 < a) (h1 : a ≤ 1) {z : ℂ} (hz : z ∈ D) : fm a z = kinv ((a:ℂ) * kb z) := by
  set q : ℂ → ℂ := fun y => sq2 a y / (1+y) with hq
  have hsq : ∀ y ∈ D, q y ^ 2 = 1 - 4*((a:ℂ) * kb y) := by
    intro y hy
    have := one_add_ne hy
    simp only [hq, div_pow, sq2_sq h0.le h1, kb]
    field_simp
  have hne : ∀ y ∈ D, (q y).re ≠ 0 := by
    intro y hy h
    have h2 := slit_scaled h0 h1 hy
    rw [← hsq y hy, Complex.mem_slitPlane_iff, sq, Complex.mul_re, Complex.mul_im, h] at h2
    rcases h2 with h2 | h2
    · nlinarith [mul_self_nonneg (q y).im]
    · simp at h2
  have hc : ContinuousOn (fun y => (q y).re) D :=
    Complex.continuous_re.comp_continuousOn
      (((continuousOn_sq2 h0.le h1).mono ball_subset_closedBall).div (by fun_prop)
        fun y hy => one_add_ne hy)
  have h00 : (0:ℂ) ∈ D := mem_ball_self one_pos
  have hq0 : (q 0).re = 1 := by simp [hq, sq2_zero]
  have hpos : 0 < (q z).re := by
    rcases lt_or_gt_of_ne (hne z hz) with h | h
    · obtain ⟨y, hy, hy0⟩ := (convex_ball (0:ℂ) 1).isPreconnected.intermediate_value hz h00 hc
        (show (0:ℝ) ∈ Icc ((q z).re) ((q 0).re) from ⟨h.le, by rw [hq0]; norm_num⟩)
      exact absurd hy0 (hne y hy)
    · exact h
  have hr : rt (1 - 4*((a:ℂ) * kb z)) = q z :=
    rt_eq_of_sq (slit_scaled h0 h1 hz) hpos (hsq z hz)
  have h1z := one_add_ne hz
  have hd := fm_den h0 h1 z
  unfold kinv fm
  rw [hr]
  simp only [hq]
  field_simp

theorem fm_mem (h0 : 0 < a) (h1 : a ≤ 1) {z : ℂ} (hz : z ∈ D) : fm a z ∈ D := by
  rw [fm_eq h0 h1 hz]; exact kinv_mem (slit_scaled h0 h1 hz)

theorem kb_fm (h0 : 0 < a) (h1 : a ≤ 1) {z : ℂ} (hz : z ∈ D) : kb (fm a z) = a * kb z := by
  rw [fm_eq h0 h1 hz]; exact kb_kinv (slit_scaled h0 h1 hz)

theorem fm_zero (h0 : 0 < a) (h1 : a ≤ 1) : fm a 0 = 0 := by
  unfold fm; rw [sq2_zero]; ring

/-- The position of the tip. -/
def tp (a : ℝ) : ℝ := (1 - Real.sqrt (1-a)) / (1 + Real.sqrt (1-a))

theorem sq2_one (h0 : 0 < a) (h1 : a ≤ 1) : sq2 a 1 = 2 * Real.sqrt (1-a) := by
  have hre : 0 ≤ (1 - om a).re := by
    have := one_sub_om_re (norm_om h0.le h1) (z := 1) (by simp)
    rwa [one_mul] at this
  have harg : (1 - om a).arg ≠ π := fun h => by
    rw [Complex.arg_eq_pi_iff] at h; linarith [h.1]
  have hc : rt (1 - conj (om a)) = conj (rt (1 - om a)) := by
    have h := Complex.conj_cpow (1 - om a) 2⁻¹ harg
    have e1 : conj (2⁻¹ : ℂ) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
    have e2 : conj (1 - om a) = 1 - conj (om a) := by simp
    rw [e1, e2] at h
    unfold rt
    rw [h]
  have h2 : sq2 a 1 = (Complex.normSq (rt (1 - om a)) : ℝ) := by
    unfold sq2; rw [one_mul, one_mul, hc, mul_comm, Complex.mul_conj]
  have h3 := sq2_sq h0.le h1 1
  rw [h2] at h3 ⊢
  have h4 : Complex.normSq (rt (1 - om a)) ^ 2 = 4*(1-a) := by
    have : ((Complex.normSq (rt (1 - om a)) ^ 2 : ℝ) : ℂ) = ((4*(1-a) : ℝ) : ℂ) := by
      push_cast at h3 ⊢; rw [h3]; ring
    exact_mod_cast this
  have h5 : Complex.normSq (rt (1 - om a)) = 2 * Real.sqrt (1-a) := by
    have h6 := Real.sq_sqrt (show 0 ≤ 1-a by linarith)
    nlinarith [Complex.normSq_nonneg (rt (1 - om a)), Real.sqrt_nonneg (1-a)]
  rw [h5]; push_cast; ring

theorem fm_one (h0 : 0 < a) (h1 : a ≤ 1) : fm a 1 = (tp a : ℂ) := by
  have h : (1:ℂ) + Real.sqrt (1-a) ≠ 0 := by
    exact_mod_cast (by positivity : (1:ℝ) + Real.sqrt (1-a) ≠ 0)
  unfold fm tp
  rw [sq2_one h0 h1]; push_cast
  rw [show (1:ℂ) + 1 - 2 * (Real.sqrt (1-a) : ℂ) = 2 * (1 - Real.sqrt (1-a)) by ring,
    show (1:ℂ) + 1 + 2 * (Real.sqrt (1-a) : ℂ) = 2 * (1 + Real.sqrt (1-a)) by ring,
    mul_div_mul_left _ _ two_ne_zero]

theorem tp_pos (h0 : 0 < a) (h1 : a ≤ 1) : 0 < tp a := by
  have h : Real.sqrt (1-a) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  unfold tp
  exact div_pos (by linarith) (by positivity)

theorem kb_tp (h0 : 0 < a) (h1 : a ≤ 1) : kb (tp a) = a/4 := by
  have hs := Real.sq_sqrt (show 0 ≤ 1-a by linarith)
  have hp : (0:ℝ) < 1 + Real.sqrt (1-a) := by positivity
  have h : (tp a) / (1 + tp a)^2 = a/4 := by
    have e : 1 + tp a = 2/(1 + Real.sqrt (1-a)) := by unfold tp; field_simp; ring
    rw [e]; unfold tp; field_simp
    linear_combination (-4 : ℝ) * hs
  unfold kb
  exact_mod_cast h

/-! ### Generation by the constant driving function -/

def gm (t : ℝ) (z : ℂ) : ℂ := kinv ((Real.exp t : ℂ) * kb z)
def Am (t : ℝ) : Set ℂ := fm (Real.exp (-t)) '' D

variable {t : ℝ}

theorem ea (ht : 0 ≤ t) : 0 < Real.exp (-t) ∧ Real.exp (-t) ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩

theorem exp_kb_fm {u : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : w ∈ D) :
    (Real.exp u : ℂ) * kb (fm (Real.exp (-t)) w) = (Real.exp (-(t-u)) : ℂ) * kb w := by
  rw [kb_fm (ea ht).1 (ea ht).2 hw, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3; ring

theorem gm_fm (ht : 0 ≤ t) {w : ℂ} (hw : w ∈ D) : gm t (fm (Real.exp (-t)) w) = w := by
  unfold gm
  rw [exp_kb_fm ht hw, sub_self, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul, kinv_kb hw]

theorem hasDerivAt_kinv {w : ℂ} (hw : 1 - 4*w ∈ Complex.slitPlane) :
    HasDerivAt kinv (4 / (rt (1-4*w) * (1 + rt (1-4*w))^2)) w := by
  have hx : (1 - 4*w) ≠ 0 := Complex.slitPlane_ne_zero hw
  have hr0 : rt (1-4*w) ≠ 0 := fun h => by
    have := rt_re_pos hw; rw [h] at this; simp at this
  have h1 : HasDerivAt (fun v : ℂ => 1 - 4*v) (-4) w := by
    simpa using ((hasDerivAt_id w).const_mul (4:ℂ)).const_sub 1
  have h2 := h1.cpow_const (c := (2⁻¹ : ℂ)) hw
  have h3 : HasDerivAt (fun v => rt (1-4*v)) (-2 / rt (1-4*w)) w := by
    refine h2.congr_deriv ?_
    have e : (1-4*w) ^ ((2⁻¹ : ℂ) - 1) = (rt (1-4*w))⁻¹ := by
      rw [Complex.cpow_sub _ _ hx, Complex.cpow_one]
      change rt (1-4*w) / (1-4*w) = _
      rw [div_eq_iff hx, eq_inv_mul_iff_mul_eq₀ hr0, ← sq, rt_sq]
    rw [e]; field_simp; ring
  have h4 := (h3.const_sub 1).div (h3.const_add 1) (one_add_rt hw)
  refine h4.congr_deriv ?_
  have h5 := one_add_rt hw
  field_simp
  ring

theorem radQ_kinv {w : ℂ} (hw : 1 - 4*w ∈ Complex.slitPlane) :
    radQ (kinv w) = (rt (1-4*w))⁻¹ := by
  have h0 := one_add_rt hw
  have hr0 : rt (1-4*w) ≠ 0 := fun h => by
    have := rt_re_pos hw; rw [h] at this; simp at this
  have e1 : 1 + kinv w = 2 / (1 + rt (1-4*w)) := by unfold kinv; field_simp; ring
  have e2 : 1 - kinv w = 2 * rt (1-4*w) / (1 + rt (1-4*w)) := by unfold kinv; field_simp; ring
  unfold radQ; rw [e1, e2]; field_simp

theorem kinv_ode {w : ℂ} (hw : 1 - 4*w ∈ Complex.slitPlane) :
    4 / (rt (1-4*w) * (1 + rt (1-4*w))^2) * w = kinv w * radQ (kinv w) := by
  have h0 := one_add_rt hw
  have hr0 : rt (1-4*w) ≠ 0 := fun h => by
    have := rt_re_pos hw; rw [h] at this; simp at this
  have hr := rt_sq (1-4*w)
  rw [radQ_kinv hw]; unfold kinv
  field_simp
  linear_combination hr

theorem diskSol (ht : 0 ≤ t) {w : ℂ} (hw : w ∈ D) :
    DiskSol (fun _ => 0) t.toNNReal (fm (Real.exp (-t)) w)
      (fun u => gm u (fm (Real.exp (-t)) w)) := by
  set z := fm (Real.exp (-t)) w with hz
  have htc : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
  have hzD : z ∈ D := fm_mem (ea ht).1 (ea ht).2 hw
  have key : ∀ u ∈ Icc (0:ℝ) t, 1 - 4*((Real.exp u : ℂ) * kb z) ∈ Complex.slitPlane := by
    intro u hu
    rw [hz, exp_kb_fm ht hw]
    exact slit_scaled (ea (by linarith [hu.2])).1 (ea (by linarith [hu.2])).2 hw
  refine ⟨?_, ?_, ?_⟩
  · change gm 0 z = z
    rw [gm, Real.exp_zero, Complex.ofReal_one, one_mul, kinv_kb hzD]
  · intro u hu
    rw [htc] at hu
    exact kinv_mem (key u hu)
  · intro u hu
    rw [htc] at hu ⊢
    have h1 : HasDerivAt (fun v : ℝ => (Real.exp v : ℂ) * kb z) ((Real.exp u : ℂ) * kb z) u :=
      (Real.hasDerivAt_exp u).ofReal_comp.mul_const _
    have h2 := (hasDerivAt_kinv (key u hu)).comp u h1
    rw [kinv_ode (key u hu)] at h2
    have hc : cis (-(0:ℝ)) = 1 := by simp [cis]
    change HasDerivWithinAt (fun v => gm v z) (gm u z * radQ (gm u z * cis (-(0:ℝ)))) _ u
    rw [hc, mul_one]
    exact h2.hasDerivWithinAt

theorem bij_gm (ht : 0 ≤ t) : BijOn (gm t) (Am t) D := by
  refine ⟨?_, ?_, fun w hw => ⟨_, mem_image_of_mem _ hw, gm_fm ht hw⟩⟩
  · rintro _ ⟨w, hw, rfl⟩
    rwa [gm_fm ht hw]
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨v, hv, rfl⟩ h
    rw [gm_fm ht hw, gm_fm ht hv] at h
    rw [h]

theorem invOn_gm (ht : 0 ≤ t) : InvOn (gm t) (fm (Real.exp (-t))) D (Am t) := by
  refine ⟨fun w hw => gm_fm ht hw, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [gm_fm ht hw]

theorem radial_eq (ht : 0 ≤ t) :
    radialDomain (fun _ => 0) t.toNNReal = Am t ∧
      EqOn (radialMap (fun _ => 0) t.toNNReal) (gm t) (Am t) ∧
      EqOn (radialInv (fun _ => 0) t.toNNReal) (fm (Real.exp (-t))) (closure D) := by
  have htc : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
  have hcl : closure D = closedBall 0 1 := closure_ball _ one_ne_zero
  refine N24_3.radial_inverse_identity continuous_const ?_ (bij_gm ht)
    (mapsTo_image _ _) (invOn_gm ht).1 (by rw [hcl]; exact continuousOn_fm (ea ht).1 (ea ht).2)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, diskSol ht hw, by rw [htc]⟩

theorem tip_eq (ht : 0 ≤ t) : radialTip (fun _ => 0) t.toNNReal = (tp (Real.exp (-t)) : ℂ) := by
  have hc : cis (0:ℝ) = 1 := by simp [cis]
  change radialInv (fun _ => 0) t.toNNReal (cis 0) = _
  rw [hc, (radial_eq ht).2.2 (by rw [D, closure_ball _ one_ne_zero]; simp),
    fm_one (ea ht).1 (ea ht).2]

theorem mem_Am (ht : 0 ≤ t) {z : ℂ} :
    z ∈ Am t ↔ z ∈ D ∧ 1 - 4*((Real.exp t : ℂ) * kb z) ∈ Complex.slitPlane := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fm_mem (ea ht).1 (ea ht).2 hw, ?_⟩
    rw [exp_kb_fm ht hw, sub_self, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
    exact slit_kb hw
  · rintro ⟨hz, h⟩
    refine ⟨kinv ((Real.exp t : ℂ) * kb z), kinv_mem h, ?_⟩
    have hw := kinv_mem h
    rw [fm_eq (ea ht).1 (ea ht).2 hw, kb_kinv h, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul, kinv_kb hz]

theorem Am_eq (ht : 0 ≤ t) :
    Am t = D \ radialTip (fun _ => 0) '' Icc 0 t.toNNReal := by
  ext z
  rw [mem_Am ht, mem_diff]
  refine and_congr_right fun hz => ⟨?_, fun h => ?_⟩
  · rintro h ⟨u, hu, rfl⟩
    have hut : (u:ℝ) ≤ t := by
      have := NNReal.coe_le_coe.2 hu.2
      rwa [Real.coe_toNNReal t ht] at this
    have e := tip_eq (t := (u:ℝ)) u.2
    rw [Real.toNNReal_coe] at e
    rw [e] at h
    erw [kb_tp (ea u.2).1 (ea u.2).2] at h
    have h1 : (Real.exp t : ℂ) * ((Real.exp (-(u:ℝ)) : ℂ)/4)
        = ((Real.exp (t-u) / 4 : ℝ) : ℂ) := by
      rw [sub_eq_add_neg, Real.exp_add]; push_cast; ring
    have h3 : (1:ℂ) - 4 * ((Real.exp (t-u) / 4 : ℝ) : ℂ) ∈ Complex.slitPlane := by
      rw [← h1]; exact h
    have h4 : (1:ℂ) - 4 * ((Real.exp (t-u) / 4 : ℝ) : ℂ)
        = ((1 - Real.exp (t-u) : ℝ) : ℂ) := by push_cast; ring
    rw [h4, Complex.ofReal_mem_slitPlane] at h3
    have h2 : (1:ℝ) ≤ Real.exp (t-u) := Real.one_le_exp (by linarith)
    linarith
  · by_contra hs
    apply h
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    obtain ⟨hre, him⟩ := hs
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
      neg_eq_zero, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, Complex.re_ofNat, Complex.im_ofNat] at hre him
    have hk : (kb z).im = 0 := by
      have : Real.exp t * (kb z).im = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (Real.exp_pos t).ne'
    set x := (kb z).re with hx
    have hkx : kb z = (x:ℂ) := Complex.ext (by simp [hx]) (by simp [hk])
    have h2 := slit_kb hz
    rw [hkx, Complex.mem_slitPlane_iff] at h2
    have hx4 : 4*x < 1 := by
      rcases h2 with h2 | h2
      · simp at h2; linarith
      · simp at h2
    have hx0 : 0 < 4*x := by
      have : 0 < Real.exp t * x := by linarith
      have := pos_of_mul_pos_right this (Real.exp_pos t).le
      linarith
    set u := -Real.log (4*x) with hu
    have hu0 : 0 ≤ u := by
      have := Real.log_nonpos hx0.le hx4.le
      linarith
    have heu : Real.exp (-u) = 4*x := by rw [hu, neg_neg, Real.exp_log hx0]
    have hut : u ≤ t := by
      have h3 : Real.exp (-t) ≤ Real.exp (-u) := by
        rw [heu, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos t)]
        nlinarith
      linarith [Real.exp_le_exp.1 h3]
    refine ⟨u.toNNReal, ⟨zero_le', Real.toNNReal_le_toNNReal hut⟩, ?_⟩
    rw [tip_eq hu0, heu]
    have h4 : kb (tp (4*x)) = kb z := by
      rw [kb_tp hx0 hx4.le, hkx]; push_cast; ring
    have htD : (tp (4*x) : ℂ) ∈ D := by
      rw [← fm_one hx0 hx4.le]
      have hs1 : Real.sqrt (1 - 4*x) < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
      have hs0 : 0 < Real.sqrt (1 - 4*x) := Real.sqrt_pos.2 (by linarith)
      rw [fm_one hx0 hx4.le, D, mem_ball_zero_iff, Complex.norm_real,
        Real.norm_of_nonneg (tp_pos hx0 hx4.le).le, tp, div_lt_one (by positivity)]
      linarith
    rw [← kinv_kb htD, h4, kinv_kb hz]

theorem generated_zero (t : ℝ≥0) : diskGenerated (fun _ => 0) t := by
  have ht : (0:ℝ) ≤ t := t.2
  have htn : (t:ℝ).toNNReal = t := Real.toNNReal_coe
  have htc : ((t:ℝ).toNNReal : ℝ) = t := Real.coe_toNNReal _ ht
  have hcl : closure D = closedBall 0 1 := closure_ball _ one_ne_zero
  rw [← htn]
  have h00 : (0:ℂ) ∈ D := mem_ball_self one_pos
  have hA0 : (0:ℂ) ∈ Am t := ⟨0, h00, fm_zero (ea ht).1 (ea ht).2⟩
  have hAo : IsOpen (Am t) := by
    have e : Am t = D ∩ (fun z => 1 - 4*((Real.exp t : ℂ) * kb z)) ⁻¹' Complex.slitPlane := by
      ext z; exact mem_Am ht
    rw [e]
    refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_ball Complex.isOpen_slitPlane
    refine continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.mul ?_))
    exact continuousOn_id.div (by fun_prop) fun z hz => pow_ne_zero 2 (one_add_ne hz)
  refine N24_3.diskGenerated_of_mapping_ode (W := fun _ => 0) (A := Am t) (f := fm (Real.exp (-t)))
    (g := gm t) continuous_const hAo hA0 ?_ (bij_gm ht) ?_ (invOn_gm ht) ?_ ?_ ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, diskSol ht hw, by rw [htc]⟩
  · exact ⟨fun w hw => mem_image_of_mem _ hw,
      fun w hw v hv h => by rw [← gm_fm ht hw, h, gm_fm ht hv],
      fun z hz => hz⟩
  · rw [hcl]; exact continuousOn_fm (ea ht).1 (ea ht).2
  · exact differentiableOn_fm (ea ht).1 (ea ht).2
  · have hk : HasDerivAt kb 1 0 := by
      have h := (hasDerivAt_id (0:ℂ)).div (((hasDerivAt_id (0:ℂ)).const_add 1).pow 2)
        (by norm_num)
      refine h.congr_deriv ?_
      simp
    have hk0 : kb 0 = 0 := by simp [kb]
    have h1 := hk.const_mul (Real.exp t : ℂ)
    have h2 : HasDerivAt kinv 1 ((Real.exp t : ℂ) * kb 0) := by
      have h3 := hasDerivAt_kinv (w := 0) (by simp)
      rw [hk0, mul_zero]
      refine h3.congr_deriv ?_
      simp [rt_one]; norm_num
    have h4 := h2.comp 0 h1
    rw [htc]
    change deriv (kinv ∘ fun z => (Real.exp t : ℂ) * kb z) 0 = _
    rw [h4.deriv]; ring
  · rw [← Am_eq ht]
    exact (((convex_ball (0:ℂ) 1).isPreconnected.image _
      ((continuousOn_fm (ea ht).1 (ea ht).2).mono ball_subset_closedBall)).connectedComponentIn
      hA0).symm

end IGBlueprint.Lib.N78Ray
