import IGBlueprint.Lib.N5_2FinJ
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The corner at the exit of a pocket: the slit coordinate off a half ball

`exists_slit`: a symmetric map `G` of the unit disc into itself such that the Koebe coordinate `koe s ρ (G z) + s ρ` runs over the closed upper
half-plane without the closed ray of the side `s.opp` and without the closed ball of radius `R` about `0`, for `R < ρ`.

With the Cayley map `u = (1 + s z)/(1 - s z)` the map is `u ↦ v`, `v - 1/v = κ u`, `Re v > 0`; then the coordinate is `s R v²`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1Cov

open IGBlueprint IGBlueprint.Lib.N5_2Fin

/-- The root with positive real part of `v² - x v - 1 = 0`. -/
def rt (x : ℂ) : ℂ := (x + (x^2 + 4) ^ (2:ℂ)⁻¹) / 2

theorem slit_mem {x : ℂ} (hx : 0 < x.re) : x^2 + 4 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have h1 : (x^2 + 4).re = x.re^2 - x.im^2 + 4 := by simp [sq, Complex.mul_re]
  have h2 : (x^2 + 4).im = 2 * x.re * x.im := by simp [sq, Complex.mul_im]; ring
  by_cases h : x.im = 0
  · left; rw [h1, h]; nlinarith [sq_nonneg x.re]
  · right; rw [h2]; exact mul_ne_zero (by positivity) h

theorem root_re {y : ℂ} (hy : y ∈ Complex.slitPlane) : 0 < (y ^ (2:ℂ)⁻¹).re := by
  have hy0 : y ≠ 0 := Complex.slitPlane_ne_zero hy
  rw [Complex.cpow_def_of_ne_zero hy0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h1 : (Complex.log y * (2:ℂ)⁻¹).im = Complex.arg y / 2 := by
    rw [show (2:ℂ)⁻¹ = (((2:ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im]; ring
  rw [h1]
  have h2 := Complex.neg_pi_lt_arg y
  have h3 : Complex.arg y < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi y) (Complex.mem_slitPlane_iff_arg.1 hy).1
  constructor <;> linarith

theorem rt_spec {x : ℂ} (hx : 0 < x.re) : 0 < (rt x).re ∧ rt x * rt x - x * rt x = 1 := by
  have h1 := root_re (slit_mem hx)
  have h2 : ((x^2 + 4) ^ (2:ℂ)⁻¹)^2 = x^2 + 4 := by
    have := Complex.cpow_nat_inv_pow (x^2+4) (n := 2) two_ne_zero
    simp
  constructor
  · unfold rt
    rw [show ((2:ℂ)) = ((2:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_re, Complex.add_re]
    push_cast
    linarith
  · unfold rt; linear_combination h2 / 4

theorem rt_ne {x : ℂ} (hx : 0 < x.re) : rt x ≠ 0 := fun h => by
  have := (rt_spec hx).1; rw [h] at this; exact lt_irrefl _ this

theorem rt_sub {x : ℂ} (hx : 0 < x.re) : rt x - (rt x)⁻¹ = x := by
  have h := rt_ne hx
  field_simp
  linear_combination (rt_spec hx).2

theorem inv_parts (v : ℂ) : (v - v⁻¹).re = v.re * (1 - (Complex.normSq v)⁻¹) ∧ (v - v⁻¹).im = v.im * (1 + (Complex.normSq v)⁻¹) := by
  constructor
  · rw [Complex.sub_re, Complex.inv_re]; ring
  · rw [Complex.sub_im, Complex.inv_im]; ring

theorem rt_norm {x : ℂ} (hx : 0 < x.re) : 1 < Complex.normSq (rt x) := by
  have h1 := (inv_parts (rt x)).1
  rw [rt_sub hx] at h1
  have h2 : 0 < 1 - (Complex.normSq (rt x))⁻¹ := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (rt_spec hx).1.le (not_lt.1 h)
    linarith
  have h3 : 0 < Complex.normSq (rt x) := Complex.normSq_pos.2 (rt_ne hx)
  by_contra h
  have := (one_le_inv₀ h3).2 (not_lt.1 h)
  linarith

theorem rt_im {x : ℂ} (hx : 0 < x.re) : ∃ c > 0, (rt x).im = c * x.im := by
  have h1 := (inv_parts (rt x)).2
  rw [rt_sub hx] at h1
  have h3 : 0 < Complex.normSq (rt x) := Complex.normSq_pos.2 (rt_ne hx)
  have h4 : 0 < 1 + (Complex.normSq (rt x))⁻¹ := by positivity
  exact ⟨(1 + (Complex.normSq (rt x))⁻¹)⁻¹, by positivity, by rw [h1]; field_simp⟩

/-- The root is unique. -/
theorem rt_of {v : ℂ} (hv : 0 < v.re) (hn : 1 < Complex.normSq v) : 0 < (v - v⁻¹).re ∧ rt (v - v⁻¹) = v := by
  have hv0 : v ≠ 0 := fun h => by rw [h] at hv; exact lt_irrefl _ hv
  have h1 : 0 < (v - v⁻¹).re := by
    rw [(inv_parts v).1]
    exact mul_pos hv (by have := inv_lt_one_of_one_lt₀ hn; linarith)
  refine ⟨h1, ?_⟩
  have h2 := rt_sub h1
  set r := rt (v - v⁻¹) with hr
  have hr0 : r ≠ 0 := rt_ne h1
  have h3 : (r - v) * (r * v + 1) = 0 := by
    have : (r - r⁻¹) * (r * v) = (v - v⁻¹) * (r * v) := by rw [h2]
    field_simp at this
    linear_combination this
  rcases mul_eq_zero.1 h3 with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have h4 : r = -v⁻¹ := by field_simp; linear_combination h
    have h5 := (rt_spec h1).1
    rw [← hr, h4, Complex.neg_re, Complex.inv_re] at h5
    have : 0 < v.re / Complex.normSq v := div_pos hv (by linarith)
    linarith

theorem rt_diff {x : ℂ} (hx : 0 < x.re) : DifferentiableAt ℂ rt x := by
  unfold rt
  have h : DifferentiableAt ℂ (fun x : ℂ => (x^2 + 4) ^ (2:ℂ)⁻¹) x :=
    DifferentiableAt.cpow_const (by fun_prop) (slit_mem hx)
  fun_prop

/-! ### The Cayley map -/

/-- The Cayley map. -/
def cay (w : ℂ) : ℂ := (1 + w) / (1 - w)

/-- Its inverse. -/
def cai (v : ℂ) : ℂ := (v - 1) / (v + 1)

theorem add_ne {v : ℂ} (hv : 0 < v.re) : v + 1 ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp at this; linarith

theorem cay_cai {v : ℂ} (hv : 0 < v.re) : cay (cai v) = v := by
  have h := add_ne hv
  have h2 : (v + 1) - (v - 1) ≠ 0 := by ring_nf; norm_num
  unfold cay cai
  field_simp
  ring

theorem sub_ne {w : ℂ} (hw : ‖w‖ < 1) : (1 - w) ≠ 0 := fun h => by
  rw [← sub_eq_zero.1 h, norm_one] at hw
  exact lt_irrefl _ hw

theorem cai_cay {w : ℂ} (hw : ‖w‖ < 1) : cai (cay w) = w := by
  have h := sub_ne hw
  have h2 : (1 + w) + (1 - w) ≠ 0 := by ring_nf; norm_num
  unfold cay cai
  field_simp
  ring

theorem cai_norm {v : ℂ} (hv : 0 < v.re) : ‖cai v‖ < 1 := by
  have h := add_ne hv
  unfold cai
  rw [norm_div, div_lt_one (norm_pos_iff.2 h), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.add_re, Complex.add_im]
  nlinarith

theorem cai_im {v : ℂ} (hv : 0 < v.re) : ∃ c > 0, (cai v).im = c * v.im := by
  obtain ⟨c, hc, h⟩ := cayley_im (cai_norm hv)
  have h1 : (cay (cai v)).im = c * (cai v).im := h
  rw [cay_cai hv] at h1
  exact ⟨c⁻¹, by positivity, by rw [h1]; field_simp⟩

/-! ### The slit map -/

variable {σ a κ : ℝ}

/-- The map of the disc. -/
def slt (σ a κ : ℝ) (z : ℂ) : ℂ := σ * cai (a * rt (κ * cay (σ * z)))

theorem slt_parts (hσ : σ * σ = 1) (ha : 0 < a) (hκ : 0 < κ) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    ‖(σ:ℂ) * z‖ < 1 ∧ 0 < (cay (σ * z)).re ∧ 0 < ((κ:ℂ) * cay (σ * z)).re ∧ 0 < ((a:ℂ) * rt (κ * cay (σ * z))).re := by
  have h1 : ‖(σ:ℂ) * z‖ < 1 := by rw [norm_sign_mul hσ]; exact mem_ball_zero_iff.1 hz
  have h2 : 0 < (cay (σ * z)).re := cayley_re h1
  have h3 : 0 < ((κ:ℂ) * cay (σ * z)).re := by rw [Complex.re_ofReal_mul]; exact mul_pos hκ h2
  exact ⟨h1, h2, h3, by rw [Complex.re_ofReal_mul]; exact mul_pos ha (rt_spec h3).1⟩

theorem slt_ball (hσ : σ * σ = 1) (ha : 0 < a) (hκ : 0 < κ) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : slt σ a κ z ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff]; unfold slt
  rw [norm_sign_mul hσ]; exact cai_norm (slt_parts hσ ha hκ hz).2.2.2

theorem slt_im (hσ : σ * σ = 1) (ha : 0 < a) (hκ : 0 < κ) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : ∃ c > 0, (slt σ a κ z).im = c * z.im := by
  obtain ⟨h1, h2, h3, h4⟩ := slt_parts hσ ha hκ hz
  obtain ⟨c1, p1, e1⟩ := cayley_im h1
  obtain ⟨c2, p2, e2⟩ := rt_im h3
  obtain ⟨c3, p3, e3⟩ := cai_im h4
  have e1' : (cay (σ * z)).im = c1 * ((σ:ℂ) * z).im := e1
  refine ⟨c3 * a * c2 * κ * c1, by positivity, ?_⟩
  unfold slt
  rw [Complex.im_ofReal_mul, e3, Complex.im_ofReal_mul, e2, Complex.im_ofReal_mul, e1', Complex.im_ofReal_mul]
  linear_combination (c3 * a * c2 * κ * c1 * z.im) * hσ

theorem slt_cay (hσ : σ * σ = 1) (ha : 0 < a) (hκ : 0 < κ) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    cay (σ * slt σ a κ z) = a * rt (κ * cay (σ * z)) := by
  have hσ' : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ
  unfold slt
  rw [← mul_assoc, hσ', one_mul, cay_cai (slt_parts hσ ha hκ hz).2.2.2]

theorem sym_slt (hσ : σ * σ = 1) (ha : 0 < a) (hκ : 0 < κ) (h0 : slt σ a κ 0 = 0) : Sym 1 (slt σ a κ) where
  pos := one_pos
  diff z hz := by
    obtain ⟨h1, h2, h3, h4⟩ := slt_parts hσ ha hκ hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have d1 : DifferentiableAt ℂ (fun z : ℂ => (κ:ℂ) * cay (σ * z)) z := by
      have n1 : DifferentiableAt ℂ (fun z : ℂ => 1 + (σ:ℂ) * z) z := by fun_prop
      have n2 : DifferentiableAt ℂ (fun z : ℂ => 1 - (σ:ℂ) * z) z := by fun_prop
      exact (n1.div n2 (sub_ne h1)).const_mul _
    have d2 : DifferentiableAt ℂ (fun z : ℂ => (a:ℂ) * rt (κ * cay (σ * z))) z :=
      (DifferentiableAt.comp z (g := rt) (rt_diff h3) d1).const_mul _
    unfold slt cai
    exact (DifferentiableAt.div (d2.sub_const _) (d2.add_const _) (add_ne h4)).const_mul _
  inj z hz z' hz' he := by
    have e1 := slt_cay hσ ha hκ hz
    rw [he, slt_cay hσ ha hκ hz'] at e1
    have e2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') e1
    have p := slt_parts hσ ha hκ hz
    have p' := slt_parts hσ ha hκ hz'
    have e3 : (κ:ℂ) * cay (σ * z') = κ * cay (σ * z) := by rw [← rt_sub p.2.2.1, ← rt_sub p'.2.2.1, e2]
    have e4 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hκ.ne') e3
    have e5 : (σ:ℂ) * z' = σ * z := by rw [← cai_cay p.1, ← cai_cay p'.1, e4]
    refine (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 fun h => ?_) e5).symm
    rw [h, zero_mul] at hσ; exact zero_ne_one hσ
  real x hx := by
    obtain ⟨c, -, h⟩ := slt_im hσ ha hκ (Sym.mem_ball_real.2 hx)
    rw [h, Complex.ofReal_im, mul_zero]
  up z hz hi := by
    obtain ⟨c, hc, h⟩ := slt_im hσ ha hκ hz
    rw [h]; exact mul_pos hc hi
  zero := h0

/-- **The slit coordinate off a ball.** -/
theorem exists_slit (s : Side) {R ρ : ℝ} (hR : 0 < R) (hρ : R < ρ) :
    ∃ G : ℂ → ℂ, Sym 1 G ∧ (∀ z ∈ ball (0:ℂ) 1, G z ∈ ball (0:ℂ) 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, R < ‖koe s.sign ρ (G z) + ((s.sign * ρ : ℝ) : ℂ)‖) ∧
      ∀ z' ∈ ball (0:ℂ) 1, 0 ≤ z'.im → R < ‖koe s.sign ρ z' + ((s.sign * ρ : ℝ) : ℂ)‖ → ∃ z ∈ ball (0:ℂ) 1, 0 ≤ z.im ∧ G z = z' := by
  have hσ := sign_sq s
  have hρ0 := hR.trans hρ
  obtain ⟨a, ha, ha2⟩ : ∃ a : ℝ, 0 < a ∧ ρ * a^2 = R := ⟨√(R/ρ), by positivity, by rw [Real.sq_sqrt (by positivity)]; field_simp⟩
  have ha1 : a < 1 := by
    by_contra h
    have h1 := not_lt.1 h
    have : 1 ≤ a^2 := by nlinarith
    nlinarith
  set κ : ℝ := a⁻¹ - a with hκd
  have hκ : 0 < κ := by have := one_lt_inv₀ ha |>.2 ha1; linarith
  have hsq : ∀ z ∈ ball (0:ℂ) 1, ‖koe s.sign ρ z + ((s.sign * ρ : ℝ) : ℂ)‖ = ρ * Complex.normSq (cay (s.sign * z)) := by
    intro z hz
    rw [koe_add hσ hz, norm_mul, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hρ0]
    have : |s.sign| = 1 := by cases s <;> simp [Side.sign]
    rw [this, one_mul]; rfl
  have h0 : slt s.sign a κ 0 = 0 := by
    have hv : 0 < ((a⁻¹ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
    have hn : 1 < Complex.normSq ((a⁻¹ : ℝ) : ℂ) := by
      rw [Complex.normSq_ofReal]; have := one_lt_inv₀ ha |>.2 ha1; nlinarith
    have h1 := (rt_of hv hn).2
    have h2 : (κ:ℂ) * cay (s.sign * 0) = ((a⁻¹ : ℝ) : ℂ) - ((a⁻¹ : ℝ) : ℂ)⁻¹ := by
      simp [cay, hκd]
    unfold slt
    rw [h2, h1, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne']
    simp [cai]
  have key : ∀ z ∈ ball (0:ℂ) 1, ‖koe s.sign ρ (slt s.sign a κ z) + ((s.sign * ρ : ℝ) : ℂ)‖ = R * Complex.normSq (rt (κ * cay (s.sign * z))) := by
    intro z hz
    rw [hsq _ (slt_ball hσ ha hκ hz), slt_cay hσ ha hκ hz, Complex.normSq_mul, Complex.normSq_ofReal, ← ha2]; ring
  refine ⟨slt s.sign a κ, sym_slt hσ ha hκ h0, fun z hz => slt_ball hσ ha hκ hz, fun z hz => ?_, fun z' hz' hi hR' => ?_⟩
  · rw [key z hz]
    have := rt_norm (slt_parts hσ ha hκ hz).2.2.1
    nlinarith
  · -- the preimage
    have hw' : ‖(s.sign:ℂ) * z'‖ < 1 := by rw [norm_sign_mul hσ]; exact mem_ball_zero_iff.1 hz'
    set v : ℂ := ((a⁻¹ : ℝ) : ℂ) * cay (s.sign * z') with hv
    have hvr : 0 < v.re := by rw [hv, Complex.re_ofReal_mul]; exact mul_pos (by positivity) (cayley_re hw')
    have hvn : 1 < Complex.normSq v := by
      rw [hsq z' hz', ← ha2] at hR'
      have h1 : a^2 < Complex.normSq (cay (s.sign * z')) := lt_of_mul_lt_mul_left hR' hρ0.le
      rw [hv, Complex.normSq_mul, Complex.normSq_ofReal, ← mul_inv, ← sq]
      rw [inv_mul_eq_div, lt_div_iff₀ (by positivity), one_mul]; exact h1
    obtain ⟨h1, h2⟩ := rt_of hvr hvn
    set u : ℂ := ((κ⁻¹ : ℝ) : ℂ) * (v - v⁻¹) with hu
    have hur : 0 < u.re := by rw [hu, Complex.re_ofReal_mul]; exact mul_pos (by positivity) h1
    have hσ' : (s.sign : ℂ) * s.sign = 1 := by exact_mod_cast hσ
    have hzb : (s.sign:ℂ) * cai u ∈ ball (0:ℂ) 1 := by rw [mem_ball_zero_iff, norm_sign_mul hσ]; exact cai_norm hur
    have hG : slt s.sign a κ ((s.sign:ℂ) * cai u) = z' := by
      have e1 : cay ((s.sign:ℂ) * ((s.sign:ℂ) * cai u)) = u := by rw [← mul_assoc, hσ', one_mul, cay_cai hur]
      have e2 : (κ:ℂ) * u = v - v⁻¹ := by
        rw [hu, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hκ.ne', Complex.ofReal_one, one_mul]
      unfold slt
      rw [e1, e2, h2, hv, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul, cai_cay hw', ← mul_assoc, hσ', one_mul]
    refine ⟨_, hzb, ?_, hG⟩
    obtain ⟨c, hc, h⟩ := slt_im hσ ha hκ hzb
    rw [hG] at h
    by_contra hn
    have := mul_neg_of_pos_of_neg hc (not_le.1 hn)
    linarith

end IGBlueprint.Lib.N79_1Cov
