import IGBlueprint.Lib.N78_MliCmp

/-!
# Node 78.1, limit step: explicit superharmonic functions

`pot p ε` is `-log √(|x-p|² + ε²)` plus the harmonic function `log |x - p̄ + i|`. For `0 ≤ Im p`, `0 < ε ≤ 1` it is nonnegative on
`H` and superharmonic, with an explicit Laplacian (`pot_nl`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Function InnerProductSpace
open QuantumZipper QuantumZipper.K3

namespace IGBlueprint.Lib.N78_Mli

/-- The squared distance, regularised. -/
def nn (p : ℂ) (ε : ℝ) (x : ℂ) : ℝ := (x.re - p.re) ^ 2 + (x.im - p.im) ^ 2 + ε ^ 2

/-- The squared distance to the reflected point, moved down by one. -/
def rn (p : ℂ) (x : ℂ) : ℝ := (x.re - p.re) ^ 2 + (x.im + p.im + 1) ^ 2

/-- The explicit superharmonic function. -/
def pot (p : ℂ) (ε : ℝ) (x : ℂ) : ℝ := (Real.log (rn p x) - Real.log (nn p ε x)) / 2

variable {p x : ℂ} {ε : ℝ}

theorem nn_pos (hε : 0 < ε) : 0 < nn p ε x := by unfold nn; positivity

theorem nn_norm (p : ℂ) (ε : ℝ) (x : ℂ) : nn p ε x = ‖x - p‖ ^ 2 + ε ^ 2 := by
  rw [nn, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring

theorem rn_ge (hp : 0 ≤ p.im) (hx : x ∈ H) : ‖x - p‖ ^ 2 + 1 ≤ rn p x := by
  have hx : 0 < x.im := hx
  rw [rn, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [mul_nonneg hx.le hp]

theorem rn_le (hp : 0 ≤ p.im) (hx : x ∈ H) : rn p x ≤ (‖x - p‖ + (2 * p.im + 1)) ^ 2 := by
  have hx : 0 < x.im := hx
  have h1 : |(x - p).im| ≤ ‖x - p‖ := Complex.abs_im_le_norm _
  have h2 := le_abs_self (x - p).im
  rw [Complex.sub_im] at h1 h2
  have h3 : ‖x - p‖ ^ 2 = (x.re - p.re) ^ 2 + (x.im - p.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  rw [rn]
  nlinarith

theorem rn_pos (hp : 0 ≤ p.im) (hx : x ∈ H) : 0 < rn p x := lt_of_lt_of_le (by positivity) (rn_ge hp hx)

theorem nn_smooth (p : ℂ) (ε : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (nn p ε) :=
  (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)).add contDiff_const

theorem rn_smooth (p : ℂ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rn p) :=
  ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add (((Complex.imCLM.contDiff.add contDiff_const).add contDiff_const).pow 2)

theorem ln_smooth (hε : 0 < ε) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => Real.log (nn p ε x) :=
  (nn_smooth p ε).log fun _ => (nn_pos hε).ne'

theorem pot_smooth (hε : 0 < ε) (hp : 0 ≤ p.im) : ∀ z ∈ H, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pot p ε) z := fun _ hz =>
  (((rn_smooth p).contDiffAt.log (rn_pos hp hz).ne').sub (ln_smooth hε).contDiffAt).div_const 2

theorem pot_nonneg (hε : 0 < ε) (hε1 : ε ≤ 1) (hp : 0 ≤ p.im) : ∀ z ∈ H, 0 ≤ pot p ε z := fun z hz => by
  have h1 : nn p ε z ≤ rn p z := by
    rw [nn_norm]; nlinarith [rn_ge hp hz]
  have := Real.log_le_log (nn_pos hε) h1
  rw [pot]; linarith

theorem ln_lap (hε : 0 < ε) (z : ℂ) : Laplacian.laplacian (fun x => Real.log (nn p ε x)) z = 4 * ε ^ 2 / nn p ε z ^ 2 := by
  rw [laplacian_eq_fderiv_fderiv ((ln_smooth hε).of_le (by simp))]
  have hr : ∀ w : ℂ, HasFDerivAt (fun x : ℂ => x.re - p.re) Complex.reCLM w := fun w => Complex.reCLM.hasFDerivAt.sub_const _
  have hi : ∀ w : ℂ, HasFDerivAt (fun x : ℂ => x.im - p.im) Complex.imCLM w := fun w => Complex.imCLM.hasFDerivAt.sub_const _
  have hn : ∀ w : ℂ, HasFDerivAt (nn p ε) ((2 * (w.re - p.re)) • Complex.reCLM + (2 * (w.im - p.im)) • Complex.imCLM) w := fun w => by
    have h1 := (((hr w).pow 2).add ((hi w).pow 2)).add_const (ε ^ 2)
    refine h1.congr_fderiv ?_
    ext <;> simp
  have h1 : ∀ w : ℂ, fderiv ℝ (fun x => Real.log (nn p ε x)) w =
      (nn p ε w)⁻¹ • ((2 * (w.re - p.re)) • Complex.reCLM + (2 * (w.im - p.im)) • Complex.imCLM) := fun w =>
    ((hn w).log (nn_pos hε).ne').fderiv
  have e1 : (fun w => fderiv ℝ (fun x => Real.log (nn p ε x)) w 1) = fun w => (nn p ε w)⁻¹ * (2 * (w.re - p.re)) := by
    funext w; rw [h1 w]; simp
  have e2 : (fun w => fderiv ℝ (fun x => Real.log (nn p ε x)) w Complex.I) = fun w => (nn p ε w)⁻¹ * (2 * (w.im - p.im)) := by
    funext w; rw [h1 w]; simp
  have hinv : HasFDerivAt (fun w => (nn p ε w)⁻¹) _ z := (hasDerivAt_inv (nn_pos (p := p) (x := z) hε).ne').comp_hasFDerivAt z (hn z)
  have g1 : fderiv ℝ (fun w => (nn p ε w)⁻¹ * (2 * (w.re - p.re))) z = _ := (hinv.mul ((hr z).const_mul 2)).fderiv
  have g2 : fderiv ℝ (fun w => (nn p ε w)⁻¹ * (2 * (w.im - p.im))) z = _ := (hinv.mul ((hi z).const_mul 2)).fderiv
  rw [e1, e2, g1, g2]
  have h0 := (nn_pos (p := p) (x := z) hε).ne'
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  field_simp
  rw [nn]; ring

theorem rn_harm (hp : 0 ≤ p.im) {z : ℂ} (hz : z ∈ H) : HarmonicAt (fun x => Real.log (rn p x)) z := by
  let c : ℂ := (starRingEnd ℂ) p - Complex.I
  have hc : ∀ x, rn p x = ‖x - c‖ ^ 2 := fun x => by
    rw [rn, Complex.sq_norm, Complex.normSq_apply]
    simp only [c, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]; ring
  have h0 : z - c ≠ 0 := fun h => by
    have := rn_pos hp hz
    rw [hc, h] at this; simp at this
  have h1 : HarmonicAt (fun x => Real.log ‖x - c‖) z :=
    AnalyticAt.harmonicAt_log_norm (f := fun x => x - c) (analyticAt_id.sub analyticAt_const) h0
  have h2 := h1.const_smul (c := (2 : ℝ))
  refine (harmonicAt_congr_nhds (Eventually.of_forall fun x => ?_)).1 h2
  show 2 * Real.log ‖x - c‖ = Real.log (rn p x)
  rw [hc, Real.log_pow]; norm_num

/-- **The Laplacian.** -/
theorem pot_nl (hε : 0 < ε) (hp : 0 ≤ p.im) {z : ℂ} (hz : z ∈ H) : nl (pot p ε) z = ε ^ 2 / (Real.pi * nn p ε z ^ 2) := by
  have h1 := rn_harm hp hz
  have h2 : ContDiffAt ℝ 2 (fun x => Real.log (nn p ε x)) z := (ln_smooth hε).contDiffAt.of_le (by simp)
  have e : pot p ε = (2 : ℝ)⁻¹ • ((fun x => Real.log (rn p x)) - fun x => Real.log (nn p ε x)) := by
    funext x; simp only [pot, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have g1 := laplacian_smul (2 : ℝ)⁻¹ (h1.1.sub h2)
  have g2 := h1.1.laplacian_sub h2
  have g3 : Laplacian.laplacian (pot p ε) z = (2 : ℝ)⁻¹ * (0 - 4 * ε ^ 2 / nn p ε z ^ 2) := by
    rw [e]; refine g1.trans ?_
    rw [smul_eq_mul]; congr 1
    refine g2.trans ?_
    rw [ln_lap hε, h1.2.eq_of_nhds]; rfl
  rw [nl, g3]
  have h0 := (nn_pos (p := p) (x := z) hε).ne'
  field_simp
  norm_num

theorem pot_cont (hε : 0 < ε) (hp : 0 ≤ p.im) : ContinuousOn (nl (pot p ε)) H := by
  have h1 : ContinuousOn (fun z => ε ^ 2 / (Real.pi * nn p ε z ^ 2)) H := by
    have := (nn_smooth p ε).continuous
    exact (continuous_const.div (continuous_const.mul (this.pow 2)) fun z => by exact mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (nn_pos hε).ne')).continuousOn
  exact h1.congr fun z hz => pot_nl hε hp hz

theorem nl_smul (c : ℝ) {g : ℂ → ℝ} {z : ℂ} (hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g z) : nl (fun x => c * g x) z = c * nl g z := by
  have := laplacian_smul c (hg.of_le (m := 2) (by simp))
  rw [nl, nl, show (fun x => c * g x) = c • g from rfl, this, smul_eq_mul]; ring

/-- Upper bound away from the point. -/
theorem pot_le (hp : 0 ≤ p.im) (hx : x ∈ H) {r : ℝ} (hr : 0 < r) (h : r ≤ ‖x - p‖) :
    pot p ε x ≤ Real.log (1 + (2 * p.im + 1) / r) := by
  have hd : 0 < ‖x - p‖ := hr.trans_le h
  have h1 : ‖x - p‖ ^ 2 ≤ nn p ε x := by rw [nn_norm]; nlinarith [sq_nonneg ε]
  have h2 := Real.log_le_log (by positivity) h1
  have h3 := Real.log_le_log (rn_pos hp hx) (rn_le hp hx)
  rw [Real.log_pow] at h2 h3
  have h4 : Real.log (‖x - p‖ + (2 * p.im + 1)) - Real.log ‖x - p‖ ≤ Real.log (1 + (2 * p.im + 1) / r) := by
    rw [← Real.log_div (by positivity) hd.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [add_div, div_self hd.ne']
    gcongr
  push_cast at h2 h3
  rw [pot]; linarith

/-- Lower bound near the point. -/
theorem pot_ge (hε : 0 < ε) (hp : 0 ≤ p.im) (hx : x ∈ H) {s : ℝ} (h : ‖x - p‖ ≤ s) :
    -Real.log (s ^ 2 + ε ^ 2) / 2 ≤ pot p ε x := by
  have h1 : 0 ≤ Real.log (rn p x) := Real.log_nonneg (by nlinarith [rn_ge hp hx, sq_nonneg ‖x - p‖])
  have h2 : Real.log (nn p ε x) ≤ Real.log (s ^ 2 + ε ^ 2) := by
    refine Real.log_le_log (nn_pos hε) ?_
    rw [nn_norm]; gcongr
  rw [pot]; linarith

end IGBlueprint.Lib.N78_Mli
