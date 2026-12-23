import IGBlueprint.Lib.N72_4FinSen
import IGBlueprint.Lib.N72_0FinJrk
import IGBlueprint.Lib.N27_1Q3

/-!
# Node 72.4, `PrbExStep`: the chart in turns and the smooth difference

`Fc w z y = exp (i (w + 2π (y + z)))`: the chart of the collision disk at the real point `z`; it is a bank chart of the disk of any radius below `1/2`.
`exists_smooth`: a function which is affine in `w + 2π (y + z)`, minus two disk functions, and which vanishes on the real line, is `G ∘ Fc` for a smooth
function `G` of compact support which vanishes on the circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_4Fin.Pex

open IGBlueprint IGBlueprint.Lib

/-- The chart at `z`. -/
def Fc (w z : ℝ) (y : ℂ) : ℂ := crc w (y + z)

/-- The argument of its derivative. -/
def ang (w z : ℝ) (y : ℂ) : ℝ := π / 2 + ((w : ℂ) + fullTurn * (y + z)).re

variable {w z : ℝ} {j : ℤ} {R : ℝ}

theorem Fc_diff (w z : ℝ) : Differentiable ℂ (Fc w z) := (crc_diff w).comp (differentiable_id.add_const _)

theorem ang_cont (w z : ℝ) : Continuous (ang w z) := by unfold ang; fun_prop

theorem Fc_lift (w z r : ℝ) : Lift (halfDisk r) (Fc w z) (ang w z) := by
  refine ⟨(ang_cont w z).continuousOn, fun y _ => ?_⟩
  have h1 : HasDerivAt (Fc w z) (Complex.exp (Complex.I * ((w : ℂ) + fullTurn * (y + z))) * (Complex.I * (fullTurn * 1))) y :=
    ((((hasDerivAt_id y).add_const (z : ℂ)).const_mul (fullTurn : ℂ)).const_add (w : ℂ) |>.const_mul Complex.I).cexp
  have hF : (0:ℝ) < fullTurn := by unfold fullTurn; positivity
  have h2 : Complex.exp (Complex.I * ((w : ℂ) + fullTurn * (y + z))) * (Complex.I * (fullTurn * 1)) =
      ((fullTurn * Real.exp (-((w : ℂ) + fullTurn * (y + z)).im) : ℝ) : ℂ) * cis (ang w z y) := by
    set o : ℂ := (w : ℂ) + fullTurn * (y + z) with ho
    have e1 : Complex.I * o = ((-o.im : ℝ) : ℂ) + (o.re : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    unfold cis ang
    rw [← ho, e1, Complex.exp_add, ← Complex.ofReal_exp]
    rw [show (((π / 2 + o.re : ℝ) : ℂ) * Complex.I) = (π : ℂ) / 2 * Complex.I + (o.re : ℂ) * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_pi_div_two_mul_I]
    push_cast; ring
  rw [h1.deriv]
  refine ⟨mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero Complex.I_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hF.ne') one_ne_zero)), ?_⟩
  rw [h2]
  have h3 : ‖cis (ang w z y)‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, h3, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem Fc_inj (w z : ℝ) : InjOn (Fc w z) (ball 0 (1/2)) := fun y hy y' hy' e => by
  have h : ∀ {y : ℂ}, y ∈ ball (0:ℂ) (1/2) → y + z ∈ ball (z : ℂ) (1/2) := fun {y} hy => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact mem_ball_zero_iff.1 hy
  exact add_right_cancel (crc_inj_ball w z (h hy) (h hy') e)

theorem Fc_D {y : ℂ} (hy : 0 < y.im) : Fc w z y ∈ D := crc_H (by simpa using hy)

theorem Fc_bank {r : ℝ} (h0 : 0 < r) (hr : r ≤ 1/2) : bankChart (points dWin) r (Fc w z) := by
  refine ⟨h0, (Fc_diff w z).differentiableOn, (Fc_inj w z).mono (inter_subset_right.trans (ball_subset_ball hr)),
    fun y hy => by rw [N46_1Noise.dpts]; exact Fc_D hy.1, fun x _ L hL hLc => ?_⟩
  have h1 : Fc w z x ∈ Lᶜ := fun h => by
    have h2 := hL h
    rw [N46_1Noise.dpts] at h2
    have h3 : ‖Fc w z x‖ = 1 := crc_real (by simp)
    exact absurd (mem_ball_zero_iff.1 h2) (by rw [h3]; exact lt_irrefl _)
  exact ((Fc_diff w z).continuous.continuousAt.eventually_mem (hLc.isClosed.isOpen_compl.mem_nhds h1)).filter_mono nhdsWithin_le_nhds

/-- Off the integers the chart does not meet the slit of the mark. -/
theorem slit_turn {v : ℂ} (h0 : 0 ≤ v.im) (hr : v.im = 0 → v.re ∈ Ioo ((j:ℝ) - 1) j) :
    1 - Complex.exp (Complex.I * (fullTurn * v)) ∈ Complex.slitPlane := by
  left
  set e := Complex.exp (Complex.I * (fullTurn * v)) with he
  have hF : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have h3 : ‖e‖ = Real.exp (-(fullTurn * v.im)) := by rw [he, Complex.norm_exp]; congr 1; simp
  have h4 := Complex.re_le_norm e
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  rcases h0.eq_or_lt with h0 | h0
  · have h5 : ‖e‖ = 1 := by rw [h3, ← h0]; simp
    refine lt_of_le_of_ne (h4.trans h5.le) fun h6 => ?_
    have h7 : e = 1 := by
      have h8 := Complex.sq_norm e
      rw [h5, Complex.normSq_apply, h6] at h8
      exact Complex.ext h6 (by simpa using (by nlinarith : e.im = 0))
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h7
    have h9 := hr h0.symm
    have h10 : v = n := by
      have : (fullTurn : ℂ) = 2 * π := by unfold fullTurn; push_cast; ring
      rw [this] at hn
      exact mul_left_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination hn)
    have h11 : v.re = n := by rw [h10]; simp
    rw [h11] at h9
    have a1 : j - 1 < n := by exact_mod_cast h9.1
    have a2 : n < j := by exact_mod_cast h9.2
    omega
  · refine h4.trans_lt ?_
    rw [h3, Real.exp_lt_one_iff]; nlinarith

/-- The radius fits between the integers. -/
def Fits (j : ℤ) (z R : ℝ) : Prop := 0 < R ∧ R ≤ 1/4 ∧ (j:ℝ) - 1 < z - 3/2*R ∧ z + 3/2*R < j

theorem Fits.mem (h : Fits j z R) {t : ℝ} (ht : |t| < 3/2*R) : t + z ∈ Ioo ((j:ℝ) - 1) j := by
  obtain ⟨-, -, h1, h2⟩ := h
  have := abs_lt.1 ht
  exact ⟨by linarith, by linarith⟩

theorem Fits.slit (h : Fits j z R) {y : ℂ} (h0 : 0 ≤ y.im) (hy : ‖y‖ < 3/2*R) : 1 - Fc w z y * cis (-w) ∈ Complex.slitPlane := by
  unfold Fc
  rw [crc_cis]
  refine slit_turn (j := j) (by simpa using h0) fun _ => ?_
  rw [Complex.add_re, Complex.ofReal_re]
  exact h.mem ((Complex.abs_re_le_norm y).trans_lt hy)

/-- The logarithm in the chart. -/
def lg (w z : ℝ) (ζ : ℂ) : ℂ := Complex.log (ζ * cis (-(w + fullTurn * z)))

theorem Fc_cis (y : ℂ) : Fc w z y * cis (-(w + fullTurn * z)) = Complex.exp (Complex.I * (fullTurn * y)) := by
  unfold Fc crc cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem lg_Fc {y : ℂ} (hy : ‖y‖ < 1/2) : lg w z (Fc w z y) = Complex.I * (fullTurn * y) := by
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm y).trans_lt hy)
  have e : (Complex.I * (fullTurn * y)).im = fullTurn * y.re := by simp
  unfold lg
  rw [Fc_cis, Complex.log_exp] <;> rw [e] <;> unfold fullTurn <;> nlinarith [Real.pi_pos]

theorem Fc_slit {y : ℂ} (hy : ‖y‖ < 1/2) : Fc w z y * cis (-(w + fullTurn * z)) ∈ Complex.slitPlane := by
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm y).trans_lt hy)
  have h := lg_Fc (w := w) (z := z) hy
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun h2 => ?_, by rw [Fc_cis]; exact Complex.exp_ne_zero _⟩
  have h3 : (lg w z (Fc w z y)).im = π := by unfold lg; rw [Complex.log_im, h2]
  have e : (Complex.I * (fullTurn * y)).im = fullTurn * y.re := by simp
  rw [h, e] at h3
  unfold fullTurn at h3
  nlinarith [Real.pi_pos]

theorem lg_smooth {ζ : ℂ} (h : ζ * cis (-(w + fullTurn * z)) ∈ Complex.slitPlane) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lg w z) ζ :=
  ContDiffAt.comp ζ (g := Complex.log) ((Complex.contDiffAt_log h).restrict_scalars ℝ) (contDiffAt_id.mul contDiffAt_const)

/-- **The smooth difference.** -/
theorem exists_smooth (h : Fits j z R) (A B₁ B₂ E : ℝ)
    (h0 : ∀ t : ℝ, |t| < 3/2*R → A + B₁ * (fullTurn * t) + E * (1 - Fc w z t * cis (-w)).arg = 0) :
    ∃ G : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧ HasCompactSupport G ∧ (∀ ζ ∈ circle, G ζ = 0) ∧
      ∀ y : ℂ, 0 < y.im → ‖y‖ < R → G (Fc w z y) = A + B₁ * (fullTurn * y.re) + B₂ * (fullTurn * y.im) + E * (1 - Fc w z y * cis (-w)).arg := by
  have hR := h.1
  have hR4 := h.2.1
  have hF : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  set S : Set ℂ := {ζ | ζ * cis (-(w + fullTurn * z)) ∈ Complex.slitPlane} with hS
  have hSo : IsOpen S := Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hlc : ContinuousOn (fun ζ => |(lg w z ζ).im|) S := fun ζ hζ =>
    ((Complex.continuous_im.continuousAt.comp (lg_smooth hζ).continuousAt).abs).continuousWithinAt
  set U : Set ℂ := (S ∩ (fun ζ => |(lg w z ζ).im|) ⁻¹' Iio (fullTurn * (3/2*R))) ∩ {ζ | 1 - ζ * cis (-w) ∈ Complex.slitPlane} with hU
  have hUo : IsOpen U := (hlc.isOpen_inter_preimage hSo isOpen_Iio).inter (Complex.isOpen_slitPlane.preimage (by fun_prop))
  set K : Set ℂ := Fc w z '' ({y : ℂ | 0 ≤ y.im} ∩ closedBall 0 R) with hK
  have hKc : IsCompact K := (((isCompact_closedBall (0:ℂ) R).inter_left (isClosed_le continuous_const Complex.continuous_im))).image (Fc_diff w z).continuous
  have hKU : K ⊆ U := by
    rintro _ ⟨y, ⟨hy0, hy⟩, rfl⟩
    have hy1 : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 hy
    have hy2 : ‖y‖ < 1/2 := by linarith
    refine ⟨⟨Fc_slit hy2, ?_⟩, h.slit hy0 (by linarith)⟩
    show |(lg w z (Fc w z y)).im| < _
    rw [lg_Fc hy2, show (Complex.I * (fullTurn * y)).im = fullTurn * y.re by simp, abs_mul, abs_of_pos hF]
    exact mul_lt_mul_of_pos_left (((Complex.abs_re_le_norm y).trans hy1).trans_lt (by linarith)) hF
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hKc hUo hKU
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV hKc.isClosed hKV
  set q : ℂ → ℝ := fun ζ => A + B₁ * (lg w z ζ).im - B₂ * (lg w z ζ).re + E * (1 - ζ * cis (-w)).arg with hq
  have hsm : ∀ ζ ∈ U, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q ζ := fun ζ hζ => by
    have h1 := lg_smooth hζ.1.1
    have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ζ => (lg w z ζ).im) ζ := Complex.imCLM.contDiff.contDiffAt.comp ζ h1
    have h3 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ζ => (lg w z ζ).re) ζ := Complex.reCLM.contDiff.contDiffAt.comp ζ h1
    exact ((contDiffAt_const.add (contDiffAt_const.mul h2)).sub (contDiffAt_const.mul h3)).add (N72_0Fin.Loj.contDiffAt_term hζ.2)
  have htχ : tsupport χ ⊆ U := by rw [tsupport, hχs]; exact hVU
  have hcs : HasCompactSupport χ := by rw [HasCompactSupport, tsupport, hχs]; exact hVc
  refine ⟨fun ζ => χ ζ * q ζ, ?_, hcs.mul_right, fun ζ hζ => ?_, fun y hy0 hy => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases hζ : ζ ∈ tsupport χ
    · exact (hχ.contDiffAt).mul (hsm ζ (htχ hζ))
    · refine contDiffAt_const (c := (0:ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hζ] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  · by_cases hζU : ζ ∈ U
    · have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
      set t : ℝ := (lg w z ζ).im / fullTurn with ht
      have h2 : (lg w z ζ).re = 0 := by
        unfold lg; rw [Complex.log_re, norm_mul, h1]; unfold cis; rw [Complex.norm_exp_ofReal_mul_I]; simp
      have h3 : lg w z ζ = Complex.I * (fullTurn * (t : ℂ)) := by
        have : (lg w z ζ).im = fullTurn * t := by rw [ht]; field_simp
        apply Complex.ext <;> simp [h2, this]
      have h4 : |t| < 3/2*R := by
        have := hζU.1.2
        rw [ht, abs_div, abs_of_pos hF, div_lt_iff₀ hF, mul_comm]; exact this
      have h5 : ζ = Fc w z t := by
        have h6 : Complex.exp (lg w z ζ) = ζ * cis (-(w + fullTurn * z)) := Complex.exp_log (Complex.slitPlane_ne_zero hζU.1.1)
        rw [h3, ← Fc_cis (w := w) (z := z)] at h6
        exact (mul_right_cancel₀ (Complex.exp_ne_zero _) h6).symm
      have h7 : q ζ = 0 := by
        rw [← h0 t h4, ← h5]
        show A + B₁ * (lg w z ζ).im - B₂ * (lg w z ζ).re + _ = _
        rw [h2, show (lg w z ζ).im = fullTurn * t by rw [ht]; field_simp]; ring
      show χ ζ * q ζ = 0
      rw [h7, mul_zero]
    · show χ ζ * q ζ = 0
      rw [image_eq_zero_of_notMem_tsupport fun h => hζU (htχ h), zero_mul]
  · have h1 : χ (Fc w z y) = 1 := (hχ1 _).1 ⟨y, ⟨hy0.le, mem_closedBall_zero_iff.2 hy.le⟩, rfl⟩
    show χ _ * q _ = _
    rw [h1, one_mul]
    show A + B₁ * (lg w z (Fc w z y)).im - B₂ * (lg w z (Fc w z y)).re + _ = _
    rw [lg_Fc (by linarith)]
    simp

end IGBlueprint.Lib.N72_4Fin.Pex
