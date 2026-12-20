import IGBlueprint.Lib.N37_3AwayV

/-!
# Node 37.3, the energy clause: functions decaying at infinity

`Decay Φ`: `Φ` is holomorphic on the exterior `{R < |w|}` of a disc, `|Φ w| ≤ K/|w|` there, and
`Φ` is real on the real axis far out. The class is closed under sums and real multiples.

**`awayEnergy_of_decay`**: if `D = Im Φ` on `H` far out, with `Decay Φ`, then `awayEnergy A D` for
every bounded `A ⊆ ℝ`. The plateau `ψ = rcut ρ` equals `1` on a disc containing `A` and the
region where `Φ` is not controlled; `G = (1 − ψ) Im Φ` is smooth on `ℂ`, vanishes on `ℝ`, and the
Cauchy estimate `|Φ'| ≤ 4K/|w|²` gives `|∇G|² , G²/(1+|w|²) = O((1+|w|)⁻⁴)`, integrable on
`ℂ = ℝ²`; `dirichletMember_of_smooth` concludes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N37_3A

open IGBlueprint QuantumZipper

/-- Holomorphic near infinity, `O(1/|w|)`, and real on the real axis far out. -/
def Decay (Φ : ℂ → ℂ) : Prop :=
  ∃ R K : ℝ, 0 ≤ R ∧ 0 ≤ K ∧ DifferentiableOn ℂ Φ {w | R < ‖w‖} ∧
    (∀ w : ℂ, R < ‖w‖ → ‖Φ w‖ ≤ K / ‖w‖) ∧ ∀ x : ℝ, R < |x| → (Φ x).im = 0

theorem isOpen_ext (R : ℝ) : IsOpen {w : ℂ | R < ‖w‖} := isOpen_lt continuous_const continuous_norm

theorem decay_zero : Decay fun _ => 0 :=
  ⟨0, 0, le_rfl, le_rfl, differentiableOn_const 0, fun w _ => by simp, fun x _ => by simp⟩

theorem Decay.add {Φ Ψ : ℂ → ℂ} (h1 : Decay Φ) (h2 : Decay Ψ) : Decay fun w => Φ w + Ψ w := by
  obtain ⟨R1, K1, hR1, hK1, hd1, hb1, hr1⟩ := h1
  obtain ⟨R2, K2, hR2, hK2, hd2, hb2, hr2⟩ := h2
  have l1 : ∀ {t : ℝ}, max R1 R2 < t → R1 < t := fun h => lt_of_le_of_lt (le_max_left _ _) h
  have l2 : ∀ {t : ℝ}, max R1 R2 < t → R2 < t := fun h => lt_of_le_of_lt (le_max_right _ _) h
  refine ⟨max R1 R2, K1 + K2, le_max_of_le_left hR1, by positivity, ?_, fun w hw => ?_,
    fun x hx => ?_⟩
  · exact (hd1.mono fun w hw => l1 hw).add (hd2.mono fun w hw => l2 hw)
  · calc ‖Φ w + Ψ w‖ ≤ ‖Φ w‖ + ‖Ψ w‖ := norm_add_le _ _
      _ ≤ K1 / ‖w‖ + K2 / ‖w‖ := add_le_add (hb1 w (l1 hw)) (hb2 w (l2 hw))
      _ = (K1 + K2) / ‖w‖ := by ring
  · rw [add_im, hr1 x (l1 hx), hr2 x (l2 hx), add_zero]

theorem Decay.smul (c : ℝ) {Φ : ℂ → ℂ} (h : Decay Φ) : Decay fun w => (c : ℂ) * Φ w := by
  obtain ⟨R, K, hR, hK, hd, hb, hr⟩ := h
  refine ⟨R, |c| * K, hR, by positivity, (differentiableOn_const _).mul hd, fun w hw => ?_,
    fun x hx => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hb w hw) (abs_nonneg c)
  · rw [im_ofReal_mul, hr x hx, mul_zero]

theorem decay_sum {ι : Type*} (s : Finset ι) (Φ : ι → ℂ → ℂ) (h : ∀ i ∈ s, Decay (Φ i)) :
    Decay fun w => ∑ i ∈ s, Φ i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using decay_zero
  | insert a s ha ih =>
    have e : (fun w => ∑ i ∈ insert a s, Φ i w) = fun w => Φ a w + ∑ i ∈ s, Φ i w :=
      funext fun w => Finset.sum_insert ha
    rw [e]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Cauchy's estimate far out.** -/
theorem norm_deriv_le_far {g : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hg : DifferentiableOn ℂ g {w | R < ‖w‖}) {w : ℂ} (hw : 2 * R < ‖w‖) {B : ℝ}
    (hB : ∀ ζ : ℂ, ‖w‖ / 2 ≤ ‖ζ‖ → ‖g ζ‖ ≤ B) : ‖deriv g w‖ ≤ B / (‖w‖ / 2) := by
  have hr : 0 < ‖w‖ / 2 := by linarith
  have key : ∀ ζ : ℂ, ‖ζ - w‖ ≤ ‖w‖ / 2 → ‖w‖ / 2 ≤ ‖ζ‖ := fun ζ hζ => by
    have := norm_sub_norm_le w (w - ζ)
    rw [sub_sub_cancel, norm_sub_rev] at this
    linarith
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_ fun ζ hζ => hB ζ (key ζ ?_)
  · refine (hg.mono ?_).diffContOnCl
    rw [closure_ball w hr.ne']
    intro ζ hζ
    rw [mem_closedBall, dist_eq_norm] at hζ
    show R < ‖ζ‖
    linarith [key ζ hζ]
  · rw [mem_sphere, dist_eq_norm] at hζ
    exact hζ.le

theorem norm_fderiv_im_le {Φ : ℂ → ℂ} {w : ℂ} (hΦ : DifferentiableAt ℂ Φ w) :
    ‖fderiv ℝ (fun z => (Φ z).im) w‖ ≤ ‖deriv Φ w‖ := by
  have h1 : HasFDerivAt (fun z => (Φ z).im) (Complex.imCLM.comp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Φ w)).restrictScalars ℝ)) w :=
    Complex.imCLM.hasFDerivAt.comp w (hΦ.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [h1.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, Complex.imCLM_apply, smul_eq_mul]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, mul_comm]

theorem rpow_neg_four {x : ℝ} (hx : 0 < x) : x ^ (-(4 : ℝ)) = 1 / x ^ 4 := by
  rw [Real.rpow_neg hx.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]

theorem integrable_four : Integrable (fun w : ℂ => (1 + ‖w‖) ^ (-(4 : ℝ))) :=
  integrable_one_add_norm (by rw [Complex.finrank_real_complex]; norm_num)

/-- **The energy clause from a decaying holomorphic function.** -/
theorem awayEnergy_of_decay {A : Set ℝ} (hA : Bornology.IsBounded A) {D : ℂ → ℝ}
    {Φ : ℂ → ℂ} (hΦ : Decay Φ) {R0 : ℝ} (hD : ∀ w ∈ H, R0 < ‖w‖ → D w = (Φ w).im) :
    awayEnergy A D := by
  obtain ⟨R, K, hR, hK, hd, hb, hr⟩ := hΦ
  obtain ⟨a, ha⟩ := hA.subset_closedBall (0 : ℝ)
  set ρ : ℝ := max (max (2 * R) R0) (max a 0) + 1 with hρ
  have hρR : 2 * R < ρ := by
    have := le_max_left (2 * R) R0; have := le_max_left (max (2 * R) R0) (max a 0); linarith
  have hρR0 : R0 < ρ := by
    have := le_max_right (2 * R) R0; have := le_max_left (max (2 * R) R0) (max a 0); linarith
  have hρa : a < ρ := by
    have := le_max_left a 0; have := le_max_right (max (2 * R) R0) (max a 0); linarith
  have hρ1 : 1 ≤ ρ := by
    have := le_max_right a 0; have := le_max_right (max (2 * R) R0) (max a 0); linarith
  have hρ0 : 0 < ρ := by linarith
  set ψ : ℂ → ℝ := rcut ρ with hψ
  have hψ1 : ∀ w : ℂ, ‖w‖ ≤ ρ → ψ w = 1 := fun w hw => rcut_eq_one hρ0 hw
  have hψ0 : ∀ w : ℂ, 2 * ρ ≤ ‖w‖ → ψ w = 0 := fun w hw => rcut_eq_zero hρ0 hw
  -- the plateau
  have hpl : plateau (Complex.ofReal '' A) ⊤ ψ 1 := by
    refine ⟨contDiff_rcut ρ, hasCompactSupport_rcut hρ0, fun _ _ => trivial, ball 0 ρ,
      isOpen_ball, ?_, fun w hw => hψ1 w ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      have := ha hx
      rw [mem_closedBall, dist_zero_right] at this
      rw [mem_ball, dist_zero_right, Complex.norm_real]
      linarith
    · rw [mem_ball, dist_zero_right] at hw
      exact hw.le
  -- the smooth function
  set G : ℂ → ℝ := fun w => if R < ‖w‖ then (1 - ψ w) * (Φ w).im else 0 with hG
  have hGle : ∀ w : ℂ, ‖w‖ ≤ ρ → G w = 0 := fun w hw => by
    simp only [hG, hψ1 w hw, sub_self, zero_mul, ite_self]
  have hGgt : ∀ w : ℂ, R < ‖w‖ → G w = (1 - ψ w) * (Φ w).im := fun w hw => by
    simp only [hG, if_pos hw]
  have hIm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => (Φ w).im) {w | R < ‖w‖} :=
    Complex.imCLM.contDiff.comp_contDiffOn ((hd.contDiffOn (isOpen_ext R)).restrict_scalars ℝ)
  have hGs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G := by
    refine contDiff_iff_contDiffAt.2 fun w0 => ?_
    by_cases h : R < ‖w0‖
    · have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => (1 - ψ w) * (Φ w).im) w0 :=
        (contDiffAt_const.sub (contDiff_rcut ρ).contDiffAt).mul
          (hIm.contDiffAt ((isOpen_ext R).mem_nhds h))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ext R).mem_nhds h] with w hw using hGgt w hw
    · push_neg at h
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (show w0 ∈ ball (0 : ℂ) ρ by
        rw [mem_ball, dist_zero_right]; linarith)] with w hw
      rw [mem_ball, dist_zero_right] at hw
      exact hGle w hw.le
  have hG0 : ∀ x : ℝ, G x = 0 := fun x => by
    by_cases h : R < ‖(x : ℂ)‖
    · rw [hGgt _ h, hr x (by rwa [Complex.norm_real, Real.norm_eq_abs] at h), mul_zero]
    · simp only [hG, if_neg h]
  -- bounds
  have hψI : ∀ w, |1 - ψ w| ≤ 1 := fun w => by
    have := rcut_mem_Icc ρ w
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hGb : ∀ w : ℂ, G w ^ 2 / (1 + ‖w‖ ^ 2) ≤ 8 * K ^ 2 * (1 + ‖w‖) ^ (-(4 : ℝ)) := fun w => by
    by_cases hw : ‖w‖ ≤ ρ
    · rw [hGle w hw]
      norm_num
      positivity
    · push_neg at hw
      have hw1 : 1 ≤ ‖w‖ := by linarith
      have hwR : R < ‖w‖ := by linarith
      have h1 : |G w| ≤ K / ‖w‖ := by
        rw [hGgt w hwR, abs_mul]
        calc |1 - ψ w| * |(Φ w).im| ≤ 1 * ‖Φ w‖ :=
              mul_le_mul (hψI w) (Complex.abs_im_le_norm _) (abs_nonneg _) zero_le_one
          _ ≤ K / ‖w‖ := by rw [one_mul]; exact hb w hwR
      have h2 : G w ^ 2 ≤ (K / ‖w‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hn : 0 < ‖w‖ := by linarith
      have e1 : (1 + ‖w‖) ^ 2 ≤ 4 * ‖w‖ ^ 2 := by nlinarith
      have e2 : (1 + ‖w‖) ^ 2 ≤ 2 * (1 + ‖w‖ ^ 2) := by nlinarith [sq_nonneg (‖w‖ - 1)]
      have e3 : (1 + ‖w‖) ^ 4 ≤ 8 * (‖w‖ ^ 2 * (1 + ‖w‖ ^ 2)) := by
        have := mul_le_mul e1 e2 (by positivity) (by positivity)
        nlinarith
      have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
      rw [rpow_neg_four (by positivity)]
      calc G w ^ 2 / (1 + ‖w‖ ^ 2) ≤ (K / ‖w‖) ^ 2 / (1 + ‖w‖ ^ 2) :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ = K ^ 2 / (‖w‖ ^ 2 * (1 + ‖w‖ ^ 2)) := by rw [div_pow, div_div]
        _ ≤ K ^ 2 / ((1 + ‖w‖) ^ 4 / 8) :=
            div_le_div_of_nonneg_left hK2 (by positivity) (by linarith)
        _ = 8 * K ^ 2 * (1 / (1 + ‖w‖) ^ 4) := by field_simp
  have hGc : Continuous G := hGs.continuous
  have hDm : IntegrableOn (fun z => G z ^ 2 / (1 + ‖z‖ ^ 2)) (points hWin) := by
    refine Integrable.integrableOn ?_
    refine (integrable_four.const_mul (8 * K ^ 2)).mono'
      ((hGc.pow 2).div (continuous_const.add (continuous_norm.pow 2)) fun w =>
        (by positivity : (0 : ℝ) < 1 + ‖w‖ ^ 2).ne').aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hGb w
  -- the energy
  have hfc : Continuous fun z => ‖fderiv ℝ G z‖ ^ 2 :=
    ((hGs.continuous_fderiv (by simp)).norm).pow 2
  have hfb : ∀ w : ℂ, 2 * ρ < ‖w‖ → ‖fderiv ℝ G w‖ ^ 2 ≤ (16 * K) ^ 2 * (1 + ‖w‖) ^ (-(4 : ℝ)) :=
    fun w hw => by
      have hwR : 2 * R < ‖w‖ := by linarith
      have hn : 0 < ‖w‖ := by linarith
      have hev : G =ᶠ[𝓝 w] fun z => (Φ z).im := by
        filter_upwards [(isOpen_ext (2 * ρ)).mem_nhds hw] with z hz
        have hz' : 2 * ρ < ‖z‖ := hz
        rw [hGgt z (by linarith), hψ0 z hz'.le, sub_zero, one_mul]
      have hda : DifferentiableAt ℂ Φ w := hd.differentiableAt ((isOpen_ext R).mem_nhds (by
        show R < ‖w‖; linarith))
      have h1 : ‖fderiv ℝ G w‖ ≤ 4 * K / ‖w‖ ^ 2 := by
        rw [hev.fderiv_eq]
        refine (norm_fderiv_im_le hda).trans ?_
        have hc := norm_deriv_le_far hR hd hwR (B := 2 * K / ‖w‖) fun ζ hζ => by
          have hζR : R < ‖ζ‖ := by linarith
          refine (hb ζ hζR).trans ?_
          rw [div_le_div_iff₀ (by linarith) hn]
          nlinarith
        refine hc.trans (le_of_eq ?_)
        field_simp
        ring
      have h2 : ‖fderiv ℝ G w‖ ^ 2 ≤ (4 * K / ‖w‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      refine h2.trans ?_
      rw [rpow_neg_four (by positivity), div_pow, mul_one_div, div_le_div_iff₀ (by positivity)
        (by positivity)]
      have e1 : (1 + ‖w‖) ≤ 2 * ‖w‖ := by linarith
      have e4 : (1 + ‖w‖) ^ 4 ≤ 16 * ‖w‖ ^ 4 := by
        have := pow_le_pow_left₀ (by positivity) e1 4
        nlinarith
      have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
      nlinarith
  have hE : IntegrableOn (fun z => ‖fderiv ℝ G z‖ ^ 2) (points hWin) := by
    refine Integrable.integrableOn ?_
    have h1 : IntegrableOn (fun z => ‖fderiv ℝ G z‖ ^ 2) (closedBall (0 : ℂ) (2 * ρ)) :=
      hfc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have h2 : IntegrableOn (fun z => ‖fderiv ℝ G z‖ ^ 2) (closedBall (0 : ℂ) (2 * ρ))ᶜ := by
      refine (integrable_four.const_mul ((16 * K) ^ 2)).integrableOn.mono'
        hfc.aestronglyMeasurable ((ae_restrict_iff' measurableSet_closedBall.compl).2
          (Eventually.of_forall fun w hw => ?_))
      rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hw
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hfb w hw
    have := h1.union h2
    rwa [union_compl_self, integrableOn_univ] at this
  refine ⟨ψ, hpl, dirichletMember_of_smooth hGs hG0 hE hDm fun z hz => ?_⟩
  show (1 - ψ z) * D z = G z
  by_cases hz' : ‖z‖ ≤ ρ
  · rw [hGle z hz', hψ1 z hz', sub_self, zero_mul]
  · push_neg at hz'
    rw [hGgt z (by linarith), hD z hz (by linarith)]

end IGBlueprint.Lib.N37_3A
