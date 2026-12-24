import IGBlueprint.Lib.N72_7FinAbsDefs
import IGBlueprint.Lib.N64_7FinBdy

/-!
# Node 72.7, `AbsBankN`: the coordinates `circ` and `kh`

`circ y τ` is injective and continuous on the closed half-plane and takes the open half-plane onto the disc. On the closed half-plane `circ y τ ∘ kh ρ τ` is
`dk y ρ`, the half disc of `Near` in the domain. If infinity goes to the tip, the negative half-line goes onto the arc from the tip to `y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (mE mE_mem mE_cont mE_inj)

/-- The half disc of `Near`, in the closed disc of the domain at the time `v`. -/
def dk (y ρ : ℝ) : SphereMap := fun z => pt (Complex.exp (Complex.I * ((y : ℂ) + ρ * mE z)))

variable {τ : ℝ} {u w : ℂ}

theorem den_ne (hu : 0 ≤ u.im) : 1 + τ * u - Complex.I * u ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  have h3 : u.re = τ * u.im := by linarith
  rw [h3] at h1
  nlinarith [mul_nonneg (mul_self_nonneg τ) hu]

theorem sub_ne : (τ : ℂ) - Complex.I ≠ 0 := fun h => by
  have h2 := congrArg Complex.im h
  simp at h2

theorem norm_eq (τ : ℝ) (u : ℂ) : Complex.normSq (1 + τ * u + Complex.I * u) = Complex.normSq (1 + τ * u - Complex.I * u) - 4 * u.im := by
  simp only [Complex.normSq_apply]; simp; ring

/-- The linear fraction in `circ`. -/
def mob (τ : ℝ) (u : ℂ) : ℂ := (1 + τ * u + Complex.I * u) / (1 + τ * u - Complex.I * u)

theorem mob_inj (hu : 0 ≤ u.im) (hw : 0 ≤ w.im) (h : mob τ u = mob τ w) : u = w := by
  unfold mob at h
  rw [div_eq_div_iff (den_ne hu) (den_ne hw)] at h
  have h1 : (2 * Complex.I) * (u - w) = 0 := by linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (by simp))

theorem mob_ne (hu : 0 ≤ u.im) : mob τ u ≠ (τ + Complex.I) / (τ - Complex.I) := fun h => by
  unfold mob at h
  rw [div_eq_div_iff (den_ne hu) sub_ne] at h
  have h1 : (2 * Complex.I) * (1 : ℂ) = 0 := by linear_combination -h - (2 * u + 0) * (Complex.I_sq) + 2 * u * Complex.I_sq
  simp at h1

theorem mob_lt (hu : 0 < u.im) : ‖mob τ u‖ < 1 := by
  have h1 := norm_eq τ u
  have h2 := Complex.normSq_pos.2 (den_ne (τ := τ) hu.le)
  rw [← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, mob, Complex.normSq_div, div_lt_one h2]
  linarith

theorem im_of_mob (hd : 1 + τ * u - Complex.I * u ≠ 0) (h : ‖mob τ u‖ ≤ 1) : 0 ≤ u.im := by
  have h1 := norm_eq τ u
  have h2 := Complex.normSq_pos.2 hd
  rw [← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, mob, Complex.normSq_div, div_le_one h2] at h
  linarith

theorem mob_surj {v : ℂ} (hv : ‖v‖ < 1) : ∃ u : ℂ, 0 < u.im ∧ mob τ u = v := by
  have hn : Complex.normSq v < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg v]
  rw [Complex.normSq_apply] at hn
  have h1 : τ * (1 - v) + Complex.I * (1 + v) ≠ 0 := fun h => by
    have h2 := congrArg Complex.re h
    have h3 := congrArg Complex.im h
    simp at h2 h3
    have h4 : (1 - v.re) * (-(τ * v.im) + (1 + v.re)) + v.im * (τ * (1 - v.re) - v.im) = 0 := by rw [h3, show τ * (1 - v.re) - v.im = 0 by linarith]; ring
    nlinarith
  set u := (v - 1) / (τ * (1 - v) + Complex.I * (1 + v)) with hu
  have h2 : u * (τ * (1 - v) + Complex.I * (1 + v)) = v - 1 := div_mul_cancel₀ _ h1
  have h3 : 1 + τ * u + Complex.I * u = v * (1 + τ * u - Complex.I * u) := by linear_combination h2
  have hd : 1 + τ * u - Complex.I * u ≠ 0 := fun h => by
    rw [h, mul_zero] at h3
    have h4 : (2 * Complex.I) * u = 0 := by linear_combination h3 - h
    have h5 : u = 0 := (mul_eq_zero.1 h4).resolve_left (by simp)
    rw [h5] at h; simp at h
  have h4 : mob τ u = v := by unfold mob; rw [h3, mul_div_cancel_right₀ _ hd]
  refine ⟨u, lt_of_le_of_ne (im_of_mob hd (h4 ▸ hv.le)) fun e => ?_, h4⟩
  have h5 := norm_eq τ u
  rw [← e, mul_zero, sub_zero] at h5
  have h6 : ‖mob τ u‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, mob, Complex.normSq_div, h5, div_self (Complex.normSq_pos.2 hd).ne']
  rw [h4] at h6
  nlinarith [norm_nonneg v]

theorem circ_pt (y τ : ℝ) (u : ℂ) : circ y τ (pt u) = pt (cis y * mob τ u) := by
  unfold circ mob; rw [ite_eq_right (show ¬ pt u = pole from OnePoint.coe_ne_infty u)]; rfl

theorem circ_pole (y τ : ℝ) : circ y τ pole = pt (cis y * ((τ + Complex.I) / (τ - Complex.I))) := by
  unfold circ; rw [ite_eq_left rfl]

theorem cis_ne (y : ℝ) : cis y ≠ 0 := Complex.exp_ne_zero _

theorem norm_cis (y : ℝ) : ‖cis y‖ = 1 := Complex.norm_exp_ofReal_mul_I y

theorem circ_inj (y τ : ℝ) : InjOn (circ y τ) (closure half) := by
  intro a ha b hb h
  rcases N1_1.mem_cl_cases ha with rfl | ⟨u, hu, rfl⟩ <;> rcases N1_1.mem_cl_cases hb with rfl | ⟨w, hw, rfl⟩
  · rfl
  · rw [circ_pole, circ_pt] at h
    exact absurd (mul_left_cancel₀ (cis_ne y) (OnePoint.coe_injective h)).symm (mob_ne hw)
  · rw [circ_pole, circ_pt] at h
    exact absurd (mul_left_cancel₀ (cis_ne y) (OnePoint.coe_injective h)) (mob_ne hu)
  · rw [circ_pt, circ_pt] at h
    rw [mob_inj hu hw (mul_left_cancel₀ (cis_ne y) (OnePoint.coe_injective h))]

theorem circ_maps (y τ : ℝ) : MapsTo (circ y τ) half disc := by
  rintro _ ⟨u, hu, rfl⟩
  rw [circ_pt]
  refine ⟨_, ?_, rfl⟩
  rw [D, mem_ball_zero_iff, norm_mul, norm_cis, one_mul]
  exact mob_lt hu

theorem circ_surj (y τ : ℝ) : SurjOn (circ y τ) half disc := by
  rintro _ ⟨v, hv, rfl⟩
  rw [D, mem_ball_zero_iff] at hv
  obtain ⟨u, hu, h⟩ := mob_surj (τ := τ) (v := (cis y)⁻¹ * v) (by rwa [norm_mul, norm_inv, norm_cis, inv_one, one_mul])
  exact ⟨pt u, ⟨u, hu, rfl⟩, by rw [circ_pt, h, mul_inv_cancel_left₀ (cis_ne y)]⟩

theorem circ_cont (y τ : ℝ) : ContinuousOn (circ y τ) (closure half) := by
  intro q hq
  refine ContinuousAt.continuousWithinAt ?_
  rcases N1_1.mem_cl_cases hq with rfl | ⟨u, hu, rfl⟩
  · have h1 : ContinuousAt (fun m : ℂ => pt (cis y * ((m - τ - Complex.I) / (m - τ + Complex.I)))) (value (exchange pole)) := by
      refine OnePoint.continuous_coe.continuousAt.comp (continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_))
      rw [N7_1C.exchange_pole]
      show (0 : ℂ) - τ + Complex.I ≠ 0
      intro h; have := congrArg Complex.im h; simp at this
    have h2 : ContinuousAt (fun z => value (exchange z)) pole :=
      ContinuousAt.comp (g := value) (N64_7Fin.cont_value (by rw [N7_1C.exchange_pole]; exact OnePoint.coe_ne_infty _)) N17_2Rev.continuous_exchange.continuousAt
    refine (ContinuousAt.comp (f := fun z => value (exchange z)) (g := fun m : ℂ => pt (cis y * ((m - τ - Complex.I) / (m - τ + Complex.I)))) h1 h2).congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds (show pole ∈ ({pt 0} : Set Sph)ᶜ from fun h => OnePoint.infty_ne_coe _ h)] with z hz
    induction z using OnePoint.rec with
    | infty =>
      show pt (cis y * ((value (exchange pole) - τ - Complex.I) / (value (exchange pole) - τ + Complex.I))) = circ y τ pole
      rw [circ_pole, N7_1C.exchange_pole]
      show pt (cis y * (((0 : ℂ) - τ - Complex.I) / ((0 : ℂ) - τ + Complex.I))) = _
      rw [show (0 : ℂ) - τ - Complex.I = -(τ + Complex.I) by ring, show (0 : ℂ) - τ + Complex.I = -(τ - Complex.I) by ring, neg_div_neg_eq]
    | coe w =>
      have hw : w ≠ 0 := fun e => hz (by rw [e]; rfl)
      show pt (cis y * ((value (exchange (pt w)) - τ - Complex.I) / (value (exchange (pt w)) - τ + Complex.I))) = circ y τ (pt w)
      rw [circ_pt, N33_1Fin.exchange_pt hw]
      show pt (cis y * ((-w⁻¹ - τ - Complex.I) / (-w⁻¹ - τ + Complex.I))) = _
      have h3 : -w⁻¹ - τ - Complex.I = (1 + τ * w + Complex.I * w) * (-w⁻¹) := by field_simp; ring
      have h4 : -w⁻¹ - τ + Complex.I = (1 + τ * w - Complex.I * w) * (-w⁻¹) := by field_simp; ring
      rw [h3, h4, mul_div_mul_right _ _ (neg_ne_zero.2 (inv_ne_zero hw))]; rfl
  · have h1 : ContinuousAt (fun m : ℂ => pt (cis y * mob τ m)) (value (pt u)) := by
      refine OnePoint.continuous_coe.continuousAt.comp (continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_))
      exact den_ne hu
    refine (ContinuousAt.comp (g := fun m : ℂ => pt (cis y * mob τ m)) h1 (N64_7Fin.cont_value (OnePoint.coe_ne_infty u))).congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds (show pt u ∈ ({pole} : Set Sph)ᶜ from OnePoint.coe_ne_infty u)] with z hz
    induction z using OnePoint.rec with
    | infty => exact absurd rfl hz
    | coe w => exact (circ_pt y τ w).symm

end IGBlueprint.Lib.N72_7Fin.Abk
