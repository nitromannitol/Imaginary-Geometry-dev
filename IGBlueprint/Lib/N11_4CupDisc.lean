import IGBlueprint.Lib.N11_4CupShield
import IGBlueprint.Lib.N11_4Mod
import IGBlueprint.Lib.N74_1Mod
import IGBlueprint.Lib.N74_1Prefix
import IGBlueprint.Lib.N74_1Scale
import IGBlueprint.Lib.CurveMeasCore
import InteractingSLE.Spec.Restart.FCAux79MeanFlow
import InteractingSLE.Spec.Sec7.Lemma76EJunction

/-!
# Node 11.4: the plane geometry behind the last condition of the example

A Möbius coordinate of the half-plane with its modulus, the slit half-disc seen by the chart `cup`,
the joining of its complement near `i`, and the bounds for the images of two real marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N11_4

open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (H fwdHull IsForwardSol)

/-! ## The chordal distance -/

theorem le_arcsin_self {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ≤ Real.arcsin t := by
  have h := Real.sin_le (Real.arcsin_nonneg.2 h0)
  rwa [Real.sin_arcsin (by linarith) h1] at h

theorem chord_le_one (z w : ℂ) : ‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2)) ≤ 1 := by
  have h1 : 0 < √(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2) := by positivity
  rw [div_le_one h1]
  refine (norm_sub_le z w).trans ?_
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (‖z‖ * ‖w‖ - 1)]

/-- Points of the closed unit disc are chordally as far apart as in the plane. -/
theorem le_sdist {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖z - w‖ ≤ sdist (pt z) (pt w) := by
  have e : sdist (pt z) (pt w) =
      2 * Real.arcsin (‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2))) := rfl
  have hg : ∀ u : ℂ, ‖u‖ ≤ 1 → √(1 + ‖u‖ ^ 2) ≤ √2 := fun u hu =>
    Real.sqrt_le_sqrt (by nlinarith [norm_nonneg u])
  have h2 : √(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2) ≤ 2 := by
    refine (mul_le_mul (hg z hz) (hg w hw) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
    rw [Real.mul_self_sqrt (by norm_num)]
  have h3 : 0 < √(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2) := by positivity
  have h4 := chord_le_one z w
  have h5 := le_arcsin_self (div_nonneg (norm_nonneg _) h3.le) h4
  have h6 : ‖z - w‖ / 2 ≤ ‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2)) :=
    div_le_div_of_nonneg_left (norm_nonneg _) h3 h2
  rw [e]
  linarith

/-! ## The coordinate of the half-plane centred at a point -/

/-- The disc coordinate of the sphere sending `ζ` to the centre. -/
def mob (ζ : ℂ) (p : Sph) : ℂ := p.elim 1 fun w => (w - ζ) / (w - conj ζ)

/-- Its inverse. -/
def Ez (ζ x : ℂ) : Sph := if x = 1 then pole else pt ((ζ - x * conj ζ) / (1 - x))

variable {ζ : ℂ}

theorem sub_conj_ne (hζ : 0 < ζ.im) {w : ℂ} (hw : 0 ≤ w.im) : w - conj ζ ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  rw [Complex.sub_im, Complex.conj_im, Complex.zero_im] at h1
  linarith

theorem sub_conj_self_ne (hζ : 0 < ζ.im) : ζ - conj ζ ≠ 0 := sub_conj_ne hζ hζ.le

theorem norm_sub_conj_le (hζ : ‖ζ‖ = 1) : ‖ζ - conj ζ‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_conj, hζ]
  norm_num

theorem mob_pole : mob ζ pole = 1 := rfl

theorem mob_pt (w : ℂ) : mob ζ (pt w) = (w - ζ) / (w - conj ζ) := rfl

theorem Ez_one : Ez ζ 1 = pole := if_pos rfl

theorem Ez_of_ne {x : ℂ} (hx : x ≠ 1) : Ez ζ x = pt ((ζ - x * conj ζ) / (1 - x)) := if_neg hx

theorem cayley_im {x : ℂ} (hx : x ≠ 1) :
    ((ζ - x * conj ζ) / (1 - x)).im = ζ.im * (1 - ‖x‖ ^ 2) / ‖1 - x‖ ^ 2 := by
  have h : normSq (1 - x) ≠ 0 := by
    rw [ne_eq, normSq_eq_zero, sub_eq_zero]
    exact fun e => hx e.symm
  rw [Complex.sq_norm, Complex.sq_norm, Complex.div_im, ← sub_div]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

theorem cayley_im_nonneg (hζ : 0 ≤ ζ.im) {x : ℂ} (hx : x ≠ 1) (h : ‖x‖ ≤ 1) :
    0 ≤ ((ζ - x * conj ζ) / (1 - x)).im := by
  rw [cayley_im hx]
  have h1 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  exact div_nonneg (mul_nonneg hζ (by linarith)) (sq_nonneg _)

theorem cayley_im_pos (hζ : 0 < ζ.im) {x : ℂ} (h : ‖x‖ < 1) :
    0 < ((ζ - x * conj ζ) / (1 - x)).im := by
  have hx : x ≠ 1 := by
    rintro rfl
    rw [norm_one] at h
    exact lt_irrefl _ h
  rw [cayley_im hx]
  have h1 : ‖x‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) h two_ne_zero
  refine div_pos (mul_pos hζ (by linarith)) (pow_pos (norm_pos_iff.2 ?_) 2)
  exact sub_ne_zero.2 hx.symm

theorem Ez_mem (hζ : 0 ≤ ζ.im) {x : ℂ} (h : ‖x‖ ≤ 1) : Ez ζ x ∈ closure half := by
  by_cases hx : x = 1
  · rw [hx, Ez_one]
    have : pole ∈ closure half := by
      refine mem_closure_of_tendsto (f := fun y : ℝ => pt (y * I)) (b := atTop) ?_ ?_
      · refine OnePoint.tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
          ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_abs_atTop_atTop.congr fun y => ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
        exact mem_half.2 (by simpa using hy)
    exact this
  · rw [Ez_of_ne hx]
    exact mem_closure_pt.2 (cayley_im_nonneg hζ hx h)

theorem mob_Ez (hζ : 0 < ζ.im) (x : ℂ) : mob ζ (Ez ζ x) = x := by
  by_cases hx : x = 1
  · rw [hx, Ez_one, mob_pole]
  rw [Ez_of_ne hx, mob_pt]
  have h1 : (1:ℂ) - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have h2 := sub_conj_self_ne hζ
  have e1 : (ζ - x * conj ζ) / (1 - x) - ζ = x * (ζ - conj ζ) / (1 - x) := by
    field_simp
    ring
  have e2 : (ζ - x * conj ζ) / (1 - x) - conj ζ = (ζ - conj ζ) / (1 - x) := by
    field_simp
    ring
  rw [e1, e2, div_div_div_cancel_right₀ h1, mul_div_assoc, div_self h2, mul_one]

theorem Ez_mob (hζ : 0 < ζ.im) {p : Sph} (hp : p ∈ closure half) : Ez ζ (mob ζ p) = p := by
  rcases closure_half_cases hp with rfl | ⟨w, hw, rfl⟩
  · rw [mob_pole, Ez_one]
  have h1 := sub_conj_ne hζ hw
  have h2 := sub_conj_self_ne hζ
  have hne : mob ζ (pt w) ≠ 1 := by
    rw [mob_pt, ne_eq, div_eq_one_iff_eq h1]
    intro h
    exact h2 (by linear_combination -h)
  rw [Ez_of_ne hne, mob_pt]
  congr 1
  have h3 : 1 - (w - ζ) / (w - conj ζ) = (ζ - conj ζ) / (w - conj ζ) := by
    field_simp
    ring
  have h4 : ζ - (w - ζ) / (w - conj ζ) * conj ζ = w * (ζ - conj ζ) / (w - conj ζ) := by
    field_simp
    ring
  rw [h3, h4, div_div_div_cancel_right₀ h1, mul_div_assoc, div_self h2, mul_one]

theorem mob_norm_le (hζ : 0 < ζ.im) {p : Sph} (hp : p ∈ closure half) : ‖mob ζ p‖ ≤ 1 := by
  rcases closure_half_cases hp with rfl | ⟨w, hw, rfl⟩
  · rw [mob_pole, norm_one]
  rw [mob_pt, norm_div, div_le_one (norm_pos_iff.2 (sub_conj_ne hζ hw))]
  have h : ‖w - ζ‖ ^ 2 ≤ ‖w - conj ζ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_nonneg hw hζ.le]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem Ez_cont (hζ : 0 < ζ.im) : Continuous (Ez ζ) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 1
  · subst hx
    have e : Ez ζ = Function.update (fun x => pt ((ζ - x * conj ζ) / (1 - x))) 1 pole := by
      funext x
      rw [Function.update_apply]
      rfl
    rw [e, continuousAt_update_same]
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    have h1 : Tendsto (fun x : ℂ => ‖1 - x‖) (𝓝[≠] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (show Continuous fun x : ℂ => ‖1 - x‖ by fun_prop).tendsto 1
        rw [sub_self, norm_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hx))
    have h2 : Tendsto (fun x : ℂ => ‖ζ - conj ζ‖ * ‖1 - x‖⁻¹ + -‖conj ζ‖) (𝓝[≠] 1) atTop :=
      tendsto_atTop_add_const_right _ _
        ((tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop
          (norm_pos_iff.2 (sub_conj_self_ne hζ)))
    refine tendsto_atTop_mono' _ ?_ h2
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h3 : (1:ℂ) - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    have e2 : (ζ - x * conj ζ) / (1 - x) = (ζ - conj ζ) / (1 - x) - -conj ζ := by
      field_simp
      ring
    have h4 := norm_sub_norm_le ((ζ - conj ζ) / (1 - x)) (-conj ζ)
    rw [norm_neg, norm_div, div_eq_mul_inv] at h4
    rw [e2]
    linarith
  · have e : Ez ζ =ᶠ[𝓝 x] fun x => pt ((ζ - x * conj ζ) / (1 - x)) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact Ez_of_ne hy
    refine ContinuousAt.congr ?_ e.symm
    refine pt_cont.continuousAt.comp ?_
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 (Ne.symm hx))

/-- **The modulus of the coordinate**, uniform in the centre. -/
theorem mob_mod (hζ1 : ‖ζ‖ = 1) {c : ℝ} (hc : 0 < c) (hcz : c ≤ ζ.im) {p q : Sph}
    (hp : p ∈ closure half) (hq : q ∈ closure half) :
    ‖mob ζ p - mob ζ q‖ ≤ 9 / c ^ 2 * sdist p q := by
  have hζ : 0 < ζ.im := hc.trans_le hcz
  have hc1 : c ≤ 1 := hcz.trans (hζ1 ▸ (le_abs_self _).trans (Complex.abs_im_le_norm ζ))
  have key : ∀ w : ℂ, 0 ≤ w.im → c / 3 * √(1 + ‖w‖ ^ 2) ≤ ‖w - conj ζ‖ := by
    intro w hw
    rcases le_or_gt ‖w‖ 2 with h | h
    · have h1 : c ≤ ‖w - conj ζ‖ := by
        refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
        rw [Complex.sub_im, Complex.conj_im]
        linarith
      have h2 : √(1 + ‖w‖ ^ 2) ≤ 3 := by
        rw [Real.sqrt_le_left (by norm_num)]
        nlinarith [norm_nonneg w]
      nlinarith
    · have h1 := norm_sub_norm_le w (conj ζ)
      rw [Complex.norm_conj, hζ1] at h1
      have h2 : √(1 + ‖w‖ ^ 2) ≤ 3 / 2 * ‖w‖ := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      have h3 := mul_le_mul (show c / 3 ≤ 1 / 3 by linarith) h2 (Real.sqrt_nonneg _) (by norm_num)
      linarith
  have pp : ∀ w : ℂ, 0 ≤ w.im → ‖mob ζ pole - mob ζ (pt w)‖ ≤ 9 / c ^ 2 * sdist pole (pt w) := by
    intro w hw
    have h1 := sub_conj_ne hζ hw
    have e : mob ζ pole - mob ζ (pt w) = (ζ - conj ζ) / (w - conj ζ) := by
      rw [mob_pole, mob_pt]
      field_simp
      ring
    have hs : sdist pole (pt w) = 2 * Real.arcsin (1 / √(1 + ‖w‖ ^ 2)) := rfl
    have hg : 0 < √(1 + ‖w‖ ^ 2) := by positivity
    have h2 : 1 / √(1 + ‖w‖ ^ 2) ≤ 1 := by
      rw [div_le_one hg]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖w‖])
    have h3 := le_arcsin_self (by positivity) h2
    have h4 : ‖mob ζ pole - mob ζ (pt w)‖ ≤ 6 / c * (1 / √(1 + ‖w‖ ^ 2)) := by
      rw [e, norm_div]
      refine (div_le_div₀ (by norm_num) (norm_sub_conj_le hζ1) (by positivity) (key w hw)).trans
        (le_of_eq ?_)
      field_simp
      ring
    have h5 : 6 / c ≤ 18 / c ^ 2 := by
      rw [div_le_div_iff₀ hc (pow_pos hc 2)]
      nlinarith
    refine h4.trans ((mul_le_mul h5 h3 (by positivity) (by positivity)).trans (le_of_eq ?_))
    rw [hs]
    ring
  rcases closure_half_cases hp with rfl | ⟨z, hz, rfl⟩
  · rcases closure_half_cases hq with rfl | ⟨w, hw, rfl⟩
    · rw [sub_self, norm_zero]
      refine mul_nonneg (by positivity) (mul_nonneg (by norm_num) ?_)
      exact Real.arcsin_nonneg.2 le_rfl
    · exact pp w hw
  rcases closure_half_cases hq with rfl | ⟨w, hw, rfl⟩
  · rw [norm_sub_rev, show sdist (pt z) pole = sdist pole (pt z) from rfl]
    exact pp z hz
  have h1 := sub_conj_ne hζ hz
  have h2 := sub_conj_ne hζ hw
  have e : mob ζ (pt z) - mob ζ (pt w) =
      (z - w) * (ζ - conj ζ) / ((z - conj ζ) * (w - conj ζ)) := by
    rw [mob_pt, mob_pt, div_sub_div _ _ h1 h2]
    congr 1
    ring
  have hs : sdist (pt z) (pt w) =
      2 * Real.arcsin (‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2))) := rfl
  have h3 : 0 < √(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2) := by positivity
  have h4 := le_arcsin_self (div_nonneg (norm_nonneg _) h3.le) (chord_le_one z w)
  have h5 : ‖mob ζ (pt z) - mob ζ (pt w)‖ ≤
      18 / c ^ 2 * (‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2))) := by
    rw [e, norm_div, norm_mul, norm_mul]
    have h6 := mul_le_mul (key z hz) (key w hw) (by positivity) (norm_nonneg _)
    refine (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (norm_sub_conj_le hζ1) (norm_nonneg _))
      (by positivity) h6).trans (le_of_eq ?_)
    field_simp
    ring
  refine h5.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_))
  rw [hs]
  ring

/-! ## The slit half-disc -/

theorem polar_mem {z : ℂ} (hz : 0 < z.im) :
    ∃ θ ∈ Ioo 0 π, (‖z‖ : ℂ) * Complex.exp (θ * I) = z := by
  refine ⟨z.arg, ⟨?_, ?_⟩, Complex.norm_mul_exp_arg_mul_I z⟩
  · refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le) fun h => ?_
    exact hz.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  · exact Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')

/-- A half-annulus. -/
theorem preconnected_annulus {A : Set ℝ} (hA : IsPreconnected A) (h0 : ∀ r ∈ A, 0 < r) :
    IsPreconnected {z : ℂ | ‖z‖ ∈ A ∧ 0 < z.im} := by
  have e : {z : ℂ | ‖z‖ ∈ A ∧ 0 < z.im} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * I)) '' (A ×ˢ Ioo 0 π) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨θ, hθ, e⟩ := polar_mem h2
      exact ⟨(‖z‖, θ), ⟨h1, hθ⟩, e⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      have hr0 := h0 r hr
      refine ⟨?_, ?_⟩
      · rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_of_nonneg hr0.le]
        exact hr
      · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  rw [e]
  exact (hA.prod isPreconnected_Ioo).image _ (by fun_prop : Continuous _).continuousOn

theorem HD_open : IsOpen HD :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)

/-- The data of the slit: the unbounded component of the complement of a compact set. -/
structure Cut (S Ω : Set ℂ) : Prop where
  compact : IsCompact S
  im : ∀ s ∈ S, 0 ≤ s.im
  comp : ∃ z0 ∈ Ω, connectedComponentIn (H \ S) z0 = Ω
  unbounded : ¬ Bornology.IsBounded Ω

namespace Cut

variable {S Ω : Set ℂ} (h : Cut S Ω)
include h

theorem subset : Ω ⊆ H \ S := by
  obtain ⟨z0, -, e⟩ := h.comp
  exact e ▸ connectedComponentIn_subset _ _

theorem isOpen : IsOpen Ω := by
  obtain ⟨z0, -, e⟩ := h.comp
  refine e ▸ IsOpen.connectedComponentIn (IsOpen.sdiff ?_ h.compact.isClosed)
  exact isOpen_lt continuous_const Complex.continuous_im

theorem absorb {C : Set ℂ} (hC : IsPreconnected C) (hCH : C ⊆ H \ S) (hm : (C ∩ Ω).Nonempty) :
    C ⊆ Ω := by
  obtain ⟨z0, -, e⟩ := h.comp
  obtain ⟨z, hzC, hzΩ⟩ := hm
  rw [← e] at hzΩ
  rw [← e, connectedComponentIn_eq hzΩ]
  exact hC.subset_connectedComponentIn hzC hCH

theorem disj {d : ℂ} (hd : d ∈ cupF '' Ω) : d ∉ cupF '' S := by
  obtain ⟨z, hz, rfl⟩ := hd
  rintro ⟨s, hs, e⟩
  have hz' := h.subset hz
  have := cupF_inj (h.im s hs) (show 0 ≤ z.im from le_of_lt hz'.1) e
  exact hz'.2 (this ▸ hs)

theorem sub_HD : cupF '' Ω ⊆ HD := by
  rintro _ ⟨z, hz, rfl⟩
  exact cupF_mem_HD (h.subset hz).1

theorem open_image : IsOpen (cupF '' Ω) := by
  have e : cupF '' Ω = HD ∩ hF ⁻¹' Ω := by
    ext c
    constructor
    · intro hc
      refine ⟨h.sub_HD hc, ?_⟩
      obtain ⟨z, hz, rfl⟩ := hc
      show hF (cupF z) ∈ Ω
      rwa [hF_cupF (le_of_lt (h.subset hz).1)]
    · rintro ⟨hc, hcΩ⟩
      exact ⟨hF c, hcΩ, cupF_hF hc⟩
  rw [e]
  refine ContinuousOn.isOpen_inter_preimage ?_ HD_open h.isOpen
  exact hF_diff.continuousOn.mono fun c hc => mem_ball_zero_iff.2 hc.1

theorem comp_sub {C : Set ℂ} (hC : C ⊆ HD) (hpc : IsPreconnected C)
    (hd : Disjoint C (cupF '' S)) (hm : (C ∩ cupF '' Ω).Nonempty) : C ⊆ cupF '' Ω := by
  have h1 : hF '' C ⊆ Ω := by
    refine h.absorb (hpc.image _ (hF_diff.continuousOn.mono fun c hc =>
      mem_ball_zero_iff.2 (hC hc).1)) ?_ ?_
    · rintro _ ⟨c, hc, rfl⟩
      refine ⟨hF_im_pos (hC hc), fun hs => ?_⟩
      exact disjoint_left.1 hd hc ⟨hF c, hs, cupF_hF (hC hc)⟩
    · obtain ⟨d, hdC, z, hz, rfl⟩ := hm
      refine ⟨z, ⟨_, hdC, hF_cupF (le_of_lt (h.subset hz).1)⟩, hz⟩
  intro c hc
  exact ⟨hF c, h1 ⟨c, hc, rfl⟩, cupF_hF (hC hc)⟩

/-- A high point of the imaginary axis lies in the component. -/
theorem far : ∃ R : ℝ, 1 ≤ R ∧ ∀ r : ℝ, R < r → (r:ℂ) * I ∈ Ω := by
  obtain ⟨R0, hR0⟩ := h.compact.isBounded.subset_closedBall 0
  set R := max R0 1 with hR
  have hR1 : (1:ℝ) ≤ R := le_max_right _ _
  set C : Set ℂ := {z | ‖z‖ ∈ Ioi R ∧ 0 < z.im} with hC
  have hCpc : IsPreconnected C := preconnected_annulus isPreconnected_Ioi
    fun r hr => lt_trans (by linarith) hr
  have hCH : C ⊆ H \ S := fun z hz => by
    refine ⟨hz.2, fun hs => ?_⟩
    have h1 := hR0 hs
    rw [mem_closedBall_zero_iff] at h1
    exact absurd (h1.trans (le_max_left R0 1)) (not_le.2 hz.1)
  have hm : (C ∩ Ω).Nonempty := by
    by_contra hcon
    refine h.unbounded ((isBounded_closedBall (x := (0:ℂ)) (r := R)).subset fun z hz => ?_)
    rw [mem_closedBall_zero_iff]
    by_contra h2
    exact hcon ⟨z, ⟨not_le.1 h2, (h.subset hz).1⟩, hz⟩
  refine ⟨R, hR1, fun r hr => h.absorb hCpc hCH hm ⟨?_, ?_⟩⟩
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ r)]
    exact hr
  · simp only [Complex.mul_I_im, Complex.ofReal_re]
    linarith

end Cut

/-! ## The front seen in the slit half-disc -/

/-- The part of the disc above the box. -/
def cap (η : ℝ) : Set ℂ := {q | ‖q‖ < 1 ∧ 1 - 2 * η < q.im}

/-- The properties of the front used here: `Q` is the slit, `k` its crossing of the box. -/
structure Frt (η : ℝ) (k : Curve) (S : Set ℂ) : Prop where
  low : ∀ s ∈ S, (cupF s).im ≤ 1 - 2 * η
  inner : ∀ s ∈ S, ‖cupF s‖ < 1 - 5 / 4 * η
  far : ∀ s ∈ S, 1 - 18 / 5 * η ≤ ‖cupF s‖ → pt (cupF s) ∈ k.trace
  sub : k.trace ⊆ pt '' (cupF '' S)

variable {η : ℝ} {k : Curve} {S Ω : Set ℂ}

theorem cap_convex : Convex ℝ (cap η) := by
  have h : cap η = ball (0:ℂ) 1 ∩ {q : ℂ | 1 - 2 * η < q.im} := by
    ext q
    simp [cap]
  rw [h]
  exact (convex_ball _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear _)

theorem cap_sub_HD (he : Eta η) : cap η ⊆ HD := fun q hq =>
  ⟨hq.1, lt_trans (by linarith [he.le]) hq.2⟩

theorem cap_sub (he : Eta η) (h : Cut S Ω) (hF' : Frt η k S) : cap η ⊆ cupF '' Ω := by
  have h1 := he.pos
  have h2 := he.le
  refine h.comp_sub (cap_sub_HD he) cap_convex.isPreconnected ?_ ?_
  · refine disjoint_left.2 fun q hq hs => ?_
    obtain ⟨s, hs, rfl⟩ := hs
    exact absurd hq.2 (not_lt.2 (hF'.low s hs))
  obtain ⟨R, hR1, hR⟩ := h.far
  set d := min η (1 / (R + 2)) with hd
  have hR0 : (0:ℝ) < R + 2 := by linarith
  have hd0 : 0 < d := lt_min h1 (by positivity)
  have hd1 : d ≤ η := min_le_left _ _
  have hd2 : d * (R + 2) ≤ 1 := (le_div_iff₀ hR0).1 (min_le_right _ _)
  set s := 1 - d with hs
  have hs1 : 0 < 1 - s ^ 2 := by
    rw [hs]
    nlinarith
  have hn : ‖I * (s:ℂ)‖ = s := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ s)]
  have him : (I * (s:ℂ)).im = s := by simp
  have hcap : I * (s:ℂ) ∈ cap η := by
    refine ⟨?_, ?_⟩
    · rw [hn]
      linarith
    · rw [him]
      linarith
  have e : hF (I * s) = ((2 * s / (1 - s ^ 2) : ℝ) : ℂ) * I := by
    have h3 : (I * (s:ℂ)) ^ 2 = -((s:ℂ) ^ 2) := by
      rw [mul_pow, Complex.I_sq]
      ring
    rw [hF, h3, ← sub_eq_add_neg]
    push_cast
    ring
  have hbig : R < 2 * s / (1 - s ^ 2) := by
    rw [lt_div_iff₀ hs1, hs]
    have h4 : R * (1 - (1 - d) ^ 2) ≤ R * (2 * d) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg d]) (by linarith)
    nlinarith
  refine ⟨I * s, hcap, hF (I * s), ?_, cupF_hF (cap_sub_HD he hcap)⟩
  rw [e]
  exact hR _ hbig

theorem annulus_sub (he : Eta η) (h : Cut S Ω) (hF' : Frt η k S) :
    {q : ℂ | ‖q‖ ∈ Ioo (1 - 5 / 4 * η) 1 ∧ 0 < q.im} ⊆ cupF '' Ω := by
  have h1 := he.pos
  have h2 := he.le
  refine h.comp_sub (fun q hq => ⟨hq.1.2, hq.2⟩)
    (preconnected_annulus isPreconnected_Ioo fun r hr => lt_trans (by linarith) hr.1) ?_ ?_
  · refine disjoint_left.2 fun q hq hs => ?_
    obtain ⟨s, hs, rfl⟩ := hs
    exact absurd hq.1.1 (not_lt.2 (hF'.inner s hs).le)
  have hn : ‖I * ((1 - η : ℝ):ℂ)‖ = 1 - η := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ 1 - η)]
  have him : (I * ((1 - η : ℝ):ℂ)).im = 1 - η := by simp
  refine ⟨I * ((1 - η : ℝ):ℂ), ⟨?_, ?_⟩, cap_sub he h hF' ⟨?_, ?_⟩⟩
  · rw [hn]
    constructor <;> linarith
  · rw [him]
    linarith
  · rw [hn]
    linarith
  · rw [him]
    linarith

/-- A real point away from `[-1,1]` goes to the unit circle. -/
theorem cupF_real_far {x : ℝ} (hx : 1 < |x|) : ‖cupF x‖ = 1 := by
  rcases cupF_real x with ⟨t, ht, e⟩ | ⟨h, -⟩
  · exfalso
    have h1 := hF_cupF (show 0 ≤ ((x:ℂ)).im by simp)
    rw [e] at h1
    have h2 : hF t = ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) := by
      rw [hF]
      push_cast
      ring
    rw [h2] at h1
    have h3 := Complex.ofReal_injective h1
    have h4 : 0 < 1 + t ^ 2 := by positivity
    have h5 : |x| ≤ 1 := by
      rw [← h3, abs_div, abs_of_pos h4, div_le_one h4, abs_mul, abs_two, ← sq_abs t]
      nlinarith [sq_nonneg (|t| - 1)]
    linarith
  · exact h

/-- The real points far from `[-1,1]` are not swallowed. -/
theorem notMem_closure_hull (he : Eta η) (h : Cut S Ω) (hF' : Frt η k S) {K : Set ℂ}
    (hK : K ⊆ H) (hKΩ : H \ K = Ω) {x : ℝ} (hx : 1 < |x|) : (x:ℂ) ∉ closure K := by
  have h1 := he.pos
  have h2 := he.le
  have h3 : ∀ᶠ z in 𝓝 (x:ℂ), 1 - 5 / 4 * η < ‖cupF z‖ := by
    have h4 := (cupF_cont.norm).tendsto (x:ℂ)
    rw [cupF_real_far hx] at h4
    exact h4.eventually_const_lt (by linarith)
  intro hcl
  obtain ⟨z, hz3, hzK⟩ := (mem_closure_iff_frequently.1 hcl).and_eventually h3 |>.exists
  have hzH := hK hz3
  have h5 := annulus_sub he h hF' ⟨⟨hzK, cupF_norm_lt hzH⟩, cupF_im_pos hzH⟩
  obtain ⟨w, hw, e⟩ := h5
  rw [← hKΩ] at hw
  have := cupF_inj (le_of_lt hw.1) (le_of_lt hzH) e
  exact hw.2 (this ▸ hz3)

/-! ## The complement near `i` -/

theorem reach {D : Set ℂ} (hD : IsOpen D) {q a : ℂ} (hq : q ∈ D) (ha : a ∉ D) :
    ∃ a' A, IsCompact A ∧ IsPreconnected A ∧ a ∈ A ∧ a' ∈ A ∧ Disjoint A D ∧
      a' ∈ closure D ∧ a' ∉ D ∧ ‖a' - q‖ ≤ ‖a - q‖ ∧ A ⊆ closedBall q ‖a - q‖ := by
  set p : ℝ → ℂ := fun s => a + s * (q - a) with hp
  have hpc : Continuous p := by
    rw [hp]
    fun_prop
  have hp0 : p 0 = a := by simp [hp]
  have hp1 : p 1 = q := by simp [hp]
  set T := Icc (0:ℝ) 1 ∩ p ⁻¹' closure D with hT
  have hTc : IsCompact T := isCompact_Icc.inter_right (isClosed_closure.preimage hpc)
  have h1T : (1:ℝ) ∈ T := by
    refine ⟨right_mem_Icc.2 zero_le_one, ?_⟩
    show p 1 ∈ closure D
    rw [hp1]
    exact subset_closure hq
  obtain ⟨s0, hs0, hmin⟩ := hTc.exists_isLeast ⟨1, h1T⟩
  have hlt : ∀ s, 0 ≤ s → s < s0 → p s ∉ closure D := fun s h0 hs hc =>
    absurd (hmin ⟨⟨h0, hs.le.trans hs0.1.2⟩, hc⟩) (not_le.2 hs)
  have hnot : p s0 ∉ D := by
    intro hc
    rcases hs0.1.1.lt_or_eq with h0 | h0
    · have h2 : ∀ᶠ s in 𝓝[<] s0, p s ∈ D :=
        (hpc.continuousAt.eventually (hD.mem_nhds hc)).filter_mono nhdsWithin_le_nhds
      have h3 : ∀ᶠ s in 𝓝[<] s0, s ∈ Ioo 0 s0 := Ioo_mem_nhdsLT h0
      obtain ⟨s, hsD, hsI⟩ := (h2.and h3).exists
      exact hlt s hsI.1.le hsI.2 (subset_closure hsD)
    · rw [← h0, hp0] at hc
      exact ha hc
  have hball : p '' Icc 0 s0 ⊆ closedBall q ‖a - q‖ := by
    rintro _ ⟨s, hs, rfl⟩
    have hs1 : s ≤ 1 := hs.2.trans hs0.1.2
    have e : p s - q = ((1 - s : ℝ) : ℂ) * (a - q) := by
      simp only [hp]
      push_cast
      ring
    rw [mem_closedBall, dist_eq_norm, e, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])
  refine ⟨p s0, p '' Icc 0 s0, isCompact_Icc.image hpc, isPreconnected_Icc.image _ hpc.continuousOn,
    ⟨0, left_mem_Icc.2 hs0.1.1, hp0⟩, ⟨s0, right_mem_Icc.2 hs0.1.1, rfl⟩, ?_, hs0.2, hnot, ?_, hball⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ hD'
    rcases hs.2.lt_or_eq with h | h
    · exact hlt s hs.1 h (subset_closure hD')
    · exact hnot (h ▸ hD')
  · have := hball ⟨s0, right_mem_Icc.2 hs0.1.1, rfl⟩
    rwa [mem_closedBall, dist_eq_norm] at this

theorem edge (h : Cut S Ω) {a : ℂ} (ha : a ∈ closure (cupF '' Ω)) (hn : a ∉ cupF '' Ω)
    (haHD : a ∈ HD) : a ∈ cupF '' S := by
  by_contra hQ
  have hcont : Continuous (cupF : ℂ → ℂ) := cupF_cont
  have hQc : IsClosed (cupF '' S) := (h.compact.image hcont).isClosed
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (HD_open.sdiff hQc) a ⟨haHD, hQ⟩
  obtain ⟨d, hd, hda⟩ := Metric.mem_closure_iff.1 ha r hr
  refine hn (h.comp_sub (C := ball a r) (fun x hx => (hb hx).1) (convex_ball _ _).isPreconnected
    (disjoint_left.2 fun x hx => (hb hx).2) ⟨d, ?_, hd⟩ (mem_ball_self hr))
  rwa [mem_ball, dist_comm]

/-- Two points of the unit circle or outside, near a point of the cap, are joined outside. -/
theorem join_out {q a b : ℂ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ8 : ℓ ≤ 1 / 16) (hq : ‖q‖ < 1)
    (hq' : 1 / 2 ≤ ‖q‖) (ha : 1 ≤ ‖a‖) (hb : 1 ≤ ‖b‖) (haq : ‖a - q‖ ≤ ℓ)
    (hbq : ‖b - q‖ ≤ ℓ) :
    ∃ B : Set ℂ, IsCompact B ∧ IsPreconnected B ∧ a ∈ B ∧ b ∈ B ∧ (∀ x ∈ B, 1 ≤ ‖x‖) ∧
      B ⊆ closedBall q (6 * ℓ) := by
  have hray : ∀ a : ℂ, 1 ≤ ‖a‖ → ‖a - q‖ ≤ ℓ → ∃ R : Set ℂ, IsCompact R ∧ IsPreconnected R ∧
      a ∈ R ∧ (‖a‖⁻¹ : ℝ) * a ∈ R ∧ (∀ x ∈ R, 1 ≤ ‖x‖) ∧ R ⊆ closedBall q (2 * ℓ) := by
    intro a ha haq
    have ha0 : 0 < ‖a‖ := by linarith
    set f : ℝ → ℂ := fun s => (((1 - s) * ‖a‖ + s : ℝ) : ℂ) * ((‖a‖⁻¹ : ℝ) * a) with hf
    have hfc : Continuous f := by
      rw [hf]
      fun_prop
    have hu : ‖((‖a‖⁻¹ : ℝ) : ℂ) * a‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ ha0.ne']
    have hau : (‖a‖ : ℂ) * (((‖a‖⁻¹ : ℝ) : ℂ) * a) = a := by
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha0.ne', Complex.ofReal_one, one_mul]
    have hf0 : f 0 = a := by
      simp only [hf, sub_zero, one_mul, add_zero]
      exact hau
    have hf1 : f 1 = ((‖a‖⁻¹ : ℝ) : ℂ) * a := by
      simp [hf]
    have hge : ∀ s ∈ Icc (0:ℝ) 1, 1 ≤ (1 - s) * ‖a‖ + s ∧ (1 - s) * ‖a‖ + s ≤ ‖a‖ := by
      intro s hs
      constructor
      · nlinarith [hs.1, hs.2]
      · nlinarith [hs.1, hs.2]
    refine ⟨f '' Icc 0 1, isCompact_Icc.image hfc, isPreconnected_Icc.image _ hfc.continuousOn,
      ⟨0, left_mem_Icc.2 zero_le_one, hf0⟩, ⟨1, right_mem_Icc.2 zero_le_one, hf1⟩, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      simp only [hf]
      rw [norm_mul, hu, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [(hge s hs).1])]
      exact (hge s hs).1
    · rintro _ ⟨s, hs, rfl⟩
      have e : f s - a = (((1 - s) * ‖a‖ + s - ‖a‖ : ℝ) : ℂ) * (((‖a‖⁻¹ : ℝ) : ℂ) * a) := by
        conv_lhs => arg 2; rw [← hau]
        simp only [hf]
        push_cast
        ring
      have h1 : ‖f s - a‖ ≤ ℓ := by
        rw [e, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
        have h2 := norm_sub_norm_le a q
        have h3 := hge s hs
        constructor <;> linarith
      rw [mem_closedBall, dist_eq_norm]
      have := norm_sub_le_norm_sub_add_norm_sub (f s) a q
      linarith
  obtain ⟨R1, c1, p1, m1, u1, o1, s1⟩ := hray a ha haq
  obtain ⟨R2, c2, p2, m2, u2, o2, s2⟩ := hray b hb hbq
  set a1 : ℂ := ((‖a‖⁻¹ : ℝ) : ℂ) * a with ha1
  set b1 : ℂ := ((‖b‖⁻¹ : ℝ) : ℂ) * b with hb1
  have hunit : ∀ a : ℂ, 1 ≤ ‖a‖ → ‖((‖a‖⁻¹ : ℝ) : ℂ) * a‖ = 1 := by
    intro a ha
    have ha0 : 0 < ‖a‖ := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ ha0.ne']
  have hua : ‖a1‖ = 1 := hunit a ha
  have hub : ‖b1‖ = 1 := hunit b hb
  have hab : a1 ∈ closedBall q (2 * ℓ) := s1 u1
  have hbb : b1 ∈ closedBall q (2 * ℓ) := s2 u2
  set g : ℝ → ℂ := fun s => a1 + s * (b1 - a1) with hg
  have hgc : Continuous g := by
    rw [hg]
    fun_prop
  have hgq : ∀ s ∈ Icc (0:ℝ) 1, g s ∈ closedBall q (2 * ℓ) := by
    intro s hs
    have := (convex_closedBall q (2 * ℓ)).add_smul_sub_mem hab hbb hs
    rwa [Complex.real_smul] at this
  have hg1 : ∀ s ∈ Icc (0:ℝ) 1, ‖g s‖ ≤ 1 := by
    intro s hs
    have := (convex_closedBall (0:ℂ) 1).add_smul_sub_mem (x := a1) (y := b1)
      (mem_closedBall_zero_iff.2 hua.le) (mem_closedBall_zero_iff.2 hub.le) hs
    rwa [Complex.real_smul, mem_closedBall_zero_iff] at this
  have hgn : ∀ s ∈ Icc (0:ℝ) 1, 0 < ‖g s‖ := by
    intro s hs
    have h1 := hgq s hs
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at h1
    have h2 := norm_sub_norm_le q (g s)
    linarith
  have hgd : ∀ s ∈ Icc (0:ℝ) 1, ‖g s - a1‖ ≤ 4 * ℓ := by
    intro s hs
    have e : g s - a1 = (s:ℂ) * (b1 - a1) := by
      simp only [hg]
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans ?_
    rw [mem_closedBall, dist_eq_norm] at hab hbb
    have := norm_sub_le_norm_sub_add_norm_sub b1 q a1
    rw [norm_sub_rev q] at this
    linarith
  set n : ℝ → ℂ := fun s => ((‖g s‖⁻¹ : ℝ) : ℂ) * g s with hn
  have hnc : ContinuousOn n (Icc 0 1) := by
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_) hgc.continuousOn
    exact hgc.norm.continuousOn.inv₀ fun s hs => (hgn s hs).ne'
  have hn1 : ∀ s ∈ Icc (0:ℝ) 1, ‖n s‖ = 1 := by
    intro s hs
    simp only [hn]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (hgn s hs).ne']
  have hn0 : n 0 = a1 := by
    have : g 0 = a1 := by simp [hg]
    simp only [hn, this, hua, inv_one, Complex.ofReal_one, one_mul]
  have hn2 : n 1 = b1 := by
    have : g 1 = b1 := by simp [hg]
    simp only [hn, this, hub, inv_one, Complex.ofReal_one, one_mul]
  have hnq : ∀ s ∈ Icc (0:ℝ) 1, n s ∈ closedBall q (6 * ℓ) := by
    intro s hs
    have h0 := (hgn s hs).ne'
    have e : n s - g s = ((1 - ‖g s‖ : ℝ) : ℂ) * n s := by
      have h1 : (‖g s‖ : ℂ) * n s = g s := by
        simp only [hn]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one, one_mul]
      push_cast
      linear_combination h1
    have h2 : ‖n s - g s‖ ≤ 4 * ℓ := by
      rw [e, norm_mul, hn1 s hs, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hg1 s hs])]
      have h3 := norm_sub_norm_le a1 (g s)
      rw [norm_sub_rev] at h3
      linarith [hgd s hs]
    have h4 := hgq s hs
    rw [mem_closedBall, dist_eq_norm] at h4 ⊢
    have := norm_sub_le_norm_sub_add_norm_sub (n s) (g s) q
    linarith
  refine ⟨R1 ∪ (n '' Icc 0 1) ∪ R2, (c1.union (isCompact_Icc.image_of_continuousOn hnc)).union c2,
    ?_, Or.inl (Or.inl m1), Or.inr m2, ?_, ?_⟩
  · refine IsPreconnected.union b1 (Or.inr ⟨1, right_mem_Icc.2 zero_le_one, hn2⟩) u2 ?_ p2
    exact IsPreconnected.union a1 u1 ⟨0, left_mem_Icc.2 zero_le_one, hn0⟩ p1
      (isPreconnected_Icc.image _ hnc)
  · rintro x ((hx | ⟨s, hs, rfl⟩) | hx)
    · exact o1 x hx
    · exact (hn1 s hs).ge
    · exact o2 x hx
  · have h26 : closedBall q (2 * ℓ) ⊆ closedBall q (6 * ℓ) := closedBall_subset_closedBall
      (by linarith)
    exact union_subset (union_subset (s1.trans h26) (by
      rintro _ ⟨s, hs, rfl⟩
      exact hnq s hs)) (s2.trans h26)

/-- Two points of the slit near a point of the cap are joined along the crossing. -/
theorem join_slit {q a b : ℂ} {ℓ ε0 ρ : ℝ} (hsub : k.trace ⊆ pt '' (cupF '' S))
    (hS : ∀ s ∈ S, ‖cupF s‖ ≤ 1)
    (hmod : ∀ σ σ' : unitInterval, σ ≤ σ' → sdist (k.rep σ) (k.rep σ') < ρ →
      ∀ τ τ' : unitInterval, τ ∈ Icc σ σ' → τ' ∈ Icc σ σ' → sdist (k.rep τ) (k.rep τ') < 2 * ε0)
    (ha : pt a ∈ k.trace) (hb : pt b ∈ k.trace) (haq : ‖a - q‖ ≤ ℓ) (hbq : ‖b - q‖ ≤ ℓ)
    (hρ : π * (2 * ℓ) < ρ) :
    ∃ B : Set ℂ, IsCompact B ∧ IsPreconnected B ∧ a ∈ B ∧ b ∈ B ∧ B ⊆ cupF '' S ∧
      B ⊆ closedBall q (2 * ε0 + ℓ) := by
  have hrange : ∀ p : Sph, p ∈ k.trace ↔ p ∈ range k.rep := by
    intro p
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, by rw [Curve.run, dif_pos ht]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.2, by rw [Curve.run, dif_pos u.2]⟩
  obtain ⟨σ, hσ⟩ := (hrange _).1 ha
  obtain ⟨τ, hτ⟩ := (hrange _).1 hb
  have hab : ‖a - b‖ ≤ 2 * ℓ := by
    have := norm_sub_le_norm_sub_add_norm_sub a q b
    rw [norm_sub_rev q] at this
    linarith
  have hsd : sdist (k.rep (min σ τ)) (k.rep (max σ τ)) < ρ := by
    have h1 : sdist (pt a) (pt b) < ρ :=
      ((N74_1Prefix.sdist_pt_le a b).trans
        (mul_le_mul_of_nonneg_left hab Real.pi_pos.le)).trans_lt hρ
    have h2 : sdist (pt b) (pt a) < ρ :=
      ((N74_1Prefix.sdist_pt_le b a).trans
        (mul_le_mul_of_nonneg_left (by rwa [norm_sub_rev]) Real.pi_pos.le)).trans_lt hρ
    rcases le_total σ τ with h | h
    · rwa [min_eq_left h, max_eq_right h, hσ, hτ]
    · rwa [min_eq_right h, max_eq_left h, hσ, hτ]
  set A := k.rep '' Icc (min σ τ) (max σ τ) with hA
  have hAr : A ⊆ range pt := by
    rintro _ ⟨u, -, rfl⟩
    obtain ⟨z, -, e⟩ := hsub ((hrange _).2 ⟨u, rfl⟩)
    exact ⟨z, e⟩
  have hBA : pt '' (pt ⁻¹' A) = A := image_preimage_eq_of_subset hAr
  have hind := OnePoint.isOpenEmbedding_coe.isInducing (X := ℂ)
  have hσm : σ ∈ Icc (min σ τ) (max σ τ) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hτm : τ ∈ Icc (min σ τ) (max σ τ) := ⟨min_le_right _ _, le_max_right _ _⟩
  have hBQ : pt ⁻¹' A ⊆ cupF '' S := by
    intro z hz
    obtain ⟨u, -, e⟩ := hz
    obtain ⟨w, hw, e'⟩ := hsub ((hrange _).2 ⟨u, rfl⟩)
    rw [e] at e'
    exact pt_inj e' ▸ hw
  have hIcc : IsPreconnected (Icc (min σ τ) (max σ τ)) := isPreconnected_Icc
  refine ⟨pt ⁻¹' A, ?_, ?_, ?_, ?_, hBQ, fun z hz => ?_⟩
  · refine hind.isCompact_iff.2 ?_
    change IsCompact (pt '' (pt ⁻¹' A))
    rw [hBA]
    exact isCompact_Icc.image k.rep.continuous
  · refine hind.isPreconnected_image.1 ?_
    change IsPreconnected (pt '' (pt ⁻¹' A))
    rw [hBA]
    exact hIcc.image _ k.rep.continuous.continuousOn
  · exact ⟨σ, hσm, hσ⟩
  · exact ⟨τ, hτm, hτ⟩
  · have hz1 : ‖z‖ ≤ 1 := by
      obtain ⟨s, hs', rfl⟩ := hBQ hz
      exact hS s hs'
    have ha1 : ‖a‖ ≤ 1 := by
      obtain ⟨s, hs', rfl⟩ := hBQ ⟨σ, hσm, hσ⟩
      exact hS s hs'
    obtain ⟨u, hu, e⟩ := hz
    have h1 := hmod (min σ τ) (max σ τ) (min_le_max) hsd u σ hu hσm
    rw [e, hσ] at h1
    have h2 := le_sdist hz1 ha1
    rw [mem_closedBall, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub z a q
    linarith

theorem joined_cap (he : Eta η) (h : Cut S Ω) (hF' : Frt η k S) {ρ ℓ : ℝ}
    (hℓ : 0 < ℓ) (hℓη : ℓ ≤ η / 32) (hρ : π * (2 * ℓ) < ρ)
    (hmod : ∀ σ σ' : unitInterval, σ ≤ σ' → sdist (k.rep σ) (k.rep σ') < ρ →
      ∀ τ τ' : unitInterval, τ ∈ Icc σ σ' → τ' ∈ Icc σ σ' →
        sdist (k.rep τ) (k.rep τ') < 2 * (η / 16))
    {q : ℂ} (hq : q ∈ cap η) : Joined (cupF '' Ω) q ℓ (η / 4) := by
  have h1 := he.pos
  have h2 := he.le
  have hqD := cap_sub he h hF' hq
  have hqn : 1 - 2 * η < ‖q‖ :=
    hq.2.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hS1 : ∀ s ∈ S, ‖cupF s‖ ≤ 1 := fun s hs' => cupF_norm_le (h.im s hs')
  have key : ∀ a ∉ cupF '' Ω, ‖a - q‖ ≤ ℓ → ∃ a' A, IsCompact A ∧ IsPreconnected A ∧ a ∈ A ∧
      a' ∈ A ∧ Disjoint A (cupF '' Ω) ∧ ‖a' - q‖ ≤ ℓ ∧ A ⊆ closedBall q ℓ ∧
      (1 ≤ ‖a'‖ ∨ ∃ s ∈ S, cupF s = a') := by
    intro a ha haq
    obtain ⟨a', A, c, p, m, m', d, cl, n, le, sub⟩ := reach h.open_image hqD ha
    refine ⟨a', A, c, p, m, m', d, le.trans haq, sub.trans (closedBall_subset_closedBall haq), ?_⟩
    rcases le_or_gt 1 ‖a'‖ with h3 | h3
    · exact Or.inl h3
    refine Or.inr (edge h cl n ⟨h3, ?_⟩)
    have h4 := Complex.abs_im_le_norm (a' - q)
    rw [Complex.sub_im] at h4
    have h5 := neg_le_of_abs_le (h4.trans (le.trans haq))
    linarith [hq.2]
  intro a ha b hb haq hbq
  obtain ⟨a', A, cA, pA, mA, mA', dA, la, sA, ka⟩ := key a ha haq
  obtain ⟨b', A', cA', pA', mB, mB', dB, lb, sB, kb⟩ := key b hb hbq
  have mid : ∃ B : Set ℂ, IsCompact B ∧ IsPreconnected B ∧ a' ∈ B ∧ b' ∈ B ∧
      Disjoint B (cupF '' Ω) ∧ B ⊆ closedBall q (η / 4) := by
    have mixed : ∀ x y : ℂ, ‖x - q‖ ≤ ℓ → ‖y - q‖ ≤ ℓ → 1 ≤ ‖x‖ → (∃ s ∈ S, cupF s = y) →
        False := by
      rintro x _ hx hy hx1 ⟨s, hs', rfl⟩
      have h3 := hF'.inner s hs'
      have h4 := norm_sub_norm_le x (cupF s)
      have h5 := norm_sub_le_norm_sub_add_norm_sub x q (cupF s)
      rw [norm_sub_rev q] at h5
      linarith
    rcases ka with ka | ka <;> rcases kb with kb | kb
    · obtain ⟨B, c, p, m, m', o, sub⟩ := join_out (q := q) hℓ (by linarith) hq.1
        (by linarith) ka kb la lb
      refine ⟨B, c, p, m, m', disjoint_left.2 fun x hx hD => ?_,
        sub.trans (closedBall_subset_closedBall (by linarith))⟩
      exact absurd (h.sub_HD hD).1 (not_lt.2 (o x hx))
    · exact (mixed a' b' la lb ka kb).elim
    · exact (mixed b' a' lb la kb ka).elim
    · have far : ∀ x : ℂ, ‖x - q‖ ≤ ℓ → (∃ s ∈ S, cupF s = x) → pt x ∈ k.trace := by
        rintro x hx ⟨s, hs', rfl⟩
        refine hF'.far s hs' ?_
        have h3 := norm_sub_norm_le q (cupF s)
        rw [norm_sub_rev] at h3
        linarith
      obtain ⟨B, c, p, m, m', sQ, sub⟩ := join_slit (q := q) (ε0 := η / 16) (ρ := ρ) hF'.sub
        hS1 hmod (far a' la ka) (far b' lb kb) la lb hρ
      refine ⟨B, c, p, m, m', disjoint_left.2 fun x hx hD => h.disj hD (sQ hx),
        sub.trans (closedBall_subset_closedBall (by linarith))⟩
  obtain ⟨B, cB, pB, m1, m2, dM, sM⟩ := mid
  have h4 : closedBall q ℓ ⊆ closedBall q (η / 4) := closedBall_subset_closedBall (by linarith)
  refine ⟨A ∪ B ∪ A', (cA.union cB).union cA', ?_,
    disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨dA, dM⟩, dB⟩, Or.inl (Or.inl mA), Or.inr mB,
    union_subset (union_subset (sA.trans h4) sM) (sB.trans h4)⟩
  exact IsPreconnected.union b' (Or.inr m2) mB' (IsPreconnected.union a' mA' m1 pA pB) pA'

/-! ## The images of two marks -/

theorem isForwardSol_negate {W : ℝ → ℝ} {z : ℂ} {T : ℝ} {u : ℝ → ℂ} (h : IsForwardSol W z T u) :
    IsForwardSol (fun s => -W s) (-z) T (fun s => -u s) := by
  refine ⟨h.1.neg, fun t ht => ⟨neg_ne_zero.2 (h.2 t ht).1, ?_⟩⟩
  have e := (h.2 t ht).2
  have h1 : (∫ s in (0:ℝ)..t, 2 / -u s) = -∫ s in (0:ℝ)..t, 2 / u s := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext s
    rw [div_neg]
  rw [h1]
  push_cast
  linear_combination -e

theorem marks_bound {V : ℝ → ℝ} (hV : Continuous V) (hV0 : V 0 = 0) {t c C q : ℝ} (ht : 0 ≤ t)
    (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hlow : ∀ y : ℝ, 0 < y → ∀ u, IsForwardSol V (y:ℂ) t u → (u t).im = 0 → c ≤ ‖u t‖)
    (hex : ∃ u, IsForwardSol V (2:ℂ) t u)
    (hup : ∀ u, IsForwardSol V (2:ℂ) t u → (u t).im = 0 → ‖u t‖ ≤ C) :
    c ≤ rightImg V q t - V t ∧ rightImg V q t - V t ≤ C := by
  have key : ∀ y : ℝ, 0 < y → Alive V y t → ∃ u, IsForwardSol V (y:ℂ) t u ∧
      (u t).im = 0 ∧ ‖u t‖ = gImg V y t - V t := by
    intro y hy ha
    obtain ⟨u, hu, e⟩ := Restart.FCAux79.exists_isForwardSol_of_alive hV hV0 ht ha
    have h1 := QuantumZipper.re_pos_isForwardSol_real hV ht hu (by rwa [hV0]) t
      (right_mem_Icc.2 ht)
    rw [e, Complex.ofReal_re] at h1
    exact ⟨u, hu, by rw [e, Complex.ofReal_im], by
      rw [e, Complex.norm_real, Real.norm_of_nonneg h1.le]⟩
  have hne := imgSet_nonempty hV q ht
  have hlb : ∀ g ∈ imgSet V q t, V t + c ≤ g := by
    rintro _ ⟨y, hy, ha, rfl⟩
    have hy0 : 0 < y := hq.trans_lt hy
    obtain ⟨u, hu, him, e⟩ := key y hy0 ha
    have := hlow y hy0 u hu him
    rw [e] at this
    linarith
  have hbdd : BddBelow (imgSet V q t) := ⟨V t + c, hlb⟩
  refine ⟨?_, ?_⟩
  · have := le_csInf hne hlb
    change V t + c ≤ rightImg V q t at this
    linarith
  · obtain ⟨v, hv⟩ := hex
    have ha : Alive V 2 t := Sec7.Lemma76E.alive_of_isForwardSol hV ht
      (by rw [hV0]; norm_num) (by exact_mod_cast hv)
    have h2 : rightImg V q t ≤ gImg V 2 t :=
      csInf_le hbdd ⟨2, lt_of_le_of_lt hq1 one_lt_two, ha, rfl⟩
    obtain ⟨u, hu, him, e⟩ := key 2 two_pos ha
    have h3 := hup u (by exact_mod_cast hu) him
    rw [e] at h3
    linarith

end IGBlueprint.Lib.N11_4
