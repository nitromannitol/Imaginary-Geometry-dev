import QuantumZipper.Proofs.Complex.KoebeDistortion
import QuantumZipper.Proofs.Complex.KoebeCovering
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville

/-! Lemma 76.5, far field: distortion of a univalent map of the exterior of a disc which fixes
infinity and omits `0`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric QuantumZipper
open QuantumZipper.CA.Koebe
open scoped Real

namespace IGBlueprint.N765

/-- The constant of the far field distortion. -/
def farK : ℝ := 2 ^ (3 * koebeDistExp) * 48 ^ 2

theorem one_le_farK : 1 ≤ farK := by
  have h := koebeDistExp_pos
  have h1 : (1 : ℝ) ≤ 2 ^ (3 * koebeDistExp) := Real.one_le_rpow one_le_two (by positivity)
  unfold farK
  nlinarith

theorem farK_pos : 0 < farK := one_pos.trans_le one_le_farK

/-- The exterior of the disc of radius `R`. -/
def outer (R : ℝ) : Set ℂ := {z | R < ‖z‖}

theorem isOpen_outer (R : ℝ) : IsOpen (outer R) := isOpen_lt continuous_const continuous_norm

theorem isPreconnected_outer {R : ℝ} (hR : 0 ≤ R) : IsPreconnected (outer R) := by
  have e : outer R = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
      (Ioi R ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, Complex.arg z), ⟨hz, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      have hr' : R < r := hr
      show R < ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_of_nonneg (hR.trans hr'.le)]
      exact hr'
  rw [e]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)

/-- **Distortion far out.** The number `a` is the leading coefficient of `F` at infinity. -/
theorem far_distortion {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ F (outer R))
    (hinj : InjOn F (outer R)) (h0 : ∀ z ∈ outer R, F z ≠ 0)
    (hinf : Tendsto (fun z => ‖F z‖) (cocompact ℂ) atTop) :
    ∃ a : ℝ, 0 < a ∧ (∀ w, w ≠ 0 → w ∉ F '' outer R → ‖w‖ ≤ 48 * (a * R)) ∧
      ∀ z : ℂ, 2 * R ≤ ‖z‖ → a * ‖z‖ / farK ≤ ‖F z‖ ∧ ‖F z‖ ≤ farK * (a * ‖z‖) ∧
        a / farK ≤ ‖deriv F z‖ ∧ ‖deriv F z‖ ≤ farK * a := by
  set g : ℂ → ℂ := fun ζ => if ζ = 0 then 0 else (F (R / ζ))⁻¹ with hg
  set E := koebeDistExp with hE
  have hE0 : 0 < E := koebeDistExp_pos
  have hmem : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → (R : ℂ) / ζ ∈ outer R := by
    intro ζ hζ h
    rw [mem_ball_zero_iff] at hζ
    have h1 : 0 < ‖ζ‖ := norm_pos_iff.2 h
    change R < ‖(R : ℂ) / ζ‖
    rw [norm_div, Complex.norm_of_nonneg hR.le, lt_div_iff₀ h1]
    nlinarith
  have hg0 : g 0 = 0 := if_pos rfl
  have hgn : ∀ ζ, ζ ≠ 0 → g ζ = (F (R / ζ))⁻¹ := fun ζ h => if_neg h
  have hgne : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → g ζ ≠ 0 := fun ζ hζ h => by
    rw [hgn ζ h]; exact inv_ne_zero (h0 _ (hmem ζ hζ h))
  have hcont : ContinuousAt g 0 := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hg0]
    have h1 : Tendsto (fun ζ : ℂ => (R : ℂ) / ζ) (𝓝[≠] 0) (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have h2 : Tendsto (fun ζ : ℂ => ‖ζ‖⁻¹) (𝓝[≠] 0) atTop :=
        tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
      refine (h2.const_mul_atTop hR).congr fun ζ => ?_
      rw [norm_div, Complex.norm_of_nonneg hR.le, div_eq_mul_inv]
    have h3 := (hinf.comp h1).inv_tendsto_atTop
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    simp only [Pi.inv_apply, Function.comp_apply]
    rw [hgn ζ hζ, norm_inv]
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds _ one_pos)).1 ⟨?_, hcont⟩
    have h1 : DifferentiableOn ℂ (fun ζ : ℂ => (F (R / ζ))⁻¹) (ball 0 1 \ {0}) := by
      refine DifferentiableOn.inv ?_ fun ζ hζ => h0 _ (hmem ζ hζ.1 hζ.2)
      refine hd.comp ?_ fun ζ hζ => hmem ζ hζ.1 hζ.2
      exact (differentiableOn_const _).div differentiableOn_id fun ζ hζ => hζ.2
    exact h1.congr fun ζ hζ => hgn ζ hζ.2
  have hginj : InjOn g (ball 0 1) := by
    intro x hx y hy e
    by_cases hx0 : x = 0
    · by_contra hxy
      have hy0 : y ≠ 0 := fun c => hxy (hx0.trans c.symm)
      rw [hx0, hg0] at e
      exact hgne y hy hy0 e.symm
    by_cases hy0 : y = 0
    · rw [hy0, hg0] at e
      exact absurd e (hgne x hx hx0)
    rw [hgn x hx0, hgn y hy0, inv_inj] at e
    have h1 := hinj (hmem x hx hx0) (hmem y hy hy0) e
    have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
    rw [div_eq_mul_inv, div_eq_mul_inv] at h1
    exact inv_injective (mul_left_cancel₀ hR' h1)
  set d := ‖deriv g 0‖ with hdd
  have hd0 : 0 < d := by
    refine lt_of_le_of_ne (norm_nonneg _) fun c => ?_
    have hz : ∀ w ∈ ball (0 : ℂ) 1, deriv g w = 0 := by
      intro w hw
      have h1 := norm_deriv_le_distortion hgd hginj hw
      rw [← hdd, ← c, zero_mul] at h1
      exact norm_le_zero_iff.1 h1
    have h2 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have h3 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      hgd hz h2 (mem_ball_self one_pos)
    have h4 := hginj h2 (mem_ball_self one_pos) h3
    norm_num at h4
  have hkey : ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 1 / 2 →
      ‖ζ‖ * d / 48 ≤ ‖g ζ‖ ∧ ‖g ζ‖ ≤ ‖ζ‖ * d * 2 ^ E ∧
        d * 2 ^ (-E) ≤ ‖deriv g ζ‖ ∧ ‖deriv g ζ‖ ≤ d * 2 ^ E := by
    intro ζ hζ0 hζ
    have hζ1 : ζ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
    have hρ : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    have hhalf : (1 / 2 : ℝ) ≤ 1 - dist ζ 0 / 1 := by rw [dist_zero_right, div_one]; linarith
    have hup : (1 - dist ζ 0 / 1) ^ (-E) ≤ 2 ^ E := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1 / 2) hhalf (neg_nonpos.2 hE0.le)
      rwa [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 1 / 2), one_div, Real.inv_rpow zero_le_two,
        inv_inv] at h1
    have hlo : 2 ^ (-E) ≤ (1 - dist ζ 0 / 1) ^ E := by
      have h1 := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1 / 2) hhalf hE0.le
      rwa [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two] at h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsub : ball (0 : ℂ) ‖ζ‖ ⊆ ball 0 1 := ball_subset_ball (by linarith)
      have h1 := ball_subset_image_koebe (hgd.mono hsub) (hginj.mono hsub)
      rw [hg0, ← hdd] at h1
      by_contra h2
      rw [not_le] at h2
      have h3 : g ζ ∈ ball (0 : ℂ) (koebeCovConst * ‖ζ‖ * d) := by
        rw [mem_ball_zero_iff]
        refine h2.trans_eq ?_
        unfold koebeCovConst; ring
      obtain ⟨v, hv, e⟩ := h1 h3
      have h4 := hginj (hsub hv) hζ1 e
      rw [h4, mem_ball_zero_iff] at hv
      exact lt_irrefl _ hv
    · have h1 := norm_sub_le_growth_global hgd hginj hζ1
      rw [hg0, sub_zero, ← hdd, dist_zero_right] at h1
      rw [dist_zero_right] at hup
      calc ‖g ζ‖ ≤ ‖ζ‖ * (d * (1 - ‖ζ‖ / 1) ^ (-E)) := h1
        _ ≤ ‖ζ‖ * (d * 2 ^ E) := by gcongr
        _ = ‖ζ‖ * d * 2 ^ E := by ring
    · refine le_trans ?_ (distortion_le_norm_deriv hgd hginj hζ1)
      rw [← hdd]; gcongr
    · refine (norm_deriv_le_distortion hgd hginj hζ1).trans ?_
      rw [← hdd]; gcongr
  refine ⟨(R * d)⁻¹, by positivity, ?_, ?_⟩
  · intro w hw0 hw
    have h1 := ball_subset_image_koebe hgd hginj
    rw [hg0, mul_one, ← hdd] at h1
    have h2 : w⁻¹ ∉ ball (0 : ℂ) (koebeCovConst * d) := by
      intro h
      obtain ⟨v, hv, e⟩ := h1 h
      by_cases hv0 : v = 0
      · rw [hv0, hg0] at e
        exact inv_ne_zero hw0 e.symm
      rw [hgn v hv0, inv_inj] at e
      exact hw ⟨_, hmem v hv hv0, e⟩
    rw [mem_ball_zero_iff, not_lt, norm_inv] at h2
    have h3 : (48 : ℝ) * ((R * d)⁻¹ * R) = (koebeCovConst * d)⁻¹ := by
      unfold koebeCovConst; field_simp
    rw [h3, ← inv_inv ‖w‖]
    exact inv_anti₀ (mul_pos koebeCovConst_pos hd0) h2
  · intro z hz
    have hz0 : 0 < ‖z‖ := by linarith
    have hzn : z ≠ 0 := norm_pos_iff.1 hz0
    have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
    set ζ := (R : ℂ) / z with hζd
    have hζ0 : ζ ≠ 0 := div_ne_zero hR' hzn
    have hρ : ‖ζ‖ = R / ‖z‖ := by rw [hζd, norm_div, Complex.norm_of_nonneg hR.le]
    have hζ : ‖ζ‖ ≤ 1 / 2 := by
      rw [hρ, div_le_iff₀ hz0]; linarith
    obtain ⟨h1, h2, h3, h4⟩ := hkey ζ hζ0 hζ
    have hRz : (R : ℂ) / ζ = z := by rw [hζd]; field_simp
    have hFz : F z = (g ζ)⁻¹ := by rw [hgn ζ hζ0, inv_inv, hRz]
    have hgpos : 0 < ‖g ζ‖ := lt_of_lt_of_le (by
      have := norm_pos_iff.2 hζ0; positivity) h1
    have hzo : z ∈ outer R := show R < ‖z‖ by linarith
    have hFd : HasDerivAt F (deriv F z) z :=
      (hd.differentiableAt ((isOpen_outer R).mem_nhds hzo)).hasDerivAt
    have hderiv : ‖deriv F z‖ = ‖deriv g ζ‖ * R / (‖z‖ ^ 2 * ‖g ζ‖ ^ 2) := by
      have hζ1 : ζ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
      have hgζ : HasDerivAt g (deriv g ζ) ζ :=
        (hgd.differentiableAt (isOpen_ball.mem_nhds hζ1)).hasDerivAt
      have hi : HasDerivAt (fun x : ℂ => (R : ℂ) / x) (-(R : ℂ) / z ^ 2) z := by
        have := (hasDerivAt_inv hzn).const_mul (R : ℂ)
        refine (this.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
        exact div_eq_mul_inv _ _
      have hc : HasDerivAt (fun x => (g ((R : ℂ) / x))⁻¹)
          (-(deriv g ζ * (-(R : ℂ) / z ^ 2)) / g ζ ^ 2) z := by
        have := (HasDerivAt.comp z hgζ hi).inv
          (show (g ∘ fun x => (R : ℂ) / x) z ≠ 0 from norm_pos_iff.1 hgpos)
        exact this
      have he : F =ᶠ[𝓝 z] fun x => (g ((R : ℂ) / x))⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hzn] with x hx
        have h5 : (R : ℂ) / x ≠ 0 := div_ne_zero hR' hx
        rw [hgn _ h5, inv_inv]
        congr 1
        field_simp
      rw [(hc.congr_of_eventuallyEq he).deriv, norm_div, norm_neg, norm_mul, norm_div, norm_neg,
        norm_pow, norm_pow, Complex.norm_of_nonneg hR.le]
      field_simp
    have hρz : ‖ζ‖ * ‖z‖ = R := by rw [hρ]; field_simp
    set X : ℝ := 2 ^ E with hX
    have hX1 : 1 ≤ X := Real.one_le_rpow one_le_two hE0.le
    have hX0 : 0 < X := one_pos.trans_le hX1
    have hK : farK = X ^ 3 * 48 ^ 2 := by
      unfold farK
      rw [mul_comm 3, Real.rpow_mul zero_le_two, ← hE, ← hX]
      norm_num
    have hXn : (2 : ℝ) ^ (-E) = X⁻¹ := by rw [hX, Real.rpow_neg zero_le_two]
    have h48K : 48 ≤ farK := by
      have h5 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
      rw [hK]; nlinarith
    have hXK : X ≤ farK := by
      have h5 : X ≤ X ^ 3 := le_self_pow₀ hX1 three_ne_zero
      rw [hK]; nlinarith
    have hA : (R * d)⁻¹ * ‖z‖ = (‖ζ‖ * d)⁻¹ := by
      rw [← hρz]
      have := norm_pos_iff.2 hζ0
      field_simp
    have hρ0 : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hA, hFz, norm_inv, div_eq_mul_inv, ← mul_inv]
      refine inv_anti₀ hgpos (h2.trans ?_)
      exact mul_le_mul_of_nonneg_left hXK (by positivity)
    · rw [hA, hFz, norm_inv]
      have h5 : (‖ζ‖ * d / 48)⁻¹ = 48 * (‖ζ‖ * d)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      have h6 := inv_anti₀ (by positivity : 0 < ‖ζ‖ * d / 48) h1
      rw [h5] at h6
      exact h6.trans (mul_le_mul_of_nonneg_right h48K (by positivity))
    · rw [hderiv]
      have h5 : d * 2 ^ (-E) * R / (‖z‖ ^ 2 * (‖ζ‖ * d * X) ^ 2)
          ≤ ‖deriv g ζ‖ * R / (‖z‖ ^ 2 * ‖g ζ‖ ^ 2) := by
        gcongr
      have h6 : d * 2 ^ (-E) * R / (‖z‖ ^ 2 * (‖ζ‖ * d * X) ^ 2) = (R * d)⁻¹ / X ^ 3 := by
        rw [hXn, ← hρz]
        field_simp
      refine le_trans ?_ (h6 ▸ h5)
      have h7 : X ^ 3 ≤ farK := by
        have h8 : 0 ≤ X ^ 3 := by positivity
        rw [hK]; nlinarith
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h7
    · rw [hderiv]
      have h5 : ‖deriv g ζ‖ * R / (‖z‖ ^ 2 * ‖g ζ‖ ^ 2)
          ≤ d * X * R / (‖z‖ ^ 2 * (‖ζ‖ * d / 48) ^ 2) := by
        gcongr
      have h6 : d * X * R / (‖z‖ ^ 2 * (‖ζ‖ * d / 48) ^ 2) = X * 48 ^ 2 * (R * d)⁻¹ := by
        rw [← hρz]
        field_simp
      refine (h6 ▸ h5).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have h7 : X ≤ X ^ 3 := le_self_pow₀ hX1 three_ne_zero
      rw [hK]; nlinarith

/-- The second derivative far out. -/
theorem far_deriv2 {F : ℂ → ℂ} {R a : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ F (outer R))
    (hb : ∀ z : ℂ, 2 * R ≤ ‖z‖ → ‖deriv F z‖ ≤ farK * a) {z : ℂ} (hz : 4 * R ≤ ‖z‖) :
    ‖deriv (deriv F) z‖ ≤ farK * a / (‖z‖ / 2) := by
  have hz0 : 0 < ‖z‖ := by linarith
  have hsub : closedBall z (‖z‖ / 2) ⊆ {w | 2 * R ≤ ‖w‖} := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hw
    have h1 := norm_sub_norm_le z w
    show 2 * R ≤ ‖w‖
    linarith
  have hsub' : closedBall z (‖z‖ / 2) ⊆ outer R := fun w hw =>
    show R < ‖w‖ from lt_of_lt_of_le (by linarith) (hsub hw)
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_
    fun w hw => hb w (hsub (sphere_subset_closedBall hw))
  have h1 : DifferentiableOn ℂ (deriv F) (outer R) := hd.deriv (isOpen_outer R)
  refine ⟨h1.mono (ball_subset_closedBall.trans hsub'), ?_⟩
  rw [closure_ball z (by positivity)]
  exact (h1.mono hsub').continuousOn

end IGBlueprint.N765
