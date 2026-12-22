import IGBlueprint.Lib.N27_1FinChart
import IGBlueprint.Lib.N21_1

/-!
# Node 27.1: bank values of the exterior mean

`turnArg` is the argument of the derivative of the physical chart `ζ ↦ F (exp (iζ))` which tends
to `-π/2 - Re ζ` high up. It is the diagonal of the normalized pair argument plus the imaginary
part of the log chart (`turnArg_eq`). The exterior mean of a ray, minus `χ` times `turnArg`, has
the boundary values `λ` to the right of `-U` and `-λ` to the left (`mean_right`, `mean_left`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

/-- The argument of the derivative of the physical chart. -/
def turnArg (K : Set ℂ) (ζ : ℂ) : ℝ := turn K (F K (E ζ)) - π / 2 - ζ.re

theorem E_mem_punc {ζ : ℂ} (hζ : ζ ∈ H) : E ζ ∈ (N21_3.puncDisc : Set ℂ) :=
  mem_punc.2 ⟨mem_ball_zero_iff.1 (E_mem_D hζ), E_ne ζ⟩

theorem E_eq_cis (ζ : ℂ) : E ζ = (Real.exp (-ζ.im) : ℂ) * cis ζ.re := by
  unfold E cis
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp

theorem argOf_of_pos {r x : ℝ} (hr : 0 < r) : ArgOf x ((r : ℂ) * cis x) := by
  have h1 : ‖(r : ℂ) * cis x‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    unfold cis; rw [Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨norm_pos_iff.1 (by rw [h1]; exact hr), by rw [h1]⟩

section Hull

variable {K : Set ℂ} (h : Hull K)
include h

theorem phys_eq {ζ : ℂ} (hζ : ζ ∈ H) :
    Complex.exp (Lg (capOf K) (mapOf K) ζ) = F K (E ζ) := exp_Lg h.spec h.zero hζ

/-- `turnArg` is an argument of the derivative of the physical chart. -/
theorem argOf_turnArg {ζ : ℂ} (hζ : ζ ∈ H) :
    ArgOf (turnArg K ζ) (deriv (fun w => F K (E w)) ζ) := by
  obtain ⟨r, hr, he⟩ := h.turn_rel (E_mem_punc hζ)
  have hd : HasDerivAt (fun w => F K (E w)) (deriv (F K) (E ζ) * (E ζ * Complex.I)) ζ :=
    ((h.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds (E_mem_punc hζ))).hasDerivAt).comp
      ζ (E_deriv ζ)
  rw [hd.deriv]
  set x := Real.exp (-ζ.im) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hE := E_eq_cis ζ
  rw [← hx] at hE
  have hE0 := E_ne ζ
  have h1 : deriv (F K) (E ζ) * (E ζ * Complex.I) =
      -Complex.I * ((r : ℂ) * E (turn K (F K (E ζ)))) / E ζ := by
    rw [← he]; field_simp
  have h2 : -Complex.I * ((r : ℂ) * E (turn K (F K (E ζ)))) / E ζ =
      ((r / x : ℝ) : ℂ) * cis (turnArg K ζ) := by
    have hc : cis (turnArg K ζ) = E (turn K (F K (E ζ))) * (-Complex.I) * (cis ζ.re)⁻¹ := by
      unfold turnArg cis E
      rw [← Complex.exp_neg, show (-Complex.I) = Complex.exp (((-(π / 2) : ℝ) : ℂ) * Complex.I) by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
          Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hc, hE]
    have hc0 : cis ζ.re ≠ 0 := Complex.exp_ne_zero _
    have hx1 : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    push_cast
    field_simp
  rw [h1, h2]
  exact argOf_of_pos (div_pos hr hx0)

theorem continuousOn_turnArg : ContinuousOn (turnArg K) H := by
  have h1 : ContinuousOn (fun ζ => turn K (F K (E ζ))) H :=
    (h.turn_cont.comp h.F_diff.continuousOn fun _ hw => h.F_mem hw).comp E_cont.continuousOn
      fun _ hζ => E_mem_punc hζ
  exact (h1.sub continuousOn_const).sub Complex.continuous_re.continuousOn

/-- The normalized pair argument of the log chart gives `turnArg` on the diagonal. -/
theorem turnArg_eq {M : ℂ → ℂ → ℝ} (hc : ContinuousOn (Function.uncurry M) (H ×ˢ H))
    (ha : ∀ z ∈ H, ∀ w ∈ H, ArgOf (M z w) (N4_2.dd (Lg (capOf K) (mapOf K)) z w))
    (hn : ∀ z ∈ H, ∀ w ∈ H, (∀ τ : ℝ, 0 ≤ τ →
        ‖N4_2.dd (cor (capOf K) (mapOf K)) (z + τ * Complex.I) (w + τ * Complex.I)‖ < 1) →
          M z w ∈ Ioo (-π) 0) {ζ : ℂ} (hζ : ζ ∈ H) :
    turnArg K ζ = M ζ ζ + (Lg (capOf K) (mapOf K) ζ).im := by
  have hs := h.spec
  have h0 := h.zero
  set L := Lg (capOf K) (mapOf K)
  have hLd : DifferentiableOn ℂ L H := Lg_diff hs h0
  have hB : ∀ z ∈ H, ArgOf (M z z + (L z).im) (deriv (fun w => F K (E w)) z) := by
    intro z hz
    have h1 : HasDerivAt (fun w => F K (E w)) (Complex.exp (L z) * deriv L z) z := by
      have h2 := (hLd.differentiableAt (isOpen_H.mem_nhds hz)).hasDerivAt.cexp
      exact h2.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_H.mem_nhds hz)
        fun w hw => (phys_eq h hw).symm)
    rw [h1.deriv, mul_comm]
    have h3 := ha z hz z hz
    rw [show N4_2.dd L z z = deriv L z from by unfold N4_2.dd; simp] at h3
    exact N27_2.arg_mul h3 (argOf_im rfl)
  have hcont : ContinuousOn (fun z => turnArg K z - (M z z + (L z).im)) H :=
    (continuousOn_turnArg h).sub ((hc.comp (f := fun z : ℂ => (z, z)) (by fun_prop)
      fun z hz => ⟨hz, hz⟩).add (Complex.continuous_im.comp_continuousOn hLd.continuousOn))
  -- a high point where the two agree up to less than a turn
  obtain ⟨R, hR0, hR⟩ := cor_slope hs h0
  have hEt : Tendsto (fun y : ℝ => E (y * Complex.I)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun y => E_ne _⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : (fun y : ℝ => ‖E (y * Complex.I)‖) = fun y : ℝ => Real.exp (-y) := by
      funext y; rw [norm_E]; simp
    rw [this]
    exact Real.tendsto_exp_neg_atTop_nhds_zero
  have hcor : Tendsto (fun y : ℝ => (cor (capOf K) (mapOf K) (y * Complex.I)).im) atTop (𝓝 0) := by
    have h1 : ContinuousAt (logAt D (diskB (capOf K) (mapOf K)) 0 0) 0 :=
      ((logAt_diskB hs h0).1.continuousOn).continuousAt D_mem_nhds_zero
    have h2 := (h1.tendsto.mono_left nhdsWithin_le_nhds).comp hEt
    rw [(logAt_diskB hs h0).2.1] at h2
    have h3 := (Complex.continuous_im.tendsto (0 : ℂ)).comp h2
    rw [Complex.zero_im] at h3
    exact h3
  have htur : Tendsto (fun y : ℝ => turn K (F K (E (y * Complex.I)))) atTop (𝓝 0) := by
    have h1 : ContinuousAt (turnD K) 0 := by
      have h2 := ((logD_spec h.denL_props).1.continuousOn).continuousAt (Metric.ball_mem_nhds 0 one_pos)
      have h3 := ((logD_spec h.denQ_props).1.continuousOn).continuousAt (Metric.ball_mem_nhds 0 one_pos)
      exact (Complex.continuous_im.continuousAt.comp h2).sub
        ((Complex.continuous_im.continuousAt.comp h3).const_mul 2)
    have h4 : turnD K 0 = 0 := by
      unfold turnD
      rw [(logD_spec h.denL_props).2.1, (logD_spec h.denQ_props).2.1]; simp
    have h5 := (h1.tendsto.mono_left nhdsWithin_le_nhds).comp hEt
    rw [h4] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    show turnD K (E _) = turnD K (J K (F K (E _)))
    rw [h.J_F (E_mem_punc (by rw [mem_H]; simpa using hy))]
  obtain ⟨y, hy1, hy2, hyR⟩ := ((hcor.eventually (Metric.ball_mem_nhds 0 one_half_pos)).and
    ((htur.eventually (Metric.ball_mem_nhds 0 one_half_pos)).and (eventually_gt_atTop R))).exists
  have hyH : (y * Complex.I : ℂ) ∈ H := by rw [mem_H]; simpa using hR0.trans hyR
  have hMy : M (y * Complex.I) (y * Complex.I) ∈ Ioo (-π) 0 := hn _ hyH _ hyH fun τ hτ => by
    have him : R < ((y : ℂ) * Complex.I + τ * Complex.I).im := by simp; linarith
    exact (hR _ (hR0.trans him) _ (hR0.trans him) him him).trans_lt (by norm_num)
  obtain ⟨n, hn'⟩ := argOf_diff (argOf_turnArg h hyH) (hB _ hyH)
  have hLy : (L (y * Complex.I)).im = (cor (capOf K) (mapOf K) (y * Complex.I)).im := by
    show (Lg _ _ _).im = _
    rw [Lg_eq hs h0 hyH]
    simp
  have hn0 : n = 0 := by
    rw [dist_zero_right, Real.norm_eq_abs] at hy1 hy2
    have e : turnArg K (y * Complex.I) = turn K (F K (E (y * Complex.I))) - π / 2 := by
      unfold turnArg; simp
    rw [e, hLy] at hn'
    have h1 := abs_lt.1 hy1
    have h2 := abs_lt.1 hy2
    have hp := Real.pi_gt_three
    have h3 : |(n : ℝ) * fullTurn| < fullTurn := by
      rw [← hn', abs_lt]; unfold fullTurn
      constructor <;> linarith [hMy.1, hMy.2, h1.1, h1.2, h2.1, h2.2]
    have hft : 0 < fullTurn := by unfold fullTurn; positivity
    rw [abs_mul, abs_of_pos hft] at h3
    have h4 : |(n : ℝ)| < 1 := by
      by_contra h5
      exact absurd h3 (not_lt.2 (le_mul_of_one_le_left hft.le (not_lt.1 h5)))
    have h5 : |n| < 1 := by exact_mod_cast h4
    exact Int.abs_lt_one_iff.1 h5
  have h6 := connected_turn_constant convex_H.isPreconnected hcont
    (fun z hz => argOf_diff (argOf_turnArg h hz) (hB z hz)) hζ hyH
  beta_reduce at h6
  rw [hn', hn0] at h6
  simp only [Int.cast_zero, zero_mul] at h6
  linarith

end Hull

/-! ### Boundary values -/

theorem tendsto_arg_one_sub {x : ℝ} (hx : x ∈ Ioo 0 (2 * π)) :
    Tendsto (fun ζ : ℂ => (1 - E ζ).arg) (𝓝 (x : ℂ)) (𝓝 ((x - π) / 2)) := by
  have h1 : (1 - E x).arg = (x - π) / 2 := by rw [E_ofReal, N21_1.arg_one_sub_cis hx]; ring
  rw [← h1]
  have h2 : 1 - E x ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have h3 : (E x).re = Real.cos x := by
      rw [E_ofReal]; unfold cis; rw [Complex.exp_ofReal_mul_I_re]
    rw [Complex.sub_re, Complex.one_re, h3, sub_pos]
    refine lt_of_le_of_ne (Real.cos_le_one x) fun h4 => ?_
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff x).1 h4
    have hp := Real.pi_pos
    have h5 : (0 : ℝ) < n := by
      by_contra h6
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h6) (by positivity : (0 : ℝ) ≤ 2 * π)
      linarith [hx.1]
    have h6 : (n : ℝ) < 1 := by
      by_contra h7
      have := mul_le_mul_of_nonneg_right (not_lt.1 h7) (by positivity : (0 : ℝ) ≤ 2 * π)
      linarith [hx.2]
    have h7 : (0 : ℤ) < n := by exact_mod_cast h5
    have h8 : n < (1 : ℤ) := by exact_mod_cast h6
    omega
  exact ((Complex.continuousAt_arg h2).tendsto).comp
    (((continuous_const.sub E_cont).tendsto (x : ℂ)))

section Ray

variable {e : PlaneRay} {T s : ℝ} (hg : e.geometricTo T) (hs : s ≤ T)
include hg hs

/-- The boundary value of the mean at the prime end `x`, for the winding integers `i`, `j` of the
two marks. -/
theorem mean_bdry {p : Seed} (hp : Flat p) {x : ℝ} {i j : ℤ}
    (hi : x + e.U s + i * (2 * π) ∈ Ioo 0 (2 * π)) (hj : x + e.V s + j * (2 * π) ∈ Ioo 0 (2 * π)) :
    Tendsto (fun ζ : ℂ => e.extMean p s (F (e.trace s) (E ζ)) - p.σ * turnArg (e.trace s) ζ)
      (𝓝[H] (x : ℂ)) (𝓝 (π / Real.sqrt p.q - (2 * π * i + p.ρ * π * j) / Real.sqrt p.q)) := by
  have h := hull_trace hg hs
  have key : ∀ {W : ℝ} {n : ℤ}, x + W + n * (2 * π) ∈ Ioo 0 (2 * π) →
      Tendsto (fun ζ : ℂ => (1 - E ζ * cis W).arg) (𝓝[H] (x : ℂ))
        (𝓝 ((x + W + n * (2 * π) - π) / 2)) := by
    intro W n hW
    have h1 := (tendsto_arg_one_sub hW).comp (f := fun ζ : ℂ => ζ + W + n * (2 * π))
      (x := 𝓝 (x : ℂ)) (by
        have : Continuous fun ζ : ℂ => ζ + W + n * (2 * π) := by fun_prop
        have h2 := this.tendsto (x : ℂ)
        convert h2 using 2
        push_cast; ring)
    refine (h1.mono_left nhdsWithin_le_nhds).congr fun ζ => ?_
    show (1 - E (ζ + W + n * (2 * π))).arg = _
    rw [E_add, E_int, mul_one, E_add, E_ofReal]
  have h1 := key hi
  have h2 := key hj
  have hx : Tendsto (fun ζ : ℂ => ζ.re) (𝓝[H] (x : ℂ)) (𝓝 x) := by
    have := (Complex.continuous_re.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := H))
    simpa using this
  have hlim := (((tendsto_const_nhds (x := p.C + (e.U s + p.ρ * e.V s / 2) / Real.sqrt p.q)).sub
    (h1.const_mul (2 / Real.sqrt p.q))).sub (h2.const_mul (p.ρ / Real.sqrt p.q))).add
    ((hx.const_mul p.σ).sub (tendsto_const_nhds (x := π * p.σ / 2)))
  have hval : p.C + (e.U s + p.ρ * e.V s / 2) / Real.sqrt p.q -
      2 / Real.sqrt p.q * ((x + e.U s + i * (2 * π) - π) / 2) -
      p.ρ / Real.sqrt p.q * ((x + e.V s + j * (2 * π) - π) / 2) + (p.σ * x - π * p.σ / 2) =
      π / Real.sqrt p.q - (2 * π * i + p.ρ * π * j) / Real.sqrt p.q := by
    have hq : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hp.q).ne'
    have hC : p.C = π * p.σ / 2 - p.ρ * π / (2 * Real.sqrt p.q) := rfl
    rw [hC, ← hp.s]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  have hF := h.F_mem (E_mem_punc hζ)
  rw [extMean_eq hg hs hp hF, h.J_F (E_mem_punc hζ)]
  unfold turnArg
  ring

end Ray

end IGBlueprint.Lib.N27_1Fin
