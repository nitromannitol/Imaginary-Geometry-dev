import IGBlueprint.Lib.N79_1CmnRngMod
import IGBlueprint.Lib.N79_1CmnTst
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Node 79.1, `RingZero`: the ring tests read the modes

`∫ w ringTest k n b` is the integral of `ρ^n * mode n ρ` against a radial weight of fixed mass, which moves to the circle.
So a mode which has a limit at the circle has limit 0.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex IGBlueprint Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Cmn

theorem polar_circle (p : ℝ × ℝ) : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Polar coordinates for a continuous function which vanishes off the unit disk. -/
theorem polar_int {F : ℂ → ℝ} (hF : Continuous F) (h0 : ∀ z, 1 ≤ ‖z‖ → F z = 0) :
    (Continuous fun ρ : ℝ => ρ * ∫ θ in (0 : ℝ)..2 * π, F (circleMap 0 ρ θ)) ∧
      ∫ z, F z = ∫ ρ in (0 : ℝ)..1, ρ * ∫ θ in (0 : ℝ)..2 * π, F (circleMap 0 ρ θ) := by
  have hc : Continuous fun x : ℝ × ℝ => circleMap 0 x.1 x.2 := by unfold circleMap; fun_prop
  have hFc : Continuous fun x : ℝ × ℝ => F (circleMap 0 x.1 x.2) := hF.comp hc
  refine ⟨continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc 0 (2 * π)), ?_⟩
  rw [← Complex.integral_comp_polarCoord_symm]
  simp only [polar_circle, smul_eq_mul]
  have hG : Continuous fun x : ℝ × ℝ => x.1 * F (circleMap 0 x.1 x.2) := continuous_fst.mul hFc
  have hv : ∀ ρ θ : ℝ, 1 ≤ ρ → F (circleMap 0 ρ θ) = 0 := fun ρ θ h =>
    h0 _ (by rw [norm_circleMap_zero]; exact h.trans (le_abs_self ρ))
  have hi : IntegrableOn (fun x : ℝ × ℝ => x.1 * F (circleMap 0 x.1 x.2)) (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := Icc (0 : ℝ) 1 ×ˢ Icc (-π) π)
      (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
      (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, h3⟩
    have h4 : 1 ≤ ρ := by
      by_contra h
      exact h3 ⟨⟨(mem_Ioi.1 h1).le, (not_le.1 h).le⟩, Ioo_subset_Icc_self h2⟩
    simp only [hv ρ θ h4, mul_zero]
  have hT : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [hT, Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hin : ∀ ρ : ℝ, ∫ θ in Ioo (-π) π, ρ * F (circleMap 0 ρ θ) = ρ * ∫ θ in (0 : ℝ)..2 * π, F (circleMap 0 ρ θ) := by
    intro ρ
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hp : Function.Periodic (fun θ : ℝ => F (circleMap 0 ρ θ)) (2 * π) := (periodic_circleMap 0 ρ).comp F
    have := hp.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at this
    rw [this]
  simp only [hin]
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self ?_
  rintro ρ ⟨h1, h2⟩
  have h4 : 1 ≤ ρ := by
    by_contra h
    exact h2 ⟨h1, (not_le.1 h).le⟩
  simp only [hv ρ _ h4, intervalIntegral.integral_zero, mul_zero]

/-- the part of a complex number which the test `b` reads -/
def part (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

theorem part_cont (b : Bool) : Continuous (part b) := by
  cases b
  · simpa [part] using! Complex.continuous_re
  · simpa [part] using! Complex.continuous_im

theorem part_real (b : Bool) (t : ℝ) (z : ℂ) : part b (t * z) = t * part b z := by
  cases b <;> simp [part]

theorem part_int (b : Bool) {f : ℝ → ℂ} {x y : ℝ} (hf : IntervalIntegrable f volume x y) :
    part b (∫ t in x..y, f t) = ∫ t in x..y, part b (f t) := by
  cases b
  · simpa [part] using! (Complex.reCLM.intervalIntegral_comp_comm hf).symm
  · simpa [part] using! (Complex.imCLM.intervalIntegral_comp_comm hf).symm

theorem ringTest_eq (k n : ℕ) (b : Bool) (z : ℂ) :
    ringTest k n b z = 2 ^ k * bump (2 ^ k * (1 - ‖z‖ ^ 2)) * part b (z ^ n) := rfl

/-- the radial weight -/
def wgt (k : ℕ) (ρ : ℝ) : ℝ := ρ * (2 ^ k * bump (2 ^ k * (1 - ρ ^ 2)))

theorem bump_nonneg (t : ℝ) : 0 ≤ bump t := mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem bump_cont : Continuous bump :=
  (expNegInvGlue.contDiff (n := 0).continuous.comp (continuous_id.sub continuous_const)).mul
    (expNegInvGlue.contDiff (n := 0).continuous.comp (continuous_const.sub continuous_id))

theorem wgt_cont (k : ℕ) : Continuous (wgt k) := by
  have h : Continuous fun ρ : ℝ => bump (2 ^ k * (1 - ρ ^ 2)) := bump_cont.comp (by fun_prop)
  exact continuous_id.mul (continuous_const.mul h)

theorem wgt_nonneg (k : ℕ) {ρ : ℝ} (h : 0 ≤ ρ) : 0 ≤ wgt k ρ :=
  mul_nonneg h (mul_nonneg (by positivity) (bump_nonneg _))

/-- The weights keep a fixed mass. -/
theorem wgt_mass : ∃ m : ℝ, 0 < m ∧ ∀ k : ℕ, 1 ≤ k → m ≤ ∫ ρ in (0 : ℝ)..1, wgt k ρ := by
  have hpos : 0 < ∫ t in (1 : ℝ)..2, bump t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (bump_cont.intervalIntegrable _ _)
      (fun t ht => mul_pos (expNegInvGlue.pos_of_pos (by linarith [ht.1])) (expNegInvGlue.pos_of_pos (by linarith [ht.2])))
      one_lt_two
  refine ⟨(∫ t in (1 : ℝ)..2, bump t) / 2, by positivity, fun k hk => ?_⟩
  have hs := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1) (f := fun ρ : ℝ => 2 ^ k * (1 - ρ ^ 2))
    (f' := fun ρ => 2 ^ k * -(2 * ρ)) (g := bump) (fun ρ _ => by
      have := (((hasDerivAt_pow 2 ρ).const_sub 1).const_mul ((2 : ℝ) ^ k))
      simpa using this) (by fun_prop) bump_cont
  have he : ∫ ρ in (0 : ℝ)..1, wgt k ρ = (∫ t in (0 : ℝ)..2 ^ k, bump t) / 2 := by
    have h1 : ∫ ρ in (0 : ℝ)..1, wgt k ρ =
        -(1 / 2) * ∫ ρ in (0 : ℝ)..1, (bump ∘ fun ρ : ℝ => 2 ^ k * (1 - ρ ^ 2)) ρ * (2 ^ k * -(2 * ρ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ρ _ => ?_
      simp only [wgt, Function.comp]
      ring
    rw [h1, hs]
    simp only [one_pow, sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_one]
    rw [intervalIntegral.integral_symm]
    ring
  rw [he]
  have h2 : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hk
  have := intervalIntegral.integral_mono_interval (μ := volume) (f := bump) (c := 0) (d := 2 ^ k) (a := 1) (b := 2)
    zero_le_one one_le_two h2 (ae_of_all _ bump_nonneg) (bump_cont.intervalIntegrable _ _)
  linarith

section

variable {r : ℝ} {w : ℂ → ℝ}

/-- The tested function. -/
theorem read_cont (hw : Harmonic (Rg r) w) {k n : ℕ} {b : Bool} (hk : shell k ⊆ Rg r) :
    Continuous fun z => w z * ringTest k n b z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ Rg r
  · exact (w_diff hw hz).continuousAt.mul (ringTest_smooth k n b).continuous.continuousAt
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(isClosed_shell k).isOpen_compl.mem_nhds fun h => hz (hk h)] with y hy
    rw [ringTest_zero hy, mul_zero]

theorem read_circle (hr : 0 < r) (hw : Harmonic (Rg r) w) {k n : ℕ} {b : Bool} (hk : shell k ⊆ Rg r) {ρ : ℝ}
    (h0 : 0 ≤ ρ) : ρ * ∫ θ in (0 : ℝ)..2 * π, w (circleMap 0 ρ θ) * ringTest k n b (circleMap 0 ρ θ) =
      wgt k ρ * (ρ ^ n * part b (mode w n ρ)) := by
  have hn : ∀ θ : ℝ, ‖circleMap 0 ρ θ‖ = ρ := fun θ => by rw [norm_circleMap_zero, abs_of_nonneg h0]
  by_cases hs : (ρ : ℂ) ∈ shell k
  · have hρ : r < ρ ∧ ρ < 1 := by
      have := hk hs
      simpa [Rg, abs_of_nonneg h0] using this
    have hi : IntervalIntegrable (fun θ : ℝ => (w (circleMap 0 ρ θ) : ℂ) * cexp (n * θ * I)) volume 0 (2 * π) :=
      ((Complex.continuous_ofReal.comp (circ_cont hr (w_cont hw) hρ.1 hρ.2)).mul (by fun_prop)).intervalIntegrable _ _
    rw [mode, part_int b hi, wgt, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [ringTest_eq, hn, circle_pow, part_real, ← Complex.ofReal_pow]
    ring
  · have hz : ∀ θ : ℝ, circleMap 0 ρ θ ∉ shell k := fun θ h => hs (by
      simpa [shell, hn, abs_of_nonneg h0] using h)
    have h1 : wgt k ρ * part false 1 = 0 := by
      have h := ringTest_zero (n := 0) (b := false) hs
      rw [ringTest_eq] at h
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_zero] at h
      rw [wgt, mul_assoc, h, mul_zero]
    have h2 : wgt k ρ = 0 := by simpa [part] using h1
    simp only [ringTest_zero (hz _), mul_zero, intervalIntegral.integral_zero, h2, zero_mul]

/-- A mode which has a limit at the circle has limit 0. -/
theorem mode_lim (hr : 0 < r) (hr1 : r < 1) (hw : Harmonic (Rg r) w) {n : ℕ} {b : Bool}
    (ht : Tendsto (fun k : ℕ => ∫ z, w z * ringTest k n b z) atTop (𝓝 0)) {L : ℝ}
    (hL : Tendsto (fun ρ => part b (mode w n ρ)) (𝓝[<] 1) (𝓝 L)) : L = 0 := by
  by_contra hne
  obtain ⟨m, hm, hmass⟩ := wgt_mass
  have hpow : Tendsto (fun ρ : ℝ => ρ ^ n) (𝓝[<] 1) (𝓝 1) := by
    have : Tendsto (fun ρ : ℝ => ρ ^ n) (𝓝 1) (𝓝 (1 ^ n)) := (continuous_pow n).tendsto 1
    rw [one_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hG : Tendsto (fun ρ => L * (ρ ^ n * part b (mode w n ρ))) (𝓝[<] 1) (𝓝 (L * (1 * L))) :=
    (hpow.mul hL).const_mul L
  have hLL : L ^ 2 / 2 < L * (1 * L) := by nlinarith [sq_pos_of_ne_zero hne]
  obtain ⟨δ, hδ, hδG⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 (hG.eventually (lt_mem_nhds hLL))
  have hev : ∀ᶠ k : ℕ in atTop, L ^ 2 / 2 * m ≤ L * ∫ z, w z * ringTest k n b z := by
    filter_upwards [shell_eventually hr1, shell_eventually (mem_Iio.1 hδ), eventually_ge_atTop 1] with k h1 h2 h3
    obtain ⟨c1, c2⟩ := polar_int (read_cont (n := n) (b := b) hw h1)
      (fun z hz => by rw [ringTest_zero (fun h => (shell_lt h).not_ge hz), mul_zero])
    rw [c2, ← intervalIntegral.integral_const_mul]
    calc L ^ 2 / 2 * m ≤ L ^ 2 / 2 * ∫ ρ in (0 : ℝ)..1, wgt k ρ :=
          mul_le_mul_of_nonneg_left (hmass k h3) (by positivity)
      _ = ∫ ρ in (0 : ℝ)..1, L ^ 2 / 2 * wgt k ρ := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on zero_le_one ((continuous_const.mul (wgt_cont k)).intervalIntegrable _ _)
          ((continuous_const.mul c1).intervalIntegrable _ _) fun ρ hρ => ?_
        rw [read_circle hr hw h1 hρ.1]
        by_cases hz : wgt k ρ = 0
        · rw [hz]; simp
        · have hs : (ρ : ℂ) ∈ shell k := by
            by_contra hs
            have h := ringTest_zero (n := 0) (b := false) hs
            rw [ringTest_eq] at h
            simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_zero] at h
            exact hz (by rw [wgt]; simpa [part] using Or.inr h)
          have h4 := h2 hs
          simp only [mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ.1] at h4
          have h5 : L ^ 2 / 2 < L * (ρ ^ n * part b (mode w n ρ)) := hδG h4
          have h6 := mul_le_mul_of_nonneg_left h5.le (wgt_nonneg k hρ.1)
          linarith
  have := ge_of_tendsto (ht.const_mul L) hev
  have hp : 0 < L ^ 2 / 2 * m := by positivity
  linarith

end

end IGBlueprint.Lib.N79_1Cmn
