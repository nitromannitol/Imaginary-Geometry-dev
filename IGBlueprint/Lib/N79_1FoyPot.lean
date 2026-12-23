import IGBlueprint.Lib.N79_1FoyRef
import IGBlueprint.Lib.N79_1FoyTst
import IGBlueprint.Lib.N21_1DiskCovariance

/-!
# Node 79.1, `LayerStep`: the Green potential of a test off the ball

The Green potential of a test `χ` whose support is off the closed ball about `cis w` is in this ball the real part of an analytic function `pot`, which has
the limits `I * h` on the circle (`pot_re`, `pot_edge`). The difference of `h` at two marks is the pairing of `χ` with the difference of two arguments (`pot_diff`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate Real

namespace IGBlueprint.Lib.N79_1Foy

open IGBlueprint IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N21_3 (green2)

/-- A continuous function with `exp = 1` on a preconnected set is constant. -/
theorem const_of_exp {S : Set ℝ} (hS : IsPreconnected S) {f : ℝ → ℂ} (hf : ContinuousOn f S) (h1 : ∀ x ∈ S, exp (f x) = 1) :
    ∀ x ∈ S, ∀ y ∈ S, (f x).im = (f y).im := by
  have hp := Real.pi_pos
  have h3 : ∀ z ∈ S, ∃ k : ℤ, (f z).im = k * (2 * π) := fun z hz => by
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (h1 z hz); exact ⟨n, by rw [hn]; simp⟩
  have key : ∀ x ∈ S, ∀ y ∈ S, ¬ (f x).im < (f y).im := fun x hx y hy hlt => by
    obtain ⟨k, hk⟩ := h3 x hx
    obtain ⟨l, hl⟩ := h3 y hy
    have hkl : k + 1 ≤ l := by
      by_contra h
      have : (l : ℝ) ≤ k := by exact_mod_cast (by omega : l ≤ k)
      rw [hk, hl] at hlt; nlinarith
    have hkl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
    obtain ⟨z, hz, he⟩ := hS.intermediate_value hx hy (continuous_im.comp_continuousOn hf)
      (show ((k : ℝ) + 1 / 2) * (2 * π) ∈ Icc (f x).im (f y).im from ⟨by rw [hk]; nlinarith, by rw [hl]; nlinarith⟩)
    obtain ⟨m, hm⟩ := h3 z hz
    have h4 : (m : ℝ) = k + 1 / 2 := by
      have he' : (f z).im = ((k : ℝ) + 1 / 2) * (2 * π) := he
      exact mul_right_cancel₀ (by positivity : (2 * π) ≠ 0) (hm.symm.trans he')
    have h5 : (2 * m : ℤ) = 2 * k + 1 := by
      have : (2 * m : ℝ) = 2 * k + 1 := by linarith
      exact_mod_cast this
    omega
  exact fun x hx y hy => le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))

/-- An integral over a compact set of functions which are analytic in the parameter. -/
theorem diff_param {O K : Set ℂ} (hO : IsOpen O) (hK : IsCompact K) {a a' : ℂ → ℂ → ℂ} {χ : ℂ → ℝ} (hχ : Continuous χ)
    (hd : ∀ z ∈ O, ∀ y ∈ K, HasDerivAt (fun z => a z y) (a' z y) z) (hc : ContinuousOn (Function.uncurry a) (O ×ˢ K))
    (hc' : ContinuousOn (Function.uncurry a') (O ×ˢ K)) : DifferentiableOn ℂ (fun z => ∫ y in K, a z y * χ y) O := by
  intro z₀ hz₀
  obtain ⟨δ, hδ, hb⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hz₀)
  have hχ' : Continuous fun y => (χ y : ℂ) := continuous_ofReal.comp hχ
  have hs : ∀ {b : ℂ → ℂ → ℂ}, ContinuousOn (Function.uncurry b) (O ×ˢ K) → ∀ z ∈ O, ContinuousOn (fun y => b z y * χ y) K := fun hb z hz =>
    (hb.comp (by fun_prop : Continuous fun y : ℂ => (z, y)).continuousOn fun y hy => ⟨hz, hy⟩).mul hχ'.continuousOn
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ δ).prod hK).exists_bound_of_continuousOn
    ((hc'.mono (prod_mono hb subset_rfl)).mul (hχ'.comp continuous_snd).continuousOn)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict K) (F := fun z y => a z y * χ y) (F' := fun z y => a' z y * χ y)
    (bound := fun _ => M) (x₀ := z₀) (closedBall_mem_nhds z₀ hδ)
    (by filter_upwards [hO.mem_nhds hz₀] with z hz using (hs hc z hz).aestronglyMeasurable hK.measurableSet)
    ((hs hc z₀ hz₀).integrableOn_compact hK) ((hs hc' z₀ hz₀).aestronglyMeasurable hK.measurableSet)
    ((ae_restrict_iff' hK.measurableSet).2 (.of_forall fun y hy z hz => hM (z, y) ⟨hz, hy⟩))
    (integrableOn_const hK.measure_lt_top.ne)
    ((ae_restrict_iff' hK.measurableSet).2 (.of_forall fun y hy z hz => (hd z (hb hz) y hy).mul_const _))
  exact h.2.differentiableAt.differentiableWithinAt

/-- The analytic form of the Green kernel near `p`. -/
def ker (p z y : ℂ) : ℂ := log (1 - z * conj y) - log ((z - y) / (p - y)) - (Real.log ‖p - y‖ : ℝ)

/-- What is used of the points. -/
structure Near (p z y : ℂ) : Prop where
  out : ‖z * conj y‖ < 1
  far : ‖z - p‖ < ‖p - y‖

section
variable {p z y : ℂ}

theorem slit_out (h : ‖z * conj y‖ < 1) : 1 - z * conj y ∈ slitPlane := by
  rw [sub_eq_add_neg]; exact mem_slitPlane_of_norm_lt_one (by rwa [norm_neg])

theorem Near.ne (h : Near p z y) : p - y ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h.far)

theorem Near.slit (h : Near p z y) : (z - y) / (p - y) ∈ slitPlane := by
  have h1 : (z - y) / (p - y) = 1 + (z - p) / (p - y) := by have := h.ne; field_simp; ring
  rw [h1]
  exact mem_slitPlane_of_norm_lt_one (by rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 h.ne)).2 h.far)

theorem Near.ne' (h : Near p z y) : z - y ≠ 0 := fun h0 => slitPlane_ne_zero h.slit (by rw [h0, zero_div])

theorem Near.re (h : Near p z y) : (ker p z y).re = green2 z y := by
  have h1 := h.ne
  have h2 := h.ne'
  rw [ker, sub_re, sub_re, log_re, log_re, ofReal_re, norm_div, Real.log_div (norm_ne_zero_iff.2 h2) (norm_ne_zero_iff.2 h1), green2, ← starRingEnd_apply]
  ring

theorem Near.im (_h : Near p z y) : (ker p z y).im = (1 - z * conj y).arg - ((z - y) / (p - y)).arg := by
  rw [ker, sub_im, sub_im, log_im, log_im, ofReal_im, sub_zero]

theorem Near.hasDeriv (h : Near p z y) : HasDerivAt (fun z => ker p z y) (-conj y / (1 - z * conj y) - 1 / (z - y)) z := by
  have h1 := h.ne
  have h2 := h.ne'
  have a := (((hasDerivAt_id z).mul_const (conj y)).const_sub 1).clog (slit_out h.out)
  have b := (((hasDerivAt_id z).sub_const y).div_const (p - y)).clog h.slit
  refine ((a.sub b).sub_const _).congr_deriv ?_
  simp only [id]
  field_simp

theorem green2_circle (hz : ‖z‖ = 1) : green2 z y = 0 := by
  have h := QuantumZipper.K3.norm_numer_sphere_m7d (t := 0) (r := 1) (u := z) (by simpa using hz) y
  rw [green2_eq_discG, QuantumZipper.K3.discG, h]
  simp

theorem cont_ker {A : Set (ℂ × ℂ)} (hA : ∀ x ∈ A, Near p x.1 x.2) : ContinuousOn (Function.uncurry (ker p)) A := by
  have hy : Continuous fun x : ℂ × ℂ => conj x.2 := continuous_conj.comp continuous_snd
  refine ((ContinuousOn.clog ?_ fun x hx => slit_out (hA x hx).out).sub (ContinuousOn.clog ?_ fun x hx => (hA x hx).slit)).sub
    (continuous_ofReal.comp_continuousOn (ContinuousOn.log ?_ fun x hx => norm_ne_zero_iff.2 (hA x hx).ne))
  · exact (continuous_const.sub (continuous_fst.mul hy)).continuousOn
  · exact (continuous_fst.sub continuous_snd).continuousOn.div (continuous_const.sub continuous_snd).continuousOn fun x hx => (hA x hx).ne
  · exact (continuous_const.sub continuous_snd).norm.continuousOn

theorem cont_ker' {A : Set (ℂ × ℂ)} (hA : ∀ x ∈ A, Near p x.1 x.2) :
    ContinuousOn (Function.uncurry fun z y => -conj y / (1 - z * conj y) - 1 / (z - y)) A := by
  have hy : Continuous fun x : ℂ × ℂ => conj x.2 := continuous_conj.comp continuous_snd
  refine (ContinuousOn.div hy.neg.continuousOn (continuous_const.sub (continuous_fst.mul hy)).continuousOn fun x hx =>
    slitPlane_ne_zero (slit_out (hA x hx).out)).sub (continuousOn_const.div (continuous_fst.sub continuous_snd).continuousOn fun x hx => (hA x hx).ne')

end

/-- The argument of the angle seen from `y` on the arc from `w` to `w'`. -/
theorem arg_arc {w w' : ℝ} {y : ℂ} (hy : ‖y‖ < 1) (hf : |w' - w| < ‖cis w - y‖) :
    ((cis w' - y) / (cis w - y)).arg = w' - w + (1 - y * cis (-w')).arg - (1 - y * cis (-w)).arg := by
  have hn : ∀ x : ℝ, ‖cis x‖ = 1 := fun x => by rw [cis, norm_exp_ofReal_mul_I]
  have hsl : ∀ x : ℝ, 1 - y * cis (-x) ∈ slitPlane := fun x => by
    rw [sub_eq_add_neg]; exact mem_slitPlane_of_norm_lt_one (by rw [norm_neg, norm_mul, hn, mul_one]; exact hy)
  have hfar : ∀ x ∈ uIcc w w', (cis x - y) / (cis w - y) ∈ slitPlane := fun x hx => by
    have h0 : ‖cis x - cis w‖ < ‖cis w - y‖ := ((cis_dist x w).trans (abs_sub_left_of_mem_uIcc hx)).trans_lt hf
    have hne : cis w - y ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h0)
    have h1 : (cis x - y) / (cis w - y) = 1 + (cis x - cis w) / (cis w - y) := by field_simp; ring
    rw [h1]
    exact mem_slitPlane_of_norm_lt_one (by rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 hne)).2 h0)
  have hcc : Continuous cis := by unfold cis; fun_prop
  set f : ℝ → ℂ := fun x => log ((cis x - y) / (cis w - y)) - log (1 - y * cis (-x)) + log (1 - y * cis (-w)) - ((x - w : ℝ) : ℂ) * I with hfd
  have hc : ContinuousOn f (uIcc w w') := by
    refine ((ContinuousOn.clog (by fun_prop) hfar).sub (ContinuousOn.clog (by fun_prop) fun x _ => hsl x)).add continuousOn_const |>.sub (by fun_prop)
  have he : ∀ x ∈ uIcc w w', exp (f x) = 1 := fun x hx => by
    have a := slitPlane_ne_zero (hfar x hx)
    have hne : cis w - y ≠ 0 := fun h => a (by rw [h, div_zero])
    have b := slitPlane_ne_zero (hsl x)
    have c := slitPlane_ne_zero (hsl w)
    have hm : ∀ s : ℝ, cis s * cis (-s) = 1 := fun s => by rw [cis, cis, ← exp_add]; simp
    have hq : cexp (((x - w : ℝ) : ℂ) * I) = cis x * cis (-w) := by
      rw [cis, cis, ← exp_add]; congr 1; push_cast; ring
    rw [hfd]
    simp only
    rw [exp_sub, exp_add, exp_sub, exp_log a, exp_log b, exp_log c, hq]
    have h1 : cis x ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact one_pos)
    have h2 : cis (-w) ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact one_pos)
    rw [div_eq_one_iff_eq (mul_ne_zero h1 h2), div_mul_eq_mul_div, div_eq_iff b, div_mul_eq_mul_div, div_eq_iff hne]
    linear_combination (-cis x + y) * hm w + (y * cis w * cis (-w) - cis (-w) * y ^ 2) * hm x
  have h := const_of_exp isPreconnected_uIcc hc he w' right_mem_uIcc w left_mem_uIcc
  have hw1 : (cis w - y) / (cis w - y) = 1 := div_self fun h => slitPlane_ne_zero (hfar w left_mem_uIcc) (by rw [h, div_zero])
  simp only [hfd, hw1, sub_im, add_im, log_im, arg_one, mul_im, ofReal_re, ofReal_im, I_re, I_im] at h
  linarith

end IGBlueprint.Lib.N79_1Foy
