import IGBlueprint.Lib.N45_1FinLift
import IGBlueprint.Lib.N23_1FinMono

/-! # Node 45.1: lines of the boundary flow

A real access of a later chart, read in the earlier charts, solves the separator equation while it is off the driver. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N45_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open InwardLift RadSew

/-- Two angles in one window of one turn with the same point of the circle are equal. -/
theorem window_inj {a x y : ℝ} (hx : x ∈ Ioo a (a + 2 * π)) (hy : y ∈ Ioo a (a + 2 * π)) (h : cis x = cis y) : x = y := by
  rw [cis, cis, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have h6 : x = y + n * (2 * π) := by
    have h7 : (x : ℂ) = ((y + n * (2 * π) : ℝ) : ℂ) := by
      push_cast
      exact mul_right_cancel₀ Complex.I_ne_zero (hn.trans (by ring))
    exact_mod_cast h7
  have hp := Real.pi_pos
  have h8 : |(n : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  have h9 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h8)
  rw [h6, h9]; simp

/-- Each point of the circle other than `cis a` has an angle in the open window after `a`. -/
theorem exists_window {a : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (h : ζ ≠ cis a) : ∃ x ∈ Ioo a (a + 2 * π), cis x = ζ := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have h1 := toIcoMod_mem_Ico h2 a (Complex.arg ζ)
  have h3 : cis (toIcoMod h2 a (Complex.arg ζ)) = ζ := by
    have h4 : toIcoMod h2 a (Complex.arg ζ) = Complex.arg ζ + fullTurn * ((-toIcoDiv h2 a (Complex.arg ζ) : ℤ) : ℝ) := by
      rw [toIcoMod, fullTurn]; push_cast; rw [zsmul_eq_mul]; ring
    rw [h4, cis_turn]
    have := Complex.norm_mul_exp_arg_mul_I ζ
    rwa [hζ, Complex.ofReal_one, one_mul] at this
  refine ⟨_, ⟨lt_of_le_of_ne h1.1 fun h4 => h ?_, h1.2⟩, h3⟩
  rw [← h3, ← h4]

theorem cot_neg (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

theorem cot_turn (x : ℝ) : Real.cot (x + π) = Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]

variable {w v : ℝ → ℝ} {s : ℝ}

/-- **A real access solves the separator equation** while it is off the driver. -/
theorem flow_deriv (hA : AllGen (drv w s)) {T : ℝ≥0} {y : ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) T, coverStep (drv w s) u.toNNReal T y = (v (s + u) : ℂ))
    (hin : ∀ u ∈ Icc (0 : ℝ) T, w (s + u) - v (s + u) ∈ Ioo 0 (2 * π)) {r : ℝ} (hr : r ∈ Ioo s (s + T)) :
    HasDerivAt v (-Real.cot ((w r - v r) / 2)) r := by
  have hd : ∀ u ∈ Icc (0 : ℝ) T, coverStep (drv w s) u.toNNReal T ((y + 2 * π : ℝ) : ℂ) = ((v (s + u) + 2 * π : ℝ) : ℂ) := fun u hu => by
    have := coverStep_deck hA (u := u.toNNReal) (v := T) (y : ℂ) 1
    rw [h u hu] at this
    push_cast at this ⊢
    simpa using this
  have hW : ∀ u ∈ Icc (0 : ℝ) T, drv w s u.toNNReal = w (s + u) := fun u hu => by
    show w (s + (u.toNNReal : ℝ)) = _; rw [Real.coe_toNNReal _ hu.1]
  have hin' : ∀ u ∈ Icc (0 : ℝ) T, (coverStep (drv w s) u.toNNReal T ((y + 2 * π : ℝ) : ℂ)).re - drv w s u.toNNReal ∈ Ioo 0 (2 * π) :=
    fun u hu => by
      rw [hd u hu, hW u hu, Complex.ofReal_re]
      constructor <;> linarith [(hin u hu).1, (hin u hu).2]
  set q : ℝ → ℝ := fun u => Real.cot (((coverStep (drv w s) u.toNNReal T ((y + 2 * π : ℝ) : ℂ)).re - drv w s u.toNNReal) / 2) with hq
  have hqc : ContinuousOn q (Icc 0 T) := continuousOn_backcot hA T _ le_rfl hin'
  have hi : ∀ u ∈ Icc (0 : ℝ) T, ∫ x in (0 : ℝ)..u, q x = v (s + u) - v s := fun u hu => by
    have h1 : Icc 0 u ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl hu.2
    rw [back_integral hA T _ le_rfl hu.1 hu.2 (fun x hx => by rw [hd x (h1 hx)]; simp) (fun x hx => hin' x (h1 hx)), hd u hu,
      hd 0 ⟨le_rfl, T.coe_nonneg⟩]
    simp
  have hr0 : r - s ∈ Ioo (0 : ℝ) T := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h1 : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, q x) (q (r - s)) (r - s) := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hr0.1.le]; exact hqc.mono (Icc_subset_Icc le_rfl hr0.2.le)
    · exact (hqc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ hr0
    · exact (hqc.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hr0)
  have h2 : HasDerivAt (fun x => (∫ x in (0 : ℝ)..(x - s), q x) + v s) (q (r - s)) r := by
    have := (h1.comp r ((hasDerivAt_id r).sub_const s)).add_const (v s)
    rwa [mul_one] at this
  have h3 : HasDerivAt v (q (r - s)) r := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    rw [hi (x - s) ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    simp
  have hm : r - s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hr0
  convert h3 using 1
  show _ = Real.cot _
  rw [hd _ hm, hW _ hm, Complex.ofReal_re, add_sub_cancel, ← cot_neg, ← cot_turn]
  congr 1; ring

end IGBlueprint.Lib.N45_1Fin
