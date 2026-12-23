import IGBlueprint.Lib.N43_5FinVan
import IGBlueprint.Lib.N53_3FinPul

/-!
# Node 53.3: from the boundary values to the mean

`disk_vanish`: a harmonic function in the disk with logarithmic growth which tends to zero off finitely many boundary points is zero.
`ArcStep`: off finitely many boundary points the difference of the mean, seen in the disk, and the harmonic function of the marks tends to zero.
`readStep_of`: `ArcStep` gives `ReadStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N26_2 (cay)

theorem den_ne {w : ℂ} (h : 0 ≤ w.im) : w + Complex.I ≠ 0 := fun e => by
  have := congrArg Complex.im e
  simp at this; linarith

theorem cay_lt {w : ℂ} (h : 0 < w.im) : ‖cay w‖ < 1 := (N26_2.norm_cay_lt_iff (den_ne h.le)).2 h

/-- The distance of `cay w` to the circle. -/
theorem cay_gap {w : ℂ} (h : 0 < w.im) {R : ℝ} (hR : ‖w + Complex.I‖ ≤ R) : 2 * w.im / R ^ 2 ≤ 1 - ‖cay w‖ := by
  have h0 := den_ne h.le
  have h1 : 0 < ‖w + Complex.I‖ := norm_pos_iff.2 h0
  have h2 : ‖cay w‖ ^ 2 = 1 - 4 * w.im / ‖w + Complex.I‖ ^ 2 := by
    rw [cay, norm_div, div_pow, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (by positivity), Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    simp; ring
  have h3 := cay_lt h
  have h4 : 1 - ‖cay w‖ ^ 2 ≤ 2 * (1 - ‖cay w‖) := by nlinarith [norm_nonneg (cay w)]
  have h5 : 4 * w.im / R ^ 2 ≤ 4 * w.im / ‖w + Complex.I‖ ^ 2 := by gcongr
  have h6 : 4 * w.im / R ^ 2 = 2 * (2 * w.im / R ^ 2) := by ring
  linarith

/-- The logarithmic growth in the disk along a map which is comparable with the height. -/
theorem bound_of {e : ℂ → ℝ} {C : ℝ} (hC : ∀ z ∈ D, |e z| ≤ C * (1 - Real.log (1 - ‖z‖))) {g : ℂ → ℂ} {r c : ℝ} (hc : 0 < c)
    (hg : ∀ w ∈ halfDisk r, ‖g w‖ < 1 ∧ c * w.im ≤ 1 - ‖g w‖) : chartBound (e ∘ g) r := by
  intro u hu
  refine ⟨|C| * (2 + |Real.log c|) + 1, by positivity, fun w hw => ?_⟩
  obtain ⟨h1, h2⟩ := hg w ⟨hw.1, ball_subset_ball hu.2.le hw.2⟩
  have hi : 0 < w.im := hw.1
  have h3 : Real.log c + Real.log w.im ≤ Real.log (1 - ‖g w‖) := by
    rw [← Real.log_mul hc.ne' hi.ne']; exact Real.log_le_log (by positivity) h2
  have h4 : Real.log (1 - ‖g w‖) ≤ 0 := Real.log_nonpos (by linarith) (by linarith [norm_nonneg (g w)])
  have h5 := hC (g w) (mem_ball_zero_iff.2 h1)
  have m1 : -Real.log w.im ≤ max 0 (-Real.log w.im) := le_max_right _ _
  have m0 : 0 ≤ max 0 (-Real.log w.im) := le_max_left _ _
  have h6 : C * (1 - Real.log (1 - ‖g w‖)) ≤ |C| * (1 - Real.log (1 - ‖g w‖)) := by
    gcongr
    · linarith
    · exact le_abs_self C
  have h7 : |C| * (1 - Real.log (1 - ‖g w‖)) ≤ |C| * (1 + |Real.log c| + max 0 (-Real.log w.im)) := by
    gcongr
    linarith [neg_abs_le (Real.log c)]
  show |e (g w)| ≤ _
  have h8 : 0 ≤ |C| * |Real.log c| * max 0 (-Real.log w.im) := by positivity
  have h9 : 0 ≤ |C| * max 0 (-Real.log w.im) := by positivity
  nlinarith [abs_nonneg C, abs_nonneg (Real.log c)]

theorem cay_ivt {w : ℂ} (hw : 0 < w.im) : cay (N43_5Fin.ivt w) = -cay w := by
  have h1 := den_ne hw.le
  have h0 : w ≠ 0 := N43_5Fin.ne_zero_of_H hw
  have h2 : N43_5Fin.ivt w + Complex.I ≠ 0 := den_ne (le_of_lt (show 0 < (N43_5Fin.ivt w).im from N43_5Fin.ivt_mem hw))
  rw [cay, cay, div_eq_iff h2, eq_comm, ← neg_div, div_mul_eq_mul_div, div_eq_iff h1]
  unfold N43_5Fin.ivt
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **No harmonic function in the disk with logarithmic growth and without boundary values.** -/
theorem disk_vanish {e : ℂ → ℝ} (he : Harmonic D e) {C : ℝ} (hC : ∀ z ∈ D, |e z| ≤ C * (1 - Real.log (1 - ‖z‖))) {S : Set ℂ} (hS : S.Finite)
    (h0 : ∀ a : ℂ, ‖a‖ = 1 → a ∉ S → Tendsto e (𝓝[D] a) (𝓝 0)) : ∀ z ∈ D, e z = 0 := by
  have hd : DifferentiableOn ℂ cay H := (differentiableOn_id.sub_const _).div (differentiableOn_id.add_const _) fun w hw => den_ne (le_of_lt hw)
  have hm : MapsTo cay H D := fun w hw => mem_ball_zero_iff.2 (cay_lt hw)
  have hG : Harmonic H (e ∘ cay) := fun w hw => N4_1.harmonicAt_comp (he _ (hm hw)) (hd.analyticAt (QuantumZipper.isOpen_H.mem_nhds hw))
  have hinj : Function.Injective fun x : ℝ => cay (x : ℂ) := fun x y h => by
    have hx : (x : ℂ) + Complex.I ≠ 0 := den_ne (by simp)
    have hy : (y : ℂ) + Complex.I ≠ 0 := den_ne (by simp)
    simp only [cay] at h
    rw [div_eq_div_iff hx hy] at h
    have h2 : (2 * Complex.I) * ((x : ℂ) - y) = 0 := by linear_combination h
    have h3 := (mul_eq_zero.1 h2).resolve_left (by simp)
    exact_mod_cast sub_eq_zero.1 h3
  have h1 := N43_5Fin.vanish hG (E := (fun x : ℝ => cay (x : ℂ)) ⁻¹' S) (hS.preimage hinj.injOn) (fun x hx => by
    have hx' : (x : ℂ) + Complex.I ≠ 0 := den_ne (by simp)
    have hn : ‖cay (x : ℂ)‖ = 1 := by
      rw [cay, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hx'), Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
      simp
    refine (h0 _ hn hx).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : ContinuousAt cay (x : ℂ) := (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) hx'
      exact this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using hm hw)
    (fun x => ⟨1, one_pos, bound_of hC (g := fun w => cay (w + x)) (c := 2 / (|x| + 2) ^ 2) (by positivity) fun w hw => by
      have hi : 0 < (w + x).im := by simpa using (show 0 < w.im from hw.1)
      refine ⟨cay_lt hi, le_trans (le_of_eq ?_) (cay_gap hi (R := |x| + 2) ?_)⟩
      · simp; ring
      · have h2 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.2
        calc ‖w + x + Complex.I‖ ≤ ‖w‖ + ‖(x : ℂ)‖ + ‖Complex.I‖ := norm_add₃_le
          _ ≤ _ := by rw [Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]; linarith⟩)
    ⟨1, one_pos, bound_of hC (g := cay ∘ N43_5Fin.ivt) (c := 2 / 2 ^ 2) (by positivity) fun w hw => by
      have hi : 0 < w.im := hw.1
      have h2 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.2
      show ‖cay (N43_5Fin.ivt w)‖ < 1 ∧ _ ≤ 1 - ‖cay (N43_5Fin.ivt w)‖
      rw [cay_ivt hi, norm_neg]
      refine ⟨cay_lt hi, le_trans (le_of_eq (by ring)) (cay_gap hi (R := 2) ((norm_add_le _ _).trans ?_))⟩
      rw [Complex.norm_I]; linarith⟩
  intro z hz
  have hz1 : z ≠ 1 := by rintro rfl; exact absurd (mem_ball_zero_iff.1 hz) (by simp)
  obtain ⟨h2, h3⟩ := N26_2.cay_invCayley hz1
  have h4 := h1 (N26_2.invCayley z) ((N26_2.norm_cay_lt_iff h3).1 (by rw [h2]; exact mem_ball_zero_iff.1 hz))
  rw [Function.comp_apply, h2] at h4
  exact h4

end IGBlueprint.Lib.N53_3Fin
