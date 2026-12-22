import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.StageLaw
import IGBlueprint.Lib.N1_3

/-! 9.3/17. Boundary disks of the strip. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem DiskEstimate {k B C a : ℝ} (hk : ordinary k) (hC : 0 < C) (ha : 0 < a)
    (hc : N9_2.CapPower k B (avoid k) (avoid k) a C)
    {w : Word} (hw : w.ready) {s : Side}
    (hi : ∀ t, 0 ≤ t → avoid k ≤ w.cum s t)
    (ho : ∀ t, 0 ≤ t → w.cum s.opp t ≤ B)
    (R : StripTest) (hs : R.atBank = s) :
    R.disks (chordal k w) (max (C * 2^a) (16^a)) a := by
  intro y _ him h hh
  have hprob : IsProbabilityMeasure (chordal k w) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  have hh0 : 0 < h := hh.1
  have hha : 0 ≤ h^a := Real.rpow_nonneg hh0.le a
  by_cases hbig : (1 : ℝ)/16 ≤ h
  · refine measureReal_le_one.trans ?_
    have h1 : (1 : ℝ) ≤ (16 * h)^a := Real.one_le_rpow (by linarith) ha.le
    rw [Real.mul_rpow (by norm_num) hh0.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hha)
  rw [not_le] at hbig
  set X := Real.exp y.re with hX
  have hX0 : 0 < X := Real.exp_pos _
  have h2h : 2 * h ∈ Ioo (0 : ℝ) (1/8) := ⟨by linarith, by linarith⟩
  have hbound : C * (2 * h)^a ≤ max (C * 2^a) (16^a) * h^a := by
    rw [Real.mul_rpow (by norm_num) hh0.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hha
  have hnear : ∀ c : Curve, enters c (Metric.ball y h) →
      ∃ z : ℂ, pt (Complex.exp z) ∈ c.trace ∧
        ‖Complex.exp z - Complex.exp y‖ < 2 * h * X := by
    rintro c ⟨z, ⟨-, hz⟩, hzb⟩
    refine ⟨z, hz, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hzb
    have e : Complex.exp z - Complex.exp y = Complex.exp y * (Complex.exp (z - y) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]; ring_nf
    have hb := Complex.norm_exp_sub_one_le (x := z - y) (by linarith)
    rw [e, norm_mul, Complex.norm_exp, ← hX]
    calc X * ‖Complex.exp (z - y) - 1‖ ≤ X * (2 * ‖z - y‖) :=
          mul_le_mul_of_nonneg_left hb hX0.le
      _ < X * (2 * h) := mul_lt_mul_of_pos_left (by linarith) hX0
      _ = 2 * h * X := by ring
  rw [hs] at him
  cases s
  · have hey : Complex.exp y = -(X : ℂ) := by
      have e : y = (y.re : ℂ) + (π : ℂ) * Complex.I := by
        refine Complex.ext (by simp) ?_
        simpa [bankCoord, Side.select] using him
      rw [e, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, hX]
      simp
    have hsub : {c | enters c (Metric.ball y h)} ⊆
        N1_1.cmap N1_1.iso_mirror ⁻¹' N9_2.approaches X (2 * h) := by
      intro c hcur
      obtain ⟨z, ⟨t, ht, htz⟩, hz⟩ := hnear c hcur
      refine ⟨mirror (pt (Complex.exp z)) |> value, ?_, ?_⟩
      · refine ⟨t, ht, ?_⟩
        rw [N1_3.run_cmap N1_1.iso_mirror c t, htz]
        rfl
      · show -(star (Complex.exp z)) ∈ Metric.ball (X : ℂ) (2 * h * |X|)
        rw [Metric.mem_ball, dist_eq_norm, abs_of_pos hX0]
        have e : -(star (Complex.exp z)) - (X : ℂ) =
            -(star (Complex.exp z - Complex.exp y)) := by
          rw [hey, star_sub, star_neg, Complex.star_def, Complex.conj_ofReal]
          ring
        rw [e, norm_neg, norm_star]
        exact hz
    have hmap : chordal k w.swap = (chordal k w).map (N1_1.cmap N1_1.iso_mirror) :=
      N15_3.chordal_swap hk.1 hw.1
    have hsw := hc w.swap (N5_4.swap_ready w hw)
      (fun z hz => by rw [N5_4.cum_swap]; exact ho z hz) X hX0
      (fun z hz => by rw [N5_4.cum_swap]; exact hi z hz.1)
      (fun z hz => by rw [N5_4.cum_swap]; exact hi z (by linarith)) (2 * h) h2h
    rw [hmap, map_measureReal_apply (N1_1.measurable_cmap N1_1.iso_mirror)
      (N10_1.measurableSet_approaches X (2 * h))] at hsw
    exact (measureReal_mono hsub).trans (hsw.trans hbound)
  · have hey : Complex.exp y = (X : ℂ) := by
      have e : y = (y.re : ℂ) := by
        refine Complex.ext (by simp) ?_
        simpa [bankCoord, Side.select] using him
      rw [e, ← Complex.ofReal_exp, hX]
    have hsub : {c | enters c (Metric.ball y h)} ⊆ N9_2.approaches X (2 * h) := by
      intro c hcur
      obtain ⟨z, hz1, hz⟩ := hnear c hcur
      refine ⟨Complex.exp z, hz1, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, abs_of_pos hX0, ← hey]
      exact hz
    have hcap := hc w hw ho X hX0 (fun z hz => hi z hz.1) (fun z hz => hi z (by linarith))
      (2 * h) h2h
    exact (measureReal_mono hsub).trans (hcap.trans hbound)

end IGBlueprint.Lib.N9_3
