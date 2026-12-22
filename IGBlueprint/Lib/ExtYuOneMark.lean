import IGBlueprint.Lib.ExtYuOneLim
import IGBlueprint.Lib.N14_2FinStar

/-!
# The one-sided reversal with one separated mark

`rev_down`: the word `(b, a)` with `0 ≤ a ≤ b`; `rev_pos`, `rev_one`: all weights; `one_mark`: the form of the cited
theorem for `r = [(0, m), (1, ρ)]` and `κ < 4`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.N3_2 (starPath measurable_starPath Free)
open IGBlueprint.Lib.N1_1 (cmap iso_mirror map_eq_cmap measurable_cmap)
open IGBlueprint.Lib.N6_5Fin (Rev pin pin_legal)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYuOne

open IGBlueprint IGBlueprint.Lib

variable {c : Curve} {k a b m ρ : ℝ}

theorem rW_one (a b : ℝ) : rW ![1] ![a, b] = ⟨[], [(0, a), (1, b - a)]⟩ := by
  simp [rW, List.ofFn_succ, N7_2Fin.jmp]

/-- **The law of the word `(b, a)` from the word `(a, b)`.** -/
theorem law_down (hk : flowing k) (ha : 0 ≤ a) (hab : a ≤ b) : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧
    chordal k (rW ![1] ![b, a]) = C • ((chordal k (rW ![1] ![a, b])).withDensity fun c =>
      ENNReal.ofReal ((sideD c 1)⁻¹ ^ ex k a b)).map starPath := by
  have hb := ha.trans hab
  have hθ := ex_nn hk hab
  set θ := ex k a b with hθd
  set P := chordal k (rW ![1] ![a, b]) with hP
  have hPp : IsProbabilityMeasure P := prob_r hk oneP_pos (two_nn ha hb)
  have hWp : IsProbabilityMeasure (chordal k (rW ![1] ![b, a])) := prob_r hk oneP_pos (two_nn hb ha)
  have hf : ∀ᵐ c ∂P, Free c := ae_free_r hk oneP_pos (two_nn ha hb)
  have hd : AEMeasurable (fun c => sideD c 1) P := aem_der hk oneP_pos (two_nn ha hb) (0 : Fin 1)
  obtain ⟨hi, hZ⟩ := mass_pos hf one_pos hd hθ
  set Z := ∫ c, wr 1 θ [] c ∂P with hZd
  have hg : AEMeasurable (fun c => (sideD c 1)⁻¹ ^ θ) P := hd.inv.pow_const θ
  have hg0 : ∀ᵐ c ∂P, 0 ≤ (sideD c 1)⁻¹ ^ θ := by
    filter_upwards [hf] with c hc
    exact Real.rpow_nonneg (inv_nonneg.2 (sideD_free hc one_pos).le) _
  set D : Measure Curve := P.withDensity fun c => ENNReal.ofReal ((sideD c 1)⁻¹ ^ θ) with hD
  have hDu : D univ = ENNReal.ofReal Z := by
    rw [hD, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hZd]
    simp only [wr_nil]
    refine (ofReal_integral_eq_lintegral_ofReal ?_ hg0).symm
    exact hi.congr (ae_of_all _ fun c => wr_nil 1 θ c)
  have hDfin : IsFiniteMeasure D := ⟨by rw [hDu]; exact ENNReal.ofReal_lt_top⟩
  have hz0 : ENNReal.ofReal Z ≠ 0 := (ENNReal.ofReal_pos.2 hZ).ne'
  have hzt : ENNReal.ofReal Z ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨(ENNReal.ofReal Z)⁻¹, ENNReal.inv_ne_zero.2 hzt, ENNReal.inv_ne_top.2 hz0, ?_⟩
  set ν := (ENNReal.ofReal Z)⁻¹ • D.map starPath with hν
  have hνp : IsProbabilityMeasure ν := ⟨by
    rw [hν, Measure.smul_apply, Measure.map_apply measurable_starPath MeasurableSet.univ, preimage_univ, hDu,
      smul_eq_mul, ENNReal.inv_mul_cancel hz0 hzt]⟩
  have hDf : ∀ᵐ c ∂D, Free c := (withDensity_absolutelyContinuous _ _).ae_le hf
  have hνf : ∀ᵐ c ∂ν, Free c := by
    refine Measure.ae_smul_measure ?_ _
    exact AeFactor.ae_map_of_ae measurable_starPath (hDf.mono fun _ hc => hc.star)
  refine ExtYuRatio.law_eq_of_ratios (ae_free_r hk oneP_pos (two_nn hb ha)) hνf fun l hl => ?_
  have hl' : Prs l := hl
  change ∫ c, rat l c ∂_ = ∫ c, rat l c ∂ν
  have e1 : ∫ c, rat l c ∂ν = Z⁻¹ * ∫ c, wr 1 θ (fl l) c ∂P := by
    have hmr : AEMeasurable (rat l) (D.map starPath) :=
      aem_rat (AeFactor.ae_map_of_ae measurable_starPath (hDf.mono fun _ hc => hc.star)) hl'
    rw [hν, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le, smul_eq_mul,
      integral_map measurable_starPath.aemeasurable hmr.aestronglyMeasurable, hD,
      integral_withDensity_eq_integral_toReal_smul₀ hg.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hf, hg0] with c hc h0
    show (ENNReal.ofReal ((sideD c 1)⁻¹ ^ θ)).toReal • rat l (starPath c) = _
    rw [ENNReal.toReal_ofReal h0, rat_star hc hl', smul_eq_mul]; rfl
  rw [e1, moment hk ha hab hl', ← mul_assoc, inv_mul_cancel₀ hZ.ne', one_mul]

/-- **The reversal for the word `(b, a)`, `0 ≤ a ≤ b`.** -/
theorem rev_down (hk : flowing k) (ha : 0 ≤ a) (hab : a ≤ b) : Rev k (pin .right 0 b (a - b)) := by
  obtain ⟨C, C0, C1, h⟩ := law_down hk ha hab
  have hb := ha.trans hab
  have mm := measurable_cmap iso_mirror
  rw [ExtYuShift.rev_iff]
  refine ⟨C, C0, C1, ?_⟩
  have e1 : chordal k (pin .right 0 b (a - b)) = chordal k (rW ![1] ![b, a]) := by
    rw [rW_one, ExtYuShift.chordal_one hk.1]
  have hl : (pin .right 0 a (b - a)).legal :=
    pin_legal (by norm_num) (by linarith) (by linarith)
  have e2 : chordal k (pin .right 0 b (a - b)).check =
      (chordal k (rW ![1] ![a, b])).map (cmap iso_mirror) := by
    have e3 : (pin .right 0 b (a - b)).check = (pin .right 0 a (b - a)).swap := by
      simp [pin, Word.swap, Word.check, Word.checkSide, Word.total, Word.atSide, Side.select]
      exact (Fin.sum_univ_two _).trans (by simp)
    rw [e3, N15_3.chordal_swap hk.1 hl.1, rW_one, ExtYuShift.chordal_one hk.1]
  have h6 : changeEnds ∘ starPath = cmap iso_mirror := funext fun c => by
    show changeEnds (starPath c) = _
    have h7 : changeEnds (starPath c) = cmap iso_mirror (starPath (starPath c)) := by
      rw [star_eq (starPath c), N6_5Fin.mirror_invol]
    rw [h7, N14_2Fin.star_star]
  unfold reverseLaw
  rw [e1, e2, h, Measure.map_smul _ N17_2Rev.measurable_changeEnds.aemeasurable,
    Measure.map_map N17_2Rev.measurable_changeEnds measurable_starPath, h6]
  congr 1
  have h8 := N6_5Fin.invol_withDensity (μ := chordal k (rW ![1] ![a, b])) mm N6_5Fin.mirror_invol
    (ExtYuShift.measurable_Fv k (a - b))
  have h9 := congrArg (Measure.map (cmap iso_mirror)) h8
  rw [N6_5Fin.map_invol mm N6_5Fin.mirror_invol] at h9
  rw [h9]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [ae_free_r hk oneP_pos (two_nn ha hb)] with c hc
  have hg := good_of_free hc
  have hn := star_free_miss hc one_pos
  show ENNReal.ofReal _ = ENNReal.ofReal (N6_5Fin.Dv (-1) (cmap iso_mirror c) ^ _)
  have h10 : N6_5Fin.Dv (-1) (cmap iso_mirror c) = sideD c 1 := by
    have h7 := N6_5Fin.sideD_mirror hg one_ne_zero hn
    rw [map_eq_cmap iso_mirror] at h7
    rw [N6_5Fin.Dv_eq ?_ (by norm_num) ?_, h7]
    · rw [← map_eq_cmap iso_mirror]; exact N6_5Fin.good_mirror hg
    · rw [← map_eq_cmap iso_mirror, N7_1C.trace_map c iso_mirror.continuous,
        ← N6_5Fin.sym_mirror.real 1 one_ne_zero, N6_5Fin.sym_mirror.inj.mem_set_image]
      exact hn
  rw [h10, Real.inv_rpow (sideD_free hc one_pos).le, ← Real.rpow_neg (sideD_free hc one_pos).le]
  congr 2
  unfold ex reversalExponent
  ring

/-- **The reversal for nonnegative partial sums.** -/
theorem rev_pos (hk : flowing k) (hm : 0 ≤ m) (hρ : 0 ≤ m + ρ) : Rev k (pin .right 0 m ρ) := by
  rcases le_total ρ 0 with h | h
  · have := rev_down hk hρ (show m + ρ ≤ m by linarith)
    rwa [show m + ρ - m = ρ by ring] at this
  · refine ExtYuShift.rev_flip hk (by linarith) (by linarith) ?_
    have := rev_down hk hm (show m ≤ m + ρ by linarith)
    rwa [show m - (m + ρ) = -ρ by ring] at this

/-- **The reversal with one separated mark.** -/
theorem rev_one (hk : flowing k) (hm : -2 < m) (hρ : -2 < m + ρ) : Rev k (pin .right 0 m ρ) :=
  ExtYuShift.rev_shift hk hm hρ (rev_pos hk (by linarith) (by linarith))

/-- **Yu's Theorem B for one separated mark at `1`, `κ < 4`.** -/
theorem one_mark (hk : flowing k) (hm : -2 < m) (hρ : -2 < m + ρ) :
    IsTilt (reverseLaw (chordal k ⟨[], [(0, m), (1, ρ)]⟩))
      (chordal k ⟨(⟨[], [(0, m), (1, ρ)]⟩ : Word).checkSide .right, []⟩)
      (sideTilt k [(0, m), (1, ρ)]) :=
  (ExtYuShift.tilt_iff hk hm hρ).2 (rev_one hk hm hρ)

end IGBlueprint.Lib.ExtYuOne
