import IGBlueprint.Lib.N13_1FinSide
import IGBlueprint.Lib.ExtYuOneStar
import IGBlueprint.Lib.ExtYuRatio
import IGBlueprint.Lib.ChartChoice
import IGBlueprint.Lib.N9_4FinCnjB
import IGBlueprint.Lib.N8_1FinShift

/-!
# Node 9.7: a scale invariant law with a constant side derivative is a point mass

`ratio_of`: if the side derivative of a middle path is `p` on the right shore, its side ratios are powers.
`dirac_of_const`: if a scale invariant law on middle paths has an almost surely constant side derivative at one
point, all side ratios are almost surely constant, so the law is a point mass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N9_7Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- **Side ratios from a constant side derivative.** -/
theorem ratio_of {c : Curve} (hM : Middle c) {p : ℝ} (hp : ∀ x : ℝ, 0 < x → sideD c x = p) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : sideRatio c a b = Real.exp (p * (Real.log a - Real.log b)) := by
  have hn := N13_1Fin.nrm_of_middle hM .right
  have hr : ∀ {t : ℝ}, 0 < t → t ∈ Side.right.ray := fun {t} ht => by
    show 0 < (1 : ℝ) * t; rwa [one_mul]
  set g := N7_2Fin.gS c .right with hg
  have hpos : ∀ t : ℝ, 0 < t → 0 < g t := fun t ht => by
    have h : 0 < (1 : ℝ) * g t := (hn.inv _ (hr ht)).1
    rwa [one_mul] at h
  set φ : ℝ → ℝ := fun t => Real.log (g t) - p * Real.log t with hφ
  have hder : ∀ t : ℝ, 0 < t → HasDerivAt φ 0 t := by
    intro t ht
    obtain ⟨d, hd, hdd⟩ := hn.hasDeriv (hr ht)
    have h3 := (hdd.log (hpos t ht).ne').sub ((Real.hasDerivAt_log ht.ne').const_mul p)
    refine h3.congr_deriv ?_
    have h4 := hn.dEq (hr ht)
    rw [hp t ht, hdd.deriv, abs_of_pos ht, abs_of_pos (hpos t ht)] at h4
    have h5 := (hpos t ht).ne'
    have h6 := ht.ne'
    rw [h4]
    show d / g t - t * d / g t * t⁻¹ = 0
    field_simp
    ring
  have h7 : φ a = φ b := by
    refine (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun t ht => (hder t ht).differentiableAt.differentiableWithinAt) (fun t ht => ?_) ha hb
    rw [fderivWithin_of_isOpen isOpen_Ioi ht]
    ext
    simp [(hder t ht).deriv]
  rw [hn.rEq (hr ha) (hr hb), abs_of_pos (hpos a ha), abs_of_pos (hpos b hb)]
  rw [← Real.exp_log (div_pos (hpos a ha) (hpos b hb)), Real.log_div (hpos a ha).ne' (hpos b hb).ne']
  congr 1
  simp only [hφ] at h7
  linarith

/-- **A constant side derivative makes a scale invariant law a point mass.** -/
theorem dirac_of_const {P : Measure Curve} [IsProbabilityMeasure P] (hM : ∀ᵐ c ∂P, Middle c)
    (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) P = P) {p : ℝ} (hp : ∀ᵐ c ∂P, sideD c 1 = p) :
    ∃ c₀, ∀ᵐ c ∂P, c = c₀ := by
  have h1 : ∀ x : ℝ, 0 < x → ∀ᵐ c ∂P, sideD c x = p := fun x hx => by
    have h2 : ∀ᵐ c ∂inChart (dilation x⁻¹) P, sideD c 1 = p := by rw [hdil _ (inv_pos.2 hx)]; exact hp
    have h3 := ae_of_ae_map (N8_1Fin.measurable_dil (inv_pos.2 hx).ne').aemeasurable h2
    filter_upwards [h3, hM] with c h4 h5
    rw [← ExtYuOne.sideD_dil (middle_free h5) hx, h4]
  have h2 : ∀ᵐ c ∂P, ∀ q : ℚ, 0 < (q : ℝ) → sideD c q = p := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < (q : ℝ)
    · exact (h1 q hq).mono fun c h _ => h
    · exact ae_of_all _ fun c h => absurd h hq
  -- all points of the shore
  have h3 : ∀ᵐ c ∂P, Middle c ∧ ∀ x : ℝ, 0 < x → sideD c x = p := by
    filter_upwards [h2, hM] with c h4 h5
    refine ⟨h5, fun x hx => ?_⟩
    have h6 : ∀ n : ℕ, ∃ q : ℚ, x < q ∧ (q : ℝ) < x + 1 / ((n : ℝ) + 1) := fun n =>
      exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
    choose q hq hq' using h6
    have h7 : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (hq n).le) fun n => (hq' n).le
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hr : ∀ {t : ℝ}, 0 < t → t ∈ Side.right.ray := fun {t} ht => by
      show 0 < (1 : ℝ) * t; rwa [one_mul]
    have h8 := N13_1Fin.sideD_lim (c := fun _ => c) (c' := c) (s := .right) tendsto_const_nhds (fun _ => h5) h5
      (fun n => hr (hx.trans (hq n))) (hr hx) h7
    refine tendsto_nhds_unique h8 (tendsto_const_nhds.congr fun n => ?_)
    exact (h4 (q n) (hx.trans (hq n))).symm
  obtain ⟨c₀, h4, h5⟩ := h3.exists
  refine ⟨c₀, ?_⟩
  have hs := N1_2.measurableSet_singleton_curve c₀
  have h6 : ∀ᵐ c ∂Measure.dirac c₀, c = c₀ := N1_2.ae_dirac_of_meas hs rfl
  have key : P = Measure.dirac c₀ := by
    refine ExtYuRatio.law_eq_of_ratios (hM.mono fun c hc => middle_free hc)
      (h6.mono fun c hc => hc ▸ middle_free h4) fun l hl => ?_
    set v : ℝ := (l.map fun q => Real.exp (p * (Real.log q.1 - Real.log q.2))).prod with hv
    have e : ∀ c, (Middle c ∧ ∀ x : ℝ, 0 < x → sideD c x = p) →
        (l.map fun q => sideRatio c q.1 q.2).prod = v := fun c hc =>
      congrArg List.prod (List.map_congr_left fun q hq =>
        ratio_of hc.1 hc.2 (hl q hq).1 ((hl q hq).1.trans (hl q hq).2))
    rw [integral_congr_ae (h3.mono e), integral_congr_ae (h6.mono fun c hc => e c (hc ▸ ⟨h4, h5⟩))]
    simp
  rw [key]
  exact h6

end IGBlueprint.Lib.N9_7Fin
