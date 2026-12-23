import IGBlueprint.Lib.N18_1FinMax

/-!
# Node 11.4: four boundary arcs of definite measure

The half plane with the four boundary points `-b`, `0`, `1` and infinity, seen from `w`. If each of
the four arcs has harmonic measure at least `c` from `w`, then `b` is bounded above and below and `w`
lies in a fixed compact part of the half plane.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory InteractingSLE InteractingSLE.YuanCharacterisation

namespace IGBlueprint.Lib.N11_4FourArcs

/-- On `[a, π - a]` the sine is at least `sin a`. -/
lemma sin_le_sin_of_middle {a x : ℝ} (ha : 0 ≤ a) (h₁ : a ≤ x) (h₂ : x ≤ Real.pi - a) :
    Real.sin a ≤ Real.sin x := by
  have hpi := Real.pi_pos
  rcases le_total x (Real.pi / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h₁
  · rw [← Real.sin_pi_sub x]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- The measure of the right half-line, from the angle at its end. -/
lemma harmonicMeasureH_Ioi_toReal {w : ℂ} (hw : w ∈ QuantumZipper.H) (t : ℝ) :
    (harmonicMeasureH w (Ioi t)).toReal = 1 - Complex.arg (w - t) / Real.pi := by
  have := isProbabilityMeasure_harmonicMeasureH hw
  have : NullSingletonClass (harmonicMeasureH w) := by unfold harmonicMeasureH; infer_instance
  have h0 : 0 ≤ Complex.arg (w - t) / Real.pi := by
    refine div_nonneg (Complex.arg_nonneg_iff.2 ?_) Real.pi_pos.le
    simpa using (show 0 < w.im from hw).le
  have h1 : harmonicMeasureH w (Iic t) = ENNReal.ofReal (Complex.arg (w - t) / Real.pi) := by
    rw [← measure_congr Iio_ae_eq_Iic, harmonicMeasureH_Iio hw]
  have h2 := measureReal_compl (μ := harmonicMeasureH w) (measurableSet_Iic (a := t))
  rw [compl_Iic, probReal_univ] at h2
  rw [← measureReal_def, h2, measureReal_def, h1, ENNReal.toReal_ofReal h0]

/-- A positive lower bound for the `toReal` of `ofReal` passes to the real number. -/
lemma le_of_le_toReal_ofReal {c r : ℝ} (hc : 0 < c) (h : c ≤ (ENNReal.ofReal r).toReal) : c ≤ r := by
  rw [ENNReal.toReal_ofReal'] at h
  rcases le_max_iff.1 h with h | h
  · exact h
  · linarith

/-- Four boundary arcs of harmonic measure at least `c` bound the base point `b` and the point
`w`. -/
theorem four_arcs {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (w : ℂ) (b : ℝ), 0 < w.im → 0 < b →
      c ≤ (harmonicMeasureH w (Ioo (-b) 0)).toReal →
      c ≤ (harmonicMeasureH w (Ioo 0 1)).toReal →
      c ≤ (harmonicMeasureH w (Ioi 1)).toReal →
      c ≤ (harmonicMeasureH w (Iio (-b))).toReal →
      δ ≤ b ∧ b ≤ 1 / δ ∧ ‖w‖ ≤ 1 / δ ∧ δ ≤ w.im := by
  have hpi := Real.pi_pos
  set c' : ℝ := min c (1 / 4) with hc'
  have hc'0 : 0 < c' := lt_min hc (by norm_num)
  have hc'4 : c' ≤ 1 / 4 := min_le_right _ _
  have hc'c : c' ≤ c := min_le_left _ _
  set a : ℝ := Real.pi * c' with ha
  have ha0 : 0 < a := mul_pos hpi hc'0
  have ha4 : a ≤ Real.pi / 4 := by
    have := mul_le_mul_of_nonneg_left hc'4 hpi.le
    linarith
  set s : ℝ := Real.sin a with hs
  have hs0 : 0 < s := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have hs1 : s ≤ 1 := Real.sin_le_one a
  refine ⟨s ^ 2, pow_pos hs0 2, fun w b hw hb h₁ h₂ h₃ h₄ => ?_⟩
  have hwH : w ∈ QuantumZipper.H := hw
  -- the angles at the three finite boundary points
  set α : ℝ := Complex.arg (w - ((-b : ℝ) : ℂ)) with hα
  set β : ℝ := Complex.arg (w - ((0 : ℝ) : ℂ)) with hβ
  set γ : ℝ := Complex.arg (w - ((1 : ℝ) : ℂ)) with hγ
  have gap : ∀ x : ℝ, c ≤ x / Real.pi → a ≤ x := by
    intro x hx
    have := (le_div_iff₀ hpi).1 (hc'c.trans hx)
    rw [ha, mul_comm]; exact this
  rw [harmonicMeasureH_Ioo hwH (by linarith : -b ≤ 0)] at h₁
  rw [harmonicMeasureH_Ioo hwH (zero_le_one' ℝ)] at h₂
  rw [harmonicMeasureH_Ioi_toReal hwH] at h₃
  rw [harmonicMeasureH_Iio hwH] at h₄
  have g₁ : a ≤ β - α := gap _ (le_of_le_toReal_ofReal hc h₁)
  have g₂ : a ≤ γ - β := gap _ (le_of_le_toReal_ofReal hc h₂)
  have g₃ : a ≤ Real.pi - γ := by
    refine gap _ (h₃.trans_eq ?_)
    rw [← hγ, sub_div, div_self hpi.ne']
  have g₄ : a ≤ α := gap _ (le_of_le_toReal_ofReal hc h₄)
  -- polar coordinates seen from the three points
  have polar : ∀ t : ℝ, ‖w - t‖ * Real.cos (Complex.arg (w - t)) = w.re - t ∧
      ‖w - t‖ * Real.sin (Complex.arg (w - t)) = w.im := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_mul_cos_arg]; simp
    · rw [Complex.norm_mul_sin_arg]; simp
  obtain ⟨cα, sα⟩ := polar (-b)
  obtain ⟨cβ, sβ⟩ := polar 0
  obtain ⟨cγ, sγ⟩ := polar 1
  rw [← hα] at cα sα
  rw [← hβ] at cβ sβ
  rw [← hγ] at cγ sγ
  have hw0 : w - ((0 : ℝ) : ℂ) = w := by simp
  rw [hw0] at cβ sβ
  rw [sub_zero] at cβ
  have sin_ge : ∀ x : ℝ, a ≤ x → x ≤ Real.pi - a → s ≤ Real.sin x :=
    fun x hx₁ hx₂ => sin_le_sin_of_middle ha0.le hx₁ hx₂
  have sα' : s ≤ Real.sin α := sin_ge _ g₄ (by linarith)
  have sβ' : s ≤ Real.sin β := sin_ge _ (by linarith) (by linarith)
  have sγ' : s ≤ Real.sin γ := sin_ge _ (by linarith) (by linarith)
  have s10 : s ≤ Real.sin (γ - β) := sin_ge _ g₂ (by linarith)
  have sbα : s ≤ Real.sin (β - α) := sin_ge _ g₁ (by linarith)
  -- the law of sines in the two triangles
  have law₁ : ‖w‖ * Real.sin (γ - β) = Real.sin γ := by
    rw [Real.sin_sub]
    linear_combination Real.sin γ * cβ - Real.cos γ * sβ + Real.cos γ * sγ - Real.sin γ * cγ
  have law₂ : b * Real.sin α = ‖w‖ * Real.sin (β - α) := by
    rw [Real.sin_sub]
    linear_combination Real.cos α * sα - Real.sin α * cα - Real.cos α * sβ + Real.sin α * cβ
  have hr0 : 0 ≤ ‖w‖ := norm_nonneg w
  have rlow : s ≤ ‖w‖ :=
    sγ'.trans (law₁ ▸ mul_le_of_le_one_right hr0 (Real.sin_le_one _))
  have rup : ‖w‖ * s ≤ 1 :=
    (mul_le_mul_of_nonneg_left s10 hr0).trans (law₁.le.trans (Real.sin_le_one _))
  have blow : s ^ 2 ≤ b := by
    calc s ^ 2 = s * s := sq s
      _ ≤ ‖w‖ * Real.sin (β - α) := mul_le_mul rlow sbα hs0.le hr0
      _ = b * Real.sin α := law₂.symm
      _ ≤ b := mul_le_of_le_one_right hb.le (Real.sin_le_one _)
  have bup : b * s ^ 2 ≤ 1 := by
    have h : b * s ≤ ‖w‖ := by
      calc b * s ≤ b * Real.sin α := mul_le_mul_of_nonneg_left sα' hb.le
        _ = ‖w‖ * Real.sin (β - α) := law₂
        _ ≤ ‖w‖ := mul_le_of_le_one_right hr0 (Real.sin_le_one _)
    calc b * s ^ 2 = b * s * s := by ring
      _ ≤ ‖w‖ * s := mul_le_mul_of_nonneg_right h hs0.le
      _ ≤ 1 := rup
  have rup' : ‖w‖ * s ^ 2 ≤ 1 := by
    have : ‖w‖ * s ^ 2 = ‖w‖ * s * s := by ring
    rw [this]
    exact (mul_le_of_le_one_right (mul_nonneg hr0 hs0.le) hs1).trans rup
  have hs2 : 0 < s ^ 2 := pow_pos hs0 2
  refine ⟨blow, (le_div_iff₀ hs2).2 bup, (le_div_iff₀ hs2).2 rup', ?_⟩
  calc s ^ 2 = s * s := sq s
    _ ≤ ‖w‖ * Real.sin β := mul_le_mul rlow sβ' hs0.le hr0
    _ = w.im := sβ

end IGBlueprint.Lib.N11_4FourArcs
