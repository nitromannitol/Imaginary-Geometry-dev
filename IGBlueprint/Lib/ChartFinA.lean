import IGBlueprint.Lib.ChartStop

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # The time-0 normalization of the window

The chart scale at time 0 is chosen as a function of the pole `y` and the gap `g` so that the
chart force point starts at `±1` (gap inside `(0, 2π)`) or at `0` (gap `0` or `2π`):
`a(y, g) = |sin b| sin(y/2) / sin(g/2)` with `b = (y - g)/2`. -/

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc

open Classical in
/-- The normalized chart scale at time 0. -/
def aOf (y g : ℝ) : ℝ :=
  if g ∈ Ioo 0 (2 * π) ∧ Real.sin ((y - g) / 2) ≠ 0 then
    |Real.sin ((y - g) / 2)| * Real.sin (y / 2) / Real.sin (g / 2) else 1

/-- The chart force point at time 0. -/
def vOf (ε y g : ℝ) : ℝ := aOf y g * (Real.cot ((y - g) / 2) - gDrift 1 0 ε y)

theorem measurable_aOf : Measurable fun z : ℝ × ℝ => aOf z.1 z.2 := by
  have hs : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Ioo 0 (2 * π) ∧ Real.sin ((z.1 - z.2) / 2) ≠ 0} := by
    refine (measurable_snd measurableSet_Ioo).inter ?_
    exact (measurableSet_singleton (0 : ℝ)).compl.preimage
      (Real.continuous_sin.comp ((continuous_fst.sub continuous_snd).div_const 2)).measurable
  refine Measurable.ite hs ?_ measurable_const
  exact (((Real.continuous_sin.comp ((continuous_fst.sub continuous_snd).div_const 2)).abs.mul
    (Real.continuous_sin.comp (continuous_fst.div_const 2))).measurable).div
    (Real.continuous_sin.comp (continuous_snd.div_const 2)).measurable

theorem measurable_vOf {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Measurable fun z : ℝ × ℝ => vOf ε z.1 z.2 :=
  measurable_aOf.mul ((measurable_cot.comp
    ((continuous_fst.sub continuous_snd).div_const 2).measurable).sub
    ((continuous_gDrift_one hε hεπ).measurable.comp measurable_fst))

theorem aOf_pos {y g : ℝ} (hy : y ∈ Ioo 0 (2 * π)) : 0 < aOf y g := by
  unfold aOf
  split_ifs with h
  · have h1 : 0 < |Real.sin ((y - g) / 2)| := abs_pos.2 h.2
    have h2 : 0 < Real.sin (y / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])
    have h3 : 0 < Real.sin (g / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1.1]) (by linarith [h.1.2])
    positivity
  · exact one_pos

/-- The force point value: `±1` inside, `0` at the ends. -/
theorem vOf_eq {ε y g : ℝ} (hε : 0 < ε) (hy : y ∈ Icc ε (2 * π - ε)) (hg : g ∈ Icc 0 (2 * π))
    (hb : Real.sin ((y - g) / 2) ≠ 0) :
    vOf ε y g = if g ∈ Ioo 0 (2 * π) then
      (if 0 < Real.sin ((y - g) / 2) then 1 else -1) else 0 := by
  have hsy : Real.sin (y / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])).ne'
  have hc : Real.cot ((y - g) / 2) - gDrift 1 0 ε y =
      Real.sin (g / 2) / (Real.sin ((y - g) / 2) * Real.sin (y / 2)) := by
    rw [gDrift_of_mem hy, one_mul, sub_zero, cot_sub_cot hb hsy]
    congr 2; ring
  unfold vOf aOf
  rw [hc]
  by_cases hgi : g ∈ Ioo 0 (2 * π)
  · have hsg : Real.sin (g / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hgi.1]) (by linarith [hgi.2])).ne'
    rw [if_pos ⟨hgi, hb⟩, if_pos hgi]
    by_cases hpos : 0 < Real.sin ((y - g) / 2)
    · rw [if_pos hpos, abs_of_pos hpos]
      field_simp
    · have hneg : Real.sin ((y - g) / 2) < 0 := lt_of_le_of_ne (not_lt.1 hpos) hb
      rw [if_neg hpos, abs_of_neg hneg]
      field_simp
  · rw [if_neg fun h => hgi h.1, if_neg hgi]
    have hg0 : g = 0 ∨ g = 2 * π := by
      by_contra hne
      push_neg at hne
      exact hgi ⟨lt_of_le_of_ne hg.1 hne.1.symm, lt_of_le_of_ne hg.2 hne.2⟩
    have hs : Real.sin (g / 2) = 0 := by
      rcases hg0 with rfl | rfl
      · simp
      · rw [show 2 * π / 2 = π by ring, Real.sin_pi]
    rw [hs]; simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The normalized scale of the window. -/
def a0F (p : Prm) (w g : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ := aOf (y0 p w ω) (g 0 ω)

variable {p : Prm} {w g : ℝ≥0 → Ω → ℝ} {𝓗 : Filtration ℝ≥0 mΩ}

theorem measurable_a0F (hwm : StronglyAdapted 𝓗 w) (hgm : StronglyAdapted 𝓗 g) :
    Measurable[𝓗 0] (a0F p w g) :=
  measurable_aOf.comp ((measurable_y0 hwm 0).prodMk (hgm 0).measurable)

theorem measurable_y0' (hwm : StronglyAdapted 𝓗 w) : Measurable[𝓗 0] (y0 p w) :=
  measurable_y0 hwm 0

theorem Yp_zero {ω : Ω} (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π) :
    Yp p.ε (y0 p w ω) (rp w ω) 0 = y0 p w ω := by
  have := Yt_zero (ω := ω) (p := p) hwc hε hεπ
  rwa [Yt_eq_Yp, NNReal.coe_zero] at this

theorem rp_zero (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : rp X ω 0 = X 0 ω := by simp [rp]

theorem bb_zero {ω : Ω} (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π) :
    bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = (y0 p w ω - g 0 ω) / 2 := by
  simp only [bb, Yp_zero hwc hε hεπ, rp_zero]

theorem Vh_zero_eq {ω : Ω} (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π) :
    Vh (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = vOf p.ε (y0 p w ω) (g 0 ω) := by
  simp only [Vh, Ap_zero, Cp_zero, bb_zero hwc hε hεπ, vOf, a0F, Zp, Yp_zero hwc hε hεπ]
  ring

end IGBlueprint.Lib.ChartInst
