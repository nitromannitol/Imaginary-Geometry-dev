import IGBlueprint.Lib.N79_1PosFrmDcy
import IGBlueprint.Lib.N79_1PosFldCut

/-!
# `RemainderStep` of 79.1: the mean cost

`cost_mean`: second moments of size `D (edge / s) ^ 2` give a mean cost at most `2 D (|m| + 7/4 η)`, whatever the modulus.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos.Frm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Pos IGBlueprint.Lib.N79_1Pos.Fld

variable {I : AnnularCut} {m : Bool → ℝ} {η : ℝ} {j : Bool} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem cost_int_meas {G : Ω × ℂ → ℝ} (hG : Measurable G) :
    Measurable fun x : Ω × ℂ => ENNReal.ofReal (G x ^ 2 / edge I.modulus x.2 ^ 2) :=
  ((hG.pow_const 2).div (((edge_cont _).measurable.comp measurable_snd).pow_const 2)).ennreal_ofReal

theorem cost_meas {G : Ω × ℂ → ℝ} (hG : Measurable G) : Measurable fun ω => cost I m η j fun z => G (ω, z) :=
  (cost_int_meas (I := I) hG).lintegral_prod_right'

theorem cost_mean (hs : 0 < I.modulus) (hη : 0 < η) {G : Ω × ℂ → ℝ} (hG : Measurable G) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ z ∈ band I m j (7 / 4 * η), ∫⁻ ω, ENNReal.ofReal (G (ω, z) ^ 2) ∂P ≤ ENNReal.ofReal (D * (edge I.modulus z / I.modulus) ^ 2)) :
    ∫⁻ ω, cost I m η j (fun z => G (ω, z)) ∂P ≤ ENNReal.ofReal (2 * D * (|m j| + 7 / 4 * η)) := by
  unfold cost
  rw [lintegral_lintegral_swap (cost_int_meas (I := I) hG).aemeasurable]
  have h1 : ∀ z ∈ band I m j (7 / 4 * η), ∫⁻ ω, ENNReal.ofReal (G (ω, z) ^ 2 / edge I.modulus z ^ 2) ∂P ≤
      ENNReal.ofReal (D / I.modulus ^ 2) := fun z hz => by
    have he : 0 < edge I.modulus z := lt_min hz.1.1 (sub_pos.2 hz.1.2)
    have e : ∀ ω, ENNReal.ofReal (G (ω, z) ^ 2 / edge I.modulus z ^ 2) =
        ENNReal.ofReal (1 / edge I.modulus z ^ 2) * ENNReal.ofReal (G (ω, z) ^ 2) := fun ω => by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal (1 / edge I.modulus z ^ 2) * ENNReal.ofReal (D * (edge I.modulus z / I.modulus) ^ 2) := by gcongr; exact h z hz
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  calc _ ≤ ∫⁻ _ in band I m j (7 / 4 * η), ENNReal.ofReal (D / I.modulus ^ 2) := setLIntegral_mono' (isOpen_band I m j _).measurableSet h1
    _ = ENNReal.ofReal (D / I.modulus ^ 2) * volume (band I m j (7 / 4 * η)) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (D / I.modulus ^ 2) * ENNReal.ofReal (2 * (|m j| + 7 / 4 * η) * I.modulus ^ 2) := by gcongr; exact band_vol hs
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp

/-- The cost of functions which agree on the band. -/
theorem cost_congr {f g : ℂ → ℝ} (h : ∀ z ∈ band I m j (7 / 4 * η), f z = g z) : cost I m η j f = cost I m η j g :=
  setLIntegral_congr_fun (isOpen_band I m j _).measurableSet fun z hz => by simp only [h z hz]

omit [IsProbabilityMeasure P] in
/-- Two costs are large together with small probability. -/
theorem large_le {f : Bool → Ω → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) {Q : Bool → ℝ} (hQ : ∀ j, 0 ≤ Q j)
    (h : ∀ j, ∫⁻ ω, f j ω ∂P ≤ ENNReal.ofReal (Q j)) :
    P {ω | ∃ j, ENNReal.ofReal (4 * (Q false + Q true) + 1) ≤ f j ω} ≤ 1 / 2 := by
  set q := 4 * (Q false + Q true) + 1 with hq
  have h0 := hQ false
  have h1 := hQ true
  have hq0 : 0 < q := by positivity
  have key : ∀ j, P {ω | ENNReal.ofReal q ≤ f j ω} ≤ ENNReal.ofReal (1 / 4) := fun j => by
    refine (meas_ge_le_lintegral_div (hf j).aemeasurable (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right (h j) _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos hq0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hq0]
    cases j <;> linarith
  have hsub : {ω | ∃ j, ENNReal.ofReal q ≤ f j ω} ⊆ {ω | ENNReal.ofReal q ≤ f false ω} ∪ {ω | ENNReal.ofReal q ≤ f true ω} := by
    rintro ω ⟨j, hj⟩
    cases j
    · exact Or.inl hj
    · exact Or.inr hj
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (key false) (key true)).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

end IGBlueprint.Lib.N79_1Pos.Frm
