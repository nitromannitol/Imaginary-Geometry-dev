import IGBlueprint.Lib.N5_4TerminalGapEnergy
import InteractingSLE.Spec.Zhan.StripDrift
import InteractingSLE.Spec.Zhan.WordsSublinear

/-! The actual single-force gap has the required logarithmic decay
on its outer gap clock. The existing strip Brownian representation
provides the log gap without a new time-change argument. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open InteractingSLE

namespace IGBlueprint.Lib.N5_4

open InteractingSLE.Strip
open InteractingSLE.Zhan

/-- The actual normalized single separated left mark has logarithmic
gap slope r + 2 − κ/2 on the strip clock, up to its lifetime. -/
theorem ae_oneForce_log_gap {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin 1 → ℝ≥0 → Ω → ℝ} {VR : Fin 0 → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {κ r : ℝ} (hκ : 0 < κ)
    (hE : IsStripSLEEvolution κ (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ)
      (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ) r P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P,
      let τ := chordalTime (extPath (W · ω)) (extPath (VL (Fin.last 0) · ω))
      let X := fun s : ℝ => W (τ s).toNNReal ω - VL (Fin.last 0) (τ s).toNNReal ω
      (∀ s ≥ 0, IsStripLife (W · ω) (VL (Fin.last 0) · ω) (ζ ω) (τ s).toNNReal ∧
        0 < X s) ∧
      Tendsto (fun s => Real.log (X s) / s) atTop (𝓝 (r+2-κ/2)) := by
  have : IsProbabilityMeasure P := hE.1.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨𝓗,B',hB',hrep⟩ := exists_stripBrownian_of_prefixSums hκ
    isSeparatedStripWord_elim0 hasStripPrefixSums_elim0 hE
  filter_upwards [hrep,ae_abs_le_add_mul hB'] with ω hrepω hsub
  intro τ X
  have hlife (s : ℝ) (hs : 0 ≤ s) :
      IsStripLife (W · ω) (VL (Fin.last 0) · ω) (ζ ω) (τ s).toNNReal := by
    have h := (hrepω s.toNNReal).1
    simpa [chordT,τ,Real.coe_toNNReal _ hs] using h
  have hX (s : ℝ) (hs : 0 ≤ s) : 0 < X s :=
    sub_pos.2 ((hlife s hs).2 _ le_rfl)
  have hlog (s : ℝ) (hs : 0 ≤ s) :
      Real.log (X s) = Real.sqrt κ * B' s.toNNReal ω + (r+2-κ/2)*s := by
    have h := (hrepω s.toNNReal).2
    simp only [Finset.univ_eq_empty,Finset.sum_empty,sub_zero,tauPlus,
      Real.coe_toNNReal _ hs,stripDriver,extPath] at h
    change s + Real.log (X s) = _ at h
    linarith
  refine ⟨fun s hs => ⟨hlife s hs,hX s hs⟩,?_⟩
  have hsκ := Real.sqrt_pos.2 hκ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C,hC⟩ := hsub (ε / (4*Real.sqrt κ)) (by positivity)
  let S := max 1 (4*Real.sqrt κ * |C| / ε + 1)
  refine (eventually_gt_atTop S).mono ?_
  intro s hs
  have hs0 : 0 < s := zero_lt_one.trans_le (le_max_left _ _) |>.trans hs
  have hCs := hC s.toNNReal
  rw [Real.coe_toNNReal _ hs0.le] at hCs
  have hM : 4*Real.sqrt κ*|C| / ε < s := by
    have hh := (le_max_right (1:ℝ) (4*Real.sqrt κ*|C| / ε + 1)).trans_lt hs
    linarith
  have hM' : Real.sqrt κ * |C| < ε*s/4 := by
    rw [div_lt_iff₀ hε] at hM
    linarith
  have hBnd : Real.sqrt κ * |B' s.toNNReal ω| ≤
      Real.sqrt κ * |C| + ε*s/4 := by
    have hh := mul_le_mul_of_nonneg_left hCs hsκ.le
    have he : Real.sqrt κ * (C + ε / (4*Real.sqrt κ)*s) =
        Real.sqrt κ * C + ε*s/4 := by field_simp
    rw [he] at hh
    exact hh.trans (by linarith [mul_le_mul_of_nonneg_left (le_abs_self C) hsκ.le])
  rw [Real.dist_eq,hlog s hs0.le,add_div,mul_div_cancel_right₀ _ hs0.ne',add_sub_cancel_right,
    abs_div,abs_mul,abs_of_pos hsκ,abs_of_pos hs0,div_lt_iff₀ hs0]
  nlinarith [mul_pos hε hs0]

end IGBlueprint.Lib.N5_4
