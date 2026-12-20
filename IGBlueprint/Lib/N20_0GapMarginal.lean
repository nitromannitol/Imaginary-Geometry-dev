import IGBlueprint.Lib.N20_0GapStationary

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N20_0

variable {Ω : Type} [MeasurableSpace Ω]

/-- The joint law of the centered noise and the gap on the real line is
invariant under shifting the observation clock and recentering the noise. -/
theorem map_noise_gap_shift_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {B : ℝ → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) (hB₀ : ∀ ω, B 0 ω = 0) (s : ℝ) :
    P.map (fun ω => (fun t => shiftedNoise B s t ω, fun t => entranceGap q ρ μ B ω (s + t))) =
      P.map (fun ω => (fun t => B t ω, entranceGap q ρ μ B ω)) := by
  let C := shiftedNoise B s
  have hCm (t : ℝ) : Measurable (C t) := (hBm _).sub (hBm _)
  have hCc (ω : Ω) : Continuous (fun t => C t ω) :=
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hmap : P.map (toBilateralPath C hCc) = P.map (toBilateralPath B hBc) := by
    apply QuantumZipper.RS.map_val_injective_rs
    rw [Measure.map_map measurable_subtype_coe (measurable_toBilateralPath hCm hCc),
        Measure.map_map measurable_subtype_coe (measurable_toBilateralPath hBm hBc)]
    change P.map (fun ω t => shiftedNoise B s t ω) = P.map (fun ω t => B t ω)
    rw [map_shiftedNoise_eq hBm hB s]
    congr 1
    funext ω t
    simp [shiftedNoise, hB₀]
  let R (p : BilateralPath) := (p.1, entranceGap q ρ μ bilateralCoordinate p)
  have hR : Measurable R := measurable_subtype_coe.prodMk
    (measurable_entranceGap hρ measurable_bilateralCoordinate fun p => p.2)
  have he (A : ℝ → Ω → ℝ) (hAm : ∀ t, Measurable (A t)) (hAc : ∀ ω, Continuous (fun t => A t ω)) :
      P.map (fun ω => (fun t => A t ω, entranceGap q ρ μ A ω)) = (P.map (toBilateralPath A hAc)).map R := by
    rw [Measure.map_map hR (measurable_toBilateralPath hAm hAc)]
    rfl
  calc
    _ = P.map (fun ω => (fun t => C t ω, entranceGap q ρ μ C ω)) := by
      apply Measure.map_congr
      filter_upwards [ae_entranceGap_shift hq hρ hBm hBc hB s] with ω hω
      exact Prod.ext rfl hω.symm
    _ = _ := by rw [he C hCm hCc, he B hBm hBc, hmap]

/-- In particular the scalar gap distribution is stationary. -/
theorem map_entranceGap_eval_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {B : ℝ → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) (hB₀ : ∀ ω, B 0 ω = 0) (s : ℝ) :
    P.map (fun ω => entranceGap q ρ μ B ω s) = P.map (fun ω => entranceGap q ρ μ B ω 0) := by
  let e (p : (ℝ → ℝ) × (ℝ → ℝ)) := p.2 0
  have hm : Measurable e := (measurable_pi_apply 0).comp measurable_snd
  have hG := measurable_entranceGap (q := q) (μ := μ) hρ hBm hBc
  have hGs : Measurable (fun ω t => entranceGap q ρ μ B ω (s + t)) :=
    Measurable.of_eval fun t => (measurable_pi_apply (s + t)).comp hG
  have hC : Measurable (fun ω t => shiftedNoise B s t ω) := Measurable.of_eval fun _ => (hBm _).sub (hBm _)
  have hBm' : Measurable (fun ω t => B t ω) := Measurable.of_eval hBm
  have h := congrArg (Measure.map e) (map_noise_gap_shift_eq (μ := μ) hq hρ hBm hBc hB hB₀ s)
  rw [Measure.map_map hm (hC.prodMk hGs), Measure.map_map hm (hBm'.prodMk hG)] at h
  simpa [Function.comp_def, e] using h

/-- At every specified time the stationary gap has no endpoint atoms. The
pathwise zero occupation property and stationarity together imply this through Fubini. -/
theorem ae_entranceGap_interior {P : Measure Ω} [IsProbabilityMeasure P]
    {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {B : ℝ → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) (hB₀ : ∀ ω, B 0 ω = 0) (s : ℝ) :
    ∀ᵐ ω ∂P, entranceGap q ρ μ B ω s ∈ Ioo 0 (2 * π) := by
  let X := entranceGap q ρ μ B
  let Bad : Set Ω := {ω | ¬ Continuous (X ω)}
  let G := (toMeasurable P Bad)ᶜ
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGc : ∀ ω ∈ G, Continuous (X ω) := fun ω hw => by
    by_contra he
    exact hw (subset_toMeasurable P Bad he)
  have hGa : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff, show {ω | ω ∉ G} = toMeasurable P Bad by ext ω; simp [G], measure_toMeasurable]
    exact ae_iff.1 ((ae_entranceGap_uniform (q := q) (μ := μ) hρ hBm hBc hB).mono fun _ h => h.1)
  let Y (t : ℝ) (ω : Ω) : ℝ := if ω ∈ G then X ω t else π
  have hYm (t : ℝ) : Measurable (Y t) := Measurable.ite hGm
    ((measurable_pi_apply t).comp (measurable_entranceGap hρ hBm hBc)) measurable_const
  have hYc (ω : Ω) : Continuous (fun t => Y t ω) := by
    by_cases hω : ω ∈ G
    · simpa [Y, hω] using hGc ω hω
    · simp [Y, hω]
      exact continuous_const
  have hYprod : Measurable (Function.uncurry Y) := measurable_uncurry_of_continuous_of_measurable hYc hYm
  let ν := volume.restrict (Icc (0 : ℝ) 1)
  have hOcc : ∀ᵐ ω ∂P, ∀ᵐ t ∂ν, Y t ω ∈ Ioo 0 (2 * π) := by
    filter_upwards [hGa, ae_entranceGap_goodFrom (q := q) (μ := μ) hq hρ hBm hBc hB 0] with ω hω hgood
    have ht := (hgood.2.2.1 1).1
    filter_upwards [ht, ae_restrict_mem measurableSet_Icc] with t hti hT
    have ht₀ : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ hT.1
    simpa only [Y, if_pos hω, zero_add, ht₀] using hti
  have hRev : ∀ᵐ t ∂ν, ∀ᵐ ω ∂P, Y t ω ∈ Ioo 0 (2 * π) := by
    apply (Measure.ae_ae_comm (μ := ν) (ν := P) (p := fun t ω => Y t ω ∈ Ioo 0 (2 * π))
      (show MeasurableSet {p : ℝ × Ω | Y p.1 p.2 ∈ Ioo 0 (2 * π)} from hYprod measurableSet_Ioo)).2
    exact hOcc
  have hν : ν univ ≠ 0 := by simp [ν, Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]
  haveI : NeBot (ae ν) := ae_neBot.2 (fun h => hν (by simp [h]))
  obtain ⟨t, ht⟩ := hRev.exists
  have ht' : ∀ᵐ ω ∂P, X ω t ∈ Ioo 0 (2 * π) := by
    filter_upwards [ht, hGa] with ω hω hG'
    simpa [Y, hG'] using hω
  have hm (t : ℝ) : Measurable (fun ω => X ω t) := (measurable_pi_apply t).comp
    (measurable_entranceGap hρ hBm hBc)
  have hmap := (ae_map_iff (hm t).aemeasurable measurableSet_Ioo).2 ht'
  rw [map_entranceGap_eval_eq hq hρ hBm hBc hB hB₀ t, ← map_entranceGap_eval_eq hq hρ hBm hBc hB hB₀ s] at hmap
  exact (ae_map_iff (hm s).aemeasurable measurableSet_Ioo).1 hmap

end IGBlueprint.Lib.N20_0
