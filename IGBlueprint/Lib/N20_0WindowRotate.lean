import IGBlueprint.Lib.N20_0WindowCover
import IGBlueprint.Lib.N20_0Relative
import IGBlueprint.Lib.N20_0Generated

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N20_0

open SW RadSew

/-- Jointly rotating the driver and pole leaves the chordal Schramm–Wilson
system, clock and chordal trace exactly the same. -/
theorem TracedShortWindow.rotate {W : Angle} {T : ℝ} (h : TracedShortWindow W T) (c : ℝ) :
    TracedShortWindow (fun t => c + W t) T := by
  obtain ⟨θ, A, C, u, hw, h0, η, hη⟩ := h
  let W' : Angle := fun t => c + W t
  let θ' (r : ℝ) := c + θ r
  have he (r : ℝ) : θ' r - shiftW W' 0 r.toNNReal = θ r - shiftW W 0 r.toNNReal := by
    simp only [θ', W', shiftW, zero_add]
    ring
  have hz (r : ℝ) : zc θ' (shiftW W' 0) r = zc θ (shiftW W 0) r := by
    unfold zc
    rw [he]
  have hW' : IsWindow (shiftW W' 0) T θ' A C u := by
    refine ⟨hw.nonneg, continuousOn_const.add hw.cont, fun r hr => ?_, fun r hr => ?_, hw.A_pos,
      fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, hw.u_zero⟩
    · rw [he]
      exact (hw.pole r hr).const_add c
    · rw [he]
      exact hw.sep r hr
    · rw [hz]
      exact hw.A_deriv r hr
    · rw [hz]
      exact hw.C_deriv r hr
    · simp only [udot, hz]
      exact hw.u_deriv r hr
  have hD : chordDriver A C θ' (shiftW W' 0) u T = chordDriver A C θ (shiftW W 0) u T := by
    funext v
    simp only [chordDriver, wch, hz]
  exact ⟨θ', A, C, u, hW', by rwa [hD], η, by rwa [hD]⟩

/-- The stationary Brownian pullback gives compatible generated radial windows
at all real cuts, simultaneously. Angular normalization can be chosen for each
sample without changing this geometric conclusion. -/
theorem ae_exteriorGenerated_phaseDriver {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {B : ℝ → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) :
    ∀ᵐ ω ∂P, ∀ θ : ℝ, exteriorGenerated
      (normalizedPhaseDriver q ρ μ θ (fun t => B t ω) (entranceGap q ρ μ B ω)) := by
  have htr : ∀ᵐ ω ∂P, ∀ s T x : ℚ, 0 < T → AvoidsMod x (2 * π - entranceGap q ρ μ B ω s) →
      WinTracedE (fun u => relativeDriver q ρ μ B s u ω) 0 T x := by
    rw [ae_all_iff]
    intro s
    rw [ae_all_iff]
    intro T
    rw [ae_all_iff]
    intro x
    by_cases hT : 0 < T
    · exact (ae_relative_window hq hρ hBm hBc hB s (show 0 ≤ (T : ℝ) by exact_mod_cast hT.le) x).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => absurd h hT
  filter_upwards [htr, ae_entranceGap_uniform (q := q) (μ := μ) hρ hBm hBc hB] with ω hω hgap θ
  let U := normalizedPhaseDriver q ρ μ θ (fun t => B t ω) (entranceGap q ρ μ B ω)
  have hU : Continuous U := by
    have hX := hgap.1
    have hBω := hBc ω
    unfold U normalizedPhaseDriver phaseDriver
    fun_prop (disch := assumption)
  apply exteriorGenerated_of_rational_short_windows hU
  intro s T hT hTπ hcl
  let W : Angle := fun u => relativeDriver q ρ μ B s u ω
  have he (u : ℝ≥0) : W u = exteriorDriver U s u + U s := by
    rw [show W u = relativeDriver q ρ μ B s u ω from rfl, relativeDriver_eq_phaseDriver q ρ μ θ B s u ω]
    change -(U (s + u) - U s) = -U (s + u) + U s
    ring
  have hW : Continuous W := by
    rw [show W = fun u => exteriorDriver U s u + U s from funext he]
    exact (continuous_exteriorDriver hU s).add continuous_const
  have hcl' (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) : |W r.toNNReal - W 0| < π / 8 := by
    rw [he, he, add_sub_add_right_eq_sub]
    exact hcl r hr
  obtain h := exists_traced_short_window hT hTπ hW hcl' (fun x hx => hω s T x hT hx)
  have hr := h.rotate (-U s)
  have he' : (fun u : ℝ≥0 => -U s + W u) = exteriorDriver U s := by
    funext u
    rw [he]
    ring
  rwa [he'] at hr

/-- A real gap path and any angular phase seed produce the actual frozen
generated plane ray almost surely under the bilateral noise. -/
theorem ae_generated_phaseDriver {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {B : ℝ → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) :
    ∀ᵐ ω ∂P, ∀ θ : ℝ,
      let X := entranceGap q ρ μ B ω
      let U := normalizedPhaseDriver q ρ μ θ (fun t => B t ω) X
      (⟨U, X, exteriorTipM U⟩ : PlaneRay).generated := by
  filter_upwards [ae_exteriorGenerated_phaseDriver hq hρ hBm hBc hB,
    ae_entranceGap_uniform (q := q) (μ := μ) hρ hBm hBc hB] with ω hω hgap θ
  apply generated_of_exteriorGenerated ?_ (hω θ) hgap.2.1
  have hX := hgap.1
  have hBω := hBc ω
  unfold normalizedPhaseDriver phaseDriver
  fun_prop (disch := assumption)

end IGBlueprint.Lib.N20_0
