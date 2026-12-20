import IGBlueprint.Lib.N4_1AmbientClockStops

/-! Intersect the two genuine protection sequences in the same
capacity clock. They still exhaust the common loss/observation stop. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE.Ito.GenCont
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] {P : Measure Ω}
  {a s : ℝ≥0 → Ω → ℝ≥0}

theorem ambient_common_announcing_stops
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω : WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω))
    (hs : ∀ ω, StrictMono (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω = u)
    (hInv' : ∀ t ω, a (s t ω) ω = t)
    (hac : ∀ ω, Continuous (a · ω)) (hsc : ∀ ω, Continuous (s · ω))
    {τ η : ℕ → Ω → ℝ≥0} {σ : Ω → ℝ≥0}
    (hτ : ∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0)))
    (hη : ∀ n, IsStoppingTime (samplingFiltration ha ham) (fun ω => (η n ω : WithTop ℝ≥0)))
    (hτm : Monotone τ) (hηm : Monotone η)
    (hτlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω)))
    (hηlim : ∀ᵐ ω ∂P, Tendsto (fun n => η n ω) atTop (𝓝 (s (σ ω) ω))) :
    ∃ (ρ ξ : ℕ → Ω → ℝ≥0),
      (∀ n, IsStoppingTime F (fun ω => (ρ n ω : WithTop ℝ≥0))) ∧
      (∀ n, IsStoppingTime (samplingFiltration ha ham) (fun ω => (ξ n ω : WithTop ℝ≥0))) ∧
      Monotone ρ ∧ Monotone ξ ∧
      (∀ n ω, ρ n ω ≤ τ n ω ∧ ξ n ω ≤ η n ω ∧ ξ n ω = s (ρ n ω) ω) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => ρ n ω) atTop (𝓝 (σ ω))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => ξ n ω) atTop (𝓝 (s (σ ω) ω))) := by
  let ρ (n : ℕ) (ω : Ω) := min (τ n ω) (a (η n ω) ω)
  let ξ (n : ℕ) (ω : Ω) := s (ρ n ω) ω
  have hρ (n : ℕ) : IsStoppingTime F (fun ω => (ρ n ω : WithTop ℝ≥0)) := by
    convert (hτ n).min (ambient_clock_stop_original ha ham hs hInv (hη n)) using 1
    funext ω
    exact WithTop.coe_min _ _
  have hξ (n : ℕ) := ambient_clock_stop_image ha ham hs hInv (hρ n)
  have hρm : Monotone ρ := fun n m hnm ω =>
    min_le_min (hτm hnm ω) (ham ω (hηm hnm ω))
  have hξm : Monotone ξ := fun n m hnm ω => (hs ω).monotone (hρm hnm ω)
  have hρlim : ∀ᵐ ω ∂P, Tendsto (fun n => ρ n ω) atTop (𝓝 (σ ω)) := by
    filter_upwards [hτlim,hηlim] with ω h1 h2
    have h := (hac ω).tendsto (s (σ ω) ω) |>.comp h2
    rw [hInv'] at h
    simpa only [Function.comp_def,min_self] using h1.min h
  refine ⟨ρ,ξ,hρ,hξ,hρm,hξm,fun n ω => ⟨min_le_left _ _,?_,rfl⟩,hρlim,?_⟩
  · rw [← hInv (η n ω) ω]
    exact (hs ω).monotone (min_le_right _ _)
  · filter_upwards [hρlim] with ω hω
    exact (hsc ω).tendsto (σ ω) |>.comp hω

end IGBlueprint.Lib.N4_1
