import IGBlueprint.Lib.N46_1EndChart
import IGBlueprint.Lib.N34_3_LensShift

/-!
# A measurable chart of a strip domain

The case of `exists_measurable_endChart` where the two ends are the two ends of the strip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib.N34_3
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper (H)

/-- `h` is a conformal chart of the strip domain `U` with the marked point `w₀` on the unit half
circle, whose two ends `0` and `∞` are the two ends of the strip. -/
structure StripEnds (U : Set ℂ) (w₀ : ℂ) (h : ℂ → ℂ) : Prop where
  conf : IsConformalBijection h H U
  mark : ∃ z ∈ H, ‖z‖ = 1 ∧ h z = w₀
  memlo : (-1 : ℂ) ∈ closure (packedC '' U)
  memhi : (1 : ℂ) ∈ closure (packedC '' U)
  lo : ∀ q : ℕ → ℂ, (∀ n, q n ∈ U) → Tendsto (fun n => packedC (q n)) atTop (𝓝 (-1)) →
    Tendsto (fun n => Function.invFunOn h H (q n)) atTop (𝓝 0)
  hi : ∀ q : ℕ → ℂ, (∀ n, q n ∈ U) → Tendsto (fun n => packedC (q n)) atTop (𝓝 1) →
    Tendsto (fun n => ‖Function.invFunOn h H (q n)‖) atTop atTop

/-- **A measurable chart of a strip domain.** -/
theorem exists_measurable_stripChart {Ω : Type*} [MeasurableSpace Ω] (U : Ω → Set ℂ) (w₀ : Ω → ℂ)
    (hUo : ∀ ω, IsOpen (U ω)) (hUc : ∀ ω, IsConnected (U ω)) (hsc : ∀ ω, IsSimplyConnected (U ω))
    (hne : ∀ ω, U ω ≠ univ) (hw₀ : Measurable w₀) (hw₀U : ∀ ω, w₀ ω ∈ U ω)
    (hmeas : ∀ (c : ℂ) (r : ℝ), MeasurableSet {ω | closedBall c r ⊆ U ω}) :
    ∃ g : Ω → ℂ → ℂ, (∀ z, Measurable fun ω => g ω z) ∧
      ∀ ω h, StripEnds (U ω) (w₀ ω) h → EqOn h (g ω) H := by
  have hcont : ∀ p : ℂ, Continuous fun w => dist (packedC w) p := fun p =>
    continuous_packedC.dist continuous_const
  have hmem : ∀ (V : Set ℂ) (p : ℂ), p ∈ closure (packedC '' V) →
      ∀ ε > 0, ∃ w ∈ V, dist (packedC w) p < ε := by
    intro V p hp ε hε
    obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := Metric.mem_closure_iff.1 hp ε hε
    exact ⟨w, hw, by rwa [dist_comm]⟩
  obtain ⟨g, hg, h⟩ := exists_measurable_endChart U w₀ hUo hUc hsc hne hw₀ hw₀U hmeas
    (fun _ w => dist (packedC w) (-1)) (fun _ w => dist (packedC w) 1)
    (fun _ => measurable_const) (fun _ => measurable_const) (fun _ => hcont _) (fun _ => hcont _)
    (fun _ _ => dist_nonneg) (fun _ _ => dist_nonneg)
  refine ⟨g, hg, fun ω f hf => h ω f ?_⟩
  exact
    { conf := hf.conf
      mark := hf.mark
      memlo := hmem _ _ hf.memlo
      memhi := hmem _ _ hf.memhi
      lo := fun q hq ht => hf.lo q hq (tendsto_iff_dist_tendsto_zero.2 ht)
      hi := fun q hq ht => hf.hi q hq (tendsto_iff_dist_tendsto_zero.2 ht) }

end IGBlueprint.Lib.N46_1
