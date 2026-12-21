import IGBlueprint.Lib.N4_1BoundedStops
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Only the finitely many stopped scalar observations need
deterministic bounds for the local chart martingale argument.
The spatial Taylor constants may depend on the sample. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem finite_control_exhaustion {Ω ι : Type} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    {X : ι → ℝ≥0 → Ω → ℝ} (hm : ∀ i, Adapted 𝓕 (X i))
    (hc : ∀ i ω, Continuous (X i · ω))
    (hf : ∀ i t ω, X i t ω=X i (min t (σ ω)) ω)
    (B : ι → ℝ) (hB : ∀ i ω, |X i 0 ω|≤B i) :
    ∃ τ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime 𝓕 fun ω => (τ n ω : WithTop ℝ≥0)) ∧ Monotone τ ∧
      (∀ n ω, τ n ω≤σ ω ∧ τ n ω≤(n:ℝ≥0)+1) ∧
      (∀ n ω, 0<σ ω → 0<τ n ω) ∧
      (∀ n i ω t, t≤τ n ω → |X i t ω|≤(∑ j,B j)+(n:ℝ)+1) ∧
      ∀ ω, ∀ᶠ n in atTop, τ n ω=σ ω := by
  classical
  let Y := fun t ω => ∑ i, |X i t ω|
  have hYm : Adapted 𝓕 Y := by
    intro t
    letI : MeasurableSpace Ω := 𝓕 t
    exact Finset.measurable_sum _ fun i _ => continuous_abs.measurable.comp (hm i t)
  have hYc (ω : Ω) : Continuous (Y · ω) := continuous_finsetSum _ fun i _ => (hc i ω).abs
  have hYf (t ω) : Y t ω=Y (min t (σ ω)) ω := by
    unfold Y
    exact Finset.sum_congr rfl fun i _ => congrArg abs (hf i t ω)
  have hYB (ω : Ω) : Y 0 ω≤∑ i,B i := Finset.sum_le_sum fun i _ => hB i ω
  obtain ⟨τ,hτ,hmon,hle,hpos,hbound,hend⟩ :=
    exists_exhausting_positive_threshold_stops hσ hYm hYc hYf hYB
  exact ⟨τ,hτ,hmon,hle,hpos,fun n i ω t ht =>
    (Finset.single_le_sum (f := fun i => |X i t ω|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (hbound n ω t ht),hend⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.finite_control_exhaustion
