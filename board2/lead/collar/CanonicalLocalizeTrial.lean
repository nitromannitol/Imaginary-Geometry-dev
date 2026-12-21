import IGBlueprint.Lib.N4_1CanonicalInnovation
import IGBlueprint.Lib.N4_1ControlSuccess

/-! A finite family of continuous stopped scalar reads has a canonical
bounded localization from the complete record. The corresponding
success set is determined by those very same observations. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω ι : Type} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0}

def controlEnvelope (Y : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, |Y i t ω|

theorem controlEnvelope_read {Y : ι → ℝ≥0 → Ω → ℝ} (hY : ∀ i, StoppedScalarRead 𝓕 σ (Y i)) :
    StoppedScalarRead 𝓕 σ (controlEnvelope Y) := by
  refine ⟨?_,?_,?_⟩
  · intro t
    exact (Finset.measurable_sum _ fun i _ => continuous_abs.measurable.comp ((hY i).adapted t).measurable).stronglyMeasurable
  · intro ω
    exact continuous_finsetSum _ fun i _ => ((hY i).continuous ω).abs
  · intro t ω
    unfold controlEnvelope
    exact Finset.sum_congr rfl fun i _ => congrArg abs ((hY i).frozen t ω)

theorem controlEnvelope_bound (Y : ι → ℝ≥0 → Ω → ℝ) (i : ι) (t : ℝ≥0) (ω : Ω) :
    |Y i t ω|≤controlEnvelope Y t ω :=
  Finset.single_le_sum (f:=fun j => |Y j t ω|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)

theorem exact_scalar_control_localization {Y : ι → ℝ≥0 → Ω → ℝ}
    (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω:WithTop ℝ≥0)))
    (hY : ∀ i, StoppedScalarRead 𝓕 σ (Y i))
    {B : ℝ} (hB : ∀ ω, controlEnvelope Y 0 ω≤B) :
    let τ := fun (n : ℕ) ω => recordControlStop (σ ω) ((n:ℝ≥0)+1) (B+(n:ℝ)+1) (controlEnvelope Y · ω)
    (∀ n, IsStoppingTime 𝓕 (fun ω => (τ n ω:WithTop ℝ≥0))) ∧ Monotone τ ∧
    (∀ n ω, τ n ω≤σ ω ∧ τ n ω≤(n:ℝ≥0)+1) ∧
    (∀ n ω, 0<σ ω→0<τ n ω) ∧
    (∀ n i ω t, t≤τ n ω→ |Y i t ω|≤B+(n:ℝ)+1) ∧
    ∀ ω, ∀ᶠ n in atTop, τ n ω=σ ω := by
  intro τ
  have h := controlEnvelope_read hY
  obtain ⟨hst,hm,hle,hp,hb,he⟩ := exact_recordControlStops hσ h.adapted.adapted h.continuous h.frozen hB
  exact ⟨hst,hm,hle,hp,fun n i ω t ht => (controlEnvelope_bound Y i t ω).trans (hb n ω t ht),he⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exact_scalar_control_localization
