import IGBlueprint.Lib.N3_2ActualColumnAdapted
import IGBlueprint.Lib.N3_2TiltedImageDriver

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.ZhanGT4

/-- Native frozen reads give the actual chart jets even on the seed
axis. The drifted map generator uses the exact removable D2 value,
so its adaptedness only needs the continuous corrected source drift. -/
theorem image_adapted_of_frozen {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0→Ω→ℝ}
    (hXm : ∀ t,Measurable[𝓕 t] (X t)) (hXc : ∀ ω,Continuous (X · ω))
    {W U a : Ω→ℝ→ℝ} (hW : ∀ ω,W ω=Ito.rpath (X · ω))
    {K : Set ℂ} {φ : ℂ→ℂ} {T : Ω→ℝ} {G : Set Ω} {s : ℝ≥0}
    (hG : MeasurableSet[𝓕 s] G) (hown : ∀ ω∈G,OwnData (W ω) K φ (T ω) (a ω) (U ω))
    (hmem : ∀ ω∈G,(s:ℝ)≤T ω)
    {β : Ω→ℝ→ℝ} (hβ : Measurable[𝓕 s] (G.indicator fun ω=>β ω s)) (k : ℝ) :
    let F (j : ℕ) ω := frzA (W ω) (U ω) (a ω) φ j s
    (∀ j,Measurable[𝓕 s] (G.indicator (F j))) ∧
      Measurable[𝓕 s] (G.indicator fun ω=>β ω s*F 1 ω+(k/2-3)*F 2 ω) := by
  intro F
  letI : MeasurableSpace Ω := 𝓕 s
  have h := frzMeas_of_adaptedX hXm hXc hW hG hown
    (show (s:ℝ)∈Icc 0 (s:ℝ) from ⟨s.coe_nonneg,le_rfl⟩)
    (fun ω hω=>⟨s.coe_nonneg,hmem ω hω⟩)
  have hF (j : ℕ) : Measurable (G.indicator (F j)) := h.measurable_frzA j
  refine ⟨hF,?_⟩
  apply ((hβ.mul (hF 1)).add ((hF 2).const_mul (k/2-3))).congr
  intro ω
  by_cases hω : ω∈G <;> simp [hω]

/-- The localized generator is exactly the corrected image drift
on each live positive-time band. -/
theorem image_generator_eq {Ω : Type*} {σ k : ℝ} (hσ : σ^2=k)
    {B D : ℝ≥0→Ω→ℝ} {b : Ω→ℝ→ℝ}
    {F Fx Fxx Ft : Ω→ℝ→ℝ} {ω : Ω} {t : ℝ}
    (hTime : Ft ω t (driftDriver σ B D ω t)= -3*Fxx ω t (driftDriver σ B D ω t)) :
    seedDriftGenerator Fx Fxx Ft b σ B D ω t=
      b ω t*Fx ω t (driftDriver σ B D ω t)+(k/2-3)*Fxx ω t (driftDriver σ B D ω t) := by
  rw [seedDriftGenerator,hTime,hσ]
  ring

end IGBlueprint.Lib.N3_2
