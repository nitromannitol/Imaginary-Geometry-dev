import IGBlueprint.Lib.N4_1AmbientPhysicalBankGrid
import IGBlueprint.Lib.N4_1AmbientRecordPassiveRead
import IGBlueprint.Lib.N4_1AmbientRecordPointTarget

/-! All physical grid quantities are Borel reads of the two frozen
physical records. The active chart is read only at fixed physical
probe points, with zero on swallowed points. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory QuantumZipper InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

def ambientRecordLiveForward {Y : Type} (R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (d : Y) (z : ℂ) : ℂ :=
  ambientLiveForward (fun t d => (R d).2 t) d z (R d).1.toNNReal

set_option maxHeartbeats 1000000 in
theorem ambient_record_live_forward_measurable {Y : Type} [MeasurableSpace Y]
    {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR : Measurable R) (hRc : ∀ d, Continuous (R d).2) (z : ℂ) :
    Measurable (fun d : Y => ambientRecordLiveForward R d z) := by
  let W (t : ℝ≥0) (d : Y) := (R d).2 t
  let T (d : Y) := (R d).1.toNNReal
  have hm (t : ℝ≥0) : Measurable (W t) := (measurable_pi_apply t).comp hR.snd
  have hT : Measurable T := ENNReal.measurable_toNNReal.comp hR.fst
  have hF := ambient_live_forward_joint hm hRc
  have hmap : Measurable (fun d : Y => ((T d:ℝ),(z,d))) :=
    (NNReal.continuous_coe.measurable.comp hT).prodMk (measurable_const.prodMk measurable_id)
  change Measurable (fun d : Y => ambientLiveForward W d z (T d))
  have hcomp := hF.comp hmap
  simpa only [Function.comp_def] using hcomp

set_option maxHeartbeats 1000000 in
theorem ambient_record_physical_bank_grid_measurable {Y : Type} [MeasurableSpace Y]
    {q : ℝ} {w v : Word} {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)}
    (hR₁ : Measurable R₁) (hR₂ : Measurable R₂)
    (hc₁ : ∀ d, Continuous (R₁ d).2) (hc₂ : ∀ d, Continuous (R₂ d).2)
    {J : Set ℂ} (hJ : MeasurableSet J) {ψ : ℂ → ℂ} (hψ : Measurable ψ)
    {a₀ : ℂ → ℝ} (ha₀ : Measurable a₀) (f : ℂ → ℂ) (U : Set ℂ) (l r : ℝ) (D : ℕ → ℂ) :
    MeasurableSet {d | ambientPhysicalBankGrid D U
      (ambientRecordPassive R₁ d l-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordPassive R₁ d r-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordLiveForward R₁ d ∘ f)
      (fun z => ambientRecordPointTarget q w v R₁ R₂ J ψ a₀ (d,f z))} := by
  have hW : Measurable (fun d => (R₁ d).2 (R₁ d).1.toNNReal) :=
    (measurable_uncurry_of_continuous_of_measurable hc₁
      (fun t => (measurable_pi_apply t).comp hR₁.snd)).comp
      ((ENNReal.measurable_toNNReal.comp hR₁.fst).prodMk measurable_id)
  exact ambient_physical_bank_grid_measurable D U
    ((ambient_record_passive_measurable hR₁ hc₁ l).sub hW)
    ((ambient_record_passive_measurable hR₁ hc₁ r).sub hW)
    (fun k => ambient_record_live_forward_measurable hR₁ hc₁ (f (D k)))
    (fun k => (ambient_record_point_target_measurable hR₁ hR₂ hc₁ hc₂ hJ hψ ha₀).comp
      (measurable_id.prodMk measurable_const))

end IGBlueprint.Lib.N4_1
