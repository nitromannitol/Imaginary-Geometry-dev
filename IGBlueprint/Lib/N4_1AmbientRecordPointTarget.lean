import IGBlueprint.Lib.N4_1AmbientReferenceActiveRead
import IGBlueprint.Lib.N4_1AmbientPointTargetRead

/-! The successful point correction is a Borel function of the two
normalized physical driving records. -/
set_option autoImplicit false
noncomputable section
open Classical Set MeasureTheory Complex QuantumZipper InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Adapt N2_2Integrand

def ambientRecordPointTarget {Y : Type} (q : ℝ) (w v : Word)
    (R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (J : Set ℂ) (ψ : ℂ → ℂ) (a₀ : ℂ → ℝ) (p : Y × ℂ) : ℝ :=
  ambientPointTarget q w v (fun t d => (R₁ d).2 t) (fun t d => (R₂ d).2 t)
    (fun i t d => recordLeft (w.xL i) (R₁ d).2 t)
    (fun i t d => recordRight (w.xR i) (R₁ d).2 t)
    (fun i t d => recordLeft (v.xL i) (R₂ d).2 t)
    (fun i t d => recordRight (v.xR i) (R₂ d).2 t)
    (fun d => (R₁ d).1.toNNReal) (fun d => (R₂ d).1.toNNReal) J ψ a₀ p

theorem ambient_record_point_target_measurable {Y : Type} [MeasurableSpace Y] {q : ℝ} {w v : Word}
    {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR₁ : Measurable R₁) (hR₂ : Measurable R₂)
    (hc₁ : ∀ d, Continuous (R₁ d).2) (hc₂ : ∀ d, Continuous (R₂ d).2)
    {J : Set ℂ} (hJ : MeasurableSet J) {ψ : ℂ → ℂ} (hψ : Measurable ψ)
    {a₀ : ℂ → ℝ} (ha₀ : Measurable a₀) :
    Measurable (ambientRecordPointTarget q w v R₁ R₂ J ψ a₀) := by
  have hW : Adapted (⊤ : Filtration ℝ≥0 ‹MeasurableSpace Y›) (fun t d => (R₁ d).2 t) :=
    fun t => (measurable_pi_apply t).comp hR₁.snd
  have hV : Adapted (⊤ : Filtration ℝ≥0 ‹MeasurableSpace Y›) (fun t d => (R₂ d).2 t) :=
    fun t => (measurable_pi_apply t).comp hR₂.snd
  exact ambient_point_target_measurable hW hc₁ hV hc₂
    (fun i => adapted_recordLeft hW hc₁ (w.xL i)) (fun i d => recordLeft_continuous (hc₁ d) (w.xL i))
    (fun i => adapted_recordRight hW hc₁ (w.xR i)) (fun i d => recordRight_continuous (hc₁ d) (w.xR i))
    (fun i => adapted_recordLeft hV hc₂ (v.xL i)) (fun i d => recordLeft_continuous (hc₂ d) (v.xL i))
    (fun i => adapted_recordRight hV hc₂ (v.xR i)) (fun i d => recordRight_continuous (hc₂ d) (v.xR i))
    (ENNReal.measurable_toNNReal.comp hR₁.fst) (ENNReal.measurable_toNNReal.comp hR₂.fst) hJ hψ ha₀

theorem ambient_record_point_target_read {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {q : ℝ} {w v : Word}
    {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {T : Ω → ℝ≥0}
    {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (ω : Ω) (d : Y)
    (hr : R₁ d=((T ω:ℝ≥0∞),fun t => (X ω).W (min t (T ω))))
    (hpath : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (X ω).W
      (fun i t => (X ω).toDrive.left w i t) (fun i t => (X ω).toDrive.right w i t) (B · ω) (X ω).life)
    (hW : Continuous (X ω).W) (hL : ∀ i, Continuous ((X ω).toDrive.left w i))
    (hR : ∀ i, Continuous ((X ω).toDrive.right w i))
    (hT : 0<T ω) (hle : (T ω:ℝ≥0∞)≤(X ω).life)
    {J : Set ℂ} {ψ : ℂ → ℂ} {a₀ : ℂ → ℝ} {z : ℂ} (hz : z∈J) (hzH : z∈H) :
    ambientRecordPointTarget q w v R₁ R₂ J ψ a₀ (d,z)=
      if z∉fwdHull (Ito.rpath (X ω).W) (T ω) then
        ambientReferenceActiveMean q v R₂ d (ψ z)-
        ambientActiveMean q w (drvW X) (drvL w X) (drvR w X) T ω z-chi q*a₀ z else 0 := by
  classical
  have hcap : (R₁ d).1.toNNReal=T ω := by rw [hr]; rfl
  have hV : Continuous (R₁ d).2 := by rw [hr]; exact hW.comp (continuous_id.min continuous_const)
  have he : EqOn (Ito.rpath (X ω).W) (Ito.rpath (R₁ d).2) (Icc 0 (T ω:ℝ)) := by
    intro t ht
    change (X ω).W t.toNNReal=(R₁ d).2 t.toNNReal
    rw [hr]
    exact congrArg (X ω).W (min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2)).symm
  have hHull := QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn (hW.comp continuous_real_toNNReal)
    (hV.comp continuous_real_toNNReal) (T ω).coe_nonneg he
  have hOld := ambient_reference_active_read ω d hr hpath hW hL hR hT hle hzH
  unfold ambientRecordPointTarget
  rw [ambient_point_target_read d hV hz hzH]
  have hread : z∉fwdHull (Ito.rpath (R₁ d).2) ((R₁ d).1.toNNReal:ℝ) ↔
      z∉fwdHull (Ito.rpath (X ω).W) (T ω) := by
    rw [hcap]
    change z∉fwdHull ((R₁ d).2 ∘ Real.toNNReal) (T ω) ↔ z∉fwdHull ((X ω).W ∘ Real.toNNReal) (T ω)
    rw [←hHull]
  by_cases hs : z∉fwdHull (Ito.rpath (X ω).W) (T ω)
  · rw [if_pos hs,indicator_of_mem (show d∈{d' | z∉fwdHull (Ito.rpath (R₁ d').2) ((R₁ d').1.toNNReal:ℝ)} from hread.2 hs)]
    change ambientReferenceActiveMean q v R₂ d (ψ z)-ambientReferenceActiveMean q w R₁ d z-_= _
    rw [←hOld]
  · rw [if_neg hs,indicator_of_notMem (show d∉{d' | z∉fwdHull (Ito.rpath (R₁ d').2) ((R₁ d').1.toNNReal:ℝ)} from fun h => hs (hread.1 h))]

end IGBlueprint.Lib.N4_1
