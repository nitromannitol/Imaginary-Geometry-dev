import IGBlueprint.Lib.N4_1AmbientRecordPointTarget
import IGBlueprint.Lib.N4_1ActiveStageMean

/-! Read the physical point correction as the negative canonical launch
discrepancy, with exactly the actual terminal force order and winding. -/
set_option autoImplicit false
noncomputable section
open Set Complex MeasureTheory QuantumZipper InteractingSLE IGBlueprint Classical
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand

theorem ambient_canonical_discrepancy_read {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {q : ℝ} {A : Launch} {v : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ}
    {T : Ω → ℝ≥0} {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (ω : Ω) (y : Y)
    (hr : R₁ y=((T ω:ℝ≥0∞),fun t => (X ω).W (min t (T ω))))
    (hp : IsIntegratedSLEPath q A.word.xL A.word.xR A.word.ρL A.word.ρR (X ω).W
      (fun i t => (X ω).toDrive.left A.word i t)
      (fun i t => (X ω).toDrive.right A.word i t) (B · ω) (X ω).life)
    (hf : (X ω).toDrive.frozen A.word) (hT : 0<T ω) (hle : (T ω:ℝ≥0∞)≤(X ω).life)
    (ho : ((X ω).reword A.word (T ω)).ordered)
    (hl : ∀ i, (X ω).toDrive.left A.word i (T ω)≤(X ω).W (T ω))
    (hr' : ∀ i, (X ω).W (T ω)≤(X ω).toDrive.right A.word i (T ω))
    {J : Set ℂ} {ψ : ℂ → ℂ} {a₀ : ℂ → ℝ} {z : ℂ}
    (hz : localCoord A.embed z∈J) (hzH : localCoord A.embed z∈H) :
    ambientRecordPointTarget q A.word v R₁ R₂ J
      (J.piecewise ψ (fun _ => 0)) (J.piecewise a₀ (fun _ => 0)) (y,localCoord A.embed z)=
      -(if localCoord A.embed z∈fwdHull (fun r : ℝ => (X ω).W r.toNNReal) (T ω) then 0
        else closedLaunchMean q A (X ω) (T ω) z-ambientReferenceActiveMean q v R₂ y (ψ (localCoord A.embed z))+
          chi q*(a₀ (localCoord A.embed z)+A.arg z)) := by
  rw [ambient_record_point_target_read ω y hr hp hf.1 (fun i => hf.2.1 .left i)
    (fun i => hf.2.1 .right i) hT hle hz hzH]
  rw [piecewise_eq_of_mem J _ _ hz,piecewise_eq_of_mem J _ _ hz]
  by_cases h : localCoord A.embed z∈fwdHull (Ito.rpath (X ω).W) (T ω)
  · rw [if_neg (not_not_intro h)]
    change 0=-(if localCoord A.embed z∈fwdHull (Ito.rpath (X ω).W) (T ω) then _ else _)
    rw [if_pos h,neg_zero]
  · rw [if_pos h]
    have h' : localCoord A.embed z∉fwdHull (fun r : ℝ => (X ω).W r.toNNReal) (T ω) := h
    rw [if_neg h']
    rw [active_stage_mean_read ω (X ω) hf.1 rfl (fun _ => rfl) (fun _ => rfl) ho hl hr' ⟨hzH,h'⟩]
    unfold closedLaunchMean
    ring

end IGBlueprint.Lib.N4_1
