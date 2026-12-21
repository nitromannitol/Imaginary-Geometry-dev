import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N4_1ClosedHull
import IGBlueprint.Lib.N4_1ClosedApprox
import InteractingSLE.Spec.Sec7.ContinuityProbCollision
import QuantumZipper.Proofs.RS.HullBasics

/-! Any finite positive closed prefix of a generated reference stage
has strictly increasing filled hulls and uniform simple approximation. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

theorem reference_closed_trace {a : Stage} (ha : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0=0) {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life) :
    let η := fun r : ℝ => a.η r.toNNReal
    ContinuousOn η (Icc 0 (T:ℝ)) ∧ η 0=0 ∧ Sec6.HasSimpleApproxOn η T ∧
      StrictMonoOn (fun t => fillH (η '' Icc 0 t)) (Icc 0 (T:ℝ)) := by
  intro η
  let W := fun r : ℝ => a.W r.toNNReal
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have h0 : W 0=0 := by simpa [W] using hW0
  have hη0 : η 0=0 := by simpa [η] using ha.1.1
  have hηc : Continuous η := (N4_3Start.eta_continuous ha).comp continuous_real_toNNReal
  have hI (r : ℝ) (hr : 0≤r) : η '' Icc 0 r=a.η '' Icc 0 r.toNNReal := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.toNNReal,⟨bot_le,Real.toNNReal_le_toNNReal hu.2⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      refine ⟨(u:ℝ),⟨u.coe_nonneg,?_⟩,by simp [η]⟩
      rw [← Real.coe_toNNReal _ hr]
      exact NNReal.coe_le_coe.2 hu.2
  have hfill (r : ℝ) (hr : r∈Icc 0 (T:ℝ)) : fwdHull W r=fillH (η '' Icc 0 r) := by
    rcases lt_or_eq_of_le hr.1 with hp|hp
    · have hrT : (r.toNNReal:ℝ≥0∞)≤a.life :=
        (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl
      have h := closed_generating_hull (Real.toNNReal_pos.2 hp) hW hW0 (ha.1.mono_horizon hrT)
      rw [Real.coe_toNNReal _ hr.1,← hI r hr.1] at h
      exact h
    · rw [← hp,RS.fwdHull_zero_eq_empty hWc,YuanCharacterisation.fillH_image_Icc_zero hη0]
  have hηLT : IsLoewnerTraceLT W T η := by
    exact ⟨hη0,hηc.continuousOn,fun r hr hrT => hfill r ⟨hr,hrT.le⟩⟩
  refine ⟨hηc.continuousOn,hη0,finite_closed_simple_approx (NNReal.coe_pos.2 hT) hηLT hWc h0 hηc.continuousOn,?_⟩
  intro u hu v hv huv
  change fillH (η '' Icc 0 u) ⊂ fillH (η '' Icc 0 v)
  rw [← hfill u hu,← hfill v hv]
  exact RS.fwdHull_ssubset hWc h0 hu.1 huv

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.reference_closed_trace
