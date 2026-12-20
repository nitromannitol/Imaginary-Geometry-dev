import IGBlueprint.Lib.N15_4StoppedField
import IGBlueprint.Lib.N4_6RestartGen
import IGBlueprint.Lib.N4_6Active
import IGBlueprint.Lib.N5_2PocketField
import IGBlueprint.Lib.N37_3Kern0

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint InteractingSLE N2_3KK N4_6RestartGen N5_2 N15_1M
open InteractingSLE.LocalExt InteractingSLE.Sec7

/-- The actual fixed stopped stage transports the original field under its
conditional kernel to a GFF with the current restarted word's boundary datum. -/
theorem ae_stopped_active {Ω : Type} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : 0<k) {w : Word}
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {H₀ : Ω → HField}
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P F W VL VR B ζ H₀)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {T : Ω → ℝ≥0}
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0)) :
    ∀ᵐ ω₀ ∂P, (T ω₀ : ℝ≥0∞)<ζ ω₀ →
      let a := stageOfC w W VL VR ζ ω₀
      let d := wordSteps k (a.reword w (T ω₀))
      IsGFFWithBoundaryData (condExpKernel P hT.measurableSpace ω₀)
        (fun ω=>a.active k (H₀ ω) (T ω₀)) d.value d.changes := by
  obtain ⟨K,hKm,hK,hG⟩ := stopped_chart_field hk hC hX hT
  filter_upwards [hK,hG,ae_good_stageOfC hk hC,hC.1.2.2.2.2] with ω₀ hKω hGω hg hp ht
  let a := stageOfC w W VL VR ζ ω₀
  let v := a.reword w (T ω₀)
  have hf : (fun ω=>restartField k (H₀ ω,K ω₀))=(fun ω=>a.active k (H₀ ω) (T ω₀)) := by
    funext ω
    rw [hKω ht]
    exact N4_6Active.restartField_eq_active (H₀ ω) hp hg ht
  obtain ⟨hW,hL,hR⟩ := hg.2.2 (T ω₀) ht
  have eL : (fun i=>a.toDrive.left w i (T ω₀)-a.W (T ω₀))=
      fun i=>VL i (T ω₀) ω₀-W (T ω₀) ω₀ := funext fun i=>congrArg₂ (·-·) (hL i) hW
  have eR : (fun j=>a.toDrive.right w j (T ω₀)-a.W (T ω₀))=
      fun j=>VR j (T ω₀) ω₀-W (T ω₀) ω₀ := funext fun j=>congrArg₂ (·-·) (hR j) hW
  have hv : v.heights k=forceBoundaryData k w.ρL w.ρR
      (fun i=>a.toDrive.left w i (T ω₀)-a.W (T ω₀))
      (fun j=>a.toDrive.right w j (T ω₀)-a.W (T ω₀)) := by
    funext x
    exact InteractingSLE.Restart.RetAux79.forceBoundaryData_eq_of_cast length_left_rw length_right_rw
      (fun i=>ρL_rw i) (fun j=>ρR_rw j) (fun i=>xL_rw i) (fun j=>xR_rw j) x
  have hM : v.marks=forceJumpSet (fun i=>a.toDrive.left w i (T ω₀)-a.W (T ω₀))
      (fun j=>a.toDrive.right w j (T ω₀)-a.W (T ω₀)) := by
    ext x
    change x∈insert 0 (range v.xL ∪ range v.xR) ↔ x∈insert 0 (range _ ∪ range _)
    simp only [mem_insert_iff,mem_union,mem_range]
    constructor
    · rintro (h|⟨i,h⟩|⟨j,h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨Fin.cast length_left_rw i,(xL_rw i).symm.trans h⟩)
      · exact Or.inr (Or.inr ⟨Fin.cast length_right_rw j,(xR_rw j).symm.trans h⟩)
    · rintro (h|⟨i,h⟩|⟨j,h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨Fin.cast length_left_rw.symm i,by simpa only [v,xL_rw,Fin.cast_cast,Fin.cast_eq_self] using h⟩)
      · exact Or.inr (Or.inr ⟨Fin.cast length_right_rw.symm j,by simpa only [v,xR_rw,Fin.cast_cast,Fin.cast_eq_self] using h⟩)
  change IsGFFWithBoundaryData _ _ (v.heights k) ((wordSteps k v).changes:Set ℝ)
  rw [←hf,wordSteps_marks,hv,hM,eL,eR]
  exact hGω ht

end IGBlueprint.Lib.N15_4
