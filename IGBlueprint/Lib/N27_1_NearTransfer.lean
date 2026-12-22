import IGBlueprint.Lib.N27_1CollarRef
import IGBlueprint.Lib.N27_1RefScale
import IGBlueprint.Lib.N27_1_JointNear
import IGBlueprint.Lib.N27_1_CapFits
import IGBlueprint.Lib.N27_1_ReadCollar

/-! 27.1: a null identity of near-field functions transfers to the affine pulls of the collar field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefLaw RefScale RefNear
open InteractingSLE.Chart (pullField pushTest)
open CollarRoute CollarLaw CollarScaled RefSucc

theorem NearTransfer {Rc : Type} [mR : MeasurableSpace Rc] {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {E : Set Ω} {rc : Ω → Rc} {col : Ω → Fld hWin}
    {R : Set ℂ} {mb : ℝ}
    (hn : ∀ B : Set (Rc × Fld hWin), MeasurableSet[mR.prod (nearFld R)] B →
      (∀ r, gffLaw hWin (fun _ => mb) {T | (r,T) ∈ B} = 0) →
      P (E ∩ {x | (rc x, col x) ∈ B}) = 0)
    {D : Set ℂ} {x y : Rc → ℝ} (hp : ∀ r, 0 < y r)
    {A : Set Rc} (ha : MeasurableSet A)
    (hg : Measurable[mR.prod (nearFld R), nearFld D] (guardedPull x y hp A))
    {u v : Fld hWin → ℝ≥0∞} (hu : Measurable[nearFld D] u)
    (hv : Measurable[nearFld D] v) (he : u =ᵐ[gffLaw hWin (fun _ => mb)] v) :
    ∀ᵐ ω ∂P, ω ∈ E → rc ω ∈ A →
      u (pullField (isConformal_affChart (x (rc ω)) (hp (rc ω))) (col ω)) =
      v (pullField (isConformal_affChart (x (rc ω)) (hp (rc ω))) (col ω)) := by

  set G := guardedPull x y hp A with hG
  let B : Set (Rc × Fld hWin) := Prod.fst ⁻¹' A ∩ {q | u (G q) = v (G q)}ᶜ
  have hB : MeasurableSet[mR.prod (nearFld R)] B :=
    (ha.preimage (@measurable_fst Rc (Fld hWin) mR (nearFld R))).inter
      (measurableSet_eq_fun (hu.comp hg) (hv.comp hg)).compl
  have h0 : P (E ∩ {x | (rc x, col x) ∈ B}) = 0 := by
    refine hn B hB (fun r => ?_)
    by_cases hr : r ∈ A
    · have hc := isConformal_affChart (x r) (hp r)
      have hmap := map_pullField_gffLaw_const (c := affChart (x r) (y r)) hc
        (image_affChart (hp r)) mb
      have hae : ∀ᵐ T ∂gffLaw hWin (fun _ => mb), u (pullField hc T) = v (pullField hc T) := by
        refine ae_of_ae_map (p := fun T => u T = v T)
          (measurable_pullField hc).aemeasurable ?_
        rw [hmap]
        exact he
      refine measure_mono_null (fun T hT => ?_) (ae_iff.1 hae)
      have h2 : ¬ u (G (r, T)) = v (G (r, T)) := hT.2
      have h3 : G (r, T) = pullField hc T := if_pos hr
      rw [h3] at h2
      exact h2
    · have : {T : Fld hWin | (r, T) ∈ B} = ∅ :=
        eq_empty_of_forall_notMem fun T hT => hr hT.1
      rw [this, measure_empty]
  have h1 : ∀ᵐ ω ∂P, ¬ (ω ∈ E ∧ (rc ω, col ω) ∈ B) := by
    rw [ae_iff]
    simp only [not_not]
    exact h0
  filter_upwards [h1] with ω h hE hA
  by_contra hne
  refine h ⟨hE, hA, fun hq => hne ?_⟩
  have h3 : G (rc ω, col ω) = pullField (isConformal_affChart (x (rc ω)) (hp (rc ω))) (col ω) :=
    if_pos hA
  have h4 : u (G (rc ω, col ω)) = v (G (rc ω, col ω)) := hq
  rwa [h3] at h4

end IGBlueprint.Lib.N27_1
