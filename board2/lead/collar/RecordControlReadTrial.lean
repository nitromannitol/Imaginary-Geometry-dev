import IGBlueprint.Lib.N4_1RecordForceData
import IGBlueprint.Lib.N4_1RecordControlVector

/-! The canonical bounded comparison envelope is a continuous adapted
stopped read, with deterministic initial value. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
    {w : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {nL nR mL mR : ℕ}

set_option maxHeartbeats 700000 in
theorem record_control_reads (hw : Adapted F w) (hc : ∀ ω, Continuous (w · ω))
    (h0 : ∀ ω, w 0 ω=0) (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    {a l r : ℝ} (ha : 0<a) (hl : l<0) (hr : 0<r) (hra : r<a)
    {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (p : ∀ ω, ProtectedChartGeometry (fun t : ℝ => w t.toNNReal ω) (σ ω) a l r K φ)
    (q : ℝ) (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR)
    (hL : ∀ i, xL (eL i)∈Icc l 0) (hR : ∀ i, xR (eR i)∈Icc 0 r)
    (hLo : ∀ i, i∉range eL → xL i≤l) (hRo : ∀ i, i∉range eR → r≤xR i) :
    let Y := fun (i : Fin 7) t ω => recordControlVector q a K xL ρL xR ρR eL eR (w · ω) (min t (σ ω)) i
    (∀ i, StoppedScalarRead F σ (Y i)) ∧
      StoppedScalarRead F σ (fun t ω => recordControlEnvelope q a K xL ρL xR ρR eL eR (w · ω) (σ ω) t) := by
  intro Y
  let W := fun (t : ℝ) ω => w t.toNNReal ω
  let X := fun (t : ℝ) ω => retainedRecordForces xL xR eL eR (w · ω) t.toNNReal
  let R := fun (t : ℝ) ω => remoteRecordDrift xL ρL xR ρR eL eR (w · ω) t.toNNReal
  let b := Sum.elim (ρL ∘ eL) (ρR ∘ eR)
  have hWa : Adapted F (fun t : ℝ≥0 => W t) := by simpa only [W,Real.toNNReal_coe] using hw
  have hWc (ω : Ω) : Continuous (W · ω) := (hc ω).comp continuous_real_toNNReal
  have hW0 (ω : Ω) : W 0 ω=0 := by simpa only [W,Real.toNNReal_zero] using h0 ω
  obtain ⟨hXm,hXc,hXI,hRm,hRc,_,_⟩ := record_force_data hw hc h0 hl hr p xL ρL xR ρR eL eR hL hR hLo hRo
  obtain ⟨hD,hE,hU,hV,hC⟩ := protected_stopped_controls hWa hWc hW0 hσ ha hl hr hra hK hφ p
    (X:=X) hXm hXc hXI (R:=R) hRm hRc q b
  let D := fun t ω => recordSlope a K (w · ω) (min t (σ ω))
  let E := fun t ω => (deriv (deriv (canonicalChart a K (w · ω) (min t (σ ω))))
    (w (min t (σ ω)) ω)).re
  let U := fun t ω => recordImageValue a K (w · ω) (min t (σ ω))
  let V := fun i t ω => recordImageMark a K xL xR eL eR (w · ω) (min t (σ ω)) i
  have hDr : StoppedScalarRead F σ D := by
    convert hD using 1
    funext t ω
    simp [D,recordSlope,clampRead,W]
    rw [←NNReal.coe_min,Real.toNNReal_coe]
  have hEr : StoppedScalarRead F σ E := by
    convert hE using 1
    funext t ω
    simp [E,clampRead,W]
    rw [←NNReal.coe_min,Real.toNNReal_coe]
  have hUr : StoppedScalarRead F σ U := by
    convert hU using 1
    funext t ω
    simp [U,recordImageValue,clampRead,W]
    rw [←NNReal.coe_min,Real.toNNReal_coe]
  have hVr (i : Fin mL ⊕ Fin mR) : StoppedScalarRead F σ (V i) := by
    convert hV i using 1
    funext t ω
    simp [V,recordImageMark,clampRead,X,W]
    rw [←NNReal.coe_min,Real.toNNReal_coe]
  have hCr : StoppedScalarRead F σ (fun t ω =>
      recordChartDrift q a K xL ρL xR ρR eL eR (w · ω) (min t (σ ω))) := by
    convert hC using 1
    funext t ω
    simp [recordChartDrift,clampRead,W,X,R,b]
    rw [←NNReal.coe_min,Real.toNNReal_coe]
  have hHr : StoppedScalarRead F σ (fun t ω =>
      recordCurvature q a K (w · ω) (min t (σ ω))) := by
    change StoppedScalarRead F σ (fun t ω => Real.sqrt q*E t ω/2)
    exact ⟨fun t => (measurable_const.mul ((hEr.adapted t).measurable) |>.div_const _).stronglyMeasurable,
      fun ω => (continuous_const.mul (hEr.continuous ω)).div_const _,
      fun t ω => by rw [hEr.frozen t ω]⟩
  have hGr : StoppedScalarRead F σ (fun t ω =>
      recordImageInnovation q a K xL ρL xR ρR eL eR (w · ω) (min t (σ ω))) := by
    convert stopped_imageInnovation hUr hVr q b using 1
    funext t ω
    simp [imageInnovation,recordImageInnovation,U,V,b]
  have hI := adapted_stoppedSquareClock hσ hDr.adapted hDr.continuous hDr.frozen
  have hIr : StoppedScalarRead F σ (fun t ω => recordImageClock a K (w · ω) (min t (σ ω))) := by
    have he : stoppedSquareClock D σ=(fun t ω => recordImageClock a K (w · ω) (min t (σ ω))) := by
      funext t ω
      unfold stoppedSquareClock recordImageClock
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (min t (σ ω)).coe_nonneg] at hu
      have hle : u.toNNReal≤σ ω :=
        (Real.toNNReal_le_iff_le_coe.2 hu.2).trans (min_le_right _ _)
      change recordSlope a K (w · ω) (min u.toNNReal (σ ω)) ^ 2=_
      rw [min_eq_left hle]
    rw [←he]
    exact ⟨hI.1,hI.2.1,hI.2.2⟩
  have hpos (t : ℝ≥0) (ω : Ω) : 0<D t ω := by
    let u := min t (σ ω)
    have h := ((p ω).clock_read (hWc ω) (hW0 ω) hl hr hra hK hφ).2.2.2.1
      (u:ℝ) ⟨u.coe_nonneg,NNReal.coe_le_coe.2 (min_le_right _ _)⟩
    simpa only [D,recordSlope,W,Real.toNNReal_coe,u] using h.2.1
  have hInv := hDr.inv_of_ne (fun t ω => (hpos t ω).ne')
  let Z := fun t ω => recordInnovation q xL ρL xR ρR (w · ω) t
  have hZa : Adapted F Z := by
    intro t
    change Measurable[F t] (fun ω => (w t ω -
      (∑ i,(-ρL i/2)*(recordLeft (xL i) (w · ω) t-xL i)) -
      (∑ i,(-ρR i/2)*(recordRight (xR i) (w · ω) t-xR i)))/Real.sqrt q)
    exact (((hw t).sub (Finset.measurable_sum _ fun i _ => measurable_const.mul
      ((adapted_recordLeft hw hc (xL i) t).sub_const _))).sub
      (Finset.measurable_sum _ fun i _ => measurable_const.mul
      ((adapted_recordRight hw hc (xR i) t).sub_const _))).div_const _
  have hZc (ω : Ω) : Continuous (Z · ω) := by
    change Continuous (fun t => (w t ω -
      (∑ i,(-ρL i/2)*(recordLeft (xL i) (w · ω) t-xL i)) -
      (∑ i,(-ρR i/2)*(recordRight (xR i) (w · ω) t-xR i)))/Real.sqrt q)
    exact (((hc ω).sub (continuous_finsetSum _ fun i _ => continuous_const.mul
      ((recordLeft_continuous (hc ω) (xL i)).sub continuous_const))).sub
      (continuous_finsetSum _ fun i _ => continuous_const.mul
      ((recordRight_continuous (hc ω) (xR i)).sub continuous_const))).div_const _
  have hZ : StoppedScalarRead F σ (fun t ω => Z (min t (σ ω)) ω) := by
    have h := stopped_scalar_of_prefix hσ
      (Y:=fun t : ℝ => Z t.toNNReal)
      (fun t => by
        have hS : MeasurableSet[F t] {ω | t≤σ ω} := by
          simpa only [WithTop.coe_le_coe] using hσ.measurableSet_ge t
        simpa only [Real.toNNReal_coe] using (hZa t).indicator hS)
      (fun ω => ((hZc ω).comp continuous_real_toNNReal).continuousOn)
    convert h using 1
    funext t ω
    simp [clampRead]
    rw [←NNReal.coe_min,Real.toNNReal_coe]
  have hY : ∀ i, StoppedScalarRead F σ (Y i) := by
    intro i
    fin_cases i
    · exact hZ
    · exact hDr
    · exact hHr
    · exact hGr
    · exact hIr
    · exact hCr
    · exact hInv
  exact ⟨hY,controlEnvelope_read hY⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.record_control_reads
