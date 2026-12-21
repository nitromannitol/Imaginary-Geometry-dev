import IGBlueprint.Lib.N4_1RecordControlRead

/-! The actual image driver and retained bank values are stopped
continuous adapted reads of the same original record. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped NNReal
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
    {w : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {nL nR mL mR : ℕ}

theorem record_image_control_reads (hw : Adapted F w) (hc : ∀ ω, Continuous (w · ω))
    (h0 : ∀ ω, w 0 ω=0) (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    {a l r : ℝ} (ha : 0<a) (hl : l<0) (hr : 0<r) (hra : r<a)
    {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (p : ∀ ω, ProtectedChartGeometry (fun t : ℝ => w t.toNNReal ω) (σ ω) a l r K φ)
    (q : ℝ) (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR)
    (hL : ∀ i, xL (eL i)∈Icc l 0) (hR : ∀ i, xR (eR i)∈Icc 0 r)
    (hLo : ∀ i, i∉range eL → xL i≤l) (hRo : ∀ i, i∉range eR → r≤xR i) :
    StoppedScalarRead F σ (fun t ω => recordImageValue a K (w · ω) (min t (σ ω))) ∧
    ∀ i, StoppedScalarRead F σ (fun t ω => recordImageMark a K xL xR eL eR (w · ω) (min t (σ ω)) i) := by
  let W := fun (t : ℝ) ω => w t.toNNReal ω
  let X := fun (t : ℝ) ω => retainedRecordForces xL xR eL eR (w · ω) t.toNNReal
  let R := fun (t : ℝ) ω => remoteRecordDrift xL ρL xR ρR eL eR (w · ω) t.toNNReal
  have hWa : Adapted F (fun t : ℝ≥0 => W t) := by simpa only [W,Real.toNNReal_coe] using hw
  have hWc (ω : Ω) : Continuous (W · ω) := (hc ω).comp continuous_real_toNNReal
  have hW0 (ω : Ω) : W 0 ω=0 := by simpa only [W,Real.toNNReal_zero] using h0 ω
  obtain ⟨hXm,hXc,hXI,hRm,hRc,_,_⟩ := record_force_data hw hc h0 hl hr p xL ρL xR ρR eL eR hL hR hLo hRo
  obtain ⟨_,_,hU,hV,_⟩ := protected_stopped_controls hWa hWc hW0 hσ ha hl hr hra hK hφ p
    (X:=X) hXm hXc hXI (R:=R) hRm hRc q (Sum.elim (ρL ∘ eL) (ρR ∘ eR))
  constructor
  · convert hU using 1
    funext t ω
    simp [recordImageValue,clampRead,W]
    rw [←NNReal.coe_min,Real.toNNReal_coe]
  · intro i
    convert hV i using 1
    funext t ω
    simp [recordImageMark,clampRead,X,W]
    rw [←NNReal.coe_min,Real.toNNReal_coe]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.record_image_control_reads
