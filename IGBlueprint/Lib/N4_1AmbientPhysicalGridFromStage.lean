import IGBlueprint.Lib.N4_1AmbientRecordPhysicalBankRead
import IGBlueprint.Lib.N4_1AmbientBankCertificateFromStage

set_option autoImplicit false
noncomputable section
open Classical Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N61_1 N2_2Integrand

set_option maxHeartbeats 1800000 in
theorem ambient_record_physical_bank_grid_from_stage {Y : Type} [MeasurableSpace Y] {q : ℝ}
    {w v : Word} {A B : Stage} {T S : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}
    (hfA : A.toDrive.frozen w) (hfB : B.toDrive.frozen v) {β β' : ℝ≥0 → ℝ}
    (hpA : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR A.W
      (fun i => A.toDrive.left w i) (fun i => A.toDrive.right w i) β A.life)
    (hpB : IsIntegratedSLEPath q v.xL v.xR v.ρL v.ρR B.W
      (fun i => B.toDrive.left v i) (fun i => B.toDrive.right v i) β' B.life)
    (hT : 0<T) (hTl : (T:ℝ≥0∞)≤A.life) (hS : 0<S) (hSl : (S:ℝ≥0∞)≤B.life)
    (p : ProtectedChartGeometry (Ito.rpath A.W) T a l r K φ)
    (hl : l<0) (hr : 0<r) (hφ : IsMapOut K φ)
    (hclock : (S:ℝ)=p.s (p.C T)) (δ₀ : ℝ)
    (hBW : ∀ u≤S,B.W u=p.U u-δ₀)
    (a₀ : ℂ → ℝ)
    {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y)
    (hread₁ : R₁ d=((T:ℝ≥0∞),fun t => A.W (min t T)))
    {c : ℝ≥0} (hc : c≠0)
    (hread₂ : R₂ d=(((S/c:ℝ≥0):ℝ≥0∞),fun t => (sdil c B).W (min t (S/c))))
    {v₀ : Word} (hv₀ : v₀.ordered) (hv : (wdil (√(c:ℝ))⁻¹ v).ordered)
    (hCum : ∀ s r,v₀.cum s r=(wdil (√(c:ℝ))⁻¹ v).cum s r)
    (hbank : ∀ y : ℝ, y+A.W T∈Icc (gmap (Ito.rpath A.W) T l).re (gmap (Ito.rpath A.W) T r).re →
      Tendsto (centeredMeanDiscrepancy q A B w v T S (fun z => φ (Sec7.targetChange a z)-(δ₀:ℂ)) a₀)
        (𝓝[H] (y:ℂ)) (𝓝 0))
    (D : ℕ → ℂ) {U : Set ℂ} {f : ℂ → ℂ}
    (hJ : MapsTo f U (H∩(Sec7.targetChange a)⁻¹' Kᶜ)) :
    let J := H∩(Sec7.targetChange a)⁻¹' Kᶜ
    let ψ := fun z => (φ (Sec7.targetChange a z)-(δ₀:ℂ))/(√(c:ℝ):ℂ)
    ambientPhysicalBankGrid D U
      (ambientRecordPassive R₁ d l-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordPassive R₁ d r-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordLiveForward R₁ d ∘ f)
      (fun z => ambientRecordPointTarget q w v₀ R₁ R₂ J (J.piecewise ψ (fun _ => 0)) (J.piecewise a₀ (fun _ => 0)) (d,f z)) := by
  intro J ψ
  have hWc := hfA.1.comp continuous_real_toNNReal
  have hW0 : Ito.rpath A.W 0=0 := by simpa [Ito.rpath] using hpA.1
  have hl' := ambient_record_passive_centered_eq hfA.1 d hread₁ p.leftFlow
  have hr' := ambient_record_passive_centered_eq hfA.1 d hread₁ p.rightFlow
  have hinterval := (canonical_force_bounds hWc hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 T ⟨T.coe_nonneg,le_rfl⟩
  change (Ito.rpath A.W T)∈Ioo (gmap (Ito.rpath A.W) T l).re (gmap (Ito.rpath A.W) T r).re at hinterval
  rw [hl',hr']
  apply ambient_physical_bank_grid_of_limits D (by linarith [hinterval.1,hinterval.2])
    (g:=centeredMeanDiscrepancy q A B w v T S (fun z => φ (Sec7.targetChange a z)-(δ₀:ℂ)) a₀)
  · intro z hz hG
    exact ambient_record_physical_bank_read hfA hfB hpA hpB hT hTl hS hSl p hφ hclock δ₀ hBW a₀ d hread₁ hc hread₂ hv₀ hv hCum (f z) (hJ hz) hG
  · intro y hy
    exact hbank y ⟨by linarith [hy.1],by linarith [hy.2]⟩

end IGBlueprint.Lib.N4_1
