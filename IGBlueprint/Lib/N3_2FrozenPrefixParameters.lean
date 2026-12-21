import IGBlueprint.Lib.N3_2FiniteTargetRemoteReads
import IGBlueprint.Lib.N3_2ActualColumnInitialGap
import IGBlueprint.Lib.N3_2IntermediateParameterLaw

set_option autoImplicit false
noncomputable section
open Complex Set Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper InteractingSLE.ZhanGT4

/-- The physical initial target-normalization coefficients and the
second gap are Borel reads of the original frozen force data at
the deterministic frozen height. No random choice of a conformal
extension is required in these coefficients. -/
theorem frozen_prefix_initial_parameters {k ρ p : ℝ} (hp : 0<p)
    {w b : ℝ≥0→ℝ} {vL : Fin 2→ℝ≥0→ℝ} {vR : Fin 0→ℝ≥0→ℝ} {ζ : ℝ≥0∞}
    (h : IsIntegratedSLEPath k ![0,-p] Fin.elim0 ![ρ,k-6-ρ] Fin.elim0 w vL vR b ζ)
    (hg : GoodFiniteTargetLeft w vL vR b ζ) {T y : ℝ≥0}
    (hT : (T:ℝ≥0∞)<ζ) (hy : 0<y) (hyT : y≤T) :
    let W := fun t=>A1Ref.stopDrv (Strip.extPath w) T t+p
    let φ := frzChart W y
    (φ 0).re=vL 1 y+p ∧ W y=w y+p ∧
      0<w y-vL 1 y ∧ 0<w y-vL 0 y ∧
      (vL 0 y+p-(φ 0).re)/(W y-(vL 0 y+p))=
        (vL 0 y-vL 1 y)/(w y-vL 0 y) := by
  intro W φ
  have hread := (finite_target_left_remote_read hp h hg hT).1 (y:ℝ)
    ⟨y.coe_nonneg,NNReal.coe_le_coe.2 hyT⟩
  have hφ : (φ 0).re=vL 1 y+p := by
    unfold φ frzChart originalTargetRead at *
    simpa using hread.symm
  have hW : W y=w y+p := by
    dsimp [W]
    rw [A1Common.stopDrv_extPath_coe,min_eq_left hyT]
  have hsep := hg.2.1 y hy ((ENNReal.coe_le_coe.2 hyT).trans_lt hT)
  refine ⟨hφ,hW,sub_pos.2 (hsep 1),sub_pos.2 (hsep 0),?_⟩
  rw [hφ,hW]
  congr 2 <;> ring

/-- Borel coefficient reads at a fixed frozen time from stopped
measurable driver and material force coordinates. -/
theorem measurable_frozen_parameter_reads {Y : Type} [MeasurableSpace Y]
    {w v₀ v₁ : Y→ℝ} (hw : Measurable w) (h₀ : Measurable v₀) (h₁ : Measurable v₁) :
    Measurable (fun y=>w y-v₁ y) ∧ Measurable (fun y=>(v₀ y-v₁ y)/(w y-v₀ y)) :=
  ⟨hw.sub h₁,(h₀.sub h₁).div (hw.sub h₀)⟩

end IGBlueprint.Lib.N3_2
