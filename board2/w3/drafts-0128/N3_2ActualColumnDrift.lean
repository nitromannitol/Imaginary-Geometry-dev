import IGBlueprint.Lib.N3_2ActualColumnLog
import InteractingSLE.Spec.ZhanGT4.A1G3CalcDrift

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- Brownian drift on the actual finite-target right-force marginal
after the protected stop is imposed on the driver. -/
theorem actual_column_driver_drift {k ρ p : ℝ}
    {w b : ℝ≥0→ℝ} {vR : Fin 2→ℝ≥0→ℝ} {ζ : ℝ≥0∞}
    (hP : IsIntegratedSLEPath k (Fin.elim0 : Fin 0→ℝ) ![0,p]
      Fin.elim0 ![ρ,k-6-ρ] w Fin.elim0 vR b ζ)
    {S : ℝ≥0} (hS : (S:ℝ≥0∞)<ζ)
    (hseed : ∀ t : ℝ≥0,0<t→t≤S→vR 0 t≠w t)
    (hremote : ∀ t : ℝ≥0,t≤S→vR 1 t≠w t) :
    let W := A1Ref.stopDrv (Strip.extPath w) S
    let V := Strip.extPath (vR 0)
    let Q := originalTargetRead W p
    let D := fun t : ℝ=>W t-Real.sqrt k*b t.toNNReal
    let β := fun t=>ρ/(W t-V t)+(k-6-ρ)/(W t-Q t)
    ∀ t∈Ioc (0:ℝ) S,HasDerivWithinAt D (β t) (Ioc 0 S) t := by
  intro W V Q D β t ht
  have hEq := A1Ref.stopDrv_eqOn (Strip.extPath w) (S:ℝ)
  have hD (s : ℝ) (hs : s∈Icc (0:ℝ) S) :
      D s=w s.toNNReal-Real.sqrt k*b s.toNNReal := by
    dsimp [D,W]
    rw [hEq hs]
    rfl
  have hder := A1G3Calc.hasDerivWithinAt_pathDrift hP hS
    (fun i=>i.elim0) (fun i x hx hxS=>by fin_cases i;exact hseed x hx hxS;exact hremote x hxS) hD ht
  obtain ⟨-, -, -, hw, -, hv, -, -, -, -, -, -, -, -, hveq, -⟩ := hP
  obtain ⟨hQ,-⟩ := original_force_read_before_stop hw (hv 1)
    (fun s hs=>by simpa using hveq s hs 1) hS hremote
  refine hder.congr_deriv ?_
  simp only [Fin.sum_univ_zero,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,zero_add]
  rw [show W t=w t.toNNReal from hEq (Ioc_subset_Icc_self ht),
    show Q t=vR 1 t.toNNReal from hQ t (Ioc_subset_Icc_self ht)]
  rfl

/-- The stopped driver is exactly the Brownian plus drift driver on
the real time extension, even beyond the protected lifetime. -/
theorem actual_column_driftDriver {Ω : Type*} (k : ℝ) (w B : ℝ≥0→Ω→ℝ) (S : Ω→ℝ≥0) :
    let W := fun ω=>A1Ref.stopDrv (Strip.extPath (w · ω)) (S ω)
    let D := fun t ω=>W ω t-Real.sqrt k*B t ω
    ∀ ω,driftDriver (Real.sqrt k) B D ω=W ω := by
  intro W D ω
  funext t
  have hW : W ω (t.toNNReal:ℝ)=W ω t := by
    rcases le_or_gt 0 t with ht|ht
    · rw [Real.coe_toNNReal t ht]
    · simp [W,A1Ref.stopDrv,Strip.extPath,Real.toNNReal_of_nonpos ht.le,
        max_eq_left ht.le,min_eq_left (S ω).coe_nonneg]
  unfold driftDriver
  dsimp [D]
  rw [hW]
  ring

end IGBlueprint.Lib.N3_2
