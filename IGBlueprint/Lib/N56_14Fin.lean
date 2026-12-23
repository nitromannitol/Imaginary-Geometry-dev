import IGBlueprint.Lib.N56_14FinDefs
import InteractingSLE.Spec.Sec4.Heights

/-!
# Node 56.14: counterflow disk superscript and angle formulas

No input is used. The hypotheses `crit K < ρ` and `1 ≤ j` and the height range of the dimension clause are not needed.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped Real

namespace IGBlueprint.Lib.N56_14Fin

theorem sqrt_dual {K : ℝ} : Real.sqrt (dual K) = 4/Real.sqrt K := by
  rw [dual, Real.sqrt_div (by norm_num), show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- `lam` of the dual parameter. -/
theorem lam_dual {K : ℝ} (hK : 0 < K) : lam (dual K) = lam K*K/4 := by
  have hs := Real.sqrt_pos.2 hK
  have h2 := Real.sq_sqrt hK.le
  simp only [lam, InteractingSLE.sleLambda, sqrt_dual]
  field_simp
  rw [h2]

/-- Half a period of the dual parameter, in units of `lam K`. -/
theorem period_dual {K : ℝ} (hK : 0 < K) : period (dual K)/2 = lam K*(K/2-2) := by
  have hs := Real.sqrt_pos.2 hK
  have h2 := Real.sq_sqrt hK.le
  simp only [period, chi, QuantumZipper.chiC, lam, InteractingSLE.sleLambda, sqrt_dual]
  field_simp
  rw [h2]
  ring

theorem driftStep : DriftStep := by
  intro K r β hK
  have hs := Real.sqrt_pos.2 hK
  have h2 := Real.sq_sqrt hK.le
  have h : -(inwardSeed K r (-β)).μ = -β/Real.sqrt K := by
    simp only [inwardSeed, Seed.μ, neg_neg, neg_div]
  refine ⟨h, ?_⟩
  rw [h]
  field_simp
  rw [h2]
  ring

theorem heightStep : HeightStep := by
  intro K ρ j hK
  rw [period_dual hK, forcedHeight]
  ring

theorem dimStep : DimStep := by
  intro K X hK
  have hl : lam K ≠ 0 := InteractingSLE.Sec4.sleLambda_ne_zero hK
  have hq : lam K*X/lam (dual K) = 4*X/K := by
    rw [lam_dual hK]
    field_simp
  rw [oneSidedDimension, hq, dual]
  field_simp
  ring

theorem otherStep : OtherStep := by
  intro K ρ h4 h8
  have hl : 0 < lam K := InteractingSLE.Sec4.sleLambda_pos (by linarith)
  have e : otherHeight K ρ 1 = lam K*(4-K/2) := by
    rw [otherHeight]
    push_cast
    ring
  rw [e]
  constructor <;> nlinarith

theorem eightStep : EightStep := by
  rw [EightStep, otherHeight]
  push_cast
  ring

/-- Node 56.14 in the text of the shared main. -/
theorem shared : Shared56_14 :=
  n56_14_of_steps driftStep heightStep dimStep otherStep eightStep

/-- 56.14. Counterflow disk superscript and angle formulas. -/
theorem n56_14 (K ρ β : ℝ) (j : ℕ) (hK : 4 < K) (hr : crit K < ρ) (hj : 1 ≤ j) :
    let μ := -(inwardSeed K ((ρ+2)*lam K) (-β)).μ
    let k := dual K
    let Δ := forcedHeight K ρ j
    μ = -β/Real.sqrt K ∧ K*μ = -Real.sqrt K*β ∧
    (K = 8 → β = 1 → K*μ = -Real.sqrt 8 ∧ K*β = 8) ∧
    Δ = j*((ρ+2)*lam K) - period k/2 ∧
    (Δ ∈ Ioo 0 (2*lam K) → oneSidedDimension k Δ = circleDimension K ρ j) ∧
    (K < 8 → otherHeight K ρ 1 ∈ Ioo 0 (2*lam K) ∧
      oneSidedDimension k (otherHeight K ρ 1) = 2-8/K) ∧
    otherHeight 8 2 2 = 4*lam 8 :=
  shared K ρ β j hK hr hj

end IGBlueprint.Lib.N56_14Fin
