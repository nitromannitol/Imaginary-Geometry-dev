import IGBlueprint.Lib.SemimartExit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ}

/-- The continuous-time maximal bound, obtained by optional sampling at
 the first threshold crossing, including the end of the time interval. -/
theorem radial_martingale_maximal {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (hc : ∀ ω,Continuous (M · ω)) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    MeasurableSet {ω | ∃ t ≤ T,ε ≤ |M t ω|} ∧
    ε * P.real {ω | ∃ t ≤ T,ε ≤ |M t ω|} ≤ ∫ ω,|M T ω| ∂P := by
  let Y (t : ℝ≥0) (ω : Ω) := M t ω / ε
  have hY (t : ℝ≥0) : Measurable[F t] (Y t) := (hM.stronglyAdapted t).measurable.div_const ε
  have hYc (ω : Ω) : Continuous (Y · ω) := (hc ω).div_const ε
  have hnorm (t : ℝ≥0) (ω : Ω) : 1 ≤ |Y t ω| ↔ ε ≤ |M t ω| := by
    change 1 ≤ |M t ω / ε| ↔ ε ≤ |M t ω|
    rw [abs_div,abs_of_pos hε,le_div_iff₀ hε,one_mul]
  let E : Set Ω := {ω | ∃ t ≤ T,ε ≤ |M t ω|}
  have hE : E={ω | MathFin.exitTime Y 1 ω ≤ (T:WithTop ℝ≥0)} := by
    ext ω
    change (∃ t ≤ T, ε ≤ |M t ω|) ↔ MathFin.exitTime Y 1 ω ≤ (T:WithTop ℝ≥0)
    rw [MathFin.exitTime_le_iff hYc]
    simp only [Nat.cast_one,Set.mem_Icc,zero_le,true_and]
    change (∃ t ≤ T,ε ≤ |M t ω|) ↔ ∃ t ≤ T,1 ≤ |Y t ω|
    simp_rw [hnorm]
  have hEm : MeasurableSet E := by
    rw [hE]
    exact F.le T _ ((MathFin.isStoppingTime_exitTime_of_measurable hY hYc 1) T)
  refine ⟨hEm,?_⟩
  let τ := Semimart.hitTime Y T
  have hτ := Semimart.isStoppingTime_hitTime hY hYc T
  have hτT (ω : Ω) := Semimart.hitTime_le Y T ω
  have hhit (ω : Ω) (hw : ω∈E) : ε ≤ |M (τ ω) ω| := by
    have h : MathFin.exitTime Y 1 ω ≤ (T:WithTop ℝ≥0) := by rw [hE] at hw;exact hw
    have he : MathFin.exitTime Y 1 ω = (τ ω:WithTop ℝ≥0) := by
      rw [Semimart.coe_hitTime,min_eq_left h]
    obtain ⟨s,hs,hsb⟩ := (MathFin.exitTime_le_iff hYc 1 (τ ω) ω).1 he.le
    have hst : s=τ ω := by
      by_contra hne
      have hlt : s<τ ω := lt_of_le_of_ne hs.2 hne
      have hh := Semimart.abs_lt_of_lt_hitTime hYc hlt
      exact (not_le_of_gt hh) (by simpa only [Nat.cast_one] using hsb)
    rw [hst] at hsb
    exact (hnorm _ _).1 (by simpa only [Nat.cast_one] using hsb)
  have hopt := InteractingSLE.Martingale.stoppedValue_ae_eq_condExp_of_rightContinuous hM
    (fun ω t => (hc ω).continuousWithinAt) hτ (isStoppingTime_const F T)
    (fun ω => WithTop.coe_le_coe.2 (hτT ω)) (T := T) (fun _ => le_rfl)
  rw [stoppedValue_const] at hopt
  have hopt' : (fun ω => M (τ ω) ω)=ᵐ[P] P[M T | hτ.measurableSpace] := by
    exact hopt
  have hi : Integrable (fun ω => |M (τ ω) ω|) P := (integrable_condExp.congr hopt'.symm).abs
  calc ε*P.real E = ∫ _ in E,ε ∂P := by rw [setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ ∫ ω in E,|M (τ ω) ω| ∂P := setIntegral_mono_on (integrable_const ε) hi.integrableOn hEm hhit
    _ ≤ ∫ ω,|M (τ ω) ω| ∂P := setIntegral_le_integral hi (ae_of_all _ fun ω => abs_nonneg _)
    _ = ∫ ω,|P[M T | hτ.measurableSpace] ω| ∂P := integral_congr_ae (hopt'.fun_comp abs)
    _ ≤ ∫ ω,|M T ω| ∂P := integral_abs_condExp_le _

end IGBlueprint.Lib.N21_1Pair
