import IGBlueprint.Lib.N1_1CutIto
import IGBlueprint.Lib.N1_1Phys
import IGBlueprint.Lib.N1_1Stopped

/-! The smooth-test identities in physical time on every interior logarithmic interval. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff
open IGBlueprint

theorem continuous_generator (n : ℕ) (b σ : ℝ) :
    Continuous (fun z => drift b σ ((n + 1 : ℝ) * z) / z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : z = 0
  · subst z
    have hz : ∀ᶠ u : ℝ in 𝓝 0, (n + 1 : ℝ) * u < 1 :=
      (continuousAt_const.mul continuousAt_id).eventually (gt_mem_nhds (by simp))
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hz] with u hu
    simp [(below hu b σ).2.1]
  exact ((continuous_coefficients b σ).1.comp
    (continuous_const.mul continuous_id')).continuousAt.div continuousAt_id h

variable {E E' : Set Curve} {x : ℝ} {c : Curve}

theorem gap_phys_eq (hx : 0 < x) (hc : c ∈ E') (hC : ClockOK E x c) {u : ℝ} (hu : 0 ≤ u) :
    gapR E x c (physT (sGap (procY E E' x) x c) u) = sGap (procY E E' x) x c u := by
  rw [sGap_procY_mem hc,physT_logGap hx hC hu]
  exact (mul_exp_logGap hx hC u).symm

theorem transport_integral (hx : 0 < x) (hc : c ∈ E') (hC : ClockOK E x c)
    (s : ℝ≥0) {f : ℝ → ℝ} (hf : Continuous f) :
    let X := sGap (procY E E' x) x c
    (∫ u in (0 : ℝ)..s, f (X u) * X u ^ 2) =
      ∫ t in (0 : ℝ)..invR E x c s, f (gapR E x c t) := by
  intro X
  have hX : Continuous X := by
    unfold X
    rw [sGap_procY_mem hc]
    simp only [mul_exp_logGap hx hC]
    exact (continuous_gapR E x c).comp (continuous_invR hC)
  have key := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := s) (f := physT X)
    (f' := fun u => X u ^ 2) (fun u _ => hasDerivAt_physT hX u)
    (hX.pow 2).continuousOn (hf.comp (continuous_gapR E x c))
  have hT : physT X s = invR E x c s := by
    unfold X
    rw [sGap_procY_mem hc,physT_logGap hx hC (NNReal.coe_nonneg s)]
  rw [physT_zero,hT] at key
  refine Eq.trans ?_ key
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le (NNReal.coe_nonneg s)] at hu
  simp only [Function.comp_apply,X,gap_phys_eq hx hc hC hu.1]

theorem log_to_physical (hx : 0 < x) (hc : c ∈ E') (hE : c ∈ E)
    (hg : GoodD c) (hC : ClockOK E x c) (n : ℕ) (m σ : ℝ) (s : ℝ≥0) :
    logM (procY E E' x) n x m σ s c =
      correctedTest (m + σ^2/2) σ n (gapR E x c) (invR E x c s) ∧
    logA (procY E E' x) n x σ s c =
      testClock σ n (gapR E x c) (invR E x c s) := by
  let X := sGap (procY E E' x) x c
  have he : x * Real.exp (procY E E' x s c) = gapR E x c (invR E x c s) := by
    simpa only [procY,indicator_of_mem hc,Real.toNNReal_coe] using
      (show x * Real.exp (procY E E' x (s : ℝ).toNNReal c) = gapR E x c (invR E x c s) by
        rw [procY,indicator_of_mem hc]; exact mul_exp_logGap hx hC _)
  constructor
  · unfold logM correctedTest
    rw [he,gapR_zero hx hE hg]
    congr 1
    refine Eq.trans ?_ (transport_integral hx hc hC s (continuous_generator n (m + σ^2/2) σ))
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hz : X u ≠ 0 := (sGap_pos hx c u).ne'
    change _ = _ / X u * X u ^ 2
    field_simp
    exact mul_comm _ _
  · exact transport_integral hx hc hC s
      ((continuous_coefficients m σ).2.comp (continuous_const.mul continuous_id'))

end IGBlueprint.Lib.N1_1.GapCutoff
