import IGBlueprint.Lib.N4_1SegmentTaylor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc

/-! The two segment integrals depend continuously on the chart and
both endpoints, including the diagonal. Only the common convex part
of the reflected chart is used. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace IGBlueprint.Lib.N4_1

variable {X : Type} [TopologicalSpace X] {O : Set ℂ} {w v : X → ℂ}

theorem continuous_segment_integral (hc : Convex ℝ O) (hw : Continuous w) (hv : Continuous v)
    (hwO : ∀ x, w x ∈ O) (hvO : ∀ x, v x ∈ O) {g : X → ℂ → ℂ}
    (hg : ContinuousOn (fun p : X × ℂ => g p.1 p.2) (univ ×ˢ O))
    (b : ℝ → ℂ) (hb : Continuous b) :
    Continuous (fun x => ∫ r : ℝ in 0..1, b r * g x (along (w x) (v x) r)) := by
  let t : ℝ → ℝ := fun r => projIcc 0 1 zero_le_one r
  have ht : Continuous t := by unfold t; fun_prop
  have htI : ∀ r, t r ∈ Icc (0 : ℝ) 1 := fun r => (projIcc 0 1 zero_le_one r).property
  let f : X → ℝ → ℂ := fun x r => b (t r) * g x (along (w x) (v x) (t r))
  have hf : Continuous (Function.uncurry f) := by
    have ha : Continuous fun p : X × ℝ => (p.1,along (w p.1) (v p.1) (t p.2)) := by
      unfold along
      fun_prop
    exact (hb.comp (ht.comp continuous_snd)).mul (hg.comp_continuous ha
      (fun p => ⟨mem_univ _,along_mem hc (hwO p.1) (hvO p.1) (htI p.2)⟩))
  have he (x) : (∫ r in (0 : ℝ)..1, f x r) =
      ∫ r : ℝ in 0..1, b r * g x (along (w x) (v x) r) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le zero_le_one] at hr
    have ht' : t r = r := congrArg Subtype.val (projIcc_of_mem zero_le_one hr)
    simp only [f,ht']
  simp_rw [← he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _

theorem continuous_dslope_family (ho : IsOpen O) (hc : Convex ℝ O)
    (hw : Continuous w) (hv : Continuous v) (hwO : ∀ x, w x ∈ O) (hvO : ∀ x, v x ∈ O)
    {f : X → ℂ → ℂ} (hf : ∀ x, DifferentiableOn ℂ (f x) O)
    (h₁ : ContinuousOn (fun p : X × ℂ => deriv (f p.1) p.2) (univ ×ˢ O))
    : Continuous fun x => dslope (f x) (w x) (v x) := by
  have ha := continuous_segment_integral hc hw hv hwO hvO
    (g := fun x => deriv (f x)) h₁ (fun _ => 1) continuous_const
  simp only [one_mul] at ha
  simp_rw [fun x => segment_slope ho hc (hf x) (hwO x) (hvO x)]
  exact ha

theorem continuous_differences (ho : IsOpen O) (hc : Convex ℝ O)
    (hw : Continuous w) (hv : Continuous v) (hwO : ∀ x, w x ∈ O) (hvO : ∀ x, v x ∈ O)
    {f : X → ℂ → ℂ} (hf : ∀ x, DifferentiableOn ℂ (f x) O)
    (h₁ : ContinuousOn (fun p : X × ℂ => deriv (f p.1) p.2) (univ ×ˢ O))
    (h₂ : ContinuousOn (fun p : X × ℂ => deriv (deriv (f p.1)) p.2) (univ ×ˢ O)) :
    Continuous (fun x => dslope (f x) (w x) (v x)) ∧
    Continuous (fun x => dslope (dslope (f x) (w x)) (w x) (v x)) := by
  constructor
  · exact continuous_dslope_family ho hc hw hv hwO hvO hf h₁
  · simp_rw [fun x => segment_second ho hc (hf x) (hwO x) (hvO x)]
    exact continuous_segment_integral hc hw hv hwO hvO (g := fun x => deriv (deriv (f x)))
      h₂ (fun t => 1 - (t : ℂ)) (by fun_prop)

end IGBlueprint.Lib.N4_1
