import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4CapAngle
import IGBlueprint.Lib.N62_4ActiveComponent
import IGBlueprint.Lib.N62_4ImReflection
import InteractingSLE.Spec.Sec7.SideHeightGeom
import InteractingSLE.Spec.Supplement.R6RefPhase
import IGBlueprint.Lib.N27_4_HistRead
import IGBlueprint.Lib.N27_4LandingAngle
import IGBlueprint.Lib.N5_3LiftBase

/-!
# Node 27.4: the normalized argument lift of the reflected chart (card 40)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)
open Sec2.Assembly Exist.Param12

theorem flat_lift {G : ℂ → ℂ}
    (hd : DifferentiableOn ℂ G (Metric.ball 0 4)) (hi : InjOn G (Metric.ball 0 4))
    (hp : ∀ x ∈ Ioo (-4 : ℝ) 4, ∃ d : ℝ, 0 < d ∧ deriv G (x : ℂ) = (d : ℂ)) :
    ∃ α : ℂ → ℝ, Lift (Metric.ball 0 4) G α ∧ (∀ x ∈ Ioo (-4 : ℝ) 4, α x = 0) ∧
      ∀ z ∈ halfDisk 2, α z = vertDerivArgLift (deriv G) z := by
  have hq : ContinuousOn (deriv G) (Metric.ball 0 4) := (hd.deriv isOpen_ball).continuousOn
  have hn : ∀ z ∈ Metric.ball (0 : ℂ) 4, deriv G z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi hz
  have hθ : ArgOf 0 (deriv G 0) := by
    obtain ⟨d, hd0, hde⟩ := hp 0 (by norm_num)
    rw [Complex.ofReal_zero] at hde
    rw [hde]; exact N27_4LandingAngle.argOf_pos hd0
  obtain ⟨α, hαc, hα, hα0⟩ := N27_4LandingAngle.exists_lift (T := Metric.ball (0 : ℂ) 4) (c := 0)
    ((convex_ball (0 : ℂ) 4).starConvex (mem_ball_self (by norm_num)))
    (mem_ball_self (by norm_num)) hq hn hθ
  have hmem : ∀ x ∈ Ioo (-4 : ℝ) 4, (x : ℂ) ∈ Metric.ball (0 : ℂ) 4 := fun x hx => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx
  have hreal : EqOn (fun x : ℝ => α x) (fun _ => (0 : ℝ)) (Ioo (-4) 4) := by
    refine N5_3LiftBase.arg_lifts_eqOn isPreconnected_Ioo (f := fun x : ℝ => deriv G (x : ℂ))
      (hαc.comp Complex.continuous_ofReal.continuousOn hmem) continuousOn_const
      (fun x hx => hα _ (hmem x hx)) (fun x hx => ?_) (z₀ := 0) (by norm_num) ?_
    · obtain ⟨d, hd0, hde⟩ := hp x hx
      change ArgOf 0 (deriv G (x : ℂ))
      rw [hde]; exact N27_4LandingAngle.argOf_pos hd0
    · change α ((0 : ℝ) : ℂ) = 0
      rw [Complex.ofReal_zero]; exact hα0
  refine ⟨α, ⟨hαc, hα⟩, fun x hx => hreal hx, fun z hz => ?_⟩
  have hzim : 0 < z.im := hz.1
  have hzn : ‖z‖ < 2 := mem_ball_zero_iff.1 hz.2
  have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hseg : ∀ y ∈ Icc (0 : ℝ) z.im,
      (z.re : ℂ) + (y : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) 4 := fun y hy => by
    rw [mem_ball_zero_iff]
    have h1 := norm_add_le (z.re : ℂ) ((y : ℂ) * Complex.I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hy.1] at h1
    have h2 : y ≤ ‖z‖ := hy.2.trans (Complex.im_le_norm z)
    linarith
  refine (vertDerivArgLift_eq_of_lift hzim (hαc.mono (image_subset_iff.2 hseg)) ?_
    fun y hy => hα _ (hseg y hy)).symm
  exact hreal (abs_lt.1 (lt_of_le_of_lt hre (by linarith)))

end IGBlueprint.Lib.N27_4
