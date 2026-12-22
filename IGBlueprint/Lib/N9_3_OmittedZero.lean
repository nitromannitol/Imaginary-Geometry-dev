import IGBlueprint.Updates
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N9_2Koebe
import IGBlueprint.Lib.N10_1Tail

/-! Card 9.3/04: Koebe bound for a boundary-real conformal map omitting zero. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem OmittedZero {f : ℂ → ℂ} {x h : ℝ} (hx : x ≠ 0) (hh : 0 < h)
    (hf : let D := Metric.ball (x : ℂ) (h * |x|)
          DifferentiableOn ℂ f (QuantumZipper.H ∩ D) ∧ ContinuousOn f (QuantumZipper.Hbar ∩ D) ∧
          (∀ z ∈ D, z.im = 0 → (f z).im = 0) ∧
          MapsTo f (QuantumZipper.H ∩ D) QuantumZipper.H ∧ InjOn f (QuantumZipper.H ∩ D) ∧
          InjOn f {z | z ∈ D ∧ z.im = 0} ∧
          ∀ z ∈ QuantumZipper.Hbar ∩ D, f z ≠ 0) :
    |x * deriv (fun t : ℝ => (f t).re) x / (f x).re| ≤ 48 / h := by
  obtain ⟨hd, hcont, hreal, hmapH, hinjH, hinjR, homit⟩ := hf
  have hr : 0 < h * |x| := mul_pos hh (abs_pos.2 hx)
  obtain ⟨G, hGd, hEq, hbound⟩ := N9_2Koebe.koebe_boundary hr hd hcont hreal hmapH hinjH hinjR
    (K := {0}) (singleton_nonempty 0) (by simp) (fun z hz h0 => homit z hz h0)
  rw [Metric.infDist_singleton, dist_zero_right] at hbound
  have hxD : (x : ℂ) ∈ Metric.ball (x : ℂ) (h * |x|) := Metric.mem_ball_self hr
  have hxHbar : (x : ℂ) ∈ QuantumZipper.Hbar ∩ Metric.ball (x : ℂ) (h * |x|) :=
    ⟨show (0 : ℝ) ≤ (x : ℂ).im by simp, hxD⟩
  have him : (f x).im = 0 := hreal _ hxD (by simp)
  have hnorm : ‖f x‖ = |(f x).re| := (Complex.abs_re_eq_norm.2 him).symm
  have hpos : 0 < |(f x).re| := by
    rw [← hnorm]; exact norm_pos_iff.2 (homit _ hxHbar)
  have hGx : DifferentiableAt ℂ G x := hGd.differentiableAt (Metric.isOpen_ball.mem_nhds hxD)
  have hder : HasDerivAt (fun t : ℝ => (G t).re) (deriv G x).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hGx.hasDerivAt.comp_ofReal
  have hev : (fun t : ℝ => (f t).re) =ᶠ[𝓝 x] fun t : ℝ => (G t).re := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ Metric.ball (x : ℂ) (h * |x|) :=
      Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hxD)
    filter_upwards [h1] with t ht
    exact congrArg Complex.re (hEq ⟨show (0 : ℝ) ≤ (t : ℂ).im by simp, ht⟩).symm
  have hle : |deriv (fun t : ℝ => (f t).re) x| ≤ ‖deriv G x‖ := by
    rw [hev.deriv_eq, hder.deriv]
    exact Complex.abs_re_le_norm _
  rw [hnorm] at hbound
  unfold QuantumZipper.CA.Koebe.koebeCovConst at hbound
  rw [abs_div, abs_mul, div_le_div_iff₀ hpos hh]
  have h2 : |x| * |deriv (fun t : ℝ => (f t).re) x| * h ≤ (h * |x|) * ‖deriv G x‖ := by
    have := mul_le_mul_of_nonneg_left hle hr.le
    linarith
  linarith

end IGBlueprint.Lib.N9_3
