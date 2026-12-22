import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4CapAngle
import IGBlueprint.Lib.N62_4ActiveComponent
import IGBlueprint.Lib.N62_4ImReflection
import InteractingSLE.Spec.Sec7.SideHeightGeom
import InteractingSLE.Spec.Supplement.R6RefPhase
import QuantumZipper.Proofs.Zipper.FieldLawler3Refl

/-!
# Node 27.4: reflection of the transition chart across the real segment (card 37)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open Sec2.Assembly Exist.Param12

theorem flat_reflect {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g (halfDisk 4)) (hi : InjOn g (halfDisk 4))
    (hH : MapsTo g (halfDisk 4) H)
    (hl : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 4 →
      Tendsto (fun z => (g z).im) (𝓝[H] (x : ℂ)) (𝓝 0)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball 0 4) ∧ EqOn G g (halfDisk 4) ∧
      (∀ x ∈ Ioo (-4 : ℝ) 4, (G x).im = 0) ∧
      (∀ x ∈ Ioo (-4 : ℝ) 4, ∃ d : ℝ, 0 < d ∧ deriv G (x : ℂ) = (d : ℂ)) ∧
      StrictMonoOn (fun x : ℝ => (G x).re) (Ioo (-4) 4) ∧
      InjOn G (halfDisk 4 ∪ Complex.ofReal '' Ioo (-4) 4) := by
  have h0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hhalf : Metric.ball ((0 : ℝ) : ℂ) 4 ∩ QuantumZipper.H = halfDisk 4 := by
    rw [h0, inter_comm]; rfl
  obtain ⟨G, hGd, hGg, hGr⟩ := N62_4.reflection_of_im_limit (P := g) (x := 0) (r := 4)
    (by norm_num) (by rw [hhalf]; exact hd) (fun y hy => hl y (by rwa [h0] at hy))
  rw [h0] at hGd hGr
  rw [hhalf] at hGg
  have hmem : ∀ x ∈ Ioo (-4 : ℝ) 4, (x : ℂ) ∈ Metric.ball (0 : ℂ) 4 := fun x hx => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx
  have hreal : ∀ x ∈ Ioo (-4 : ℝ) 4, (G x).im = 0 := fun x hx => hGr _ (hmem x hx) (by simp)
  have hGdiff : ∀ x ∈ Ioo (-4 : ℝ) 4, HasDerivAt (fun t : ℝ => G t) (deriv G (x : ℂ)) x :=
    fun x hx => (hGd.differentiableAt (isOpen_ball.mem_nhds (hmem x hx))).hasDerivAt.comp_ofReal
  have hderiv : ∀ x ∈ Ioo (-4 : ℝ) 4, ∃ d : ℝ, 0 < d ∧ deriv G (x : ℂ) = (d : ℂ) := by
    intro x hx
    have hxn : |x| < 4 := abs_lt.2 hx
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (4 - |x|) / 2 := ⟨_, rfl⟩
    have hρ0 : 0 < ρ := by rw [hρ]; linarith
    have hsub : Metric.ball (x : ℂ) ρ ⊆ Metric.ball (0 : ℂ) 4 := by
      refine ball_subset_ball' ?_
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, hρ]
      linarith
    have hup : H ∩ Metric.ball (x : ℂ) ρ ⊆ halfDisk 4 := fun z hz => ⟨hz.1, hsub hz.2⟩
    have hGH : EqOn G g (H ∩ Metric.ball (x : ℂ) ρ) := fun z hz => hGg (hup hz)
    have hR : InteractingSLE.R16.IsRealBoundaryConformal G x ρ := by
      refine ⟨(hGd.mono hsub).mono inter_subset_right, (hGd.continuousOn.mono hsub).mono
        inter_subset_right, fun z hz hzi => hGr z (hsub hz) hzi, fun z hz => ?_, ?_⟩
      · rw [hGH hz]; exact hH (hup hz)
      · intro a ha b hb hab
        rw [hGH ha, hGH hb] at hab
        exact hi (hup ha) (hup hb) hab
    have hxx : (x : ℂ) ∈ Metric.ball (x : ℂ) ρ := mem_ball_self hρ0
    have hpos := hR.deriv_schwarzReflect_pos hxx
    have h2 : HasDerivAt (fun t : ℝ => QuantumZipper.CA.schwarzReflect G t)
        (deriv (QuantumZipper.CA.schwarzReflect G) (x : ℂ)) x :=
      (hR.differentiableOn_schwarzReflect.differentiableAt
        (isOpen_ball.mem_nhds hxx)).hasDerivAt.comp_ofReal
    have heq : (fun t : ℝ => QuantumZipper.CA.schwarzReflect G t) = fun t : ℝ => G t := by
      funext t
      exact if_pos (by simp)
    rw [heq] at h2
    refine ⟨(deriv (QuantumZipper.CA.schwarzReflect G) (x : ℂ)).re, hpos.2, ?_⟩
    rw [(hGdiff x hx).unique h2]
    exact Complex.ext (by simp) (by simpa using hpos.1)
  have hre : ∀ x ∈ Ioo (-4 : ℝ) 4,
      HasDerivAt (fun t : ℝ => (G t).re) (deriv G (x : ℂ)).re x := fun x hx =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hGdiff x hx)
  have hmono : StrictMonoOn (fun x : ℝ => (G x).re) (Ioo (-4) 4) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun x hx => (hre x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioo] at hx
    obtain ⟨d, hd0, hd1⟩ := hderiv x hx
    rw [(hre x hx).deriv, hd1, Complex.ofReal_re]
    exact hd0
  refine ⟨G, hGd, hGg, hreal, hderiv, hmono, ?_⟩
  have hpos : ∀ z ∈ halfDisk 4, 0 < (G z).im := fun z hz => by
    rw [hGg hz]; exact hH hz
  rintro a (ha | ⟨s, hs, rfl⟩) b (hb | ⟨t, ht, rfl⟩) hab
  · rw [hGg ha, hGg hb] at hab
    exact hi ha hb hab
  · have h1 := hpos a ha
    rw [hab, hreal t ht] at h1
    exact absurd h1 (lt_irrefl _)
  · have h1 := hpos b hb
    rw [← hab, hreal s hs] at h1
    exact absurd h1 (lt_irrefl _)
  · have h1 : s = t := hmono.injOn hs ht (congrArg Complex.re hab)
    rw [h1]

end IGBlueprint.Lib.N27_4
