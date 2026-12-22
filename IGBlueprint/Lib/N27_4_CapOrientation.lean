import IGBlueprint.Lib.N27_4_FlatReflect
import IGBlueprint.Lib.N27_4_CapInverse
import IGBlueprint.Lib.N27_4CapBoundary

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary
open QuantumZipper.CA.Koebe

theorem CapInverse.mono {J G : ℂ → ℂ} {ε : ℝ} {q : ℚ} (h : CapInverse J G ε q) :
    StrictMonoOn (fun x : ℝ => (G x).re) (Ioo (-4) 4) := by
  have hsub : halfDisk 4 ⊆ ball (0:ℂ) 4 := fun z hz => hz.2
  have hreal : ∀ x : ℝ, (x:ℂ) ∈ ball (0:ℂ) 4 → x ∈ Ioo (-4 : ℝ) 4 := by
    intro x hx
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hx
    exact hx
  have hca : ∀ x : ℝ, (x:ℂ) ∈ ball (0:ℂ) 4 → ContinuousAt G x := fun x hx =>
    h.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)
  obtain ⟨G', hd', heq, -, -, hmono, -⟩ := flat_reflect (g := G) (h.diff.mono hsub)
    (h.inj.mono hsub) h.upper (fun x hx => by
      have h1 : Tendsto (fun z => (G z).im) (𝓝 (x:ℂ)) (𝓝 (G x).im) :=
        (Complex.continuous_im.continuousAt).tendsto.comp (hca x hx).tendsto
      rw [h.real x (hreal x hx)] at h1
      exact h1.mono_left nhdsWithin_le_nhds)
  have hval : ∀ x ∈ Ioo (-4 : ℝ) 4, G' x = G x := by
    intro x hx
    have hxb : (x:ℂ) ∈ ball (0:ℂ) 4 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact hx
    haveI := neBot_nhdsWithin_H (z := (x:ℂ)) (by simp)
    have h1 : Tendsto G' (𝓝[H] (x:ℂ)) (𝓝 (G' x)) :=
      (hd'.continuousOn.continuousAt (isOpen_ball.mem_nhds hxb)).tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto G (𝓝[H] (x:ℂ)) (𝓝 (G x)) := (hca x hxb).tendsto.mono_left
      nhdsWithin_le_nhds
    have hev : G' =ᶠ[𝓝[H] (x:ℂ)] G := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxb)] with z hz hzb
      exact heq ⟨hz, hzb⟩
    exact tendsto_nhds_unique (h1.congr' hev) h2
  intro x hx y hy hxy
  have := hmono hx hy hxy
  simp only at this ⊢
  rwa [hval x hx, hval y hy] at this

end IGBlueprint.Lib.N27_4
