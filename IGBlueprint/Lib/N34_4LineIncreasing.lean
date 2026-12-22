import QuantumZipper.Proofs.Complex.BasicsReflection
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Node 34.4: a boundary map of the half-plane increases along the line

A map which is holomorphic near a boundary point, sends the half-plane to itself, is real and
injective on the line, is strictly increasing on the line.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N34_4

open QuantumZipper (H Hbar)

theorem line_increasing {Φ : ℂ → ℂ} {x₀ κ : ℝ}
    (hd : DifferentiableOn ℂ Φ (H ∩ ball (x₀ : ℂ) κ))
    (hc : ContinuousOn Φ (Hbar ∩ ball (x₀ : ℂ) κ))
    (hup : MapsTo Φ (H ∩ ball (x₀ : ℂ) κ) H)
    (hr : ∀ x ∈ Ioo (x₀ - κ) (x₀ + κ), (Φ x).im = 0)
    (hi : InjOn (fun x : ℝ => (Φ x).re) (Ioo (x₀ - κ) (x₀ + κ))) :
    StrictMonoOn (fun x : ℝ => (Φ x).re) (Ioo (x₀ - κ) (x₀ + κ)) := by
  have hmem : ∀ x ∈ Ioo (x₀ - κ) (x₀ + κ), (x : ℂ) ∈ ball (x₀ : ℂ) κ := fun x hx => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hreal : ∀ z ∈ ball (x₀ : ℂ) κ, z.im = 0 → (Φ z).im = 0 := by
    intro z hz h0
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    have h3 := hz
    rw [hzr, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt] at h3
    rw [hzr]
    exact hr _ ⟨by linarith [h3.1], by linarith [h3.2]⟩
  obtain ⟨G, hG, hGe, -⟩ := QuantumZipper.CA.exists_reflection_extension hd hc hreal
  have hGx : ∀ x ∈ Ioo (x₀ - κ) (x₀ + κ), G x = Φ x := fun x hx =>
    hGe ⟨show (0 : ℝ) ≤ (x : ℂ).im by simp, hmem x hx⟩
  have hGd : ∀ x ∈ Ioo (x₀ - κ) (x₀ + κ), HasDerivAt G (deriv G x) x := fun x hx =>
    (hG.differentiableAt (isOpen_ball.mem_nhds (hmem x hx))).hasDerivAt
  have hf : ∀ x ∈ Ioo (x₀ - κ) (x₀ + κ),
      HasDerivAt (fun x : ℝ => (Φ x).re) (deriv G x).re x := by
    intro x hx
    refine (hGd x hx).real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [hGx y hy]
  have hpos : ∀ x ∈ Ioo (x₀ - κ) (x₀ + κ), 0 ≤ (deriv G x).re := by
    intro x hx
    have hline : HasDerivAt (fun y : ℝ => (x : ℂ) + (y : ℂ) * I) I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add (x : ℂ)
    have h0 : (x : ℂ) + ((0 : ℝ) : ℂ) * I = (x : ℂ) := by simp
    have h1 : HasDerivAt (fun y : ℝ => G ((x : ℂ) + (y : ℂ) * I)) (deriv G x * I) 0 := by
      have h2 : HasDerivAt G (deriv G x) ((x : ℂ) + ((0 : ℝ) : ℂ) * I) := by
        rw [h0]; exact hGd x hx
      exact h2.comp (0 : ℝ) hline
    have h3 : HasDerivAt (fun y : ℝ => (G ((x : ℂ) + (y : ℂ) * I)).im) (deriv G x).re 0 := by
      have h4 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      simpa [Function.comp_def, Complex.mul_im] using h4
    have h5 := h3.tendsto_slope.mono_left (nhdsWithin_mono (0 : ℝ)
      (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun y hy => ne_of_gt hy))
    refine ge_of_tendsto h5 ?_
    have hev : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), (x : ℂ) + (y : ℂ) * I ∈ ball (x₀ : ℂ) κ := by
      refine mem_nhdsWithin_of_mem_nhds (hline.continuousAt.preimage_mem_nhds ?_)
      rw [h0]; exact isOpen_ball.mem_nhds (hmem x hx)
    filter_upwards [hev, self_mem_nhdsWithin] with y hy (hy0 : 0 < y)
    have hyH : (x : ℂ) + (y : ℂ) * I ∈ H := show 0 < ((x : ℂ) + (y : ℂ) * I).im by simpa using hy0
    have h6 : 0 < (G ((x : ℂ) + (y : ℂ) * I)).im := by
      rw [hGe ⟨le_of_lt (show 0 < ((x : ℂ) + (y : ℂ) * I).im by simpa using hy0), hy⟩]
      exact hup ⟨hyH, hy⟩
    have h7 : (G ((x : ℂ) + ((0 : ℝ) : ℂ) * I)).im = 0 := by
      rw [h0, hGx x hx]; exact hr x hx
    rw [slope_def_field, h7, sub_zero, sub_zero]
    exact div_nonneg h6.le hy0.le
  have hm : MonotoneOn (fun x : ℝ => (Φ x).re) (Ioo (x₀ - κ) (x₀ + κ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => (deriv G x).re) (convex_Ioo _ _)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hf x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact hpos x hx
  exact fun a ha b hb hab => lt_of_le_of_ne (hm ha hb hab.le) fun h => hab.ne (hi ha hb h)

end IGBlueprint.Lib.N34_4
