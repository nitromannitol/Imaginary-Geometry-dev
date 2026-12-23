import IGBlueprint.Lib.N67_1FinTsa
import IGBlueprint.Lib.N59_1FinTst

/-!
# Node 67.1: free real points in a chart

`pre_free`: a real point which is joined to a real point of the chart by free real points is a real point of the chart. `link_flat`: the argument of
a coordinate change is zero where both points are free.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open QuantumZipper (Hbar)

variable {r r' y ρ : ℝ} {T T' U : Set ℂ} {e e' : ℂ} {f fA fB P : ℂ → ℂ} {θ θA θB : ℂ → ℝ}

theorem pre_free (hs : Slit r T e f θ) {Y w₀ w₁ : ℝ} (hY : f Y = w₁) (hfree : ∀ w ∈ uIcc w₀ w₁, (w : ℂ) ∉ T) : ∃ p : ℝ, f p = w₀ := by
  set O : Set ℝ := {w | ∀ᶠ v : ℝ in 𝓝 w, ∃ p : ℝ, f p = v} with hO
  have hOo : IsOpen O := isOpen_setOfPred_eventually_nhds
  have near : ∀ w : ℝ, (w : ℂ) ∉ T → (∃ p : ℝ, f p = w) → w ∈ O := by
    rintro w hw ⟨p, hp⟩
    obtain ⟨G, δ, hδ, -, -, h1, -⟩ := near_free hs hp hw
    filter_upwards [Ioo_mem_nhds (show w - δ < w by linarith) (show w < w + δ by linarith)] with v hv
    obtain ⟨h2, h3⟩ := h1 v hv
    exact ⟨(G v).re, by rw [← h2]; exact h3⟩
  have hcl : closure O ∩ uIcc w₀ w₁ ⊆ O := by
    rintro w ⟨h1, h2⟩
    refine near w (hfree w h2) ?_
    have h3 : (w : ℂ) ∈ closure (f '' H) := by
      refine mem_closure_iff_nhds.2 fun V hV => ?_
      obtain ⟨V', hV', hV'o, hwV⟩ := _root_.mem_nhds_iff.1 hV
      obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 h1 _ (hV'o.preimage Complex.continuous_ofReal) hwV
      obtain ⟨p, hp⟩ := hv'.self_of_nhds
      have := neBot_real p
      obtain ⟨z, hz, hz'⟩ := (((tendsto_real hs.plate p).eventually (hV'o.mem_nhds (by rw [hp]; exact hv))).and self_mem_nhdsWithin).exists
      exact ⟨f z, hV' hz, mem_image_of_mem f hz'⟩
    obtain ⟨z, hz, hz'⟩ := closure_image hs.plate h3
    rcases (show (0 : ℝ) ≤ z.im from hz).eq_or_lt with h4 | h4
    · exact ⟨z.re, by rw [← real_of h4.symm]; exact hz'⟩
    · have h5 : 0 < (f z).im := hs.plate.up h4
      rw [hz', Complex.ofReal_im] at h5; exact absurd h5 (lt_irrefl _)
  have h1 := isPreconnected_uIcc.subset_of_closure_inter_subset hOo ⟨w₁, right_mem_uIcc, near w₁ (hfree w₁ right_mem_uIcc) ⟨Y, hY⟩⟩ hcl
  exact (h1 left_mem_uIcc).self_of_nhds

/-- The argument is zero where both points are free. -/
theorem link_flat (hA : Slit r T e fA θA) (hB : Slit r' T' e' fB θB) (hy : ρ < |y|) (hU : IsOpen U) (hP : Link fA fB U P) {x : ℝ}
    (hx : (x : ℂ) ∈ U) (hb : fA x ∈ ball (y : ℂ) ρ) (h1 : fA x ∉ T) (h2 : fB ((P x).re : ℝ) ∉ T') :
    Tendsto (turnOf y fA P θA θB) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have h3 := hA.flat x (hA.free_real h1).1 h1
  have h4 := hB.flat _ (hB.free_real h2).1 h2
  rw [← real_of (hP.real x hx).1] at h4
  have h5 : Tendsto P (𝓝[H] (x : ℂ)) (𝓝[H] (P x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((hP.diff.differentiableAt (hU.mem_nhds hx)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hx)] with z hz hz'
      exact hP.up z hz' hz
  have h6 : Tendsto (fun z => -2 * Complex.arg (y * fA z)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    have h7 := real_of (hA.free_real h1).2.1
    have h9 : 0 < y * (fA x).re := by
      rw [h7, mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hb
      have h10 : -(|y| * |(fA x).re - y|) ≤ y * ((fA x).re - y) := by rw [← abs_mul]; exact neg_abs_le _
      have h12 : 0 < |y| := (abs_nonneg _).trans_lt (hb.trans hy)
      have h11 : |y| * |(fA x).re - y| < |y| * |y| := mul_lt_mul_of_pos_left (hb.trans hy) h12
      rw [abs_mul_abs_self] at h11
      nlinarith
    have h10 : (y : ℂ) * fA x = ((y * (fA x).re : ℝ) : ℂ) := by rw [Complex.ofReal_mul, ← h7]
    have h11 : (y : ℂ) * fA x ∈ Complex.slitPlane := by rw [h10]; exact Complex.ofReal_mem_slitPlane.2 h9
    have h12 : Tendsto (fun z => (y : ℂ) * fA z) (𝓝[H] (x : ℂ)) (𝓝 ((y : ℂ) * fA x)) := (tendsto_real hA.plate x).const_mul _
    have h13 := ((Complex.continuousAt_arg h11).tendsto.comp h12).const_mul (-2 : ℝ)
    rw [h10, Complex.arg_ofReal_of_nonneg h9.le, mul_zero] at h13
    exact h13
  have := (h6.add h3).sub (h4.comp h5)
  rwa [add_zero, sub_zero] at this

/-- The order under the exchange, close to `y`. -/
theorem inv_lt_of {v y ρ : ℝ} (hy : ρ < |y|) (hv : |v - y| < ρ) (h : v < y) : -v⁻¹ < -y⁻¹ := by
  have h1 : 0 < y * v := by
    have h2 : -(|y| * |v - y|) ≤ y * (v - y) := by rw [← abs_mul]; exact neg_abs_le _
    have h3 : 0 < |y| := (abs_nonneg _).trans_lt (hv.trans hy)
    have h4 : |y| * |v - y| < |y| * |y| := mul_lt_mul_of_pos_left (hv.trans hy) h3
    rw [abs_mul_abs_self] at h4
    nlinarith
  have hy0 : y ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact lt_irrefl _ h1
  have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  have h5 : y⁻¹ - v⁻¹ = (v - y) / (y * v) := by field_simp
  have h6 : (v - y) / (y * v) < 0 := div_neg_of_neg_of_pos (by linarith) h1
  linarith

end IGBlueprint.Lib.N67_1Fin
