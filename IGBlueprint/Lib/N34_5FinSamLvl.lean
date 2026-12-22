import IGBlueprint.Lib.N34_5FinDefs
import IGBlueprint.Lib.N30_1FinKoebeBoundaryLimit

/-!
# Node 34.5: the level is determined by the domain

Two normalized disk charts of one domain have the same level (Schwarz). Hence for an inward chain the level at a time is a function
of the domain at this time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint

variable {U : Window} {s t : ℝ} {F G : SphereMap}

theorem chart_val (h : normalizedDisk U s F) {z : ℂ} (hz : z ∈ D) : localCoord F z ∈ points U ∧ F (pt z) = pt (localCoord F z) := by
  obtain ⟨w, hw, h1⟩ := h.1.2.2.1.mapsTo (mem_image_of_mem pt hz)
  have h2 : localCoord F z = w := congrArg value h1.symm
  rw [h2]
  exact ⟨hw, h1.symm⟩

theorem chart_diff (h : normalizedDisk U s F) : DifferentiableOn ℂ (localCoord F) D := fun z hz =>
  (h.1.2.2.2.2 z (mem_image_of_mem pt hz) (by rw [(chart_val h hz).2]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt

theorem chart_inj (h : normalizedDisk U s F) : InjOn (localCoord F) D := fun z hz w hw e =>
  OnePoint.coe_injective (h.1.2.2.1.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hw) (by
    exact (chart_val h hz).2.trans ((congrArg pt e).trans (chart_val h hw).2.symm)))

theorem lvl_le (h : normalizedDisk U s F) (h' : normalizedDisk U t G) : t ≤ s := by
  obtain ⟨u, hd, -, hu⟩ := N30_1FinKoebe.bdry_chart h'.1 (chart_diff h) (chart_inj h)
    fun z hz => mem_image_of_mem pt (chart_val h hz).1
  have h0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hn : D ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hm : MapsTo u D D := fun z hz => mem_ball_zero_iff.2 (hu z hz).1
  have u0 : u 0 = 0 := by
    refine OnePoint.coe_injective (h'.1.2.2.1.injOn (mem_image_of_mem pt (hm h0)) (mem_image_of_mem pt h0) ?_)
    rw [(hu 0 h0).2, ← (chart_val h h0).2, h.2.1]
    exact h'.2.1.symm
  have h1 : localCoord G ∘ u =ᶠ[𝓝 0] localCoord F := by
    filter_upwards [hn] with z hz
    show value (G (pt (u z))) = localCoord F z
    rw [(hu z hz).2]; rfl
  have h2 : HasDerivAt u (deriv u 0) 0 := (hd.differentiableAt hn).hasDerivAt
  have h3 : HasDerivAt (localCoord G) (Real.exp (-t) : ℂ) (u 0) := by
    rw [u0, ← h'.2.2]
    exact ((chart_diff h').differentiableAt hn).hasDerivAt
  have h4 : (Real.exp (-t) : ℂ) * deriv u 0 = (Real.exp (-s) : ℂ) := by
    rw [← (h3.comp 0 h2).deriv, h1.deriv_eq, h.2.2]
  have h5 : ‖deriv u 0‖ ≤ 1 := by
    have := Complex.norm_deriv_le_div_of_mapsTo_ball (f := u) (c := 0) (R₁ := 1) (R₂ := 1) hd (by rw [u0]; exact fun z hz => ball_subset_closedBall (hm hz)) one_pos
    simpa using this
  have h6 := congrArg norm h4
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _)] at h6
  have h7 : Real.exp (-s) ≤ Real.exp (-t) := by
    rw [← h6]; exact mul_le_of_le_one_right (Real.exp_pos _).le h5
  linarith [Real.exp_le_exp.1 h7]

/-- **The level is determined by the domain.** -/
theorem lvl_eq (h : normalizedDisk U s F) (h' : normalizedDisk U t G) : s = t := le_antisymm (lvl_le h' h) (lvl_le h h')

end IGBlueprint.Lib.N34_5Fin
