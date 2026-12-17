import IGBlueprint.Lib.N20_0Plane
import IGBlueprint.Lib.N20_1

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

/-- A univalent disk map, continuous on the closed disk and fixing zero, has a
bounded reciprocal error after removing its pole. -/
theorem reciprocal_error_le {F : ℂ → ℂ} (hc : ContinuousOn F (closure D))
    (hd : DifferentiableOn ℂ F D) (hi : InjOn F D)
    (hopen : ∀ s ⊆ D, IsOpen s → IsOpen (F '' s)) (h₀ : F 0 = 0)
    {b : ℝ} (hb : 0 < b) (hb' : deriv F 0 = (b : ℂ))
    {z : ℂ} (hz : z ∈ closure D) (hz₀ : z ≠ 0) :
    ‖(F z)⁻¹ - (b : ℂ)⁻¹ / z‖ ≤ 5 / b := by
  have hD : IsOpen D := isOpen_ball
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hbdy : frontier D = sphere (0 : ℂ) 1 := frontier_ball 0 one_ne_zero
  have hfront (w : ℂ) (hw : w ∈ frontier D) : F w ∉ F '' D := by
    apply RadSew.not_mem_image_of_frontier hc hi hopen (frontier_subset_closure hw)
    intro hwD
    rw [frontier, hD.interior_eq] at hw
    exact hw.2 hwD
  have hne (w : ℂ) (hw : w ∈ closure D) (hw₀ : w ≠ 0) : F w ≠ 0 := by
    intro h
    have hw' : w ∈ D ∪ frontier D := by rwa [← closure_eq_self_union_frontier]
    rcases hw' with hwD | hwF
    · exact hw₀ (hi hwD h0D (h.trans h₀.symm))
    · exact hfront w hwF ⟨0, h0D, h₀.trans h.symm⟩
  let ψ : ℂ → ℂ := fun w => (dslope F 0 w)⁻¹
  have hψ₀ : ψ 0 = (b : ℂ)⁻¹ := by
    change (dslope F 0 0)⁻¹ = _
    rw [dslope_same, hb']
  have hψval (w : ℂ) (hw : w ≠ 0) : ψ w = w * (F w)⁻¹ := by
    change (dslope F 0 w)⁻¹ = _
    rw [dslope_of_ne F hw, slope_def_field, sub_zero, h₀, sub_zero, inv_div, div_eq_mul_inv]
  have hψd : DifferentiableOn ℂ ψ D := by
    refine (Koebe.differentiableOn_phi hd).inv ?_
    intro w hw hw₀
    by_cases he : w = 0
    · subst w
      rw [dslope_same, hb'] at hw₀
      exact (Complex.ofReal_ne_zero.2 hb.ne') hw₀
    · exact hne w (subset_closure hw) he (by
        simpa only [hw₀, mul_zero] using Koebe.eq_mul_dslope h₀ w)
  have hψc : ContinuousOn ψ (closure D) := by
    intro w hw
    by_cases hw₀ : w = 0
    · subst w
      exact (hψd.differentiableAt (hD.mem_nhds h0D)).continuousAt.continuousWithinAt
    · have he : ψ =ᶠ[𝓝[closure D] w] (fun u => u * (F u)⁻¹) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hw₀)] with u hu
        exact hψval u hu
      exact (continuousWithinAt_id.mul ((hc w hw).inv₀ (hne w hw hw₀))).congr_of_eventuallyEq_of_mem he hw
  let E := dslope ψ 0
  have hE : DiffContOnCl ℂ E D :=
    ⟨Koebe.differentiableOn_phi hψd,
      (continuousOn_dslope (mem_of_superset (hD.mem_nhds h0D) subset_closure)).mpr
        ⟨hψc, hψd.differentiableAt (hD.mem_nhds h0D)⟩⟩
  have hEval (w : ℂ) (hw : w ≠ 0) : E w = (F w)⁻¹ - (b : ℂ)⁻¹ / w := by
    change dslope ψ 0 w = _
    rw [dslope_of_ne ψ hw, slope_def_field, sub_zero, hψ₀, hψval w hw, sub_div]
    rw [mul_div_cancel_left₀ _ hw]
  rw [← hEval z hz₀]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hE ?_ hz
  intro w hw
  have hw₁ : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp (hbdy ▸ hw)
  have hw₀ : w ≠ 0 := by intro he; simp [he] at hw₁
  have hball := KoebeAreaBound.ball_subset_image_quarter hd hi
  rw [h₀, hb', Complex.norm_real, Real.norm_of_nonneg hb.le] at hball
  have hlow : b / 4 ≤ ‖F w‖ := by
    by_contra! hlt
    exact hfront w hw (hball (mem_ball_zero_iff.2 hlt))
  have hpos : 0 < ‖F w‖ := lt_of_lt_of_le (by positivity) hlow
  rw [hEval w hw₀]
  calc
    _ ≤ ‖(F w)⁻¹‖ + ‖(b : ℂ)⁻¹ / w‖ := norm_sub_le _ _
    _ = ‖F w‖⁻¹ + b⁻¹ := by
      rw [norm_inv, norm_div, hw₁, div_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg hb.le]
    _ ≤ (b / 4)⁻¹ + b⁻¹ := add_le_add ((inv_le_inv₀ hpos (by positivity)).2 hlow) le_rfl
    _ = 5 / b := by field_simp; ring

end IGBlueprint.Lib.N20_0
