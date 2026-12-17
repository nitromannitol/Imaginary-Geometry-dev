import IGBlueprint.Lib.KoebeQuarter
import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.KoebeReciprocal
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.ArcNonconstancy
import Mathlib.Analysis.Complex.AbsMax

/-! The analytic radius and exterior-chart error estimates used in node 20.0. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.KoebeRadius

open N74_1Ray (recip recip_apply recip_zero differentiableOn_recip injOn_recip mem_of_mem_D)

variable {K : Set ℂ} {t : ℝ} {f : SphereMap}

/-- The sharp covering estimate on the reciprocal chart bounds the entire complement of the
unbounded component, including any bounded complementary faces of the traced set. -/
theorem norm_le_of_recip_cover (hf : reciprocalDisk K t f)
    (hc : ball (0 : ℂ) (Real.exp (-t) / 4) ⊆ recip f '' D)
    {z : ℂ} (hz : pt z ∉ unboundedComp K) : ‖z‖ ≤ 4 * Real.exp t := by
  by_cases hz0 : z = 0
  · simp [hz0, (Real.exp_pos t).le]
  have hnot : z⁻¹ ∉ recip f '' D := by
    rintro ⟨w, hw, hval⟩
    have hmem := mem_of_mem_D hf hw
    rw [recip_apply, inv_inj] at hval
    cases he : f (pt w) using OnePoint.rec with
    | infty => exact hz0 (by simpa [he, value] using hval.symm)
    | coe v =>
      have hv : v = z := by simpa [he, value] using hval
      have hpt : f (pt w) = pt z := by
        rw [he, hv]
        rfl
      exact hz (hpt ▸ hmem)
  have hpos : 0 < Real.exp (-t) / 4 := by positivity
  have hle : Real.exp (-t) / 4 ≤ ‖z‖⁻¹ := by
    by_contra! hlt
    exact hnot (hc (mem_ball_zero_iff.mpr (by rw [norm_inv]; exact hlt)))
  have hbound := (le_inv_comm₀ hpos (norm_pos_iff.mpr hz0)).mp hle
  simpa [div_eq_mul_inv, mul_inv, Real.exp_neg] using hbound

/-- Removing the pole from the exterior map and applying the maximum modulus principle
propagates the bound on the unit circle to the closed disk. -/
theorem exterior_difference_le (hf : reciprocalDisk K t f) (hK : (0 : ℂ) ∈ K)
    (hull : ∀ z : ℂ, pt z ∉ unboundedComp K → ‖z‖ ≤ 4 * Real.exp t)
    {z : ℂ} (hz : z ∈ closure D) (hz0 : z ≠ 0) :
    ‖value (f (pt z)) - (Real.exp t : ℂ) / z‖ ≤ 5 * Real.exp t := by
  have hD : IsOpen D := isOpen_ball
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hn : D ∈ 𝓝 (0 : ℂ) := hD.mem_nhds h0D
  have hbdy : frontier D = sphere (0 : ℂ) 1 := frontier_ball 0 one_ne_zero
  have hpole : pole ∈ unboundedComp K := mem_connectedComponentIn
    (show pole ∉ pt '' K from fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw)
  have hfront : ∀ w ∈ frontier D, f (pt w) ∉ unboundedComp K := by
    intro w hw
    rw [hbdy] at hw
    have hm := ArcNonconstancy.mapsTo_frontier hf.1
      (show pt w ∈ unitCircle from ⟨w, hw, rfl⟩)
    exact (hf.1.1.2.1.1.frontier_eq ▸ hm).2
  have hne : ∀ w ∈ closure D, w ≠ 0 → f (pt w) ≠ pole := by
    intro w hw hw0 hwp
    have hw' : w ∈ D ∪ frontier D := by rwa [← closure_eq_self_union_frontier]
    rcases hw' with hwi | hwb
    · exact hw0 (OnePoint.coe_injective (hf.1.1.2.2.1.injOn ⟨w, hwi, rfl⟩ ⟨0, h0D, rfl⟩
        (hwp.trans hf.2.1.symm)))
    · exact hfront w hwb (hwp.symm ▸ hpole)
  let g := recip f
  let ψ : ℂ → ℂ := fun w => (dslope g 0 w)⁻¹
  have hg0 : g 0 = 0 := recip_zero hf
  have hg' : deriv g 0 = (Real.exp (-t) : ℂ) := hf.2.2
  have hψ0 : ψ 0 = (Real.exp t : ℂ) := by
    change (dslope g 0 0)⁻¹ = _
    rw [dslope_same, hg', Real.exp_neg, Complex.ofReal_inv, inv_inv]
  have hψval : ∀ w, w ≠ 0 → ψ w = w * value (f (pt w)) := by
    intro w hw
    have h := Koebe.eq_mul_dslope hg0 w
    have hdiv : dslope g 0 w = g w / w := by
      rw [eq_div_iff hw, mul_comm]
      exact h.symm
    change (dslope g 0 w)⁻¹ = _
    rw [hdiv, show g w = _ from recip_apply f w, inv_div, div_eq_mul_inv, inv_inv]
  have hψd : DifferentiableOn ℂ ψ D := by
    refine (Koebe.differentiableOn_phi (differentiableOn_recip hf hK)).inv ?_
    intro w hw hw0
    have hgw := Koebe.eq_mul_dslope hg0 w
    rw [hw0, mul_zero] at hgw
    have heq := injOn_recip hf hK hw h0D (hgw.trans hg0.symm)
    subst w
    rw [dslope_same, hg'] at hw0
    exact (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hw0
  have hψc : ContinuousOn ψ (closure D) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst w
      exact (hψd.differentiableAt hn).continuousAt.continuousWithinAt
    · have he : ψ =ᶠ[𝓝[closure D] w] (fun u => u * value (f (pt u))) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hw0)] with u hu
        exact hψval u hu
      have hcl : MapsTo pt (closure D) (closure disc) :=
        fun u hu => image_closure_subset_closure_image OnePoint.continuous_coe ⟨u, hu, rfl⟩
      have hc := (hf.1.2 _ (hcl hw)).comp OnePoint.continuous_coe.continuousWithinAt hcl
      have hv : ContinuousAt value (f (pt w)) := by
        rw [← N17_2Chart.pt_value (hne w hw hw0)]
        exact SphereRiemann.continuousAt_value _
      have huv : ContinuousWithinAt (fun u => value (f (pt u))) (closure D) w :=
        ContinuousAt.comp_continuousWithinAt (g := value) (f := f ∘ pt) hv hc
      exact (continuousWithinAt_id.mul huv).congr_of_eventuallyEq_of_mem he hw
  let E := dslope ψ 0
  have hE : DiffContOnCl ℂ E D :=
    ⟨Koebe.differentiableOn_phi hψd, (continuousOn_dslope
      (mem_of_superset hn subset_closure)).mpr ⟨hψc, hψd.differentiableAt hn⟩⟩
  have hEval : ∀ w, w ≠ 0 → E w = value (f (pt w)) - (Real.exp t : ℂ) / w := by
    intro w hw
    change dslope ψ 0 w = _
    rw [dslope_of_ne ψ hw, slope_def_field, sub_zero, hψ0, hψval w hw, sub_div]
    rw [mul_div_cancel_left₀ _ hw]
  rw [← hEval z hz0]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hE ?_ hz
  intro w hw
  have hws : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp (hbdy ▸ hw)
  have hw0 : w ≠ 0 := by intro e; simp [e] at hws
  have hval : ‖value (f (pt w))‖ ≤ 4 * Real.exp t := by
    apply hull
    rw [N17_2Chart.pt_value (hne w (frontier_subset_closure hw) hw0)]
    exact hfront w hw
  rw [hEval w hw0]
  calc
    _ ≤ ‖value (f (pt w))‖ + ‖(Real.exp t : ℂ) / w‖ := norm_sub_le _ _
    _ ≤ 5 * Real.exp t := by
      rw [norm_div, hws, div_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le]
      linarith

/-- Both analytic estimates for normalized charts, assuming the sharp second-coefficient
inequality. -/
theorem estimates_of_secondCoeffBound
    (secondCoeffBound : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) →
      InjOn g (ball 0 1) → g 0 = 0 → deriv g 0 = 1 → ‖deriv (deriv g) 0‖ ≤ 4)
    (hf : reciprocalDisk K t f) (hK : (0 : ℂ) ∈ K) :
    (∀ z : ℂ, pt z ∉ unboundedComp K → ‖z‖ ≤ 4 * Real.exp t) ∧
    ∀ z ∈ closure D, z ≠ 0 → ‖value (f (pt z)) - (Real.exp t : ℂ) / z‖ ≤ 5 * Real.exp t := by
  have hc := KoebeQuarter.ball_subset_image_of_secondCoeffBound secondCoeffBound
    (differentiableOn_recip hf hK) (injOn_recip hf hK)
  rw [recip_zero hf, show deriv (recip f) 0 = (Real.exp (-t) : ℂ) from hf.2.2,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hc
  have h := fun z => @norm_le_of_recip_cover _ _ _ hf hc z
  exact ⟨h, fun _ hz hz0 => exterior_difference_le hf hK h hz hz0⟩

end IGBlueprint.Lib.KoebeRadius
