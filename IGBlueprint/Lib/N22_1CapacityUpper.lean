import IGBlueprint.Lib.N21_3Coef
import IGBlueprint.Lib.N21_3VarFix
import Mathlib.Analysis.Complex.Schwarz

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3 SphereTopology

/-- A trace contained in the closed radius-R disk has an exterior
reciprocal chart containing the open radius-1/R disk. This uses only
connectedness of the latter disk and the normalization at infinity. -/
theorem recipBall_of_trace_subset {e : PlaneRay} {s R : ℝ} (hR : 0<R)
    (hK : e.trace s⊆closedBall (0:ℂ) R)
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    ball (0:ℂ) R⁻¹⊆recipChart (e.inv s) '' ball 0 1 := by
  rw [image_recipChart hf (zero_mem_trace e s)]
  let A := ball (0:ℂ) R⁻¹
  have hdis : (fun z : ℂ=>invert (pt z)) '' A⊆(pt '' e.trace s)ᶜ := by
    rintro _ ⟨w,hw,rfl⟩ ⟨z,hz,he⟩
    change pt z=invert (pt w) at he
    by_cases h0 : w=0
    · subst w
      rw [invert_pt_zero] at he
      exact OnePoint.coe_ne_infty _ he
    · rw [invert_pt_of_ne h0] at he
      have he' : z=w⁻¹ := OnePoint.coe_injective he
      have hz' := hK hz
      rw [he',mem_closedBall,dist_zero_right,norm_inv] at hz'
      have hw' : ‖w‖<R⁻¹ := by simpa [A,mem_ball,dist_zero_right] using hw
      have hp : 0<‖w‖ := norm_pos_iff.2 h0
      have h1 := (inv_le_comm₀ hp hR).1 hz'
      linarith
  have h0 : (0:ℂ)∈A := mem_ball_self (inv_pos.2 hR)
  have hsub := (isPreconnected_ball.image _ continuous_invPt.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem (fun z : ℂ=>invert (pt z)) h0) hdis
  rw [show invert (pt 0)=pole from invert_pt_zero] at hsub
  intro z hz
  exact hsub (mem_image_of_mem _ hz)

/-- Capacity is at most the logarithm of the containing radius, by the
Schwarz derivative bound on the reciprocal exterior chart. -/
theorem capacity_le_log_radius {e : PlaneRay} {s R : ℝ} (hR : 0<R)
    (hK : e.trace s⊆closedBall (0:ℂ) R)
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) : s≤Real.log R := by
  have hB := recipBall_of_trace_subset hR hK hf
  have hF := isConformalBijection_cInv hf
  have hm : MapsTo (cInv e s) (ball 0 R⁻¹) (closedBall (cInv e s 0) 1) := by
    rw [cInv_zero hf]
    exact fun z hz=>ball_subset_closedBall (hF.2.mapsTo (hB hz))
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball (hF.1.mono hB) hm (inv_pos.2 hR)
  rw [deriv_cInv_zero hf,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos s).le,one_div,inv_inv] at h
  exact (Real.le_log_iff_exp_le hR).2 h

end IGBlueprint.Lib.N22_1
