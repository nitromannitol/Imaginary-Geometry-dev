import IGBlueprint.Lib.N50_2FinYRot
import IGBlueprint.Lib.N29_1ExteriorScale

/-!
# Node 50.2, step `LowStep`: the exterior chart of a turned ray

`inv_rot`: the exterior chart of `rot α e` is the chart of `e`, turned on both sides. `chartTerm_rot`: the correction of the field does not change.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY
open IGBlueprint IGBlueprint.Lib N21_3 N29_2 N24_5Scale N24_5Ray

variable {α : ℝ} {e : PlaneRay}

/-- The turn of the sphere. -/
def rs (α : ℝ) : Sph ≃ₜ Sph := (Homeomorph.mulLeft₀ (cis α) (cis_ne α)).onePointCongr

theorem rs_pt (α : ℝ) (z : ℂ) : rs α (pt z) = pt (cis α * z) := rfl
theorem rs_pole (α : ℝ) : rs α pole = pole := rfl

theorem value_rs (α : ℝ) (y : Sph) : value (rs α y) = cis α * value y := by
  induction y using OnePoint.rec with
  | infty => show (0 : ℂ) = _ * 0; rw [mul_zero]
  | coe z => rfl

theorem norm_turn (α : ℝ) (z : ℂ) : ‖cis α * z‖ = ‖z‖ := by rw [norm_mul, ArcNonconstancy.norm_cis, one_mul]

theorem rs_disc (α : ℝ) : rs α '' disc = disc := by
  ext y
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨cis α * z, mem_ball_zero_iff.2 (by rw [norm_turn]; exact mem_ball_zero_iff.1 hz), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨pt (cis (-α) * z), ⟨_, mem_ball_zero_iff.2 (by rw [norm_turn]; exact mem_ball_zero_iff.1 hz), rfl⟩, ?_⟩
    rw [rs_pt, ← mul_assoc, cis_mul_neg, one_mul]

theorem rs_cl (α : ℝ) : rs α '' closure disc = closure disc := by rw [(rs α).image_closure, rs_disc]

theorem rs_mem {x : Sph} : rs α x ∈ closure disc ↔ x ∈ closure disc := by
  conv_lhs => rw [← rs_cl α]
  exact (rs α).injective.mem_set_image

theorem trace_rot (α : ℝ) (e : PlaneRay) (s : ℝ) : (rot α e).trace s = (fun z => cis α * z) '' e.trace s := by
  simp only [PlaneRay.trace, rot, image_insert_eq, mul_zero, image_image]

theorem comp_rot (α : ℝ) (K : Set ℂ) : unboundedComp ((fun z => cis α * z) '' K) = rs α '' unboundedComp K := by
  have hp : pole ∈ (pt '' K)ᶜ := fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz
  have h : pt '' ((fun z => cis α * z) '' K) = rs α '' (pt '' K) := by simp only [image_image]; rfl
  rw [unboundedComp, unboundedComp, (rs α).image_connectedComponentIn hp, (rs α).image_compl, h]
  rfl

theorem disk_rot {K : Set ℂ} {s : ℝ} {f : SphereMap} (hf : reciprocalDisk K s f) :
    reciprocalDisk ((fun z => cis α * z) '' K) s (rs α ∘ f ∘ rs α) := by
  obtain ⟨⟨⟨hU, hV, hbij, hc, hhol⟩, hcl⟩, hp, hder⟩ := hf
  unfold reciprocalDisk
  rw [comp_rot]
  have hD : BijOn (rs α) disc disc := by
    have := (rs α).injective.injOn.bijOn_image (s := disc); rwa [rs_disc] at this
  have hDc : MapsTo (rs α) (closure disc) (closure disc) := fun x hx => rs_mem.2 hx
  have hlc : localCoord (rs α ∘ f ∘ rs α) = fun w => cis α * localCoord f (cis α * w) := funext fun w => value_rs _ _
  have hm : ∀ z : ℂ, DifferentiableAt ℂ (fun w : ℂ => cis α * w) z := fun z => (differentiableAt_const _).mul differentiableAt_id
  refine ⟨⟨⟨hU, ⟨(rs α).isOpenMap _ hV.1, hV.2.image _ (rs α).continuous.continuousOn⟩, ?_, ?_, fun z hz hzp => ?_⟩, ?_⟩, ?_, ?_⟩
  · exact (rs α).injective.injOn.bijOn_image.comp (hbij.comp hD)
  · exact (rs α).continuous.comp_continuousOn (hc.comp (rs α).continuous.continuousOn hD.mapsTo)
  · have h1 : f (pt (cis α * z)) ≠ pole := fun h0 => hzp (by show rs α (f (pt (cis α * z))) = _; rw [h0]; rfl)
    have h2 := hhol _ (hD.mapsTo hz) h1
    rw [hlc]
    exact (DifferentiableAt.comp z (f := fun w : ℂ => cis α * w) h2 (hm z)).const_mul _
  · exact (rs α).continuous.comp_continuousOn (hcl.comp (rs α).continuous.continuousOn hDc)
  · show rs α (f (pt (cis α * 0))) = pole
    rw [mul_zero, hp]; rfl
  · have hlc' : localCoord (invert ∘ rs α ∘ f ∘ rs α) = fun w => (cis α)⁻¹ * recip f (cis α * w) := by
      funext w
      show value (invert (rs α (f (pt (cis α * w))))) = _
      rw [value_invert, value_rs, mul_inv, recip_apply]
    rw [hlc', deriv_const_mul_field']
    show (cis α)⁻¹ * deriv (fun w => recip f (cis α * w)) 0 = _
    rw [deriv_comp_mul_left, mul_zero, smul_eq_mul, show deriv (recip f) 0 = _ from hder,
      inv_mul_cancel_left₀ (cis_ne α)]

theorem inv_rot (he : e.generated) (s : ℝ) : (rot α e).inv s = rs α ∘ e.inv s ∘ rs α := by
  have hspec := inv_spec he s
  show exteriorInverse ((rot α e).trace s) s = _
  rw [trace_rot]
  refine exteriorInverse_eq (show (0 : ℂ) ∈ (fun z => cis α * z) '' e.trace s from ⟨0, N24_5Ray.zero_mem_trace e _, mul_zero _⟩) (disk_rot hspec.1) fun x hx => ?_
  show rs α (e.inv s (rs α x)) = pole
  rw [hspec.2 _ fun h => hx (rs_mem.1 h)]; rfl

theorem tip_rot (he : e.generated) (s : ℝ) : reciprocalDisk ((rot α e).trace s) s ((rot α e).inv s) := by
  rw [inv_rot he, trace_rot]
  exact disk_rot (inv_spec he s).1

theorem chart_rot (he : e.generated) (s : ℝ) (w : ℂ) : chart ((rot α e).inv s) w = cis α * chart (e.inv s) (cis α * w) := by
  unfold chart
  rw [inv_rot he]
  exact value_rs _ _

theorem turn_D {z : ℂ} (hz : z ∈ D) : cis α * z ∈ D := mem_ball_zero_iff.2 (by rw [norm_turn]; exact mem_ball_zero_iff.1 hz)

theorem turn_punc {z : ℂ} (hz : z ∈ (puncDisc : Set ℂ)) : cis α * z ∈ (puncDisc : Set ℂ) :=
  ⟨turn_D hz.1, mul_ne_zero (cis_ne α) hz.2⟩

theorem ext_logs (he : e.generated) (s : ℝ) : EqOn (extQ (rot α e) s) (fun z => extQ e s (cis α * z)) D ∧
    EqOn (extL (rot α e) s) (fun z => extL e s (cis α * z)) D := by
  let e' := rot α e
  let R := recipChart (e.inv s)
  let R' := recipChart (e'.inv s)
  have h0 := (atTip_of_generated he s).1
  have h1 : reciprocalDisk (e'.trace s) s (e'.inv s) := tip_rot he s
  have heq : ∀ z ∈ D, R' z = (cis α)⁻¹ * R (cis α * z) := by
    intro z hz
    by_cases hn : z = 0
    · subst z
      show recipChart (e'.inv s) 0 = (cis α)⁻¹ * recipChart (e.inv s) (cis α * 0)
      rw [mul_zero, recipChart_zero h1, recipChart_zero h0, mul_zero]
    have hw : z ∈ (puncDisc : Set ℂ) := ⟨hz, hn⟩
    show recipChart (e'.inv s) z = (cis α)⁻¹ * recipChart (e.inv s) (cis α * z)
    rw [recipChart_eq h1 hw, recipChart_eq h0 (turn_punc hw), chart_rot he, mul_inv]
  have hderiv : ∀ z ∈ D, deriv R' z = deriv R (cis α * z) := by
    intro z hz
    have hR := differentiableOn_recipChart h0 (N24_5Ray.zero_mem_trace e _)
    have h2 : deriv R' z = deriv (fun w => (cis α)⁻¹ * R (cis α * w)) z :=
      Filter.EventuallyEq.deriv_eq (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq)
    rw [h2, deriv_const_mul_field']
    show (cis α)⁻¹ * deriv (fun w => R (cis α * w)) z = _
    rw [deriv_comp_mul_left, smul_eq_mul, inv_mul_cancel_left₀ (cis_ne α)]
  have hQ (z : ℂ) (hz : z ∈ D) : denQ e' s z = denQ e s (cis α * z) := by
    by_cases hne : z = 0
    · subst z; rw [mul_zero, (denQ_props h1).2.2, (denQ_props h0).2.2]
    have hne' : cis α * z ≠ 0 := mul_ne_zero (cis_ne α) hne
    unfold denQ
    rw [dslope_of_ne _ hne, dslope_of_ne _ hne', slope_def_field, slope_def_field, recipChart_zero h1, recipChart_zero h0]
    simp only [sub_zero]
    show (Real.exp s : ℂ) * (R' z / z) = (Real.exp s : ℂ) * (R (cis α * z) / (cis α * z))
    rw [heq z hz]
    congr 1
    have := cis_ne α
    field_simp
  have hL (z : ℂ) (hz : z ∈ D) : denL e' s z = denL e s (cis α * z) := by
    show (Real.exp s : ℂ) * deriv R' z = (Real.exp s : ℂ) * deriv R (cis α * z)
    rw [hderiv z hz]
  have hm : MapsTo (fun z : ℂ => cis α * z) D D := fun z hz => turn_D hz
  have hmc : ContinuousOn (fun z : ℂ => cis α * z) D := (continuous_const.mul continuous_id).continuousOn
  constructor
  · refine eq_of_exp_eq_on_D (differentiableOn_extDisc h1 (extLog_Q_spec h1).1 (extLog_Q_spec h1).2.1).continuousOn
      ((differentiableOn_extDisc h0 (extLog_Q_spec h0).1 (extLog_Q_spec h0).2.1).continuousOn.comp hmc hm) (fun z hz => ?_)
      (by simp [extQ, extDisc_zero])
    show Complex.exp (extQ e' s z) = Complex.exp (extQ e s (cis α * z))
    rw [exp_extQ_eq h1 hz, exp_extQ_eq h0 (turn_D hz), hQ z hz]
  · refine eq_of_exp_eq_on_D (differentiableOn_extDisc h1 (extLog_L_spec h1).1 (extLog_L_spec h1).2.1).continuousOn
      ((differentiableOn_extDisc h0 (extLog_L_spec h0).1 (extLog_L_spec h0).2.1).continuousOn.comp hmc hm) (fun z hz => ?_)
      (by simp [extL, extDisc_zero])
    show Complex.exp (extL e' s z) = Complex.exp (extL e s (cis α * z))
    rw [exp_extL_eq h1 hz, exp_extL_eq h0 (turn_D hz), hL z hz]

/-- **The correction of the field** in the exterior chart. -/
theorem chartTerm_rot (he : e.generated) (p : Seed) (s : ℝ) {z : ℂ} (hz : z ∈ (puncDisc : Set ℂ)) :
    (rot α e).chartTerm p s (chart ((rot α e).inv s) z) = e.chartTerm p s (chart (e.inv s) (cis α * z)) := by
  have ⟨hq, hl⟩ := ext_logs (α := α) he s
  have hz' := turn_punc (α := α) hz
  have hq' (u : PlaneRay) {v : ℂ} (hv : v ≠ 0) : extQ u s v =
      u.extLog s (fun x => x * u.jCoord s x / Real.exp s) (chart (u.inv s) v) := extDisc_of_ne _ hv
  have hl' (u : PlaneRay) {v : ℂ} (hv : v ≠ 0) : extL u s v =
      u.extLog s (fun x => -x ^ 2 * deriv (u.jCoord s) x / Real.exp s) (chart (u.inv s) v) := extDisc_of_ne _ hv
  simp only [PlaneRay.chartTerm]
  rw [← hq' _ hz.2, ← hl' _ hz.2, ← hq' _ hz'.2, ← hl' _ hz'.2, hq hz.1, hl hz.1]

end IGBlueprint.Lib.N50_2Fin.LowY
