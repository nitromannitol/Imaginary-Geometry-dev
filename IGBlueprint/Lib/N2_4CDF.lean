import IGBlueprint.Lib.N2_4CDFLimit
import IGBlueprint.Lib.N2_4GapStage
import IGBlueprint.Lib.N2_4Law

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N2_4
open InteractingSLE InteractingSLE.Aux25 InteractingSLE.MartChar.RealFlow
open IGBlueprint IGBlueprint.Lib.N2_4Gap IGBlueprint.Lib.N2_4Law IGBlueprint.Lib.N2_6

/-- The decreasing substitution sends the upper end of the ratio interval
to zero in the normalized physical coordinate. -/
theorem scale_tail_kernel {q ρ x y : ℝ} (hq : 0 < q) (hx : 0 < x) (hxy : x < y) :
    (∫ t in (x/y)..1, scaleDens (2*(2+ρ)/q) (2*(4+ρ-q)/q) t) =
      ∫ u in (0 : ℝ)..x⁻¹*(y-x), kern q ρ u := by
  let α := 2*(2+ρ)/q
  let β := 2*(4+ρ-q)/q
  let L := x⁻¹*(y-x)
  have hL : 0 < L := mul_pos (inv_pos.2 hx) (sub_pos.2 hxy)
  let f (u : ℝ) := (1+u)⁻¹
  let g (u : ℝ) := -((1+u)^2)⁻¹
  have hf : ContinuousOn f (uIcc 0 L) := by
    rw [uIcc_of_le hL.le]
    exact (continuousOn_const.add continuousOn_id).inv₀ fun u hu => by change 1 + u ≠ 0; linarith [hu.1]
  have hd (u : ℝ) (hu : u ∈ Ioo (min 0 L) (max 0 L)) : HasDerivAt f (g u) u := by
    rw [min_eq_left hL.le,max_eq_right hL.le] at hu
    simpa [f,g,div_eq_mul_inv] using!
      (((hasDerivAt_id' u).const_add (1 : ℝ)).inv (by linarith [hu.1]))
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := scaleDens α β) hf hd (fun u _ => neg_nonpos.2 (by positivity))
  have hy := hx.trans hxy
  have hfl : f L = x/y := by
    have h : 1 + L = y/x := by unfold L; field_simp; ring
    unfold f; rw [h,inv_div]
  rw [hfl,show f 0 = 1 by simp [f]] at he
  rw [intervalIntegral.integral_symm,← he,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_ae
  refine .of_forall fun u hu => ?_
  rw [uIoc_of_le hL.le] at hu
  have hu' := hu.1
  have hu1 : 0 < 1 + u := by linarith
  have hβ : aexp q ρ - 1 = β := by unfold aexp crit β; field_simp; ring
  have hexp : α + (-β) + (-2) = -(4/q) := by unfold α β; field_simp; ring
  have hrem : 1 - f u = u * (1 + u)⁻¹ := by unfold f; field_simp; ring
  rw [Function.comp_apply,scaleDens,hrem,kern,hβ,Real.mul_rpow hu'.le (by positivity)]
  unfold f g
  rw [← Real.rpow_neg_eq_inv_rpow,neg_neg,← Real.rpow_neg_eq_inv_rpow,
    ← Real.rpow_two,← Real.rpow_neg hu1.le,← hexp,
    Real.rpow_add hu1,Real.rpow_add hu1]
  ring

theorem exposure_cdf {q ρ x : ℝ} (hq : 0 < q) (hx : 0 < x) (h1 : crit q < ρ)
    (h2 : ρ < avoid q) (e : Experiment) (X : e.space → Stage) (hR : Runs q (w1 x ρ) e.law X) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, x < y →
      e.law {ω | ∃ t, (X ω).toDrive.contact .right 0 t ∧ (X ω).toDrive.exposed y t} =
        ENNReal.ofReal (c * ∫ u in (0 : ℝ)..x⁻¹ * (y - x), kern q ρ u) := by
  let α := 2*(2+ρ)/q
  let β := 2*(4+ρ-q)/q
  have hα : α < 1 := (div_lt_iff₀ hq).2 (by unfold avoid at h2; linarith)
  have hβ : -1 < β := (lt_div_iff₀ hq).2 (by unfold crit at h1; linarith)
  refine ⟨(scaleMass α β)⁻¹,inv_pos.2 (scaleMass_pos hβ),fun y hxy => ?_⟩
  let E := {ω | ∃ t, (X ω).toDrive.contact .right 0 t ∧ (X ω).toDrive.exposed y t}
  let τ (ω : e.space) : ℝ≥0 := (N2_7Life.sig x hx (X ω).W).toNNReal
  let u (ω : e.space) := gapF ((X ω).V .right 0) (X ω).W
  let v (ω : e.space) := cflow (fun s : ℝ => (X ω).W s.toNNReal) y
  obtain ⟨G,B,hB,hBc,hB0,hc,hpaths⟩ := coupledGaps hq h2 hx hxy hR
  haveI := hB.isProbabilityMeasure'
  have hu : ∀ᵐ ω ∂e.law, Continuous (fun t : ℝ≥0 => u ω t) ∧ u ω (τ ω) = 0 := by
    filter_upwards [hc,hR.2.2] with ω hh hf
    refine ⟨(N2_7Life.continuous_gapF (hf.1.2.1 .right 0) hf.1.1).comp NNReal.continuous_coe,?_⟩
    change (X ω).V .right 0 (τ ω : ℝ).toNNReal - (X ω).W (τ ω : ℝ).toNNReal = 0
    rw [Real.toNNReal_coe]
    exact sub_eq_zero.2 hh.2.1
  have he : ∀ᵐ ω ∂e.law, ω ∈ E ↔ ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ≥0, t < τ ω →
      d ≤ v ω t - u ω t := by
    filter_upwards [hc,ae_exposed_iff_gap hx hR] with ω hc' hI
    have he' : ω ∈ E ↔ (X ω).toDrive.exposed y (τ ω) := by
      refine ⟨?_,fun h => ⟨τ ω,hc',h⟩⟩
      rintro ⟨t,ht,hy⟩
      have et : t = τ ω := N2_4Swallow.contact_unique ht hc'
      rwa [← et]
    rw [he',hI _ hc' y hxy]
    have hdiff (t : ℝ≥0) :
        gImg (fun s : ℝ => (X ω).W s.toNNReal) y t - (X ω).V .right 0 t =
          v ω t - u ω t := by
      simp only [v,u,gImg,gapF,Real.toNNReal_coe]
      ring
    simp only [hdiff,τ]
  have hr : x/y ∈ Ioo 0 1 :=
    ⟨div_pos hx (hx.trans hxy),(div_lt_one (hx.trans hxy)).2 hxy⟩
  rw [← scale_tail_kernel hq hx hxy,← mass_sub_eq hα hβ hr,← div_eq_inv_mul]
  exact separated_prob hα hβ hr (fun _ ha ha₀ hA =>
    measure_collapse_le hB hBc hB0 hq (Real.sq_sqrt hq.le) hx hxy hα
      (hpaths.mono fun _ h => h.1) (hpaths.mono fun _ h => h.2) he ha ha₀ hA)
    (fun _ hb hA => measure_separated_le hB hBc hB0 hq (Real.sq_sqrt hq.le) hx hxy hα hβ
      (hpaths.mono fun _ h => h.1) (hpaths.mono fun _ h => h.2) he hu hb hA)

end IGBlueprint.Lib.N2_4
