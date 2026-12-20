import IGBlueprint.Lib.N22_1ExteriorMeanEnergy
import IGBlueprint.Lib.N30_2ExteriorCutoff
import IGBlueprint.Lib.N22_1TraceAdmissible

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3 N30_2ExteriorCutoff

/-- The actual whole-plane bank mean, cut off near its compact trace,
extends to a globally smooth bounded finite-energy function. It equals
the original mean on the entire exterior of the chosen neighborhood. -/
theorem exists_exterior_mean_energy {e : PlaneRay} {s : ℝ} (p : Seed)
    (hK : IsCompact (e.trace s)) (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (hb : e.hasBanks p s) {O : Window} (hO : Bornology.IsBounded (points O))
    (hKO : e.trace s⊆points O) :
    ∃ f : ℂ→ℝ,smooth f ∧ tsupport f⊆e.outside s ∧
      EqOn f (e.mean p s) (points O)ᶜ ∧
      (∃ C : ℝ,0≤C ∧ ∀ z,|f z|≤C) ∧ Integrable (fun z=>‖fderiv ℝ f z‖^2) := by
  obtain ⟨χ⟩ := exists_exterior_cutoff hK O.isOpen hKO
  let f := fun z=>χ.ψ z*e.mean p s z
  have hfsup : tsupport f⊆e.outside s := by
    exact tsupport_mul_subset_left.trans (χ.supported.trans (compl_subset_compl.2 (χ.inside.trans interior_subset)))
  have hfs : smooth f := by
    apply contDiff_iff_contDiffAt.2
    intro z
    by_cases hz : z∈tsupport χ.ψ
    · have hzo : z∈e.outside s := (χ.supported.trans (compl_subset_compl.2 (χ.inside.trans interior_subset))) hz
      exact χ.smooth.contDiffAt.mul ((_root_.HarmonicAt.analyticAt (hb.1 z hzo)).contDiffAt)
    · have he : f=ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport χ.ψ).isOpen_compl.mem_nhds hz] with w hw
        simp [f,image_eq_zero_of_notMem_tsupport hw]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hfo : EqOn f (e.mean p s) (points O)ᶜ := by
    intro z hz
    simp [f,χ.outside hz]
  obtain ⟨R0,hR0⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  let R1 := max R0 1
  have hR1 : 0<R1 := zero_lt_one.trans_le (le_max_right _ _)
  have hR1K : e.trace s⊆closedBall (0:ℂ) R1 := hR0.trans (closedBall_subset_closedBall (le_max_left _ _))
  let V : Window := ⟨ball 0 (R1⁻¹/2),isOpen_ball⟩
  let W : Window := ⟨recipChart (e.inv s) '' ball 0 1,isOpen_recipImage hf⟩
  have hV : insideCompactly V W := by
    have he : closure (points V)=closedBall 0 (R1⁻¹/2) := closure_ball (0:ℂ) (by positivity : R1⁻¹/2≠0)
    unfold insideCompactly
    rw [he]
    exact ⟨isCompact_closedBall _ _,(closedBall_subset_ball (by linarith [inv_pos.2 hR1] : R1⁻¹/2<R1⁻¹)).trans (recipBall_of_trace_subset hR1 hR1K hf)⟩
  obtain ⟨g,hg,hgEq⟩ := N25_2.exists_cutoff hV.1 hV.2 (harmonicOnNhd_meanRecip hf p)
  obtain ⟨R2,hR2⟩ := hO.subset_closedBall (0:ℂ)
  let R := max (max R2 (2*R1)) 1
  have hR : 0<R := zero_lt_one.trans_le (le_max_right _ _)
  have hR2' : R2≤R := (le_max_left _ _).trans (le_max_left _ _)
  have hR1' : 2*R1≤R := (le_max_right _ _).trans (le_max_left _ _)
  have hG (z : ℂ) (hz : R<‖z‖) : f z=g z⁻¹ := by
    have hz0 : z≠0 := by intro h;rw [h,norm_zero] at hz;linarith
    have hzo : z∈(points O)ᶜ := fun h=>not_lt_of_ge ((mem_closedBall_zero_iff.1 (hR2 h)).trans hR2') hz
    have hzV : z⁻¹∈points V := by
      change z⁻¹∈ball 0 (R1⁻¹/2)
      rw [mem_ball_zero_iff,norm_inv,show R1⁻¹/2=(2*R1)⁻¹ by field_simp]
      exact (inv_lt_inv₀ (norm_pos_iff.2 hz0) (by positivity : 0<2*R1)).2 (hR1'.trans_lt hz)
    have hzW : z⁻¹∈points W := hV.2 (subset_closure hzV)
    have hx : z∈e.exterior s := by
      simpa only [inv_inv] using inv_mem_exterior hf hzW (inv_ne_zero hz0)
    rw [hfo hzo,hgEq _ hzV,PlaneRay.mean,if_pos hx]
    simpa [Function.comp_apply,inv_inv] using extMean_inv_eq hf p hzW (inv_ne_zero hz0)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hfs.continuous.continuousOn
  obtain ⟨A,hA⟩ := hg.2.1.exists_bound_of_continuous hg.1.continuous
  let C := max (max A B) 0
  refine ⟨f,hfs,hfsup,hfo,⟨C,le_max_right _ _,?_⟩,integrable_gradient_sq_of_reciprocal hfs hg.1 hg.2.1 hR hG⟩
  intro z
  rw [←Real.norm_eq_abs]
  by_cases hz : ‖z‖≤R
  · exact (hB z (mem_closedBall_zero_iff.2 hz)).trans ((le_max_right _ _).trans (le_max_left _ _))
  · rw [hG z (lt_of_not_ge hz)]
    exact (hA _).trans ((le_max_left _ _).trans (le_max_left _ _))

end IGBlueprint.Lib.N22_1
