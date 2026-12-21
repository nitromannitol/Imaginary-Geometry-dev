import IGBlueprint.Lib.N35_2Legal

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE
namespace IGBlueprint.Lib.N72_10
open N35_2 N21_1Pair

/-- At time one the force-compensated angular driver has mean q μ
under the honest infinite-lifetime radial law. -/
theorem radial_compensated_mean {q μ : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.legal) :
    (∫ r : Radial, (r.W 1-a.w+(∑ i : a.Idx, a.ρ i*(r.V i.val 1-a.v i))/2)
      ∂radial q μ a)=q*μ := by
  obtain ⟨e,F,X,B,hS,hL⟩ := Classical.epsilon_spec (exists_radialLaw_all (μ:=μ) hq ha.1)
  haveI := hS.1
  let f (r : Radial) := r.W 1-a.w+(∑ i : a.Idx, a.ρ i*(r.V i.val 1-a.v i))/2
  have hm : Measurable (fun r : Radial => (r.W,r.V,r.life,decide (Continuous r.W ∧ ∀ i,Continuous (r.V i)))) :=
    Measurable.of_comap_le le_rfl
  have hWm : Measurable (fun r : Radial=>r.W 1) := (measurable_pi_apply 1).comp hm.fst
  have hVm (i : a.Idx) : Measurable (fun r : Radial=>r.V i.val 1) :=
    (measurable_pi_apply 1).comp ((measurable_pi_apply i.val).comp hm.snd.fst)
  have hfm : Measurable f := (hWm.sub_const _).add
    ((Finset.measurable_sum _ fun i _ => measurable_const.mul ((hVm i).sub_const _)).div_const 2)
  have he : (fun ω=>f (X ω))=ᵐ[e.law] fun ω=>Real.sqrt q*B 1 ω+q*μ := by
    filter_upwards [hS.2.2.2.2] with ω h
    have htop := life_top_of_legal ha h
    have h1 : ((1:ℝ≥0):ℝ≥0∞)≤(X ω).life := by rw [htop]; exact le_top
    have hh := h.2 1 h1
    have hV (i : a.Idx) : (X ω).V i.val 1-a.v i=cotInt ((X ω).gap a i) 1 := by
      rw [(hh.2.2.1 i).2]; ring
    have hW := hh.2.2.2
    unfold f
    simp_rw [hV]
    rw [hW]
    simp only [NNReal.coe_one,mul_one]
    ring
  have hb := hS.2.2.1.1.toIsPreBrownianReal.hasLaw_eval (1:ℝ≥0)
  have hBm : Measurable (B 1) := (hS.2.2.1.2.1 1).mono (F.le 1) le_rfl
  have hBI : Integrable (B 1) e.law := by
    change Integrable ((fun z : ℝ=>z) ∘ B 1) e.law
    rw [←integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun z : ℝ=>z) (e.law.map (B 1))) hBm.aemeasurable,
      hb.map_eq]
    exact (memLp_id_gaussianReal (μ:=0) (v:=1) 1).integrable le_rfl
  have hB0 : (∫ ω,B 1 ω ∂e.law)=0 := by
    change (∫ ω,id (B 1 ω) ∂e.law)=0
    rw [←integral_map hBm.aemeasurable continuous_id.aestronglyMeasurable,hb.map_eq]
    exact integral_id_gaussianReal
  change ∫ r,f r ∂radial q μ a=q*μ
  have hmap : e.law.map X=radial q μ a := hL.2
  rw [←hmap,integral_map hL.1 hfm.aestronglyMeasurable,integral_congr_ae he,
    integral_add (hBI.const_mul _) (integrable_const _),integral_const_mul,hB0,mul_zero,zero_add]
  simp

theorem radial_ne_of_drift {q μ ν : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.legal) (hμν : μ≠ν) :
    radial q μ a≠radial q ν a := by
  intro he
  have h₁ := radial_compensated_mean (μ:=μ) hq ha
  have h₂ := radial_compensated_mean (μ:=ν) hq ha
  rw [he,h₂] at h₁
  exact hμν (mul_left_cancel₀ hq.ne' h₁.symm)

end IGBlueprint.Lib.N72_10
#print axioms IGBlueprint.Lib.N72_10.radial_ne_of_drift
