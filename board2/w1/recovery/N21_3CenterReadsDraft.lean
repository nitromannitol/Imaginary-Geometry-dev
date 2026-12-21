import IGBlueprint.Lib.N21_3CenterBr
import IGBlueprint.Lib.N21_2PlaneCovVec

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib QuantumZipper.CA.Koebe

theorem resonant_variance_read {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    (t : ℝ) (φ : PlaneTest) (hφ : resonant p.r φ) :
    AEStronglyMeasurable[recFilt J p.ρ t] (fun x=>greenCov (x.1.outside t) φ φ) J := by
  obtain ⟨M,hM,hχ⟩ := exists_charMart J hJ
  let f (x : PlanePair p) := J[fun x : PlanePair p=>x.2.character φ|recFilt J p.ρ t] x
  have hm : StronglyMeasurable[recFilt J p.ρ t] f := stronglyMeasurable_condExp
  have he : (fun x=>greenCov (x.1.outside t) φ φ)=ᵐ[J] fun x=> -2*Real.log ‖f x‖ := by
    filter_upwards [(hχ φ hφ).2 t] with x hx
    change _= -2*Real.log ‖f x‖
    rw [show f x=charGaussian (M t x φ) (greenCov (x.1.outside t) φ φ) from hx,
      norm_charGaussian_cm,Real.log_exp]
    ring
  have hmg : StronglyMeasurable[recFilt J p.ρ t] (fun x=> -2*Real.log ‖f x‖) := by
    letI := recFilt J p.ρ t
    exact (measurable_const.mul (Real.measurable_log.comp hm.measurable.norm)).stronglyMeasurable
  exact hmg.aestronglyMeasurable.congr he.symm

theorem plane_center_cross_reads {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    {δ T : ℝ} (hδ : δ < koebeCovConst*Real.exp (-T))
    (b ψ : LQGMetric.TestOn puncPlane) (hbm : ∫ z,b z=0) (hψ : ∫ z,ψ z=1)
    (hbs : ∀ x,δ<‖x‖→b x=0) (hψs : ∀ x,δ<‖x‖→ψ x=0)
    {w : ℝ} (hw : w≠0) (hres : ∃ k : ℤ,p.r*w=2*π*(k:ℝ)) {t : ℝ} (ht : t≤T) :
    AEStronglyMeasurable[recFilt J p.ρ t] (fun x=>planeVar x.1 t ψ) J ∧
      AEStronglyMeasurable[recFilt J p.ρ t] (fun x=>planeCross x.1 t b ψ) J := by
  obtain ⟨k,hk⟩ := hres
  have hres₀ : resonant p.r (planeTest ((0:ℝ) • b+w • ψ)) := ⟨k,by rw [mass_planeTest,integral_lin_test,hbm,hψ,← hk];ring⟩
  have hres₁ : resonant p.r (planeTest ((1:ℝ) • b+w • ψ)) := ⟨k,by rw [mass_planeTest,integral_lin_test,hbm,hψ,← hk];ring⟩
  have hres₂ : resonant p.r (planeTest ((-1:ℝ) • b+w • ψ)) := ⟨k,by rw [mass_planeTest,integral_lin_test,hbm,hψ,← hk];ring⟩
  have h₀ := resonant_variance_read hJ t _ hres₀
  have h₁ := resonant_variance_read hJ t _ hres₁
  have h₂ := resonant_variance_read hJ t _ hres₂
  have hlin (a : ℝ) : ∀ᵐ x∂J,planeVar x.1 t (a • b+w • ψ)=a^2*planeVar x.1 t b+2*a*w*planeCross x.1 t b ψ+w^2*planeVar x.1 t ψ := by
    filter_upwards [hJ.2.2.1] with x he
    have hB := closedBall_subset_of_le he hδ ht
    have hsupp : ∀ {h : LQGMetric.TestOn puncPlane},(∀ x,δ<‖x‖→h x=0)→tsupport h⊆recipChart (x.1.inv t) '' Metric.ball 0 1 :=
      fun hh=>(tsupport_subset_closedBall (z:=0) fun y hy=>hh y (by rwa [sub_zero] at hy)).trans hB
    exact planeVar_lin (reciprocalDisk_inv he t) (isClosed_trace_of_admissible he t) b ψ (hsupp hbs) (hsupp hψs) a w
  have hb : AEStronglyMeasurable[recFilt J p.ρ t] (fun x=>planeVar x.1 t ((0:ℝ) • b+w • ψ)/w^2) J := by
    simpa only [div_eq_mul_inv,planeVar,Pi.mul_def,Pi.sub_def] using h₀.mul (show AEStronglyMeasurable[recFilt J p.ρ t] (fun _ : PlanePair p=>(w^2)⁻¹) J from aestronglyMeasurable_const)
  have hc : AEStronglyMeasurable[recFilt J p.ρ t] (fun x=>(planeVar x.1 t ((1:ℝ) • b+w • ψ)-planeVar x.1 t ((-1:ℝ) • b+w • ψ))/(4*w)) J := by
    simpa only [div_eq_mul_inv,planeVar,Pi.mul_def,Pi.sub_def] using (h₁.sub h₂).mul (show AEStronglyMeasurable[recFilt J p.ρ t] (fun _ : PlanePair p=>(4*w)⁻¹) J from aestronglyMeasurable_const)
  constructor
  · apply hb.congr
    filter_upwards [hlin 0] with x hx
    rw [hx]
    field_simp
    ring
  · apply hc.congr
    filter_upwards [hlin 1,hlin (-1)] with x hx hy
    rw [hx,hy]
    field_simp
    ring

end IGBlueprint.Lib.N21_3
