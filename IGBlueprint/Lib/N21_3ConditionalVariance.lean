import IGBlueprint.Lib.N21_3PlaneTwistedMean
import IGBlueprint.Lib.N21_2ConditionalGaussian
import IGBlueprint.Lib.N21_3ProtectedReads

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2

theorem tested_field_memLp {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (f : PlaneTest) (hf : mass f=0) :
    MemLp (fun x : PlanePair p=>x.2.rep f) 2 J := by
  have hl := tested_field_zeroMass_law hp hJ f hf
  exact hl.memLp (memLp_id_gaussianReal (μ:=0) (v:=(planeCov f f).toNNReal) 2)

theorem scalar_cond_gaussian {p : Seed} (hp : p.good) {J : Measure (PlanePair p)} [IsProbabilityMeasure J]
    (hJ : PlanePrescription p J) (t : ℝ) (f : PlaneTest) (hf : mass f=0)
    {M : PlanePair p→PlaneField}
    (hM : ModGreenGiven J (recFilt J p.ρ t) Prod.snd M (fun x=>x.1.outside t)) :
    ∀ᵐ x∂J,condDistrib (fun y : PlanePair p=>y.2.rep f) (fun y=>y.1.record p.ρ t) J (x.1.record p.ρ t)=
      gaussianReal (M x f) (greenCov (x.1.outside t) f f).toNNReal := by
  haveI := hJ.1
  let R (x : PlanePair p) := x.1.record p.ρ t
  let X (x : PlanePair p) := x.2.rep f
  have hR : Measurable R := (measurable_fixed_record p t).comp measurable_fst
  have hX : Measurable X := (LQGMetric.measurable_distOn_apply f).comp
    ((measurable_rep (seed_r_pos hp)).comp measurable_snd)
  have hChar (q : ℚ) : ∀ᵐ x∂J,
      (∫ y,cis ((q:ℝ)*y) ∂condDistrib X R J (R x))=
        charGaussian ((q:ℝ)*M x f) ((q:ℝ)^2*greenCov (x.1.outside t) f f) := by
    have hr : resonant p.r ((q:ℝ) • f) := by
      refine ⟨0,?_⟩
      rw [mass_eq,map_smul,smul_eq_mul,← mass_eq,hf,mul_zero,mul_zero,Int.cast_zero,mul_zero]
    have hcm := N21_2.continuous_cis.measurable.comp (measurable_const.mul measurable_id : Measurable (fun y : ℝ=>(q:ℝ)*y))
    have hEq : (fun x : PlanePair p=>cis ((q:ℝ)*X x))=fun x=>x.2.character ((q:ℝ) • f) := by
      funext x
      simp [X,ModField.character,map_smul,smul_eq_mul]
    have hC := condExp_readSigma_condDistrib (P:=J) hR hX.aemeasurable hcm (fun _=>(norm_cis _).le)
    change J[(fun x=>cis ((q:ℝ)*X x))|recFilt J p.ρ t]=ᵐ[J] _ at hC
    rw [hEq] at hC
    filter_upwards [hC.symm.trans (hM.2.2 _ hr),hJ.2.2.1] with x hx ha
    change (∫ y,cis ((q:ℝ)*y) ∂condDistrib X R J (R x))=charGaussian (M x ((q:ℝ) • f)) (greenCov (x.1.outside t) ((q:ℝ) • f:PlaneTest) ((q:ℝ) • f:PlaneTest)) at hx
    rw [hx,map_smul,smul_eq_mul]
    have he : x.1.generated := fun T=>(ha.2 T).1
    have hV : greenCov (x.1.outside t) (((q:ℝ) • f):PlaneTest) (((q:ℝ) • f):PlaneTest)=
        (q:ℝ)^2*greenCov (x.1.outside t) f f := by
      rw [plane_greenCov_inner he t _ _,plane_greenCov_inner he t f f]
      have hlin := plane_covVec_linear he t f f ((q:ℝ) • f) ((q:ℝ)-1) (fun z=>by change (q:ℝ)*f z=((q:ℝ)-1)*f z+f z;ring)
      rw [hlin]
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
      ring
    rw [hV]
  filter_upwards [ae_all_iff.2 hChar,hJ.2.2.1] with x hx ha
  have he : x.1.generated := fun T=>(ha.2 T).1
  have hV : 0≤greenCov (x.1.outside t) f f := by rw [plane_greenCov_inner he t f f];exact real_inner_self_nonneg
  have hh := gaussian_of_rational_chars (μ:=condDistrib X R J (R x)) measurable_id (M x f) _ hV hx
  rwa [Measure.map_id] at hh

theorem gaussian_second_moment (m : ℝ) (v : ℝ≥0) :
    ∫ y,y^2 ∂gaussianReal m v=m^2+(v:ℝ) := by
  have h := variance_eq_sub (μ:=gaussianReal m v) (memLp_id_gaussianReal (μ:=m) (v:=v) 2)
  change Var[(fun x : ℝ=>x); gaussianReal m v]=(∫ x,x^2 ∂gaussianReal m v)-(∫ x,x ∂gaussianReal m v)^2 at h
  rw [variance_fun_id_gaussianReal,integral_id_gaussianReal] at h
  change (v:ℝ)=(∫ x,x^2 ∂gaussianReal m v)-m^2 at h
  linarith

theorem plane_second_moment {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (t : ℝ) (f : PlaneTest) (hf : mass f=0) :
    let X := fun x : PlanePair p=>x.2.rep f
    let M := J[X|recFilt J p.ρ t]
    (∀ᵐ x∂J,J[fun y=>X y^2|recFilt J p.ρ t] x=M x^2+greenCov (x.1.outside t) f f) ∧
      Integrable (fun x=>greenCov (x.1.outside t) f f) J ∧
      (∫ x,X x^2 ∂J)=(∫ x,M x^2 ∂J)+∫ x,greenCov (x.1.outside t) f f ∂J := by
  intro X M
  haveI := hJ.1
  let R (x : PlanePair p) := x.1.record p.ρ t
  have hR : Measurable R := (measurable_fixed_record p t).comp measurable_fst
  have hX : Measurable X := (LQGMetric.measurable_distOn_apply f).comp
    ((measurable_rep (seed_r_pos hp)).comp measurable_snd)
  have hXi := (tested_field_memLp hp hJ f hf).integrable_sq
  have hM2 : Integrable (fun x=>M x^2) J := ((tested_field_memLp hp hJ f hf).condExp (m:=recFilt J p.ρ t) (by norm_num)).integrable_sq
  obtain ⟨L,hL,_⟩ := exists_charMart J hJ
  have hG := scalar_cond_gaussian hp hJ t f hf (hL t).2
  have hMean := plane_test_mean hp hJ t (hL t).2 f hf
  have hCE := condExp_ae_eq_integral_condDistrib hR hX.aemeasurable
    ((continuous_id.pow 2).stronglyMeasurable) hXi
  have hC : J[fun y=>X y^2|recFilt J p.ρ t]=ᵐ[J] fun x=>∫ y,y^2 ∂condDistrib X R J (R x) :=
    (condExp_read_eq_observed hR hXi).trans hCE
  have he : ∀ᵐ x∂J,J[fun y=>X y^2|recFilt J p.ρ t] x=M x^2+greenCov (x.1.outside t) f f := by
    filter_upwards [hC,hG,hMean,hJ.2.2.1] with x hx hy hz ha
    change _=(M x)^2+_
    have hV : 0≤greenCov (x.1.outside t) f f := by
      rw [plane_greenCov_inner (fun T=>(ha.2 T).1) t f f]
      exact real_inner_self_nonneg
    change (condDistrib X R J (R x))=_ at hy
    rw [hx,hy,gaussian_second_moment,Real.coe_toNNReal _ hV,show M x=L t x f from hz]
  have hVi : Integrable (fun x=>greenCov (x.1.outside t) f f) J :=
    ((integrable_condExp (μ:=J) (m:=recFilt J p.ρ t) (f:=fun y=>X y^2)).sub hM2).congr (he.mono fun x hx=>by simp only [Pi.sub_apply,hx];ring)
  refine ⟨he,hVi,?_⟩
  have he' : J[fun y=>X y^2|recFilt J p.ρ t]=ᵐ[J] fun x=>M x^2+greenCov (x.1.outside t) f f := he
  rw [← integral_add hM2 hVi,integral_congr_ae he'.symm,integral_condExp ((recFilt J p.ρ).le t)]

end IGBlueprint.Lib.N21_3
