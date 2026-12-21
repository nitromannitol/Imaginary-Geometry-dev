import IGBlueprint.Lib.N21_3TwistedMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2

theorem plane_twisted_mean {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (t : ℝ) {M : PlanePair p→PlaneField}
    (hM : ModGreenGiven J (recFilt J p.ρ t) Prod.snd M (fun x=>x.1.outside t))
    (f g : PlaneTest) (hf : mass f=0) (hg : resonant p.r g) :
    J[fun x=>x.2.character g*(Complex.I*(x.2.rep f:ℂ))|recFilt J p.ρ t]=ᵐ[J]
      fun x=>charGaussian (M x g) (greenCov (x.1.outside t) g g)*
        (Complex.I*(M x f:ℂ)-(greenCov (x.1.outside t) f g:ℝ)) := by
  haveI := hJ.1
  have hX := integrable_tested_field_zeroMass hp hJ f hf
  have hZ : Measurable (fun x : PlanePair p=>x.2.character g) :=
    (measurable_character (seed_r_pos hp) hg).comp measurable_snd
  have hZb (x : PlanePair p) : ‖x.2.character g‖≤1 := by
    unfold ModField.character
    rw [IGBlueprint.Lib.norm_cis]
  apply condExp_twisted_mean ((recFilt J p.ρ).le t) hX hZ hZb
    (V:=fun x=>greenCov (x.1.outside t) f f)
  intro ξ
  have hr : resonant p.r (ξ • f+g) := by
    rw [resonant,mass_lin_test,hf,mul_zero,zero_add]
    exact hg
  have he (x : PlanePair p) : x.2.character g*cis (ξ*x.2.rep f)=x.2.character (ξ • f+g) := by
    unfold ModField.character
    rw [← N21_2.cis_add,map_add,map_smul,smul_eq_mul,add_comm]
  refine (condExp_congr_ae (ae_of_all _ he)).trans ((hM.2.2 _ hr).trans ?_)
  filter_upwards [hJ.2.2.1] with x hx
  have he : x.1.generated := fun T=>(hx.2 T).1
  change charGaussian (M x (ξ • f+g)) (greenCov (x.1.outside t) (ξ • (f : ℂ → ℝ)+g) (ξ • (f : ℂ → ℝ)+g)) = _
  rw [plane_greenCov_lin he t f g ξ,map_add,map_smul,smul_eq_mul,add_comm]

theorem plane_test_mean {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (t : ℝ) {M : PlanePair p→PlaneField}
    (hM : ModGreenGiven J (recFilt J p.ρ t) Prod.snd M (fun x=>x.1.outside t))
    (f : PlaneTest) (hf : mass f=0) :
    J[fun x=>x.2.rep f|recFilt J p.ρ t]=ᵐ[J] fun x=>M x f := by
  have hz : resonant p.r (0:PlaneTest) := ⟨0,by simp [mass]⟩
  have h := plane_twisted_mean hp hJ t hM f 0 hf hz
  have hX := integrable_tested_field_zeroMass hp hJ f hf
  have hY : Integrable (fun x=>Complex.I*(x.2.rep f:ℂ)) J :=
    (Complex.ofRealCLM.integrable_comp hX).const_mul _
  have hC1 := ContinuousLinearMap.comp_condExp_comm (m:=recFilt J p.ρ t) hY Complex.imCLM
  have hC0 : (fun x : PlanePair p=>x.2.character (0:PlaneTest)*(Complex.I*(x.2.rep f:ℂ))) =
      fun x=>Complex.I*(x.2.rep f:ℂ) := by funext x;simp [ModField.character,cis]
  rw [hC0] at h
  have he : Complex.imCLM ∘ (fun x : PlanePair p=>Complex.I*(x.2.rep f:ℂ))=fun x=>x.2.rep f := by
    funext x
    simp [Function.comp_def,mul_im]
  filter_upwards [h,hC1,hJ.2.2.1] with x hx hy ha
  rw [he] at hy
  rw [← hy,Function.comp_apply,hx]
  have he : x.1.generated := fun T=>(ha.2 T).1
  have hzero : QuantumZipper.Thm11Asm.covVec (x.1.outside t) (0:PlaneTest)=0 := by
    have h := plane_covVec_linear he t 0 0 0 1 (fun z=>by simp)
    rw [one_smul] at h
    exact add_left_cancel (show QuantumZipper.Thm11Asm.covVec (x.1.outside t) (0:PlaneTest)+QuantumZipper.Thm11Asm.covVec (x.1.outside t) (0:PlaneTest) = QuantumZipper.Thm11Asm.covVec (x.1.outside t) (0:PlaneTest)+0 by rw [add_zero];exact h.symm)
  rw [plane_greenCov_inner he t 0 0,plane_greenCov_inner he t f 0,hzero]
  simp [charGaussian,mul_im]

end IGBlueprint.Lib.N21_3
