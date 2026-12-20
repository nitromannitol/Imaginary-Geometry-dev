import IGBlueprint.Lib.N21_3PhaseNoise

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N20_0

local instance : Fact (0<fullTurn) := ⟨by unfold fullTurn;positivity⟩

theorem norm_integral_fourier_gaussian {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω→ℝ} {v : ℝ≥0} (hB : HasLaw B (gaussianReal 0 v) P)
    (k : ℤ) {d : ℝ} (hd : d≠0) (b : ℝ) :
    ‖∫ x, fourier k (((B x-b)/d:ℝ):AddCircle fullTurn) ∂P‖ =
      Real.exp (-((k:ℝ)/d)^2*(v:ℝ)/2) := by
  have hreal : Continuous (fun z : ℝ=>(z-b)/d) := by fun_prop
  have hcoe : Continuous (fun z : ℝ=>(z:AddCircle fullTurn))  := AddCircle.continuous_mk' fullTurn
  have hc : Continuous (fun z : ℝ=>fourier k (((z-b)/d:ℝ):AddCircle fullTurn)) :=
    (fourier k).continuous.comp (hcoe.comp hreal)
  have hh := hB.integral_comp hc.measurable.aestronglyMeasurable
  simp only [Function.comp_apply] at hh
  rw [hh]
  have he (x : ℝ) : fourier k (((x-b)/d:ℝ):AddCircle fullTurn)=
      Complex.exp (-(((k:ℝ)/d*b:ℝ):ℂ)*Complex.I)*
        Complex.exp ((((k:ℝ)/d:ℝ):ℂ)*x*Complex.I) := by
    rw [fourier_coe_apply,← Complex.exp_add]
    congr 1
    unfold fullTurn
    push_cast
    field_simp [hd,Real.pi_ne_zero]
    ring
  simp_rw [he,integral_const_mul]
  rw [← charFun_apply_real,charFun_gaussianReal,norm_mul]
  have hphase : ‖Complex.exp (-(((k:ℝ)/d*b:ℝ):ℂ)*Complex.I)‖=1 := by
    rw [← Complex.ofReal_neg]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hphase,one_mul,Complex.norm_exp]
  congr 1
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,zero_sub]
  have heq : -((v:ℂ)*(((k:ℝ)/d:ℝ):ℂ)^2/2) =
      (((-((k:ℝ)/d)^2*(v:ℝ)/2:ℝ)):ℂ) := by
    push_cast
    ring
  rw [heq,Complex.ofReal_re]

theorem phaseCircle_uniform {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (s : ℝ) :
    J.map (phaseCircle p s)=circleAngleLaw := by
  haveI := hJ.1
  haveI := circleAngleLaw_probability
  haveI : IsProbabilityMeasure (J.map (phaseCircle p s)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_phaseCircle p s).aemeasurable).2 hJ.1
  apply measure_eq_of_fourier
  intro k
  by_cases hk : k=0
  · subst k
    simp [fourier_zero]
  rw [integral_fourier_circleAngleLaw k hk,integral_map (measurable_phaseCircle p s).aemeasurable
    (fourier k).continuous.aestronglyMeasurable]
  let d := cc p+uu p
  have hd : 0<d := dd_pos p hp
  let f := fun x=>fourier k (phaseCircle p s x)
  have hbound (n : ℕ) : ‖∫ x,f x ∂J‖ ≤ Real.exp (-((k:ℝ)/d)^2*(n:ℝ)/2) := by
    let r := s-(n:ℝ)
    let B (x : PlanePair p) := actualNoise p s x-actualNoise p r x
    let Z (x : PlanePair p) := fourier k (phaseCircle p r x)
    let W (x : PlanePair p) := fourier k (((B x-p.b*n)/d:ℝ):AddCircle fullTurn)
    have hB : HasLaw B (gaussianReal 0 (n:ℝ≥0)) J := by
      have h := (actualNoise_cut hp hJ r).1.toIsPreBrownianReal.hasLaw_eval (n:ℝ≥0)
      simpa only [r,NNReal.coe_natCast,sub_add_cancel] using h
    have hI : IndepFun Z W J := by
      have h := phaseCircle_indep_future hp hJ r
      have hm : Measurable (fun g : ℝ≥0→ℝ=>fourier k (((g n-p.b*n)/d:ℝ):AddCircle fullTurn)) :=
        (fourier k).continuous.measurable.comp (AddCircle.measurable_mk'.comp
          (((measurable_pi_apply (X:=fun _ : ℝ≥0=>ℝ) (n:ℝ≥0)).sub_const (p.b*(n:ℝ))).div_const d))
      have hh := h.comp (fourier k).continuous.measurable hm
      simpa only [Function.comp_def,r,NNReal.coe_natCast,sub_add_cancel,Z,W,B] using hh
    have hZ : Measurable Z := (fourier k).continuous.measurable.comp (measurable_phaseCircle p r)
    have hW : Measurable W := (fourier k).continuous.measurable.comp (AddCircle.measurable_mk'.comp
      ((((measurable_actualNoise p s).sub (measurable_actualNoise p r)).sub_const _).div_const d))
    have he : ∫ x,f x ∂J=∫ x,Z x*W x ∂J := by
      apply integral_congr_ae
      filter_upwards [ae_phaseCircle_increment hp hJ r s] with x hx
      have hsr : s-r=(n:ℝ) := by unfold r;ring
      simp only [hsr] at hx
      rw [show f x= fourier k (phaseCircle p s x) from rfl,hx]
      change fourier k (phaseCircle p r x+(((B x-p.b*n)/d:ℝ):AddCircle fullTurn))=fourier k (phaseCircle p r x)*fourier k (((B x-p.b*n)/d:ℝ):AddCircle fullTurn)
      simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
    rw [he,hI.integral_fun_mul_eq_mul_integral hZ.aestronglyMeasurable hW.aestronglyMeasurable,norm_mul]
    have hZb : ‖∫ x,Z x ∂J‖≤1 := by
      simpa using (norm_integral_le_of_norm_le_const (μ:=J) (C:=1) (f:=Z) (ae_of_all _ fun x=>by simp [Z,fourier_apply]))
    have hWb := norm_integral_fourier_gaussian hB k hd.ne' (p.b*n)
    change ‖∫ x,W x ∂J‖=_ at hWb
    rw [hWb,NNReal.coe_natCast]
    exact (mul_le_mul_of_nonneg_right hZb (Real.exp_pos _).le).trans_eq (one_mul _)
  have hk' : (k:ℝ)/d≠0 := div_ne_zero (Int.cast_ne_zero.2 hk) hd.ne'
  have hc : 0<((k:ℝ)/d)^2/2 := by positivity
  have ht : Tendsto (fun n : ℕ=>Real.exp (-((k:ℝ)/d)^2*(n:ℝ)/2)) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop_of_neg
      (show -((k:ℝ)/d)^2/2<0 by linarith))
    apply hh.congr'
    exact Eventually.of_forall fun n=>by simp only [Function.comp_apply];congr 1 <;> ring
  exact norm_eq_zero.1 (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall hbound)) (norm_nonneg _))

end IGBlueprint.Lib.N21_3
