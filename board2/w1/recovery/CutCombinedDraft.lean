import IGBlueprint.Lib.N24_4Prescription
import IGBlueprint.Lib.N21_3GoodGap
import IGBlueprint.Lib.N20_0RecordMeas
import InteractingSLE.Spec.Sec2.RestartMarkov
import IGBlueprint.Lib.N20_0GapInvariant
import IGBlueprint.Lib.N20_0PhaseNoise
import IGBlueprint.Lib.N20_0Sample
import Mathlib.Probability.Independence.Integration

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N20_0 N24_4 QuantumZipper.StrongMarkov

theorem admissible_cont {e : PlaneRay} (he : e.admissible) : e∈planeCont := by
  have hU : Continuous e.U := continuous_iff_continuousAt.2 fun u=>
    ((he.2 (u+1)).1.2.1).continuousAt (Iic_mem_nhds (by linarith))
  have hη : Continuous e.η := N24_5Ray.continuous_eta (fun T=>(he.2 T).1)
  exact ⟨⟨hU,hη⟩,continuous_X_of_admissible he⟩

theorem planeContinuous_eq_of_admissible {e : PlaneRay} (he : e.admissible) : planeContinuous e=e :=
  if_pos (admissible_cont he)

theorem measurable_centerValue (p : Seed) (u : ℝ) : Measurable fun e=>centerValue e p u := by
  have hU := (measurable_pi_apply u).comp measurable_planeU
  have hX := (measurable_pi_apply u).comp measurable_planeX
  simp only [centerValue_explicit,PlaneRay.V]
  fun_prop

def actualNoise (p : Seed) (u : ℝ) (x : PlanePair p) : ℝ :=
  centerValue (planeContinuous x.1) p u-centerValue (planeContinuous x.1) p 0

theorem measurable_actualNoise (p : Seed) (u : ℝ) : Measurable (actualNoise p u) :=
  ((measurable_centerValue p u).sub (measurable_centerValue p 0)).comp
    (measurable_planeContinuous.comp measurable_fst)

theorem continuous_actualNoise (p : Seed) (x : PlanePair p) : Continuous fun u=>actualNoise p u x := by
  have hc := planeContinuous_cont x.1
  have hU : Continuous (planeContinuous x.1).U := hc.1.1
  have hX : Continuous (planeContinuous x.1).X := hc.2
  unfold actualNoise
  simp only [centerValue_explicit,PlaneRay.V]
  fun_prop

theorem actualNoise_zero (p : Seed) (x : PlanePair p) : actualNoise p 0 x=0 := sub_self _

theorem centerValue_view_increment (p : Seed) (e : PlaneRay) (s u : ℝ) :
    centerValue (e.viewedAt s) p u-centerValue (e.viewedAt s) p 0 =
      centerValue e p (s+u)-centerValue e p s := by
  simp only [centerValue_explicit,PlaneRay.V,PlaneRay.viewedAt,zero_add,sub_self,add_zero]
  rw [add_comm u s]
  ring

theorem measurable_fixed_record (p : Seed) (s : ℝ) :
    Measurable (fun e : PlaneRay=>e.record p.ρ s) := by
  have hU := (measurable_pi_apply s).comp measurable_planeU
  have hX := (measurable_pi_apply s).comp measurable_planeX
  have hw : Measurable (fun e : PlaneRay=>e.w s) :=
    (Complex.measurable_arg.comp (N21_2.continuous_cis.measurable.comp hU)).neg
  have hV : Measurable (fun e : PlaneRay=>e.v s) := hw.sub hX
  exact measurable_const.prodMk ((measurable_past s).prodMk ((measurable_reciprocal p.ρ).comp (hw.prodMk hV)))

/-- The bilateral continuous center noise has Brownian increments after
every real cut, independent of the complete marked record at that cut. -/
theorem actualNoise_cut {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (s : ℝ) :
    IsBrownianReal (fun t : ℝ≥0=>fun x=>actualNoise p (s+t) x-actualNoise p s x) J ∧
    IndepFun (fun x : PlanePair p=>x.1.record p.ρ s)
      (fun (x : PlanePair p) (t : ℝ≥0)=>actualNoise p (s+t) x-actualNoise p s x) J := by
  haveI := hJ.1
  let Q := J.map (rescale p s)
  have hQ := prescription_view_admissible hp s hJ
  haveI := hQ.1
  have hT := rescale_preserving hp s J
  obtain ⟨L,hLm,hLc,hLe,hB⟩ := isFilteredBrownianReal_center hQ (N21_2.seed_r_pos hp)
  have hL := ae_center_real_increments hp hQ hLc hLe
  let B (t : ℝ≥0) (y : PlanePair p) := L t y-L 0 y
  let F (y : PlanePair p) := changeRecord (-s) (y.1.record p.ρ 0)
  let G (y : PlanePair p) (t : ℝ≥0) := B t y
  have hG : Measurable G := Measurable.of_eval fun t=>(hLm t).sub (hLm 0)
  have hF0 : Measurable (fun y : PlanePair p=>y.1.record p.ρ 0) := (measurable_fixed_record p 0).comp measurable_fst
  have hF : Measurable F := (measurable_changeRecord (-s)).comp hF0
  have hFm : Measurable[recFiltNN Q p.ρ 0] F :=
    measurable_readSigma Q (measurable_changeRecord (-s)) hF (fun _=>rfl)
  have hi : IndepFun F G Q := by
    have hh := InteractingSLE.Sec2.Restart.indep_future hB 0
    have he : smPath B (fun _=>0)=G := by
      funext y t
      simp [smPath,smShift,B,G]
    rw [he] at hh
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hh hFm.comap_le
  let R (x : PlanePair p) := x.1.record p.ρ s
  let H (x : PlanePair p) (t : ℝ≥0) := actualNoise p (s+t) x-actualNoise p s x
  have hR : Measurable R := (measurable_fixed_record p s).comp measurable_fst
  have hH : Measurable H := Measurable.of_eval fun t=>(measurable_actualNoise p _).sub (measurable_actualNoise p _)
  have heF : F ∘ rescale p s =ᵐ[J] R := by
    filter_upwards [hJ.2.2.1] with x hx
    have hh := record_view (x.1.viewedAt s) (-s) s p.ρ
    rw [show s + -s=0 by ring,undo_viewed hx.1 s] at hh
    exact hh.symm
  have heG : G ∘ rescale p s =ᵐ[J] H := by
    filter_upwards [hJ.2.2.1,hT.quasiMeasurePreserving.ae hL] with x hx hLx
    funext t
    change L t (rescale p s x)-L 0 (rescale p s x)=_
    rw [hLx t t.2]
    change centerValue (x.1.viewedAt s) p t-centerValue (x.1.viewedAt s) p 0=_
    rw [centerValue_view_increment]
    simp [H,actualNoise,planeContinuous_eq_of_admissible hx]
  refine ⟨⟨?_,ae_of_all _ fun x=>((continuous_actualNoise p x).comp
      (continuous_const.add NNReal.continuous_coe)).sub continuous_const⟩,?_⟩
  · refine ⟨fun I=>?_⟩
    have hh := (hB.1.toIsPreBrownianReal.hasLaw I).comp hT.hasLaw
    apply hh.congr
    filter_upwards [heG] with x hx
    exact congrArg I.restrict hx.symm
  · have hh := hi.map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable
    change (J.map (rescale p s)).map (fun y=>(F y,G y))=((J.map (rescale p s)).map F).prod ((J.map (rescale p s)).map G) at hh
    rw [Measure.map_map (hF.prodMk hG) hT.measurable,
      Measure.map_map hF hT.measurable,Measure.map_map hG hT.measurable] at hh
    apply (indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable hH.aemeasurable).2
    convert hh using 1
    · exact Measure.map_congr (heF.prodMk heG).symm
    · rw [Measure.map_congr heF,Measure.map_congr heG]

end IGBlueprint.Lib.N21_3

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N20_0 N24_4 OneRad

theorem ae_actual_gap_cut {p : Seed} (hp : p.good) (hu : uu p≠0)
    {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) (s : ℝ) :
    ∀ᵐ x∂J, GoodGap p.q p.ρ p.μ (x.1.X s)
      (fun t : ℝ≥0=>actualNoise p (s+t) x-actualNoise p s x) (fun t=>x.1.X (s+t)) ∧
      ∀ t : ℝ≥0,x.1.U (s+t)-x.1.U s=
        Real.sqrt p.q*(actualNoise p (s+t) x-actualNoise p s x)+p.q*p.μ*t-
          p.ρ/2*cotInt (fun u=>x.1.X (s+u)) t := by
  have hQ := prescription_view_admissible hp s hJ
  have hT := rescale_preserving hp s J
  obtain ⟨L,_,_,_,hL⟩ := exists_actual_goodGap hp hu hQ
  filter_upwards [hJ.2.2.1,hT.quasiMeasurePreserving.ae hL] with x hx hy
  have hB (t : ℝ≥0) : L t (rescale p s x)-L 0 (rescale p s x)=
      actualNoise p (s+t) x-actualNoise p s x := by
    rw [hy.2.1 t t.2]
    change centerValue (x.1.viewedAt s) p t-centerValue (x.1.viewedAt s) p 0=_
    rw [centerValue_view_increment]
    simp [actualNoise,planeContinuous_eq_of_admissible hx]
  have hG := hy.2.2.1
  rw [show (fun t : ℝ≥0=>L t (rescale p s x)-L 0 (rescale p s x)) = _ from funext hB] at hG
  constructor
  · simpa [rescale,PlaneRay.viewedAt,add_comm] using hG
  · intro t
    have h := hy.2.2.2 t
    rw [hB] at h
    simp only [rescale,PlaneRay.viewedAt,zero_add,sub_self,add_zero] at h
    simp_rw [add_comm (↑t : ℝ) s,add_comm _ s] at h
    linarith only [h]

end IGBlueprint.Lib.N21_3

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N20_0 OneRad

theorem ae_actual_gap_pullback {p : Seed} (hp : p.good) (hu : uu p≠0)
    {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) :
    ∀ᵐ x∂J,x.1.X=entranceGap p.q p.ρ p.μ (actualNoise p) x := by
  haveI := hJ.1
  have hB (n : ℕ) : IsBrownianReal (entranceIncrement (actualNoise p) n) J :=
    (actualNoise_cut hp hJ (-(n:ℝ))).1
  have hG := ae_all_iff.2 fun n : ℕ=>ae_actual_gap_cut hp hu hJ (-(n:ℝ))
  filter_upwards [hG,
    ae_entranceGapApprox_family (q:=p.q) (μ:=p.μ) hp.2 (measurable_actualNoise p) (continuous_actualNoise p) hB,
    ae_entranceGap_uniform (q:=p.q) (μ:=p.μ) hp.2 (measurable_actualNoise p) (continuous_actualNoise p) hB]
    with x hG hFam hConv
  have hY : GapPullbackFamily p.q p.ρ p.μ (fun r=> -actualNoise p r x) (fun _=>x.1.X) := by
    apply gapPullbackFamily_of_starts
    intro n
    have h := OneRad.gapEq_of_goodGap (hG n).1 (by simp)
    convert h using 1
    funext t
    ring
  exact (gapPullback_unique hp.2 hFam hY
    (fun t=>(hConv.2.2 t).tendsto_at (mem_Ici.2 le_rfl)) (fun _=>tendsto_const_nhds)).symm

end IGBlueprint.Lib.N21_3

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N20_0

local instance : Fact (0<fullTurn) := ⟨by unfold fullTurn;positivity⟩

def phaseReal (p : Seed) (e : PlaneRay) (s : ℝ) := e.U s+p.ρ/(p.ρ+2)*e.X s

def phaseCircle (p : Seed) (s : ℝ) (x : PlanePair p) : AddCircle fullTurn :=
  (phaseReal p x.1 s : AddCircle fullTurn)

theorem measurable_phaseCircle (p : Seed) (s : ℝ) : Measurable (phaseCircle p s) := by
  apply AddCircle.measurable_mk'.comp
  unfold phaseReal
  have hU := ((measurable_pi_apply s).comp measurable_planeU).comp
    (measurable_fst : Measurable (Prod.fst : PlanePair p→PlaneRay))
  have hX := ((measurable_pi_apply s).comp measurable_planeX).comp
    (measurable_fst : Measurable (Prod.fst : PlanePair p→PlaneRay))
  exact hU.add (measurable_const.mul hX)

theorem phaseCircle_indep_future {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (s : ℝ) :
    IndepFun (phaseCircle p s)
      (fun (x : PlanePair p) (t : ℝ≥0)=>actualNoise p (s+t) x-actualNoise p s x) J := by
  let F : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord → AddCircle fullTurn := fun z=>
    (((z.2.1 s).1.arg+p.ρ/(p.ρ+2)*(z.2.1 s).2.1):ℝ)
  have hF : Measurable F := by
    apply AddCircle.measurable_mk'.comp
    have h := (measurable_pi_apply s).comp (measurable_fst.comp measurable_snd :
      Measurable (fun z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord=>z.2.1))
    exact (Complex.measurable_arg.comp h.fst).add (measurable_const.mul h.snd.fst)
  have h := (actualNoise_cut hp hJ s).2.comp hF measurable_id
  apply h.congr _ (EventuallyEq.rfl)
  apply Eventually.of_forall
  intro x
  apply coe_eq_of_cis_eq
  simp only [Function.comp_apply,F,PlaneRay.record,PlaneRay.past,min_self,phaseCircle,phaseReal]
  rw [N21_2.cis_add,N21_2.cis_add]
  congr 1
  exact N24_5Scale.cis_fracTurn _

theorem phaseReal_increment {p : Seed} (hp : p.good) {e : PlaneRay} (s t : ℝ) :
    (cc p+uu p)*(phaseReal p e t-phaseReal p e s)=
      centerValue e p t-centerValue e p s-p.b*(t-s) := by
  simp only [phaseReal,centerValue_explicit,PlaneRay.V,cc,uu]
  have hq := (Real.sqrt_pos.2 hp.1).ne'
  have hρ : p.ρ+2≠0 := by linarith [hp.2]
  field_simp [hq,hρ]
  ring

theorem ae_phaseCircle_increment {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (s t : ℝ) :
    ∀ᵐ x∂J,phaseCircle p t x=phaseCircle p s x+
      ((actualNoise p t x-actualNoise p s x-p.b*(t-s))/(cc p+uu p):ℝ) := by
  filter_upwards [hJ.2.2.1] with x hx
  have h := phaseReal_increment hp (e:=x.1) s t
  have hd := (dd_pos p hp).ne'
  have he : phaseReal p x.1 t=phaseReal p x.1 s+
      (actualNoise p t x-actualNoise p s x-p.b*(t-s))/(cc p+uu p) := by
    simp only [actualNoise,planeContinuous_eq_of_admissible hx]
    field_simp [hd]
    linarith only [h]
  unfold phaseCircle
  rw [he,AddCircle.coe_add]

/-- Fourier coefficients of the normalized angular measure. -/
theorem integral_fourier_circleAngleLaw (n : ℤ) (hn : n≠0) :
    (∫ z, fourier n z ∂circleAngleLaw)=0 := by
  let c : AddCircle fullTurn := ((fullTurn/2/n:ℝ):AddCircle fullTurn)
  have h := circleAngleLaw_shift c
  have he := integral_map (μ:=circleAngleLaw) (measurable_id.add_const c).aemeasurable
    (fourier n).continuous.aestronglyMeasurable
  change (∫ y, fourier n y ∂circleAngleLaw.map (fun x=>x+c))=(∫ x, fourier n (x+c) ∂circleAngleLaw) at he
  rw [h] at he
  have hneg : (∫ x, fourier n (x+c) ∂circleAngleLaw)= -(∫ x, fourier n x ∂circleAngleLaw) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ (fourier_add_half_inv_index hn Fact.out))
  rw [hneg] at he
  exact (add_self_eq_zero.1 (by linear_combination he))

end IGBlueprint.Lib.N21_3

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
  have hc : Continuous (fun z : ℝ=>fourier k (((z-b)/d:ℝ):AddCircle fullTurn)) :=
    (fourier k).continuous.comp (AddCircle.continuous_mk'.comp ((continuous_id.sub continuous_const).div_const d))
  rw [hB.integral_comp hc.measurable.aestronglyMeasurable]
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
  rw [← charFun_apply_real,charFun_gaussianReal,norm_mul,Complex.norm_exp,Complex.norm_exp]
  simp only [Complex.zero_re,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,Complex.neg_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
    sub_zero,zero_sub,neg_zero,Real.exp_zero,one_mul]
  congr 1
  push_cast
  ring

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
      change fourier k (phaseCircle p r x+((B x-p.b*n)/d:ℝ))=fourier k (phaseCircle p r x)*fourier k (((B x-p.b*n)/d:ℝ):AddCircle fullTurn)
      simp only [fourier_apply,zsmul_add,toCircle_add,Metric.unitSphere.coe_mul]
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