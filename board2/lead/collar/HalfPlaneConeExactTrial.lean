import IGBlueprint.S21Radial
import IGBlueprint.Lib.N35_2Legal
import IGBlueprint.Lib.N21_3Meas
import IGBlueprint.Lib.N21_1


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
end


set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex IGBlueprint
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N72_10
open N21_1

theorem chi_dual_eq_neg {K : ℝ} (hK : 0<K) : chi (dual K)= -chi K := by
  have hs : 0<Real.sqrt K := Real.sqrt_pos.2 hK
  have hsd : Real.sqrt (dual K)=4/Real.sqrt K := by
    unfold dual
    rw [Real.sqrt_div (by norm_num : (0:ℝ)≤16)]
    norm_num
  change 2/Real.sqrt (dual K)-Real.sqrt (dual K)/2= -(2/Real.sqrt K-Real.sqrt K/2)
  rw [hsd]
  field_simp
  ring

theorem half_plane_cone_weight {K α : ℝ} (hK : 0<K) :
    (period (dual K)-2*π*α)/lam K-2=K-6-2*π*α/lam K := by
  have h := chi_dual_eq_neg hK
  have hs : 0<Real.sqrt K := Real.sqrt_pos.2 hK
  unfold period
  rw [h]
  change (2*π*(-(2/Real.sqrt K-Real.sqrt K/2))-2*π*α)/(π/Real.sqrt K)-2 =
    K-6-2*π*α/(π/Real.sqrt K)
  field_simp [hs.ne',Real.pi_ne_zero]
  nlinarith [Real.sq_sqrt hK.le]

theorem one_word_pi_legal {c : ℝ} (hc : -2<c) : (CircleWord.one 0 π c).legal := by
  have hgap (i : (CircleWord.one 0 π c).Idx) : (CircleWord.one 0 π c).gap i=π := by
    have hi : i=⟨0,by simp [CircleWord.one]⟩ := Fin.eq_zero i
    rw [hi]
    change π+2*π*(0:ℤ)-0=π
    simp
  have hρ (i : (CircleWord.one 0 π c).Idx) : (CircleWord.one 0 π c).ρ i=c := by
    have hi : i=⟨0,by simp [CircleWord.one]⟩ := Fin.eq_zero i
    rw [hi]
    rfl
  refine ⟨⟨fun i j _ =>by rw [hgap,hgap],fun i=>by rw [hgap]; exact ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩⟩,?_⟩
  intro x hx
  simp_rw [hgap,hρ]
  change -2<(∑ i : Fin 1, if π≤x then c else 0) ∧ -2<(∑ i : Fin 1, if x≤π then c else 0)
  simp only [Fin.sum_univ_one]
  constructor <;> split <;> linarith

theorem half_plane_cone_bank {K c β x : ℝ} (hK : 0<K) (hx : x∈Ioo 0 π) :
    -((CircleWord.one 0 π c).harmonic K (3*period (dual K)/4+c*lam K/2) (cis x)+
      insertion ((CircleWord.one 0 π c).strength K) (-β) (cis x))=
      -lam K-3*period (dual K)/4+chi (dual K)*x := by
  have hs : 0<Real.sqrt K := Real.sqrt_pos.2 hK
  have hcut : (1-cis x).arg=x/2-π/2 := arg_one_sub_cis ⟨hx.1,by linarith [hx.2,Real.pi_pos]⟩
  have hcut' : (1-cis x*cis (-π)).arg=x/2 := by
    rw [←cis_add]
    have h := A_eq_of (θ:=x+-π) (k:=(-1:ℤ)) (by constructor <;> norm_num <;> linarith [hx.1,hx.2,Real.pi_pos])
    unfold A at h
    rw [h]
    norm_num
    ring
  have harg : (cis x).arg=x := N21_3.arg_cis_of_mem ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩
  have hn : ‖cis x‖=1 := IGBlueprint.Lib.norm_cis x
  have hχ := chi_dual_eq_neg hK
  have hw : (CircleWord.one 0 π c).w=0 := rfl
  have hρ (i : (CircleWord.one 0 π c).Idx) : (CircleWord.one 0 π c).ρ i=c := by
    have hi : i=⟨0,by simp [CircleWord.one]⟩ := Fin.eq_zero i
    rw [hi]
    rfl
  have hv (i : (CircleWord.one 0 π c).Idx) : (CircleWord.one 0 π c).v i=π := by
    have hi : i=⟨0,by simp [CircleWord.one]⟩ := Fin.eq_zero i
    rw [hi]
    rfl
  unfold CircleWord.harmonic CircleWord.strength CircleWord.total insertion
  simp_rw [hw,hρ,hv]
  change -(3*period (dual K)/4+c*(π/Real.sqrt K)/2-
    (0+(∑ i : Fin 1,c*π)/2)/Real.sqrt K-2/Real.sqrt K*(1-cis x*cis (-0)).arg-
    (∑ i : Fin 1,c/Real.sqrt K*(1-cis x*cis (-π)).arg)+
    ((chi K+(2+(∑ i : Fin 1,c))/(2*Real.sqrt K))*(cis x).arg+(-β)*Real.log ‖cis x‖))=
      -(π/Real.sqrt K)-3*period (dual K)/4+chi (dual K)*x
  have hzero : cis 0=1 := by simp [cis]
  simp only [Fin.sum_univ_one,neg_zero,hzero,mul_one,hcut,hcut',harg,hn,Real.log_one,mul_zero,add_zero]
  rw [hχ]
  field_simp [hs.ne']
  ring

end IGBlueprint.Lib.N72_10
end
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint
structure ConeProfile where
  K : ℝ
  r : ℝ
  b : ℝ
  word : Word
  closing : ℝ

namespace ConeProfile

def c (p : ConeProfile) := p.r / lam p.K - 2
def a₀ (p : ConeProfile) := period (dual p.K)/2
def C (p : ConeProfile) := 3*period (dual p.K)/4 + p.c*lam p.K/2

def circular (p : ConeProfile) : CircleWord :=
  ⟨0, p.word.right.map (fun z => (z.1,z.2,0)) ++
    [(p.closing,p.c-p.word.total .left-p.word.total .right,0)] ++
    p.word.left.reverse.map (fun z => (fullTurn+z.1,z.2,0))⟩

def law (p : ConeProfile) := diskK p.K (-p.b) p.C p.circular

end ConeProfile

def halfPlaneCone (K α β : ℝ) : ConeProfile :=
  ⟨K,period (dual K)-2*π*α,β,.bare,π⟩

theorem n72_10 (K α β : ℝ) (hK : 4 < K) (ha : α < chi (dual K)) :
    let p := halfPlaneCone K α β
    let a := p.circular
    p.c = K-6-2*π*α/lam K ∧
    (p.law.map Prod.fst = radial K (-β/Real.sqrt K) a) ∧
    (∀ x ∈ Ioo (0 : ℝ) π,
      -(a.harmonic K p.C (cis x) + insertion (a.strength K) (-β) (cis x)) =
        -lam K - 3*period (dual K)/4 + chi (dual K)*x) ∧
    radial 8 (-1/Real.sqrt 8) (halfPlaneCone 8 0 1).circular ≠
      radial 8 1 (halfPlaneCone 8 0 1).circular := by
  intro p a
  have hK0 : 0<K := by linarith
  have hpc : p.c=(period (dual K)-2*π*α)/lam K-2 := rfl
  have hac : -2<p.c := by
    rw [hpc,sub_eq_add_neg]
    have hl : 0<lam K := div_pos Real.pi_pos (Real.sqrt_pos.2 hK0)
    have hp : 0<period (dual K)-2*π*α := by
      unfold period
      nlinarith [mul_pos (show 0<2*π by positivity) (sub_pos.2 ha)]
    linarith [div_pos hp hl]
  have hzero (s : Side) : Word.bare.total s=0 := by
    cases s <;> rfl
  have haw : a=CircleWord.one 0 π p.c := by
    change p.circular=_
    unfold ConeProfile.circular
    have hw : p.word=Word.bare := rfl
    have hc : p.closing=π := rfl
    rw [hw,hc,hzero,hzero,sub_zero,sub_zero]
    rfl
  have hlegal : a.legal := haw.symm ▸ Lib.N72_10.one_word_pi_legal hac
  have hker : DiskKernels K (-β) p.C (diskK K (-β) p.C) := Classical.epsilon_spec (n21_1 K (-β) p.C hK0).2
  refine ⟨hpc.trans (Lib.N72_10.half_plane_cone_weight hK0), (hker.2 a hlegal.1).1.1, ?_, ?_⟩
  · intro x hx
    rw [haw]
    exact Lib.N72_10.half_plane_cone_bank hK0 hx
  · let p₈ := halfPlaneCone 8 0 1
    have hc : p₈.c=2 := by
      change (period (dual 8)-2*π*0)/lam 8-2=2
      rw [Lib.N72_10.half_plane_cone_weight (by norm_num : 0<(8:ℝ))]
      norm_num
    have hw : p₈.circular=CircleWord.one 0 π p₈.c := by
      unfold ConeProfile.circular
      have hpw : p₈.word=Word.bare := rfl
      have hpc : p₈.closing=π := rfl
      rw [hpw,hpc,hzero,hzero,sub_zero,sub_zero]
      rfl
    change radial 8 (-1/Real.sqrt 8) p₈.circular≠radial 8 1 p₈.circular
    apply Lib.N72_10.radial_ne_of_drift (by norm_num)
    · rw [hw,hc]
      exact Lib.N72_10.one_word_pi_legal (by norm_num)
    · exact ne_of_lt ((div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num : 0<(8:ℝ)))).trans (by norm_num))

end IGBlueprint
#print axioms IGBlueprint.n72_10
