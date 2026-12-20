import IGBlueprint.Lib.N21_3MeanUnique
import IGBlueprint.Lib.N21_3ConditionalVariance

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2

theorem condExp_eq_of_sq_integrals {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {X : Ω→ℝ} (hX : MemLp X 2 P)
    (he : (∫ x,X x^2 ∂P)=∫ x,(P[X|G] x)^2 ∂P) :
    X=ᵐ[P] P[X|G] := by
  let M := P[X|G]
  have hM : MemLp M 2 P := hX.condExp (by norm_num)
  have hMi := hM.integrable (by norm_num)
  have hXi := hX.integrable (by norm_num)
  have hXM : Integrable (fun x=>M x*X x) P := hM.integrable_mul hX
  have hCE := condExp_mul_of_aestronglyMeasurable_left (m:=G)
    (stronglyMeasurable_condExp (μ:=P) (m:=G) (f:=X)).aestronglyMeasurable hXM hXi
  have hI : (∫ x,M x*X x ∂P)=∫ x,M x^2 ∂P := by
    change (∫ x,(M*X) x ∂P)=_
    rw [← integral_condExp hG (f:=M*X),integral_congr_ae hCE]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by change M x*M x=M x^2;ring
  have hS : Integrable (fun x=>(X x-M x)^2) P := (hX.sub hM).integrable_sq
  have hZ : (∫ x,(X x-M x)^2 ∂P)=0 := by
    have hE : (fun x=>(X x-M x)^2)=fun x=>X x^2-2*(M x*X x)+M x^2 := by funext x;ring
    have hsum := integral_add (hX.integrable_sq.sub (hXM.const_mul 2)) hM.integrable_sq
    change (∫ x,X x^2-2*(M x*X x)+M x^2 ∂P)=(∫ x,X x^2-2*(M x*X x) ∂P)+∫ x,M x^2 ∂P at hsum
    have hsub := integral_sub hX.integrable_sq (hXM.const_mul 2)
    change (∫ x,X x^2-2*(M x*X x) ∂P)=(∫ x,X x^2 ∂P)-∫ x,2*(M x*X x) ∂P at hsub
    rw [hE,hsum,hsub,integral_const_mul,hI]
    change (∫ x,X x^2 ∂P)-2*(∫ x,M x^2 ∂P)+(∫ x,M x^2 ∂P)=0
    rw [he]
    ring
  have hAE := (integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _) hS).1 hZ
  filter_upwards [hAE] with x hx
  change (X x-M x)^2=0 at hx
  have hh : X x-M x=0 := by nlinarith
  exact sub_eq_zero.1 hh

theorem full_mean_unique {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K) (hKray : K.map Prod.fst=p.rayLaw)
    (f : PlaneTest) (hf : mass f=0) (hAway : 0∉tsupport f) (t : ℝ) :
    ∃ c : CenterRec→ℝ,Measurable c ∧
      J[fun x=>x.2.rep f|recFilt J p.ρ t]=ᵐ[J] c ∘ VisibleRecord p t ∧
      K[fun x=>x.2.rep f|recFilt K p.ρ t]=ᵐ[K] c ∘ VisibleRecord p t := by
  haveI := hJ.1
  haveI := hK.1
  let X (x : PlanePair p) := x.2.rep f
  let M := J[X|recFilt J p.ρ t]
  let N := K[X|recFilt K p.ρ t]
  let D := J[X|visibleFilt p J t]
  let V (x : PlanePair p) := greenCov (x.1.outside t) f f
  obtain ⟨c,hcm,hcJ,hcK⟩ := projected_mean_unique hp hJ hK hKray f hf hAway t
  have hKfull := reference_condExp_full_visible hp hK hKray (integrable_tested_field_zeroMass hp hK f hf) t
  have hN : N=ᵐ[K] c ∘ VisibleRecord p t := hKfull.symm.trans hcK
  let R := visibleRay p ∘ (Prod.fst : PlanePair p→PlaneRay)
  have hR : Measurable R := (measurable_visibleRay p).comp measurable_fst
  have hlaw := visible_ray_law_eq hp hJ hK
  have hsame (g : CenterRec→ℝ) (hg : Measurable g) :
      (∫ x,g (VisibleRecord p t x) ∂J)=∫ x,g (VisibleRecord p t x) ∂K := by
    let F (e : PlaneRay) := g (e.record p.ρ t)
    have hF : Measurable F := hg.comp (measurable_fixed_record p t)
    change (∫ x,F (R x) ∂J)=∫ x,F (R x) ∂K
    rw [← integral_map hR.aemeasurable hF.aestronglyMeasurable,
      ← integral_map hR.aemeasurable hF.aestronglyMeasurable,hlaw]
  have hDN : (∫ x,D x^2 ∂J)=∫ x,N x^2 ∂K := by
    calc
      _ = ∫ x,(c (VisibleRecord p t x))^2 ∂J := integral_congr_ae (hcJ.mono fun _ hx=>congrArg (fun y : ℝ=>y^2) hx)
      _ = ∫ x,(c (VisibleRecord p t x))^2 ∂K := hsame _ (hcm.pow_const 2)
      _ = _ := integral_congr_ae (hN.mono fun _ hx=>congrArg (fun y : ℝ=>y^2) hx.symm)
  have hr : resonant p.r f := ⟨0,by simp [hf]⟩
  obtain ⟨g,hgm,hgJ,hgK⟩ := reference_variance_read hp hJ hK hKray t f hr
  have hV : (∫ x,V x ∂J)=∫ x,V x ∂K := by
    have h1 : g ∘ VisibleRecord p t=ᵐ[J] V := hgJ
    have h2 : g ∘ VisibleRecord p t=ᵐ[K] V := hgK
    rw [integral_congr_ae h1.symm]
    change (∫ x,g (VisibleRecord p t x) ∂J)=∫ x,V x ∂K
    rw [hsame g hgm]
    exact integral_congr_ae h2
  have hXeq : (∫ x,X x^2 ∂J)=∫ x,X x^2 ∂K := by
    have hJlaw := tested_field_zeroMass_law hp hJ f hf
    have hKlaw := tested_field_zeroMass_law hp hK f hf
    have hJint := hJlaw.integral_comp (continuous_id.pow 2).aestronglyMeasurable
    have hKint := hKlaw.integral_comp (continuous_id.pow 2).aestronglyMeasurable
    exact hJint.trans hKint.symm
  have hJvar := (plane_second_moment hp hJ t f hf).2.2
  have hKvar := (plane_second_moment hp hK t f hf).2.2
  have hMD : (∫ x,M x^2 ∂J)=∫ x,D x^2 ∂J := by
    rw [hDN]
    change (∫ x,X x^2 ∂J)=(∫ x,M x^2 ∂J)+∫ x,V x ∂J at hJvar
    change (∫ x,X x^2 ∂K)=(∫ x,N x^2 ∂K)+∫ x,V x ∂K at hKvar
    linarith
  have hCE : J[M|visibleFilt p J t]=ᵐ[J] D :=
    condExp_condExp_of_le (visibleRecord_filtration_le p J t) ((recFilt J p.ρ).le t)
  have hMS : (∫ x,M x^2 ∂J)=∫ x,(J[M|visibleFilt p J t] x)^2 ∂J :=
    hMD.trans (integral_congr_ae (hCE.mono fun _ hx=>congrArg (fun y : ℝ=>y^2) hx.symm))
  have hMe := condExp_eq_of_sq_integrals ((visibleFilt p J).le t)
    ((tested_field_memLp hp hJ f hf).condExp (m:=recFilt J p.ρ t) (by norm_num)) hMS
  exact ⟨c,hcm,hMe.trans (hCE.trans hcJ),hN⟩

end IGBlueprint.Lib.N21_3
