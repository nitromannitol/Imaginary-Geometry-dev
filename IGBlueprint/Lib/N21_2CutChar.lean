import IGBlueprint.Lib.N21_2PastPull
import IGBlueprint.Lib.N21_2PhysicalChar
import IGBlueprint.Lib.N21_2GivenIntegral
import IGBlueprint.Lib.N21_2KernelLive

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3 N21_1Pair LQGMetric

def cutMean (p : Seed) (e : PlaneRay) (s : ℝ) {V : Window} (φ : Test V) :=
  ∫ z,((e.initial p.ρ s).harmonic p.q p.C (e.jCoord s z)+e.chartTerm p s z)*φ z

def cutCov (e : PlaneRay) (s : ℝ) {V : Window} (φ : Test V) :=
  ∫ x,φ x*(∫ y,φ y*green2 (e.jCoord s x) (e.jCoord s y))

/-- At a deterministic cut the characteristic function of the
physical regular field is the averaged exterior conditional Gaussian. -/
theorem plane_cut_char (p : Seed) (hp : p.good) (s : ℝ)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    {Q : Measure (PlaneRay × DiskField)} [IsProbabilityMeasure Q]
    (hQ : Q.map Prod.fst=p.rayLaw)
    (hG : Given Q (fun x=>x.1.record p.ρ s) (fun x=>(x.1.inward s,x.2)) (fun z=>L z.2.2))
    {V : Window} (hV : ∀ e : PlaneRay,e.generated→points V⊆e.exterior s) (φ : Test V) :
    AEMeasurable (fun e=>charGaussian (cutMean p e s φ) (cutCov e s φ)) p.rayLaw ∧
    (∫ x,cis (pullAdd V (x.1.jCoord s) (x.1.chartTerm p s) x.2 φ)∂Q)=
      ∫ e,charGaussian (cutMean p e s φ) (cutCov e s φ) ∂p.rayLaw := by
  obtain ⟨f,hf,hEq⟩ := exists_cut_past_pull p hp s V hV
  let F (x : PlaneRay × DiskField) := x.1.record p.ρ s
  let G (x : PlaneRay × DiskField) := (x.1.inward s,x.2)
  let ψ (x : (ℝ × PlanePast × CircleWord) × DiskPair) := cis (f (encodePlanePast x.1.2.1,x.2.2) φ)
  have hψ : Measurable ψ := (show Measurable cis from by unfold cis;fun_prop).comp
    ((measurable_distOn_apply φ).comp (hf.comp ((measurable_encodePlanePast.comp measurable_fst.snd.fst).prodMk measurable_snd.snd)))
  let v (z : ℝ × PlanePast × CircleWord) := ∫ y,ψ (z,y) ∂L z.2.2
  have hB (x : (ℝ × PlanePast × CircleWord) × DiskPair) : ‖ψ x‖≤1 := (norm_cis _).le
  have ⟨hvm,hint⟩ := integral_given_complex hG hψ hB (v:=v) (ae_of_all _ fun _=>rfl)
  have hEQ : ∀ᵐ x∂Q,ψ (F x,G x)=cis (pullAdd V (x.1.jCoord s) (x.1.chartTerm p s) x.2 φ) := by
    have hh := ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hEq)
    filter_upwards [hh] with x hx
    exact congrArg (fun g : Fld V=>cis (g φ)) (hx x.2)
  have hPL := rayLaw_planeLaw p hp
  letI := hPL.1
  have hVeq : ∀ᵐ e∂p.rayLaw,v (e.record p.ρ s)=charGaussian (cutMean p e s φ) (cutCov e s φ) := by
    filter_upwards [hEq,hPL.2.1] with e he hg
    let a := e.initial p.ρ s
    have ha : a.ordered := initial_ordered ((hg.1 s).2.2.2 s le_rfl).1 p.ρ
    have hLfld : (L a).map Prod.snd=gffLaw dWin (a.harmonic p.q p.C) := (hL.2 a ha).1.2
    have hMeas : Measurable (fun g : DiskField=>cis (f (encodePlanePast (e.past s),g) φ)) :=
      (show Measurable cis from by unfold cis;fun_prop).comp ((measurable_distOn_apply φ).comp (hf.comp (measurable_const.prodMk measurable_id)))
    change (∫ y : DiskPair,cis (f (encodePlanePast (e.past s),y.2) φ)∂L a)=_
    rw [← integral_map measurable_snd.aemeasurable hMeas.aestronglyMeasurable,hLfld]
    have hfun : (fun g : DiskField=>cis (f (encodePlanePast (e.past s),g) φ))=
        fun g=>cis (pullAdd V (e.jCoord s) (e.chartTerm p s) g φ) := funext fun g=>congrArg (fun h : Fld V=>cis (h φ)) (he g)
    rw [hfun]
    have hD := ((hg.1 s).2.2.2 s le_rfl).2.1.1
    have hm : MapsTo (e.jCoord s) (points V) D := fun z hz=>(jCoord_mem hD (hV e hg.1 hz)).1
    have hd := (differentiableOn_jCoord hD).mono (hV e hg.1)
    have hi : InjOn (e.jCoord s) (points V) := by
      intro x hx y hy h
      rw [← chart_jCoord hD (hV e hg.1 hx),← chart_jCoord hD (hV e hg.1 hy),h]
    have hL' := (extLog_L_spec hD).1.continuousOn.mono (hV e hg.1)
    have hQ' := (extLog_Q_spec hD).1.continuousOn.mono (hV e hg.1)
    have hb : ContinuousOn (e.chartTerm p s) (points V) := by
      unfold PlaneRay.chartTerm
      exact ((((Complex.continuous_im.comp_continuousOn hQ').const_mul p.a).sub ((Complex.continuous_im.comp_continuousOn hL').const_mul p.σ)).add
        ((Complex.continuous_re.comp_continuousOn hQ').const_mul p.b)).add_const _ |>.sub continuousOn_const
    exact disk_pull_char (a:=a) (q:=p.q) (C:=p.C) hd hi hm hb φ
  have hFray : AEMeasurable (fun e : PlaneRay=>e.record p.ρ s) p.rayLaw :=
    (hPL.2.2 s).2.2.1
  have hFmap : Q.map F=p.rayLaw.map (fun e=>e.record p.ρ s) := by
    rw [← hQ,AEMeasurable.map_map_of_aemeasurable (hQ.symm ▸ hFray) measurable_fst.aemeasurable]
    rfl
  obtain ⟨κ,hκ,hκK⟩ := N1_1.exists_markov_version hG.2.2.1 hG.2.2.2.1
  letI := hκ
  let v' (z : ℝ × PlanePast × CircleWord) := ∫ y,ψ (z,y) ∂κ z
  have hv' : Measurable v' := (hψ.stronglyMeasurable.integral_kernel_prod_right' (κ:=κ)).measurable
  have hEq' : v'=ᵐ[p.rayLaw.map (fun e=>e.record p.ρ s)] v := by
    filter_upwards [hFmap ▸ hκK] with z hz
    change (∫ y,ψ (z,y) ∂κ z)=∫ y,ψ (z,y) ∂L z.2.2
    rw [hz]
  have hve : AEMeasurable (fun e=>v (e.record p.ρ s)) p.rayLaw :=
    (hv'.comp_aemeasurable hFray).congr (ae_of_ae_map hFray hEq')
  have hchar := hve.congr hVeq
  refine ⟨hchar,?_⟩
  have heQ : ∀ᵐ x∂Q,v (F x)=charGaussian (cutMean p x.1 s φ) (cutCov x.1 s φ) :=
    ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hVeq)
  calc (∫ x,cis (pullAdd V (x.1.jCoord s) (x.1.chartTerm p s) x.2 φ)∂Q) =
      ∫ x,ψ (F x,G x)∂Q := integral_congr_ae (Filter.EventuallyEq.symm hEQ)
    _ = ∫ x,v (F x)∂Q := hint
    _ = ∫ x,charGaussian (cutMean p x.1 s φ) (cutCov x.1 s φ)∂Q := integral_congr_ae heQ
    _ = ∫ e,charGaussian (cutMean p e s φ) (cutCov e s φ)∂p.rayLaw := by
      rw [← hQ,integral_map measurable_fst.aemeasurable (hQ.symm ▸ hchar).aestronglyMeasurable]

end IGBlueprint.Lib.N21_2
