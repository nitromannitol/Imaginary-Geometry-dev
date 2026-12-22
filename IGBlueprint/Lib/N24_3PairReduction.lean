import IGBlueprint.Lib.N24_3LocalLaw
import IGBlueprint.Lib.N24_3Green

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- Exact uniqueness of the target exit prescription identifies the
pushforward of an actual marked transport. All marks are read in both
directions by Borel versions. The input is the actual transformed
prescription and path agreement, with no dependence on future survival. -/
theorem pair_of_transport {c : InteriorChart} (hc : c.good) {k : ℝ}
    {m : ℂ → ℝ} {B : Window}
    (hB : exitWindow B c.U)
    (hJ : ExitPrescription (Seed.flow k 0 0) m B (exitJoint (Seed.flow k 0 0) m B c.U))
    (hL : ∃! L : Measure (ExitPair c.V),ExitPrescription (Seed.flow k 0 0)
      (c.imageMean k m) (c.image B) L)
    {T S : PlaneRay→ PlaneRay} (hT : Measurable T) (hS : Measurable S)
    (hPath : ∀ᵐ x∂exitJoint (Seed.flow k 0 0) m B c.U,
      (T x.1).exitPath (c.image B)=(x.1.exitPath B).map (atInfinity c.f))
    (hTS : ∀ᵐ x∂exitJoint (Seed.flow k 0 0) m B c.U,S (T x.1)=x.1)
    (hPres : ExitPrescription (Seed.flow k 0 0) (c.imageMean k m) (c.image B)
      ((exitJoint (Seed.flow k 0 0) m B c.U).map (fun x=>(T x.1,c.write k x.2)))) :
    c.pair k m B := by
  let p := Seed.flow k 0 0
  let J := exitJoint p m B c.U
  let L := exitJoint p (c.imageMean k m) (c.image B) c.V
  let I : ExitPair c.U → ExitPair c.V := fun x=>(T x.1,c.write k x.2)
  let P := J.map (fun x=>(x,I x))
  have hI : Measurable I := (hT.comp measurable_fst).prodMk ((measurable_chart_write hc k).comp measurable_snd)
  have hM : Measurable (fun x : ExitPair c.U=>(x,I x)) := measurable_id.prodMk hI
  have hLspec : ExitPrescription p (c.imageMean k m) (c.image B) L :=
    Classical.epsilon_spec (ExistsUnique.exists hL)
  have hLI : J.map I=L := by
    obtain ⟨Q,hQ,hunique⟩ := hL
    exact (hunique _ hPres).trans (hunique _ hLspec).symm
  have hP1 : P.map Prod.fst=J := by
    dsimp [P]
    rw [Measure.map_map measurable_fst hM]
    exact Measure.map_id
  have hP2 : P.map Prod.snd=L := by
    dsimp [P]
    rw [Measure.map_map measurable_snd hM]
    exact hLI
  have hJc := N22_1.exit_continuous hJ
  have hLc := N22_1.exit_continuous hLspec
  have hP1c := ae_of_ae_map (μ:=P) (p:=fun x : ExitPair c.U=>x.1∈N20_0.planeCont)
    measurable_fst.aemeasurable (by rw [hP1];exact hJc)
  have hP2c := ae_of_ae_map (μ:=P) (p:=fun x : ExitPair c.V=>x.1∈N20_0.planeCont)
    measurable_snd.aemeasurable (by rw [hP2];exact hLc)
  let G : ExitPair c.U → Curve := fun x=>(x.1.exitPath B).map (atInfinity c.f)
  let G' : ExitPair c.V → Curve := fun x=>x.1.exitPath (c.image B)
  have hG := aemeasurable_image_exitPath hc hJ hB
  have hG' := aemeasurable_actual_exitPath hLspec
  let F := hG.mk G
  let F' := hG'.mk G'
  have hFm := hG.measurable_mk
  have hF'm := hG'.measurable_mk
  have hGae : ∀ᵐ x∂P,G x.1=F x.1 := ae_of_ae_map measurable_fst.aemeasurable (by rw [hP1];exact hG.ae_eq_mk)
  have hGae' : ∀ᵐ x∂P,G' x.2=F' x.2 := ae_of_ae_map measurable_snd.aemeasurable (by rw [hP2];exact hG'.ae_eq_mk)
  have hTF : ∀ᵐ x∂J,G' (I x)=F' (I x) :=
    ae_of_ae_map hI.aemeasurable (by rw [hLI];exact hG'.ae_eq_mk)
  have hPathP : ∀ᵐ x∂P,F' x.2=F x.1 := by
    apply (ae_map_iff hM.aemeasurable
      (measurableSet_eq_fun (hF'm.comp measurable_snd) (hFm.comp measurable_fst))).2
    filter_upwards [hTF,hPath,hG.ae_eq_mk] with x h₁ h₂ h₃
    exact h₁.symm.trans (h₂.trans h₃)
  refine ⟨P,⟨hP1,hP2⟩,?_,?_,?_⟩
  · have hf : ∀ᵐ x∂P,x.2.2=c.write k x.1.2 := by
      apply (ae_map_iff hM.aemeasurable (measurableSet_eq_fun
        (measurable_snd.comp measurable_snd)
        ((measurable_chart_write hc k).comp (measurable_snd.comp measurable_fst)))).2
      exact ae_of_all _ fun x=>rfl
    filter_upwards [hf,hPathP,hGae,hGae'] with x hx h₁ h₂ h₃
    exact ⟨hx,h₃.trans (h₁.trans h₂.symm)⟩
  · refine ⟨(measurable_fst.comp measurable_fst).aemeasurable,T,hT,?_⟩
    have hcode : ∀ᵐ x∂P,N21_2.encodePlane (T x.1.1)=N21_2.encodePlane x.2.1 := by
      apply (ae_map_iff hM.aemeasurable (measurableSet_eq_fun
        (N21_2.measurable_encodePlane.comp (hT.comp (measurable_fst.comp measurable_fst)))
        (N21_2.measurable_encodePlane.comp (measurable_fst.comp measurable_snd)))).2
      exact ae_of_all _ fun x=>rfl
    have hTc : ∀ᵐ x∂P,T x.1.1∈N20_0.planeCont := by
      apply (ae_map_iff hM.aemeasurable (N20_0.measurableSet_planeCont.preimage
        (hT.comp (measurable_fst.comp measurable_fst)))).2
      exact ae_of_ae_map hI.aemeasurable (hLI.symm ▸ hLc)
    filter_upwards [hcode,hTc,hP2c] with x he ht h₂
    rw [←N21_2.decodePlane_encode ht,←N21_2.decodePlane_encode h₂,he]
  · refine ⟨(measurable_fst.comp measurable_snd).aemeasurable,S,hS,?_⟩
    have hcode : ∀ᵐ x∂P,N21_2.encodePlane (S x.2.1)=N21_2.encodePlane x.1.1 := by
      apply (ae_map_iff hM.aemeasurable (measurableSet_eq_fun
        (N21_2.measurable_encodePlane.comp (hS.comp (measurable_fst.comp measurable_snd)))
        (N21_2.measurable_encodePlane.comp (measurable_fst.comp measurable_fst)))).2
      exact hTS.mono fun x hx=>congrArg N21_2.encodePlane hx
    have hSc : ∀ᵐ x∂P,S x.2.1∈N20_0.planeCont := by
      apply (ae_map_iff hM.aemeasurable (N20_0.measurableSet_planeCont.preimage
        (hS.comp (measurable_fst.comp measurable_snd)))).2
      filter_upwards [hTS,hJc] with x hx hc
      change S (I x).1∈N20_0.planeCont
      rw [show S (I x).1=x.1 from hx]
      exact hc
    filter_upwards [hcode,hSc,hP1c] with x he hs h₁
    rw [←N21_2.decodePlane_encode hs,←N21_2.decodePlane_encode h₁,he]

end IGBlueprint.Lib.N24_3
