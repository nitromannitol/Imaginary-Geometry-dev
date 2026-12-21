import IGBlueprint.Lib.N21_2PlaneModGiven
import IGBlueprint.Lib.N21_2CommonStoppedMean
import IGBlueprint.Lib.N21_2Canonical
import IGBlueprint.Lib.N21_2PlaneJoinMap
import IGBlueprint.Lib.N21_2CutBanks

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 LQGMetric

theorem exists_complete_entrance (p : Seed) (hp : p.good) :
    ∃ J : Measure (PlanePair p),Coupling J p.rayLaw (wpField p.r) ∧ PlanePrescription p J ∧
      (∀ᵐ x∂J,x.1.canonical) ∧
      ∃ L : CircleWord→Measure DiskPair,DiskKernels p.q p.b p.C L ∧
        ∀ τ : PlaneRay→ℝ,RecordStop (J.map Prod.fst) PlaneRay.past τ →
          Given J (fun x=>x.1.record p.ρ (τ x.1))
            (fun x=>(x.1.inward (τ x.1),x.1.rechart p (τ x.1) x.2))
            (fun z=>(L z.2.2).map (fun x : DiskPair=>(x.1,reduceField p.r (restrictField punctured x.2)))) := by
  obtain ⟨L,hL,hRat,A,hA,hStop,E,hE,hAE,hSound⟩ := exists_common_stopped_mean p hp
  obtain ⟨Q,hQ,hQs,hQf,hG,hT,hF⟩ := exists_entrance_assembly p hp hL
  letI := hQ
  let I := entranceJoin p
  let J := Q.map I
  have hIm := measurable_entranceJoin p
  have hJ : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hIm.aemeasurable).2 inferInstance
  letI := hJ
  have hJf : J.map Prod.fst=p.rayLaw := by
    rw [show J=Q.map I from rfl,Measure.map_map measurable_fst hIm]
    change Q.map (Prod.fst ∘ sequenceCut 0 ∘ (Prod.fst : EntranceSample→EntranceSequence))=p.rayLaw
    rw [← Measure.map_map measurable_fst ((measurable_sequenceCut 0).comp measurable_fst)]
    exact hQf 0
  have hred : Measurable (reduceField (U:=⊤) p.r) := fun _ h=>h
  have hJs : J.map Prod.snd=wpField p.r := by
    rw [show J=Q.map I from rfl,Measure.map_map measurable_snd hIm]
    change Q.map (reduceField p.r ∘ (Prod.snd : EntranceSample→PlaneField))=wpField p.r
    rw [← Measure.map_map hred measurable_snd,hQs,Measure.map_map hred (measurable_anchorLift _ _)]
    have he : reduceField p.r ∘ anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor=id :=
      funext fun g=>reduce_anchorLift _ _ g
    rw [he,Measure.map_id]
  have hCan : ∀ᵐ x∂J,x.1.canonical := ae_of_ae_map measurable_fst.aemeasurable (hJf.symm ▸ rayLaw_canonical p hp)
  have hAdm : ∀ᵐ x∂J,x.1.admissible := hCan.mono fun x hx=>⟨hx.1,fun T=>⟨(hx.2 T).1,(hx.2 T).2.1⟩⟩
  have hExt (τ : PlaneRay→ℝ) (hτ : RecordStop (J.map Prod.fst) PlaneRay.past τ) :
      Given J (fun x=>x.1.record p.ρ (τ x.1))
        (fun x=>(x.1.inward (τ x.1),x.1.rechart p (τ x.1) x.2))
        (fun z=>(L z.2.2).map (fun x : DiskPair=>(x.1,reduceField p.r (restrictField punctured x.2)))) := by
    have hτ' : RecordStop p.rayLaw PlaneRay.past τ := hJf ▸ hτ
    exact given_entranceJoin p hp (hQf 0) hτ'.1 (assembly_restart_on p hp hL hRat hQf hG hT hF hτ')
  refine ⟨J,⟨hJf,hJs⟩,⟨hJ,hJs.symm ▸ wpField_isWP p hp,hAdm,?_⟩,hCan,L,hL,hExt⟩
  intro τ hτ H
  have hτ' : RecordStop p.rayLaw PlaneRay.past τ := hJf ▸ hτ
  have hHJ : AEMeasurable H J := (hExt τ hτ).1
  let e (x : EntranceSample) := (I x).1
  let t := τ ∘ e
  let Hq := H ∘ I
  let F := selectedStopLift p t
  let K := condDistrib F Hq Q
  have ht : AEMeasurable t Q := by
    have h : AEMeasurable τ (J.map Prod.fst) := hJf.symm ▸ hτ'.1
    exact (h.comp_measurable measurable_fst).comp_measurable hIm
  have hHq : AEMeasurable Hq Q := hHJ.comp_measurable hIm
  have hFm : AEMeasurable F Q := aemeasurable_selectedStopLift p hp hQf ht
  have hGiven : Given Q Hq F K := given_condDistrib hHq hFm
  obtain ⟨hRed,hWindow⟩ := assembly_window_gaussian p hp hL hA hStop hE hAE hSound hQf hG hT hF hτ' hHq
  have hGenJ : ∀ᵐ x∂J,x.1.generated :=
    ae_of_ae_map measurable_fst.aemeasurable (hJf.symm ▸ (rayLaw_planeLaw p hp).2.1.mono fun _ h=>h.1)
  have hGen : ∀ᵐ x∂Q,(e x).generated := ae_of_ae_map hIm.aemeasurable hGenJ
  have hAll (φ : PlaneTest) := plane_kernel_gaussian_test hp hGiven hRed hQs hGen
    (hWindow.mono fun x hx n=>by obtain ⟨M,hM,_⟩ := hx n;exact ⟨M,hM⟩) φ
  have hMean (φ : PlaneTest) := plane_kernel_mean_test hAll φ
  have hRep := kernel_mean_represents_plane (p:=p) hGen hAll hWindow
  have hBank := assembly_hasBanks p hp hL hQf hG hT
  let M := kernelMean ⊤ K ∘ hHJ.mk H
  have hJrep : ∀ᵐ x∂J,∃ j : ℤ,Represents (kernelMean ⊤ K (H x)) (x.1.outside (τ x.1))
      (fun z=>x.1.mean p (τ x.1) z+j*p.r) := ae_entranceJoin p hp (hQf 0) hRep
  have hJbank : ∀ᵐ x∂J,x.1.hasBanks p (τ x.1) := ae_entranceJoin p hp (hQf 0)
    (hBank.mono fun x hx=>hx (t x))
  refine ⟨M,?_,stopped_plane_modGiven p hp (hQf 0) hGiven hRed hHJ hGen hMean⟩
  filter_upwards [hJrep,hJbank,hHJ.ae_eq_mk] with x hx hb hEq
  exact ⟨hb,by simpa [M,← hEq] using hx⟩

end IGBlueprint.Lib.N21_2
