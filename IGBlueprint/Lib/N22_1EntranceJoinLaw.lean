import IGBlueprint.Lib.N22_1EntranceAbsolute
import IGBlueprint.S21Entrance

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 N21_1Pair N20_0 LQGMetric

/-- The quotient of the very entrance sample used for absolute lifting
is the frozen entrance law. This identifies the graph hypothesis on
that same sample rather than using a separately chosen coupling. -/
theorem absolute_entrance_join_eq (p : Seed) (hp : p.good) {Q : Measure N21_2.EntranceSample}
    [IsProbabilityMeasure Q] {F : N21_2.EntranceSample→PlaneField}
    (hQ : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw)
    (hQs : Q.map Prod.snd=(wpField p.r).map (anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor))
    (hRed : ∀ᵐ x∂Q,reduceField p.r (F x)=reduceField p.r x.2)
    (hBank : ∀ᵐ x∂Q,∀ t,(entranceJoin p x).1.hasBanks p t)
    (hData : ∀ (τ : PlaneRay→ℝ),RecordStop p.rayLaw PlaneRay.past τ →
      let e := fun x : N21_2.EntranceSample=>(entranceJoin p x).1
      let t := τ ∘ e
      let H := fun x=> (e x).record p.ρ (t x)
      let G := fun x=>shift (F x) (-((e x).index (t x):ℝ)*p.r)
      ∃ K : Kernel CutRec PlaneField,∃ _ : IsMarkovKernel K,
        Given Q H G K ∧
        (∀ φ : PlaneTest,∀ᵐ x∂Q,(K (H x)).map (fun g=>g φ)=gaussianReal (kernelMean ⊤ K (H x) φ)
          (greenCov ((e x).outside (t x)) φ φ).toNNReal) ∧
        (∀ᵐ x∂Q,Represents (kernelMean ⊤ K (H x)) ((e x).outside (t x))
          (fun z=>(e x).mean p (t x) z+(-((e x).index (t x)):ℤ)*p.r))) :
    Q.map (entranceJoin p)=entrance p := by
  let J := Q.map (entranceJoin p)
  have hI := measurable_entranceJoin p
  have hJ : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  letI := hJ
  have hJf : J.map Prod.fst=p.rayLaw := by
    rw [show J=Q.map (entranceJoin p) from rfl,Measure.map_map measurable_fst hI]
    exact hQ
  have hQ0 : (Q.map (sequenceCut 0 ∘ Prod.fst)).map Prod.fst=p.rayLaw := by
    rw [Measure.map_map measurable_fst ((measurable_sequenceCut 0).comp measurable_fst)]
    exact hQ
  have hJs : J.map Prod.snd=wpField p.r := by
    rw [show J=Q.map (entranceJoin p) from rfl,Measure.map_map measurable_snd hI]
    change Q.map (reduceField p.r ∘ Prod.snd)=_
    rw [←Measure.map_map (measurable_reduce _) measurable_snd,hQs,
      Measure.map_map (measurable_reduce _) (measurable_anchorLift _ _),
      show reduceField p.r ∘ anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor=id from funext fun g=>reduce_anchorLift _ _ g,Measure.map_id]
  have hCan : ∀ᵐ x∂J,x.1.canonical :=
    ae_of_ae_map measurable_fst.aemeasurable (hJf.symm ▸ rayLaw_canonical p hp)
  have hAdm := hCan.mono fun x hx=>show x.1.admissible from ⟨hx.1,fun T=>⟨(hx.2 T).1,(hx.2 T).2.1⟩⟩
  have hGenJ : ∀ᵐ x∂J,x.1.generated := ae_of_ae_map measurable_fst.aemeasurable
    (hJf.symm ▸ (rayLaw_planeLaw p hp).2.1.mono fun _ h=>h.1)
  have hGen : ∀ᵐ x∂Q,(entranceJoin p x).1.generated := ae_of_ae_map hI.aemeasurable hGenJ
  have hP : PlanePrescription p J := by
    refine ⟨hJ,hJs.symm ▸ wpField_isWP p hp,hAdm,?_⟩
    intro τ hτ H
    have hτ' : RecordStop p.rayLaw PlaneRay.past τ := hJf ▸ hτ
    obtain ⟨K,hK,hGiven,hGaussian,hMean⟩ := hData τ hτ'
    letI := hK
    have hCont : ∀ᵐ e∂p.rayLaw,e∈planeCont :=
      (rayLaw_planeLaw p hp).2.1.mono fun e h=>⟨continuous_of_generated h.1,h.2.1⟩
    have hF : AEMeasurable (fun e : PlaneRay=>e.record p.ρ (τ e)) (J.map Prod.fst) :=
      hJf.symm ▸ aemeasurable_plane_record hCont hτ'.1 p.ρ
    have hHJ : AEMeasurable H J := hF.comp_measurable measurable_fst
    have hR : ∀ᵐ x∂Q,reduceField p.r
        (shift (F x) (-((entranceJoin p x).1.index (τ (entranceJoin p x).1):ℝ)*p.r))=reduceField p.r x.2 := by
      filter_upwards [hRed] with x hx
      let i := (entranceJoin p x).1.index (τ (entranceJoin p x).1)
      change reduceField p.r (shift (F x) (-((i:ℤ):ℝ)*p.r))=reduceField p.r x.2
      rw [show -((i:ℤ):ℝ)=((-i:ℤ):ℝ) by push_cast <;> rfl,←hx]
      exact (Quot.sound ⟨-i,rfl⟩).symm
    let M := kernelMean ⊤ K ∘ hHJ.mk H
    have hRep : ∀ᵐ x∂J,∃ j : ℤ,Represents (kernelMean ⊤ K (H x))
        (x.1.outside (τ x.1)) (fun z=>x.1.mean p (τ x.1) z+j*p.r) := by
      apply ae_entranceJoin p hp hQ0
      filter_upwards [hMean] with x hx
      exact ⟨-((entranceJoin p x).1.index (τ (entranceJoin p x).1)),hx⟩
    have hb : ∀ᵐ x∂J,x.1.hasBanks p (τ x.1) :=
      ae_entranceJoin p hp hQ0 (hBank.mono fun x hx=>hx (τ (entranceJoin p x).1))
    refine ⟨M,?_,stopped_plane_modGiven p hp hQ0 hGiven hR hHJ hGen hGaussian⟩
    filter_upwards [hRep,hb,hHJ.ae_eq_mk] with x hx hb' he
    exact ⟨hb',by simpa [M,←he] using hx⟩
  exact (n21_3 p hp J hP).2.1 (Or.inr hCan)

end IGBlueprint.Lib.N22_1
