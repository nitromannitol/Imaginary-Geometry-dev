import IGBlueprint.Lib.N22_1ForwardAbsoluteExit
import IGBlueprint.Lib.N22_1AbsoluteExitExistence
import IGBlueprint.Lib.N22_1SharedObservationCoupling
import Mathlib.MeasureTheory.Measure.WithDensityFinite

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2

/-- A probability source for the proper exit prescription, preserving the
whole-plane entrance ray and its stopped trace. -/
theorem exists_proper_exit_full_witness (p : Seed) (hp : p.good) {U V : Window}
    {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U) :
    ∃ J : Measure (ExitPair U), ExitPrescription p m V J ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
        (ν : Measure Ω) (_ : SFinite ν) (_ : NeZero ν) (Φ : Ω → ExitPair U) (g : Ω → PlaneRay),
        Measurable Φ ∧ Measurable g ∧ IsProbabilityMeasure ν ∧ ν.map Φ=J ∧ ν.map g ≪ p.rayLaw ∧
        ∀ᵐ ω ∂ν,(Φ ω).1∈planeCont ∧ ∃ i : ℤ,(Φ ω).1=(liftRay (g ω) i).exitRay V := by
  obtain ⟨Ω,mΩ,P,hP,h,hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  obtain ⟨Q,hQ,F,hF,hJoin,hRed,hLaw,hMarg⟩ := exists_absolute_exit_with_source p hp hV hh.1
  letI := hQ
  letI : StandardBorelSpace (PlaneCode×DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ,MeasurableSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : ∀ n : ℕ,StandardBorelSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance (fun _=>PlaneCode×DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _=>(default,0)⟩
  letI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
  let A := N21_2.EntranceSample×ℤ
  letI : StandardBorelSpace A := StandardBorelSpace.prod
  let T : Measure A := Q.prod Measure.count
  let S := ENNReal.ofReal p.r • T
  let g₀ (x : A) := (entranceJoin p x.1).1
  let e (x : A) := (absoluteSampler p F x).1
  let r (x : A) := (e x).exitRay V
  have hg₀ : Measurable g₀ := measurable_fst.comp ((measurable_entranceJoin p).comp measurable_fst)
  have he : Measurable e := measurable_fst.comp (measurable_absoluteSampler p hF)
  have hc (x : A) : e x∈planeCont := liftRay_cont (decodePlane_cont (x.1.1 0).1) _
  have hr : Measurable r := by
    have hm := (measurable_exitRay_version V).comp he
    convert hm using 1
    funext x
    simp [r,planeContinuous,hc x]
  let I (x : A) := (r x,(absoluteSampler p F x).2)
  have hI : Measurable I := hr.prodMk (measurable_snd.comp (measurable_absoluteSampler p hF))
  obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 ⟨0,subset_closure hV.1⟩ hV.2.2.2 (le_rfl : U≤U)
  obtain ⟨J,hJ,hAC,_⟩ := forward_absolute_exit_graph_ac hh hU hV G hLaw hMarg
  have hSray : (S.map I).map Prod.fst=S.map r := Measure.map_map measurable_fst hI
  have hACr : J.map Prod.fst≪S.map r := hSray ▸ hAC
  haveI : IsProbabilityMeasure J := hJ.1.1
  let B := PlaneCode×Fld U
  letI : StandardBorelSpace B := StandardBorelSpace.prod
  let E (z : ExitPair U) : B := (encodePlane z.1,z.2)
  let D (z : B) : ExitPair U := (decodePlane z.1,z.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  let Jc := J.map E
  haveI : IsProbabilityMeasure Jc := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  have hJD : Jc.map D=J := by
    rw [Measure.map_map hD hE]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [exit_continuous hJ] with x hx
    exact Prod.ext (decodePlane_encode hx) rfl
  let a := encodePlane ∘ r
  have ha : Measurable a := measurable_encodePlane.comp hr
  have hJR : Jc.map Prod.fst= (J.map Prod.fst).map encodePlane := by
    rw [Measure.map_map measurable_fst hE,Measure.map_map measurable_encodePlane measurable_fst]
    rfl
  have hA : Jc.map Prod.fst ≪ S.toFinite.map a := by
    rw [hJR,show S.toFinite.map a=(S.toFinite.map r).map encodePlane from
      (Measure.map_map measurable_encodePlane hr).symm]
    exact ((hACr.trans ((absolutelyContinuous_toFinite S).map hr)).map measurable_encodePlane)
  haveI : IsProbabilityMeasure (Jc.map (Prod.fst : B→PlaneCode)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  obtain ⟨hL,hLmap,hLAC⟩ := tilt_to_observation ha hA
  let L := S.toFinite.withDensity ((Jc.map Prod.fst).rnDeriv (S.toFinite.map a) ∘ a)
  letI : IsProbabilityMeasure L := hL
  obtain ⟨ν,hν₁,hν₂,hEq⟩ := shared_observation_coupling ha (measurable_fst : Measurable (Prod.fst : B→PlaneCode)) hLmap
  have hνprob : IsProbabilityMeasure (ν.map Prod.fst) := hν₁.symm ▸ hL
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 hνprob
  letI : StandardBorelSpace (A×B) := StandardBorelSpace.prod
  let Φ : A×B→ExitPair U := D ∘ Prod.snd
  let g : A×B→PlaneRay := g₀ ∘ Prod.fst
  have hΦ : Measurable Φ := hD.comp measurable_snd
  have hg : Measurable g := hg₀.comp measurable_fst
  have hΦlaw : ν.map Φ=J := by rw [←Measure.map_map hD measurable_snd,hν₂,hJD]
  have hJoinRay : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw := by
    change Q.map (Prod.fst ∘ entranceJoin p)=_
    rw [←Measure.map_map measurable_fst (measurable_entranceJoin p),hJoin]
    exact (Classical.epsilon_spec (n21_2 p hp).2 : IsEntrance p (entrance p)).1.1
  have hLQ : L.map (Prod.fst : A→N21_2.EntranceSample)≪Q := by
    have hLT : L≪T := hLAC.trans ((toFinite_absolutelyContinuous S).trans Measure.smul_absolutelyContinuous)
    have h := hLT.map measurable_fst
    rw [Measure.map_fst_prod] at h
    exact h.trans (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _)
  refine ⟨J,hJ,A×B,inferInstance,inferInstance,inferInstance,ν,inferInstance,inferInstance,Φ,g,hΦ,hg,inferInstance,hΦlaw,?_,?_⟩
  · rw [←Measure.map_map hg₀ measurable_fst,hν₁]
    change L.map ((fun x : N21_2.EntranceSample=>(entranceJoin p x).1) ∘ Prod.fst)≪p.rayLaw
    have hJoinm : Measurable (fun x : N21_2.EntranceSample=>(entranceJoin p x).1) :=
      measurable_fst.comp (measurable_entranceJoin p)
    rw [←Measure.map_map hJoinm measurable_fst,←hJoinRay]
    exact hLQ.map hJoinm
  · filter_upwards [hEq] with x hx
    have hrc : r x.1∈planeCont := ⟨⟨(hc x.1).1.1.comp (continuous_const.min continuous_id),
      (hc x.1).1.2.comp (continuous_const.min continuous_id)⟩,(hc x.1).2.comp (continuous_const.min continuous_id)⟩
    have hread : (Φ x).1=r x.1 := by
      change decodePlane x.2.1=r x.1
      rw [←hx]
      exact decodePlane_encode hrc
    rw [hread]
    exact ⟨hrc,x.1.2,rfl⟩

theorem exists_proper_exit_witness (p : Seed) (hp : p.good) {U V : Window}
    {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U) :
    ∃ J : Measure (ExitPair U), ExitPrescription p m V J ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
        (ν : Measure Ω) (_ : SFinite ν) (_ : NeZero ν) (Φ : Ω → ExitPair U) (g : Ω → PlaneRay),
        Measurable Φ ∧ Measurable g ∧ J ≪ ν.map Φ ∧ ν.map g ≪ p.rayLaw ∧
        ∀ᵐ ω ∂ν,(Φ ω).1 ∈ planeCont ∧ (Φ ω).1.η = ((g ω).exitRay V).η := by
  obtain ⟨J,hJ,Ω,mΩ,bΩ,nΩ,ν,sν,nν,Φ,g,hΦ,hg,hProb,hMap,hgAC,hEq⟩ :=
    exists_proper_exit_full_witness p hp hU hV
  refine ⟨J,hJ,Ω,mΩ,bΩ,nΩ,ν,sν,nν,Φ,g,hΦ,hg,?_,hgAC,?_⟩
  · rw [hMap]
  · filter_upwards [hEq] with ω hω
    obtain ⟨hc,i,hi⟩ := hω
    exact ⟨hc,(congrArg PlaneRay.η hi).trans rfl⟩

theorem exitWitness_of_unique (p : Seed) (hp : p.good)
    (hu : ∀ U V m, properData U m → exitWindow V U →
      ∃! J : Measure (ExitPair U),ExitPrescription p m V J) :
    ∀ U V m, properData U m → exitWindow V U →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
        (ν : Measure Ω) (_ : SFinite ν) (_ : NeZero ν) (Φ : Ω → ExitPair U) (g : Ω → PlaneRay),
        Measurable Φ ∧ Measurable g ∧ exitJoint p m V U ≪ ν.map Φ ∧ ν.map g ≪ p.rayLaw ∧
        ∀ᵐ ω ∂ν,(Φ ω).1∈planeCont ∧ (Φ ω).1.η=((g ω).exitRay V).η := by
  intro U V m hU hV
  obtain ⟨J,hJ,hW⟩ := exists_proper_exit_witness p hp hU hV
  have he : exitJoint p m V U=J :=
    (hu U V m hU hV).unique (Classical.epsilon_spec (p := ExitPrescription p m V) ⟨J,hJ⟩) hJ
  rw [he]
  exact hW

theorem exitFullWitness_of_unique (p : Seed) (hp : p.good)
    (hu : ∀ U V m, properData U m → exitWindow V U →
      ∃! J : Measure (ExitPair U),ExitPrescription p m V J) :
    ∀ U V m, properData U m → exitWindow V U →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
        (ν : Measure Ω) (_ : SFinite ν) (_ : NeZero ν) (Φ : Ω → ExitPair U) (g : Ω → PlaneRay),
        Measurable Φ ∧ Measurable g ∧ IsProbabilityMeasure ν ∧ ν.map Φ=exitJoint p m V U ∧ ν.map g ≪ p.rayLaw ∧
        ∀ᵐ ω ∂ν,(Φ ω).1∈planeCont ∧ ∃ i : ℤ,(Φ ω).1=(liftRay (g ω) i).exitRay V := by
  intro U V m hU hV
  obtain ⟨J,hJ,hW⟩ := exists_proper_exit_full_witness p hp hU hV
  have he : exitJoint p m V U=J :=
    (hu U V m hU hV).unique (Classical.epsilon_spec (p := ExitPrescription p m V) ⟨J,hJ⟩) hJ
  rw [he]
  exact hW

end IGBlueprint.Lib.N22_1
