import IGBlueprint.S34InwardData
import IGBlueprint.Lib.N29_1GivenBank
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N22_1MaxGraph
import IGBlueprint.S24Window
import IGBlueprint.S21Radial
import IGBlueprint.Lib.N20_0RecordWord
import IGBlueprint.Lib.N21_2Inward
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_1DiskMarginal
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.N21_2GivenRecode
import IGBlueprint.Lib.N21_2GivenExhaust
import IGBlueprint.Lib.N21_2EntranceWindow
import IGBlueprint.Lib.N21_2WindowUnique
import IGBlueprint.Lib.N21_3Center
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N20_0TraceRead
import IGBlueprint.Lib.N21_2SequenceUnique
import IGBlueprint.Lib.N4_7Reg
import IGBlueprint.S04Path
import IGBlueprint.Lib.N21_3Third
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N34_2_Angles
import IGBlueprint.Lib.N34_2_Reader
import IGBlueprint.Lib.N34_2_Inverse
import IGBlueprint.Lib.N34_2_InvertedChart
import IGBlueprint.Lib.N34_2_ChartLaw
import IGBlueprint.Lib.N34_2_WholeRegular
import IGBlueprint.Lib.N34_2_EarlyKernel
import IGBlueprint.Lib.N34_2_Reciprocal
import IGBlueprint.Lib.N34_2_Tail
import IGBlueprint.Lib.N34_2_Phase
import IGBlueprint.Lib.N34_2_VisitLevels
import IGBlueprint.Lib.N34_2_SurveyProbability
import IGBlueprint.Lib.N34_2_LevelRead
import IGBlueprint.Lib.N34_2_TailRead
import IGBlueprint.Lib.N34_2_DiskKernel
import IGBlueprint.Lib.N34_2_KernelMarginal
import IGBlueprint.Lib.N34_2_KernelPaths
import IGBlueprint.Lib.N34_2_Winner
import IGBlueprint.Lib.N34_2_WinnerLimit
import IGBlueprint.Lib.N34_2_Compose
import IGBlueprint.Lib.N34_2_Rechart
import IGBlueprint.Lib.N34_2_InteriorBV
import IGBlueprint.Lib.N34_2_ItoBound
import IGBlueprint.Lib.N34_2_Occupation
import IGBlueprint.Lib.N34_2_NoEndpointDrift
import IGBlueprint.Lib.N34_2_First
import IGBlueprint.Lib.N34_2_Punctured
import IGBlueprint.Lib.N34_2_Restore

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N34_2
open IGBlueprint IGBlueprint.Lib
variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- Card 42: the joint law. -/
theorem Joint (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r) (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (hR : d.restarts P) (X : Ω → PlaneRay) (hx : HasLawOn P X p.rayLaw)
    (ha : ∀ᵐ x ∂P, (X x).generated ∧ ((X x).U,(X x).X) = (fun x : Ω =>
      let e := d.e x
      (fun s => -e.w s + (fracTurn (-e.w 0)+e.w 0),fun s => e.w s-e.v s)) x) :
    HasLawOn P (fun x => (X x, invertedField p (d.h x))) (entrance p) := by
  have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  have hr0 : 0 < p.r := Lib.N21_2.seed_r_pos hp
  have hne : (points deletedPlane).Nonempty := ⟨1, by
    show (1:ℂ) ∈ interior (({0} : Set ℂ)ᶜ)
    rw [isOpen_compl_singleton.interior_eq]
    simp⟩
  have htop : (points (⊤ : IGBlueprint.Window)).Nonempty := ⟨0, trivial⟩
  obtain ⟨R, hRm, hRa, hRb⟩ := Restore p hp
  let k' : Ω → ModField deletedPlane p.r := fun x =>
    reduceField p.r (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) (-(d.h x).rep))
  have h39 : HasLawOn P (fun x => (X x, k' x))
      ((entrance p).map (fun x => (x.1,x.2.part deletedPlane))) :=
    Punctured hp hK hr P d hd hR X hx ha
  have hpart : Measurable (fun h : WPField p.r => h.part deletedPlane) :=
    Lib.N22_1.measurable_mod_part hr0 le_top htop
  have hg : Measurable (fun r : PlanePair p => (r.1, r.2.part deletedPlane)) :=
    measurable_fst.prodMk (hpart.comp measurable_snd)
  have hF : Measurable (fun y : PlaneRay × ModField deletedPlane p.r => (y.1, R y.2)) :=
    measurable_fst.prodMk (hRm.comp measurable_snd)
  have hid : ∀ᵐ r ∂entrance p, (r.1, R (r.2.part deletedPlane)) = r := by
    have := ae_of_ae_map (μ := entrance p) measurable_snd.aemeasurable (hE.1.2.symm ▸ hRa)
    filter_upwards [this] with r h
    rw [h]
  have h1 : HasLawOn P (fun x => (X x, R (k' x))) (entrance p) := by
    refine ⟨hF.comp_aemeasurable h39.1, ?_⟩
    change P.map ((fun y => (y.1, R y.2)) ∘ (fun x => (X x, k' x))) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable h39.1, h39.2, Measure.map_map hF hg]
    exact (Measure.map_congr hid).trans Measure.map_id
  have h2 : HasLawOn P (fun x => R (k' x)) (wpField p.r) := ⟨h1.1.snd, by
    rw [← hE.1.2, ← h1.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h1.1]
    rfl⟩
  have h3 : ∀ᵐ x ∂P, NegSobolev (1/8) (R (k' x)).rep :=
    ae_of_ae_map h2.1 (h2.2.symm ▸ WholeRegular p hp)
  have hmeas : MeasurableSet
      {y : PlaneRay × ModField deletedPlane p.r | (R y.2).part deletedPlane = y.2} := by
    letI := upgradeStandardBorel (Fld deletedPlane)
    have hrep := Lib.N29_1.measurable_rep_window (U := deletedPlane) hne hr0
    obtain ⟨φ, hφ⟩ := Lib.N30_2BoundaryHilbertSchmidt.exists_unit_anchor hne
    have e : {y : PlaneRay × ModField deletedPlane p.r | (R y.2).part deletedPlane = y.2}
        = {y | ((R y.2).part deletedPlane).rep = y.2.rep} := by
      ext y
      simp only [mem_setOf_eq]
      refine ⟨fun h => congrArg ModField.rep h, fun h => ?_⟩
      have a1 := (Lib.N21_2.rep_spec_window hr0 hφ ((R y.2).part deletedPlane)).1
      have a2 := (Lib.N21_2.rep_spec_window hr0 hφ y.2).1
      exact a1.symm.trans ((congrArg (reduceField p.r) h).trans a2)
    rw [e]
    exact measurableSet_eq_fun (hrep.comp (hpart.comp (hRm.comp measurable_snd)))
      (hrep.comp measurable_snd)
  have h4 : ∀ᵐ x ∂P, (R (k' x)).part deletedPlane = k' x := by
    have hy : ∀ᵐ y ∂(entrance p).map (fun r : PlanePair p => (r.1, r.2.part deletedPlane)),
        (R y.2).part deletedPlane = y.2 := by
      rw [ae_map_iff hg.aemeasurable hmeas]
      filter_upwards [hid] with r h
      have h' : R (r.2.part deletedPlane) = r.2 := congrArg Prod.snd h
      rw [h']
    exact ae_of_ae_map h39.1 (h39.2.symm ▸ hy)
  have heq : (fun x => (X x, R (k' x))) =ᵐ[P] fun x => (X x, invertedField p (d.h x)) := by
    filter_upwards [h3, h4] with x h3 h4
    rw [hRb (d.h x) (R (k' x)) h3 h4]
  exact ⟨h1.1.congr heq, (Measure.map_congr heq).symm.trans h1.2⟩

end IGBlueprint.Lib.N34_2
