import IGBlueprint.Lib.N24_3Field
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N4_6FieldRead

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- A coupling with simultaneous agreement of the two observations and
outputs produces a single conditional kernel for both experiments, even
when the observation is only a quotient measurable space. -/
theorem common_given_of_coupling {X Y A C : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace C]
    [StandardBorelSpace C] [Nonempty C] {J : Measure X} {L : Measure Y}
    [IsFiniteMeasure J] [IsFiniteMeasure L] {P : Measure (X × Y)}
    (hP : Coupling P J L)
    {F : X → A} {F' : Y → A} {G : X → C} {G' : Y → C}
    (hF : AEMeasurable F J) (hF' : AEMeasurable F' L)
    (hG : AEMeasurable G J) (hG' : AEMeasurable G' L)
    (he : ∀ᵐ x ∂P,F x.1=F' x.2 ∧ G x.1=G' x.2) :
    ∃ K : A → Measure C,Given J F G K ∧ Given L F' G' K := by
  let κ := condDistrib G' F' L
  have hL := N21_2.given_condDistrib hF' hG'
  have hJpair : J.map (fun x=>(F x,G x))=L.map (fun x=>(F' x,G' x)) := by
    rw [←hP.1] at hF hG
    rw [←hP.2] at hF' hG'
    rw [←hP.1,←hP.2,
      AEMeasurable.map_map_of_aemeasurable (hF.prodMk hG) measurable_fst.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable (hF'.prodMk hG') measurable_snd.aemeasurable]
    exact Measure.map_congr (he.mono fun x hx=>Prod.ext hx.1 hx.2)
  have hJobs : J.map F=L.map F' := by
    rw [←hP.1] at hF
    rw [←hP.2] at hF'
    rw [←hP.1,←hP.2,AEMeasurable.map_map_of_aemeasurable hF measurable_fst.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable hF' measurable_snd.aemeasurable]
    exact Measure.map_congr (he.mono fun x hx=>hx.1)
  have hj : J.map (fun x=>(F x,G x))=(J.map F) ⊗ₘ κ := by
    rw [hJpair,hJobs]
    exact (compProd_map_condDistrib hF' hG').symm
  exact ⟨κ,N21_2.given_of_compProd_ae hF hG κ hj,hL⟩

/-- The actual stopped exit path is an a.e. measurable function of the
marked ray, using the countable prefix reader at the physical exit. -/
theorem aemeasurable_actual_exitPath {p : Seed} {U B : Window} {m : ℂ → ℝ}
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m B J) :
    AEMeasurable (fun x : ExitPair U=>x.1.exitPath B) J := by
  have hcont := N22_1.exit_continuous hJ
  have htime := N22_1.aemeasurable_exitTime measurable_fst hcont B
  refine (N22_1.measurable_prefixRead.comp_aemeasurable
    (htime.prodMk measurable_fst.aemeasurable)).congr ?_
  filter_upwards [hcont,hJ.2.1] with x hc hx
  have hreg := N22_1.prefixRegular_of_cont hc hx.2.1.1.1
  exact N22_1.prefixRead_eq hreg _

end IGBlueprint.Lib.N24_3
