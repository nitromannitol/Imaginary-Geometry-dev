import IGBlueprint.Lib.N4_1ObservationLaw
import IGBlueprint.Lib.N4_1BVGeneral
import IGBlueprint.Lib.N4_1ShareKernel
import IGBlueprint.Lib.N4_1LaunchPathPair

/-! The completed launch observation gives its actual experiment marginal,
and the already proved conditional-domain boundary vanishing closes the
corridor clause for every positive diffusivity. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem corridor_clause (q : ℝ) : CorridorClause q :=
  corridorClause_of_vside (vside_of_bv N4_1BVGeneral.corridor_BV)

theorem exists_paired_launch_coupling {q : ℝ} (hq : 0<q) {w : Word} (hw : w.ordered) :
    ∃ (e : Experiment) (X : e.space → Stage) (h : e.space → HField),
      CompletedCoupling q w e.law X h ∧ HasLawOn e.law (fun ω => ((X ω).path,h ω)) (paired q w) := by
  obtain ⟨e,X,h,hCC,hXh,hlaw⟩ := coupled_spec hq hw
  have hpp := aemeasurable_pathPair hq hw
  rw [←hlaw] at hpp
  refine ⟨e,X,h,hCC,hpp.comp_aemeasurable hXh,?_⟩
  unfold paired
  rw [←hlaw,AEMeasurable.map_map_of_aemeasurable hpp hXh]
  rfl

theorem experiment_fst_of_coupling {N : Nest} {A : Launch} {q : ℝ} (hq : 0<q) (hN : N.valid) (hA : A.valid N)
    {e : Experiment} {X : e.space → Stage} {h : e.space → HField}
    (hlaw : HasLawOn e.law (fun ω => ((X ω).path,h ω)) (paired q A.word)) :
    (A.experiment N q).fst=e.law.map (fun ω => A.segment N (X ω).path) := by
  have hZ : AEMeasurable (fun ω => A.segment N (X ω).path) e.law := by
    have hseg := (aemeasurable_segment_curve hq hN hA).comp_measurable measurable_fst
    rw [←hlaw.2] at hseg
    exact hseg.comp_aemeasurable hlaw.1
  have hY : AEMeasurable (fun ω => A.localField N q (h ω)) e.law :=
    (measurable_localField hN hA q).comp_aemeasurable ((measurable_snd.aemeasurable).comp_aemeasurable hlaw.1)
  have hLaw := launch_observation_law hq hN hA hlaw (Z:=fun ω => A.segment N (X ω).path) (ae_of_all _ fun _ => rfl)
  rw [←hLaw]
  change (e.law.map (fun ω => (A.segment N (X ω).path,A.localField N q (h ω)))).map Prod.fst=_
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hZ.prodMk hY)]
  rfl

end IGBlueprint.Lib.N4_1

/-! The common reference path comparison supplies the two actual experiment
marginals. Conditional field equivalence then gives the full frozen law. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem experiment_path_equiv {N : Nest} {A B : Launch} {q : ℝ} (hq : 0<q)
    (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N q B) :
    Equivalent (A.experiment N q).fst (B.experiment N q).fst := by
  obtain ⟨eA,XA,fA,hCCA,hLawA⟩ := exists_paired_launch_coupling hq hA.1.1
  obtain ⟨eB,XB,fB,hCCB,hLawB⟩ := exists_paired_launch_coupling hq hB.1.1
  rw [experiment_fst_of_coupling hq hN hA hLawA,experiment_fst_of_coupling hq hN hB hLawB]
  exact launch_path_pair_ac hq hN hA hB hAB hCCA hCCB

theorem experiment_equiv_of_field_fibers {N : Nest} {A B : Launch} {q : ℝ} (hq : 0<q)
    (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N q B)
    [IsFiniteMeasure (A.experiment N q)] [IsFiniteMeasure (B.experiment N q)]
    (hF : ∀ᵐ c ∂(A.experiment N q).fst,
      Equivalent ((A.experiment N q).condKernel c) ((B.experiment N q).condKernel c)) :
    Equivalent (A.experiment N q) (B.experiment N q) := by
  have hP := experiment_path_equiv hq hN hA hB hAB
  exact ⟨ac_of_conditional_fields hP.1 (hF.mono fun _ h => h.1),
    ac_of_conditional_fields hP.2 (hP.2.ae_le (hF.mono fun _ h => h.2))⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.experiment_path_equiv
#print axioms IGBlueprint.Lib.N4_1.experiment_equiv_of_field_fibers
