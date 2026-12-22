import IGBlueprint.Lib.N24_3AnchoredGermSum
import IGBlueprint.Lib.N22_1ForwardAbsoluteExit
import IGBlueprint.Lib.N22_1AbsoluteExitExistence
import IGBlueprint.Lib.N22_1LocalExistence
import IGBlueprint.Lib.N22_1AnchorSampler

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N22_1 LQGMetric InteractingSLE.GFF
open QuantumZipper.GermZeroOne

/-- All proper stopped source-ray laws are dominated, at every chosen
anchor capacity, by the countable family of actual fixed-index exits.
The original uniqueness clause identifies the law furnished by the
verified whole-plane-to-proper seam construction. -/
theorem proper_exit_anchor_ac (p : Seed) (hp : p.good) {U V : Window} {m : ℂ→ℝ}
    (hU : properData U m) (hV : exitWindow V U)
    (hUnique : ∃! J : Measure (ExitPair U),ExitPrescription p m V J)
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) (s : ℝ) :
    J.map Prod.fst≪Measure.sum (fun i : ℤ=>p.rayLaw.map (fun e=>(anchoredRay s i e).exitRay V)) := by
  obtain ⟨Ω,mΩ,P,hP,h,hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  obtain ⟨Q,hQ,F,hF,hJoin,hRed,hLaw,hMarg⟩ := exists_absolute_exit_with_source p hp hV hh.1
  letI := hQ
  let T := Q.prod (Measure.count : Measure ℤ)
  let S := ENNReal.ofReal p.r • T
  let I := absoluteSampler p F
  let R (x : PlaneRay×PlaneField) := (planeContinuous x.1).exitRay V
  have hRm : Measurable R := (measurable_exitRay_version V).comp measurable_fst
  have hIm : Measurable I := measurable_absoluteSampler p hF
  have hIc : ∀ x,(I x).1∈planeCont := fun x=>liftRay_cont (decodePlane_cont (x.1.1 0).1) _
  let C (x : N21_2.EntranceSample×ℤ) := (R (I x),(I x).2)
  have hCm : Measurable C := (hRm.comp hIm).prodMk (measurable_snd.comp hIm)
  have hC : C=(fun x=>((I x).1.exitRay V,(I x).2)) := by
    funext x; simp [C,R,planeContinuous,hIc x]
  obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 ⟨0,subset_closure hV.1⟩ hV.2.2.2 (le_rfl : U≤U)
  obtain ⟨J',hJ',hAc,_⟩ := forward_absolute_exit_graph_ac hh hU hV G hLaw hMarg
  obtain ⟨J₀,hJ₀,hUni⟩ := hUnique
  have he : J'=J := (hUni J' hJ').trans (hUni J hJ).symm
  rw [he,←hC,Measure.map_map measurable_fst hCm] at hAc
  change J.map Prod.fst≪S.map (R∘I) at hAc
  have hNoScale : J.map Prod.fst≪T.map (R∘I) := hAc.trans
    (by dsimp only [S];rw [Measure.map_smul];exacts [Measure.smul_absolutelyContinuous,(hRm.comp hIm).aemeasurable])
  have hRay : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw := by
    have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
    show Q.map (Prod.fst∘entranceJoin p)=p.rayLaw
    rw [←Measure.map_map measurable_fst (measurable_entranceJoin p),hJoin,hE.1.1]
  have hSum : T.map (R∘I)=Measure.sum (fun i : ℤ=>p.rayLaw.map (fun e=>(anchoredRay s i e).exitRay V)) := by
    rw [←Measure.map_map hRm hIm,absolute_eq_anchor_sum p s hF,Measure.map_sum hRm.aemeasurable]
    congr 1
    funext i
    let A := anchoredSampler p s i F
    have hAm : Measurable A := measurable_anchoredSampler p s i hF
    let E (e : PlaneRay) := (planeContinuous e).exitRay V
    have hEm : Measurable E := measurable_exitRay_version V
    change (Q.map A).map (E∘Prod.fst)=_
    rw [←Measure.map_map hEm measurable_fst,anchored_sampler_rayLaw p s i hF hRay]
    have hpC : ∀ᵐ e∂p.rayLaw,e∈planeCont := (rayLaw_planeLaw p hp).2.1.mono fun _ h=>⟨continuous_of_generated h.1,h.2.1⟩
    have hAemeas := aemeasurable_anchoredRay hpC s i
    rw [AEMeasurable.map_map_of_aemeasurable hEm.aemeasurable hAemeas]
    apply Measure.map_congr
    filter_upwards [hpC] with e hce
    simp [E,Function.comp_apply,planeContinuous,liftRay_cont hce _,anchoredRay]
  rwa [hSum] at hNoScale

/-- The exact completed-history right-continuity required by the
ordinary frozen RecordStop hypothesis at the inverse image capacity. -/
theorem proper_exit_right_germ (p : Seed) (hp : p.good) {U V : Window} {m : ℂ→ℝ}
    (hU : properData U m) (hV : exitWindow V U)
    (hUnique : ∃! J : Measure (ExitPair U),ExitPrescription p m V J)
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    (s : ℝ) (A : Set PlaneRay)
    (hA : ∀ n,Known (J.map Prod.fst) (observed (fun e=>e.absolute (s+QuantumZipper.GermZeroOne.epsSeq n))) A) :
    Known (J.map Prod.fst) (observed (fun e=>e.absolute s)) A :=
  source_exit_right_germ_of_ac p hp V hV.1 (hV.2.2.1.isBounded.subset subset_closure)
    (proper_exit_anchor_ac p hp hU hV hUnique hJ) s A hA

end IGBlueprint.Lib.N24_3
