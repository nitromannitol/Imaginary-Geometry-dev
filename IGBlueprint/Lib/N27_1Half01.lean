import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N27_1WallAE
import IGBlueprint.Lib.N27_1_WallLevels
import IGBlueprint.Lib.N27_1_StageOrder
import IGBlueprint.Lib.N27_1_ProperStage
import IGBlueprint.Lib.N27_1_ClockLog
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N25_6MaxCutSupport
import IGBlueprint.Lib.N25_6MaxCutTests
import IGBlueprint.S23
import IGBlueprint.S25InteriorData
import IGBlueprint.S25Interior

/-! Pieces 4.01 and 4.02 of the first half of node 27.1: the typical wall sample and the tested
conditional kernel at a rational cut. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025.Half

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N27_1.Q025 N25_6

theorem typical_ae {k : ℝ} (hk : flowing k) (e : Side) (d : ℝ) :
    ∀ᵐ x ∂wallLaw k e, typical k e d x := by
  have hp := Lib.PlaneTurn.flow_good hk
  have hU := properData_aroundI (e.sign * lam k)
  have hEx : Exhausts WallU (exhauster WallU) := exhausts_exhauster n22_1 hp hU
  have hMax := maximal_spec n22_1 hp hU
  have hstage : ∀ᵐ x ∂wallLaw k e, ∀ n, logStage (exhauster WallU n) (x.1 n) := by
    rw [ae_all_iff]
    intro n
    have hlaw := hasLawOn_maximal n22_1 hp hU n
    have h : ∀ᵐ y ∂exitJoint (Seed.flow k 0 0) (fun _ => e.sign * lam k)
        (exhauster WallU n) WallU, logStage (exhauster WallU n) y.1 :=
      ProperStage hp hk.2 hU (hEx.1 n).1
    rw [← hlaw.2] at h
    exact ae_of_ae_map hlaw.1 h
  filter_upwards [hMax.2.1, WallLevels n22_1 hk e, hstage,
    WallAE.ae_mem_wallSet n22_1 n23_1 hk e (Ioo (-d) d)] with x hc hw hs hm
  refine ⟨hc, fun n => ⟨(hw n).1, (hw n).2.2⟩, ?_, fun z hz h2 hr hl ht => hm z hz h2 hr hl ht⟩
  exact ClockLog (StageOrder hEx hc fun n => ⟨(hw n).1, (hw n).2.2.1.1⟩) hEx hs

theorem testedKernel {k : ℝ} (hk : flowing k) (e : Side) (i : ℕ) (s : ℚ) :
    ∃ Q : Kernel Rec WallSample, IsMarkovKernel Q ∧ Given (wallLaw k e) (wallCut i s) id Q ∧
    ∀ᵐ r ∂(wallLaw k e).map (wallCut i s), Ready i s k e r →
      (∀ᵐ x ∂Q r, supported i s r x.1) ∧
      ∀ l, cutTested (Seed.flow k 0 0) (exhauster WallU (i+l)) r
        ((Q r).map (maxLevelRead (i+l))) := by
  have hp := Lib.PlaneTurn.flow_good hk
  have hU := properData_aroundI (e.sign * lam k)
  have hEx : Exhausts WallU (exhauster WallU) := exhausts_exhauster n22_1 hp hU
  have hMax : Maximal (Seed.flow k 0 0) WallU (fun _ => e.sign * lam k) (exhauster WallU)
      (wallLaw k e) := maximal_spec n22_1 hp hU
  haveI : IsProbabilityMeasure (wallLaw k e) := hMax.1
  have hPres : ∀ j, ExitPrescription (Seed.flow k 0 0) (fun _ => e.sign * lam k)
      (exhauster WallU j) (exitJoint (Seed.flow k 0 0) (fun _ => e.sign * lam k)
        (exhauster WallU j) WallU) := fun j =>
    Classical.epsilon_spec
      (ExistsUnique.exists ((n22_1 (Seed.flow k 0 0) WallU _ hp hU).1 _ (hEx.1 j).1).1)
  have hW := WallLevels n22_1 hk e
  have hAd : ∀ᵐ x ∂wallLaw k e, ∀ j, (x.1 j).admissibleTo (Ray.endTime WallU x.1 j) :=
    hW.mono fun x hx j => (hx j).2.2
  have hCont : ∀ᵐ x ∂wallLaw k e, ∀ j, x.1 j ∈ N20_0.planeCont :=
    hW.mono fun x hx j => (hx j).1
  obtain ⟨Q, hQm, hQ, ht⟩ := maximal_cut_tests (p := Seed.flow k 0 0) hp hU (n25_6 k hk).1 hEx
    hMax hPres hAd hCont i (s:ℝ)
  have hsup := maximal_cut_support hMax hEx hAd hCont i (s:ℝ) hQ
  refine ⟨Q, hQm, hQ, ?_⟩
  have hE := measurableSet_beforeLevel (exhauster WallU i)
  dsimp only at ht hsup
  rw [← Measure.restrict_map_of_aemeasurable hQ.1 hE] at ht hsup
  have h1 := (ae_restrict_iff' hE).1 ht
  have h2 := (ae_restrict_iff' hE).1 hsup
  filter_upwards [h1, h2] with r hr1 hr2 hready
  obtain ⟨y, f, a, hR⟩ := hready
  have hmem : r ∈ beforeLevel (exhauster WallU i) := fun h => by
    obtain ⟨t, ht⟩ := h.2
    exact ht (hR.2.1 t)
  obtain ⟨hy1, -, hae⟩ := hr2 hmem
  refine ⟨hae.mono fun x hx l => ?_, hr1 hmem⟩
  obtain ⟨-, hst, hlt, -, habs⟩ := hx l
  exact ⟨hst, hlt, habs⟩

end IGBlueprint.Lib.N27_1.Q025.Half
