import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_Run
import IGBlueprint.Lib.N24_2_CutLegal
import IGBlueprint.Lib.N24_2_HistRecord
import IGBlueprint.Lib.N24_2_RestGiven
import IGBlueprint.Lib.N1_1Cond

/-! 24.2/19. The radial marginal of the fresh regular conditional law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem rest_law {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C a J) (s : ℝ≥0)
    [IsProbabilityMeasure (J.map pack)] :
    ∀ᵐ c ∂(J.map pack).map (hist s),
      ((decodeRadial c).atCut a s).legal ∧
      Measurable (fresh a q b s c) ∧
      (((condDistrib id (hist s) (J.map pack) c).map (fresh a q b s c)).map Prod.fst =
        radial q (b/Real.sqrt q) ((decodeRadial c).atCut a s)) := by
  obtain ⟨-, -, hhist, -, hae⟩ := run_data hq ha hJ
  obtain ⟨-, hrec, -⟩ := hist_record a s
  set P := J.map pack with hP
  set Y : Run → Radial := fun x => (decodeRadial x.1).rest s with hYdef
  have hY : Measurable Y :=
    measurable_restRadial_eval.comp (measurable_fst.prodMk (measurable_const (a := s)))
  have hleg : ∀ᵐ c ∂P.map (hist s), ((decodeRadial c).atCut a s).legal := by
    refine AeFactor.ae_map_of_ae (hhist s) ?_
    filter_upwards [hae] with x hx
    have hcut : (decodeRadial (hist s x)).atCut a s = (decodeRadial x.1).atCut a s :=
      congrArg (fun z => z.2.2) (hrec x)
    rw [hcut]
    exact cut_legal ha hx.1 s
  have hEY : Measurable (encodeRadial ∘ Y) := measurable_encodeRadial.comp hY
  have h1 := N29_2.given_comp_output (rest_given hq ha hJ s) measurable_encodeRadial
  have h2 := N29_2.given_comp_output
    (N21_2.given_condDistrib (P := P) (H := hist s) (F := id)
      (hhist s).aemeasurable measurable_id.aemeasurable) hEY
  obtain ⟨κ1, hκ1, hae1, hj1⟩ := N1_1.map_pair_eq_compProd h1
  obtain ⟨κ2, hκ2, hae2, hj2⟩ := N1_1.map_pair_eq_compProd h2
  have hjoint : (P.map (hist s)) ⊗ₘ κ1 = (P.map (hist s)) ⊗ₘ κ2 := hj1.symm.trans hj2
  have hk : κ1 =ᵐ[P.map (hist s)] κ2 := Kernel.ae_eq_of_compProd_eq hjoint
  filter_upwards [hleg, hae1, hae2, hk] with c hc h1c h2c hkc
  refine ⟨hc, fresh_meas a q b s c, ?_⟩
  have hfst : ((condDistrib id (hist s) P c).map (fresh a q b s c)).map Prod.fst
      = (condDistrib id (hist s) P c).map Y := by
    rw [Measure.map_map measurable_fst (fresh_meas a q b s c)]
    rfl
  rw [hfst]
  have heq : (radial q (b/Real.sqrt q) ((decodeRadial c).atCut a s)).map encodeRadial
      = (condDistrib id (hist s) P c).map (encodeRadial ∘ Y) := by
    rw [← h1c, hkc, h2c]
  have hcont : ∀ᵐ r ∂radial q (b/Real.sqrt q) ((decodeRadial c).atCut a s),
      Continuous r.W ∧ ∀ i, Continuous (r.V i) := by
    obtain ⟨P', hP', F', X', hX', hXc', hL'⟩ :=
      exists_radialCode_experiment (μ := b / Real.sqrt q) hq hc.1 (N24_1.not_killed_of_legal hc)
    have h : ∀ᵐ r ∂P'.map X', r ∈ RadTransfer.Cont :=
      (ae_map_iff hX'.2.1.aemeasurable RadTransfer.measurableSet_cont).2 (ae_of_all _ hXc')
    rw [hL'] at h
    exact h
  have hleft : ((radial q (b/Real.sqrt q) ((decodeRadial c).atCut a s)).map encodeRadial).map
      decodeRadial = radial q (b/Real.sqrt q) ((decodeRadial c).atCut a s) := by
    rw [Measure.map_map measurable_decodeRadial measurable_encodeRadial]
    have h : decodeRadial ∘ encodeRadial
        =ᵐ[radial q (b/Real.sqrt q) ((decodeRadial c).atCut a s)] id := by
      filter_upwards [hcont] with r hr
      exact decodeRadial_encode hr
    rw [Measure.map_congr h, Measure.map_id]
  have hright : ((condDistrib id (hist s) P c).map (encodeRadial ∘ Y)).map decodeRadial
      = (condDistrib id (hist s) P c).map Y := by
    rw [Measure.map_map measurable_decodeRadial hEY]
    congr 1
    funext x
    refine decodeRadial_encode ?_
    have h := decodeRadial_continuous x.1
    exact ⟨h.1.comp (continuous_const.add continuous_id),
      fun i => (h.2 i).comp (continuous_const.add continuous_id)⟩
  rw [← hright, ← heq, hleft]

end IGBlueprint.Lib.N24_2
