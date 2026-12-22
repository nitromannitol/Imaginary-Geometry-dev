import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_RestLaw
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N25_5BankDenseMoment
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N77_5Cond
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N24_2_FieldLaw
import IGBlueprint.Lib.N21_1DiskHarmonicAE
import IGBlueprint.Lib.N21_2SupportRead
import IGBlueprint.Lib.N25_6ProjectionMeasure
import IGBlueprint.Lib.N24_2_FreshFrame
import IGBlueprint.Lib.N14_4Fiber
import IGBlueprint.Lib.N24_2_FreshKernel
import IGBlueprint.Lib.N24_2_JoinCode
import IGBlueprint.Lib.N24_2_NestedKernel

/-! The field read at a later time under the restarted law at an earlier time is the recharted
field read at the glued history under the original law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem nested_read {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C a J) (s : ℝ≥0)
    [IsProbabilityMeasure (J.map pack)] (t : ℝ≥0) :
    ∃ glue : RadialCode → RadialCode → RadialCode,
      Measurable (Function.uncurry glue) ∧
      (∀ x : Run, (decodeRadial x.1).life = ⊤ →
        glue (hist s x) (tailHist s t x.1) = hist (s+t) x) ∧
      ∀ᵐ c ∂(J.map pack).map (hist s),
        let Q := (restarted (J.map pack) a q b s c).map pack
        ∃ hQ : IsProbabilityMeasure Q, ∀ᵐ d ∂Q.map (hist t),
          @fieldAt Q hQ t d = (fieldAt (J.map pack) (s+t) (glue c d)).map
            ((decodeRadial c).rechart (a.strength q) (chi q) b s) := by
  obtain ⟨hpm, -, hhm, -, hae⟩ := run_data hq ha hJ
  obtain ⟨-, glue, hgm, hg⟩ := split_hist s t
  have hA : Measurable (tailHist s t) := (split_hist s t).1
  refine ⟨glue, hgm, fun x hx => (hg x hx).2.1, ?_⟩
  have hlife : ∀ᵐ x ∂J.map pack, (decodeRadial x.1).life = ⊤ :=
    hae.mono fun x h => h.1.2.1
  have hF := hhm (s+t)
  have hH := hhm s
  have hZ := hhm t
  have he : hist s = stopRadialCode s ∘ hist (s+t) := funext fun x =>
    (stopRadialCode_stop s (s+t) le_self_add x.1).symm
  have hgood : ∀ᵐ c ∂(J.map pack).map (hist s),
      ∀ᵐ x ∂condDistrib id (hist s) (J.map pack) c,
        (decodeRadial x.1).life = ⊤ ∧ hist s x = c := by
    have hS : MeasurableSet {p : RadialCode × Run | p.2.1.2.2 = ⊤ ∧ hist s p.2 = p.1} :=
      ((measurableSet_singleton (⊤ : ℝ≥0∞)).preimage
        (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))).inter
        (measurableSet_eq_fun (hH.comp measurable_snd) measurable_fst)
    refine Measure.ae_ae_of_ae_compProd (p := fun z : RadialCode × Run =>
      (decodeRadial z.2.1).life = ⊤ ∧ hist s z.2 = z.1) ?_
    rw [compProd_map_condDistrib hH.aemeasurable aemeasurable_id]
    refine (ae_map_iff (hH.prodMk measurable_id).aemeasurable hS).2 ?_
    exact hlife.mono fun x h => ⟨h, rfl⟩
  filter_upwards [nested_kernel (P := J.map pack) hF (measurable_stopRadialCode s) he hZ,
    hgood] with c hk hc
  intro Q
  set T : Run → Run := pack ∘ fresh a q b s c with hTdef
  have hT : Measurable T := hpm.comp (fresh_meas a q b s c)
  have hQT : Q = (condDistrib id (hist s) (J.map pack) c).map T :=
    Measure.map_map hpm (fresh_meas a q b s c)
  have hQ : IsProbabilityMeasure Q := by
    rw [hQT]; exact (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  refine ⟨hQ, ?_⟩
  haveI := hQ
  have hB : Measurable (glue c) := hgm.comp (measurable_const.prodMk measurable_id)
  have h1 := hk T (tailHist s t) (glue c) hT hA hB (hc.mono fun x hx => by
    obtain ⟨e1, e2, -⟩ := hg x hx.1
    refine ⟨e1.symm, ?_⟩
    show glue c (tailHist s t x.1) = hist (s+t) x
    rw [← hx.2]; exact e2)
  rw [← hQT] at h1
  have h2 := N29_2.given_comp_output
    (N21_2.given_condDistrib (P := Q) (hhm t).aemeasurable aemeasurable_id)
    (measurable_snd (α := RadialCode) (β := DiskField))
  obtain ⟨κ1, hm1, e1, hp1⟩ := N1_1.map_pair_eq_compProd h1
  obtain ⟨κ2, hm2, e2, hp2⟩ := N1_1.map_pair_eq_compProd h2
  haveI := hm1
  haveI := hm2
  have h12 : κ1 =ᵐ[Q.map (hist t)] κ2 :=
    Kernel.ae_eq_of_compProd_eq (hp1.symm.trans hp2)
  filter_upwards [e1, e2, h12] with d k1 k2 k12
  show (condDistrib id (hist t) Q d).map Prod.snd =
    (fieldAt (J.map pack) (s+t) (glue c d)).map
      ((decodeRadial c).rechart (a.strength q) (chi q) b s)
  have hR : Measurable ((decodeRadial c).rechart (a.strength q) (chi q) b s) :=
    measurable_diskRechart_field (continuous_decodeAngle c.1) a q b s
  rw [← k2, ← k12, k1]
  unfold fieldAt
  rw [Measure.map_map hR measurable_snd]
  rfl

end IGBlueprint.Lib.N24_2
