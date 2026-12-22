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
import IGBlueprint.Lib.N14_4Fiber
import IGBlueprint.Lib.N24_2_NestedRead
import IGBlueprint.Lib.N24_2_FreshFrame
import IGBlueprint.Lib.N24_2_CommonPhase
import IGBlueprint.Lib.N24_2_FreshPhase
import IGBlueprint.Lib.N24_2_FreshKernel

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

def pairedAt (P Q : Measure Run) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (t : ℝ≥0) : Prop :=
  ∀ᵐ d ∂P.map (hist t),
    let U := (decodeRadial d).dom t
    agreesOn (fieldAt P t d) (fieldAt Q t d) U ∧ projOn (fieldAt P t d) U

theorem restarted_at {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C a J) (s : ℝ≥0)
    [IsProbabilityMeasure (J.map pack)]
    {L : CircleWord → Measure DiskPair} (hl : DiskKernels q b C L) (t : ℝ≥0) :
    ∀ᵐ c ∂(J.map pack).map (hist s),
      let P := (restarted (J.map pack) a q b s c).map pack
      let Q := (L ((decodeRadial c).atCut a s)).map pack
      ∃ hP : IsProbabilityMeasure P, ∃ hQ : IsProbabilityMeasure Q,
        @pairedAt P Q hP hQ t := by
  have hK := N24_1.diskSurvival_of_diskKernels hq hl ha
  obtain ⟨hpack, -, hhist, -, hJae⟩ := run_data hq ha hJ
  haveI : IsProbabilityMeasure (L a) := hK.1
  haveI : IsProbabilityMeasure ((L a).map pack) :=
    (Measure.isProbabilityMeasure_map_iff hpack.aemeasurable).2 inferInstance
  have hfield : ∀ (M : Measure Run) [IsProbabilityMeasure M] (u : ℝ≥0) (e : RadialCode),
      IsProbabilityMeasure (fieldAt M u e) := fun M _ u e =>
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have htm : Measurable (tailHist s t) := (split_hist s t).1
  obtain ⟨glJ, -, hglJ, hnJ⟩ := nested_read hq ha hJ s t
  obtain ⟨glK, -, hglK, hnK⟩ := nested_read hq ha hK s t
  have hcom := common_phase hq ha hJ s (K := L a) hK
  have hcan := canonical_restart hq ha hl s
  rw [← hcom.1] at hnK hcan
  -- facts on the original sample, lifted before the history is fixed
  have hE : ∀ᵐ x ∂J.map pack,
      agreesOn (fieldAt (J.map pack) (s+t) (hist (s+t) x))
        (fieldAt ((L a).map pack) (s+t) (hist (s+t) x))
        ((decodeRadial (hist (s+t) x)).dom (s+t)) ∧
      projOn (fieldAt (J.map pack) (s+t) (hist (s+t) x))
        ((decodeRadial (hist (s+t) x)).dom (s+t)) ∧
      (decodeRadial x.1).life = ⊤ := by
    filter_upwards [ae_of_ae_map (hhist (s+t)).aemeasurable
        (common_phase hq ha hJ (s+t) (K := L a) hK).2,
      ae_of_ae_map (hhist (s+t)).aemeasurable (proj_at hq ha hJ (s+t)), hJae] with x h1 h2 h3
    exact ⟨h1, h2, h3.1.2.1⟩
  have hfib : ∀ᵐ c ∂(J.map pack).map (hist s),
      ∀ᵐ x ∂condDistrib id (hist s) (J.map pack) c, hist s x = c ∧
        agreesOn (fieldAt (J.map pack) (s+t) (hist (s+t) x))
          (fieldAt ((L a).map pack) (s+t) (hist (s+t) x))
          ((decodeRadial (hist (s+t) x)).dom (s+t)) ∧
        projOn (fieldAt (J.map pack) (s+t) (hist (s+t) x))
          ((decodeRadial (hist (s+t) x)).dom (s+t)) ∧
        (decodeRadial x.1).life = ⊤ := by
    obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hE)
    have hSm : MeasurableSet {p : RadialCode × Run | hist s p.2 = p.1 ∧ p.2 ∉ N} :=
      (measurableSet_eq_fun ((hhist s).comp measurable_snd) measurable_fst).inter
        (hNm.compl.preimage measurable_snd)
    have hgm : Measurable (fun x : Run => (hist s x, x)) := (hhist s).prodMk measurable_id
    have hS : ∀ᵐ p ∂(J.map pack).map (fun x => (hist s x, x)), hist s p.2 = p.1 ∧ p.2 ∉ N := by
      refine (ae_map_iff hgm.aemeasurable hSm).2 ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx using ⟨rfl, hx⟩
    have hstd : ((J.map pack).map (hist s)) ⊗ₘ condDistrib id (hist s) (J.map pack)
        = (J.map pack).map (fun x => (hist s x, x)) :=
      compProd_map_condDistrib (hhist s).aemeasurable measurable_id.aemeasurable
    rw [← hstd] at hS
    filter_upwards [Measure.ae_ae_of_ae_compProd hS] with c hc
    filter_upwards [hc] with x hx
    refine ⟨hx.1, ?_⟩
    by_contra h
    exact hx.2 (hsub h)
  -- the two sources have the same law of the driving data given the history
  have hfst : (J.map pack).map Prod.fst = ((L a).map pack).map Prod.fst := by
    have h : ∀ M : Measure DiskPair,
        (M.map pack).map Prod.fst = (M.map Prod.fst).map encodeRadial := by
      intro M
      rw [Measure.map_map measurable_fst hpack,
        Measure.map_map measurable_encodeRadial measurable_fst]
      rfl
    rw [h, h, hJ.2.1.1, hK.2.1.1]
  have hcd : condDistrib Prod.fst (hist s) (J.map pack)
      = condDistrib Prod.fst (hist s) ((L a).map pack) := by
    have h : ∀ M : Measure Run, M.map (fun x => (hist s x, x.1))
        = (M.map Prod.fst).map (fun z => (stopRadialCode s z, z)) := by
      intro M
      have hg : Measurable fun z : RadialCode => (stopRadialCode s z, z) :=
        (measurable_stopRadialCode s).prodMk measurable_id
      rw [Measure.map_map hg measurable_fst]
      rfl
    rw [condDistrib_def, condDistrib_def]
    congr 1
    rw [h, h, hfst]
  have hlawJ : condDistrib Prod.fst (hist s) (J.map pack) =ᵐ[(J.map pack).map (hist s)]
      (condDistrib id (hist s) (J.map pack)).map Prod.fst :=
    condDistrib_comp (μ := J.map pack) (X := hist s) (Y := id) (f := Prod.fst)
      (hhist s).aemeasurable aemeasurable_id measurable_fst
  have hlawK : condDistrib Prod.fst (hist s) ((L a).map pack)
      =ᵐ[((L a).map pack).map (hist s)]
      (condDistrib id (hist s) ((L a).map pack)).map Prod.fst :=
    condDistrib_comp (μ := (L a).map pack) (X := hist s) (Y := id) (f := Prod.fst)
      (hhist s).aemeasurable aemeasurable_id measurable_fst
  rw [← hcom.1] at hlawK
  filter_upwards [hfib, hnJ, hnK, hcan, hlawJ, hlawK] with c hf h1 h2 h3 h4 h5
  obtain ⟨hPJ, h1⟩ := h1
  obtain ⟨hQK, h2⟩ := h2
  have h4' := h4.trans (Kernel.map_apply _ measurable_fst c)
  have h5' := h5.trans (Kernel.map_apply _ measurable_fst c)
  have hlaw : ∀ (M : Measure Run) [IsProbabilityMeasure M],
      ((restarted M a q b s c).map pack).map (hist t)
        = ((condDistrib id (hist s) M c).map Prod.fst).map (tailHist s t) := by
    intro M _
    unfold restarted
    rw [Measure.map_map (hhist t) hpack,
      Measure.map_map ((hhist t).comp hpack) (fresh_meas a q b s c),
      Measure.map_map htm measurable_fst]
    rfl
  have hPmap : ((restarted (J.map pack) a q b s c).map pack).map (hist t)
      = (condDistrib id (hist s) (J.map pack) c).map (tailHist s t ∘ Prod.fst) := by
    rw [hlaw, Measure.map_map htm measurable_fst]
  have hQP : ((restarted ((L a).map pack) a q b s c).map pack).map (hist t)
      = ((restarted (J.map pack) a q b s c).map pack).map (hist t) := by
    rw [hlaw, hlaw, ← h4', ← h5', hcd]
  obtain ⟨hQ, h2Q⟩ : ∃ hQ : IsProbabilityMeasure ((L ((decodeRadial c).atCut a s)).map pack),
      ∀ᵐ d ∂((restarted (J.map pack) a q b s c).map pack).map (hist t),
        @fieldAt ((L ((decodeRadial c).atCut a s)).map pack) hQ t d
          = (fieldAt ((L a).map pack) (s+t) (glK c d)).map
              ((decodeRadial c).rechart (a.strength q) (chi q) b s) := by
    have key : ∃ hQ : IsProbabilityMeasure ((restarted ((L a).map pack) a q b s c).map pack),
        ∀ᵐ d ∂((restarted (J.map pack) a q b s c).map pack).map (hist t),
          @fieldAt ((restarted ((L a).map pack) a q b s c).map pack) hQ t d
            = (fieldAt ((L a).map pack) (s+t) (glK c d)).map
                ((decodeRadial c).rechart (a.strength q) (chi q) b s) :=
      ⟨hQK, by rw [← hQP]; exact h2⟩
    rw [h3] at key
    exact key
  refine ⟨hPJ, hQ, ?_⟩
  unfold pairedAt
  rw [hPmap] at h1 h2Q ⊢
  have hx1 := ae_of_ae_map (htm.comp measurable_fst).aemeasurable h1
  have hx2 := ae_of_ae_map (htm.comp measurable_fst).aemeasurable h2Q
  refine N21_2.ae_map_pred_standard (htm.comp measurable_fst) ?_
  filter_upwards [hf, hx1, hx2] with x hx h1x h2x
  obtain ⟨hc, hag, hpr, hlife⟩ := hx
  simp only [Function.comp_apply] at h1x h2x ⊢
  have hcJ : glJ c (tailHist s t x.1) = hist (s+t) x := by rw [← hc]; exact hglJ x hlife
  have hcK : glK c (tailHist s t x.1) = hist (s+t) x := by rw [← hc]; exact hglK x hlife
  have hr := (decodeRadial_continuous x.1).1
  have hdom : (decodeRadial (hist (s+t) x)).dom (s+t) = (decodeRadial x.1).dom (s+t) := by
    obtain ⟨-, gl, -, hgl⟩ := split_hist s t
    exact (hgl x hlife).2.2
  have hinv : (decodeRadial c).inv s = (decodeRadial x.1).inv s := by
    rw [← hc]; exact N27_1.DiskCongr.radialInv_congr (hist_W_eqOn s x.1)
  have hrc : (decodeRadial c).rechart (a.strength q) (chi q) b s
      = (decodeRadial x.1).rechart (a.strength q) (chi q) b s := by
    funext h; simp only [Radial.rechart, hinv]
  have hdt : (decodeRadial (tailHist s t x.1)).dom t
      = ((decodeRadial x.1).rest s).dom t := by
    have hcont : Continuous ((decodeRadial x.1).rest s).W ∧
        ∀ i, Continuous (((decodeRadial x.1).rest s).V i) :=
      ⟨(decodeRadial_continuous x.1).1.comp (continuous_const.add continuous_id),
        fun i => ((decodeRadial_continuous x.1).2 i).comp (continuous_const.add continuous_id)⟩
    have h := hist_W_eqOn t (encodeRadial ((decodeRadial x.1).rest s))
    rw [decodeRadial_encode hcont] at h
    exact N27_1.DiskCongr.radialDomain_congr h
  rw [hcJ, hrc] at h1x
  rw [hcK, hrc] at h2x
  rw [h1x, h2x, hdt]
  rw [hdom] at hag hpr
  haveI := hfield (J.map pack) (s+t) (hist (s+t) x)
  haveI := hfield ((L a).map pack) (s+t) (hist (s+t) x)
  exact ⟨fresh_phase hr a q b s t hag, fresh_frame hr a q b s t hpr⟩

end IGBlueprint.Lib.N24_2
