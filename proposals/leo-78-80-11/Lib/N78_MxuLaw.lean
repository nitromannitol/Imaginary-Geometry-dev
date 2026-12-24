import IGBlueprint.Lib.N78_MxuCnd
import IGBlueprint.Lib.N78_MxuThr
import IGBlueprint.Lib.N78_KmcFin
import IGBlueprint.Lib.N78_KmeEnd

/-!
# Node 78.1, `StopStep`: the head of a prefix stop is a local record

`law_head`: given the head of a legal word's line, the field is Gaussian with the variance of the complement of the head, about its own mean (the proof of
`E3.gauss_of`, with `ball_head`, `green_head`, `far_head`). `rec_head`: the head of the boundary line is a record with a density, for each valid prefix stop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mxu

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Kmn IGBlueprint.Lib.N78_Kmv
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N78_Mva (Rec)

variable {q : ℝ} {w : Word} {S : PrefixStop}

theorem thin_head (hS : S.Valid) (ν : Measure Curve) (hthin : ThinTrace ν) : ThinTrace (ν.map (headOf S)) := by
  intro K hK hKH
  refine (ae_map_iff (head_meas hS).aemeasurable (measurableSet_thin hK)).2 ?_
  filter_upwards [hthin K hK hKH] with c ⟨α, C, hα, h⟩
  refine ⟨α, C, hα, fun ε hε => (measure_mono ?_).trans (h ε hε)⟩
  exact fun z hz => ⟨hz.1, hz.2.imp fun y hy => ⟨prefix_trace (head_prefix hS c) hy.1, hy.2⟩⟩

/-- **The law of the field given the head.** -/
theorem law_head (hq : 0 < q) (hq4 : q < 4) (hl : w.legal) (hS : S.Valid) {μ : Measure (Curve × HField)} [IsProbabilityMeasure μ]
    (hμ : μ = (paired q w).map fun x => (headOf S x.1, x.2)) (φ : HTest) :
    ∀ᵐ c ∂μ.map Prod.fst, ∫ u, cis (u φ) ∂μ.condKernel c = charGaussian (testMean μ φ c) (greenCov (offTr c) φ φ) := by
  have hw : w.ready := N5_2.ready_of_legal hl
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw q w (coupled q w) :=
    Classical.epsilon_spec (n2_3.1 q hq w hw.1).1.exists
  have hP : IsProbabilityMeasure e.law := hC.1
  have hhm : Measurable h := hC.2.1.2.1
  have r : RecordedDrive w X := N2_2.recordedDrive_of_coupling hC
  have hfa := ae_facts ⟨hq, hq4.le⟩ hw hC hXm hfg
  have hF : ∀ᵐ ω ∂e.law, N7_3Fin.Facts w (X ω) := hfa.mono fun _ h => h.1
  have hgood : ∀ᵐ ω ∂e.law, X ω ∈ StrongMarkov.GoodSt := by
    have h1 := IGBlueprint.Lib.N6_5.ae_goodSt_legal hq hl
    rw [← N4_5ZN.map_stageLaw hq hw.1 hC hXm hfg] at h1
    exact ae_of_ae_map hXm.aemeasurable h1
  have hrun : ∀ᵐ ω ∂e.law, IsRunOf w (X ω).path (X ω) := by
    filter_upwards [hF, hC.2.1.1.2.2.2.2] with ω a b using run_of a b
  have hMC : ∀ᵐ ω ∂e.law, N18_1Fin.MeanConv q w (X ω) := hfa.mono fun ω h => meanConv h.1 (h.2 hl) hl
  obtain ⟨R, τ, hR, hτ, hRm, hτm, hle, hRl, hRt, Z, hZm, hZe, hcase⟩ := stops_head hq hw hC hXm hfg hF hgood r hS
  have hcase' : ∀ᵐ ω ∂e.law, Halt X Z R τ ω := hcase
  have hG : ⨆ n, (hτ n).measurableSpace ≤ e.sigma := iSup_le fun n => (hτ n).measurableSpace_le
  have hZ : Measurable Z := hZm.mono hG le_rfl
  have hthr : Measurable fun x : Curve × HField => (headOf S x.1, x.2) := ((head_meas hS).comp measurable_fst).prodMk measurable_snd
  have h1 := N37_3.aemeasurable_pathPair hq hw.1
  have hpair : e.law.map (fun ω => (Z ω, h ω)) = μ := by
    have hXh : Measurable fun ω => (X ω, h ω) := hXm.prodMk hhm
    rw [← hlaw] at h1
    rw [hμ]
    unfold paired
    rw [AEMeasurable.map_map_of_aemeasurable hthr.aemeasurable (hlaw ▸ h1), ← hlaw,
      AEMeasurable.map_map_of_aemeasurable (hthr.comp_aemeasurable h1) hXh.aemeasurable]
    exact Measure.map_congr (hZe.mono fun ω hω => Prod.ext hω rfl)
  have hthin : ThinTrace (μ.map Prod.fst) := by
    have e1 : μ.map Prod.fst = ((paired q w).map Prod.fst).map (headOf S) := by
      rw [hμ, Measure.map_map measurable_fst hthr, Measure.map_map (head_meas hS) measurable_fst]; rfl
    rw [e1]
    exact thin_head hS _ (N78_Thn.thinTraceStep q hq hq4 w hw.1 hw)
  have hsnd : μ.map Prod.snd = (paired q w).map Prod.snd := by
    rw [hμ, Measure.map_map measurable_snd hthr]; rfl
  have hm : Harmonic (points hWin) (w.mean q) := (N2_2Integrand.mean_ext w q).1
  have hi : ∀ ψ : HTest, Integrable (fun ω => h ω ψ) e.law := fun ψ => by
    have h1 := integrable_test hm (hsnd.trans (N37_3.paired_snd hq hw.1)) ψ
    rw [← hpair] at h1
    exact h1.comp_measurable (hZ.prodMk hhm)
  have hfst : μ.map Prod.fst = e.law.map Z := fst_law hZ hhm hpair
  have hσG : MeasurableSpace.comap Z inferInstance ≤ ⨆ n, (hτ n).measurableSpace := hZm.comap_le
  have hσ : MeasurableSpace.comap Z inferInstance ≤ e.sigma := hσG.trans hG
  have hflow : Measurable fun p : Curve × ℂ => flowMean q w p.1 p.2 :=
    (N78_Kme.flowMeas q hq hq4).comp (measurable_const.prodMk measurable_id)
  have hball : ∀ (Φ : HTest) (K : Set ℂ), IsCompact K → IsPreconnected K → K ⊆ points hWin → K.Nonempty → tsupport Φ ⊆ K →
      ∀ᵐ ω ∂e.law, K ⊆ (offTr (Z ω) : Set ℂ) →
        (e.law[fun ω => h ω Φ | ⨆ n, (hτ n).measurableSpace]) ω = ∫ z, flowMean q w (Z ω) z * Φ z := fun Φ K hKc hKp hKH ⟨z₀, hz₀⟩ hΦ =>
    ball_head hq hw hC hF hrun hMC r hR hτ (fun n => hRm n.le_succ) (fun n => hτm n.le_succ) hle hRl hRt hcase' Φ hKc hKp hKH hz₀ hΦ
  have hoff : ∀ (Φ : HTest) (K : Set ℂ), IsCompact K → IsPreconnected K → K ⊆ points hWin → K.Nonempty → tsupport Φ ⊆ K →
      ∀ᵐ c ∂μ.map Prod.fst, K ⊆ (offTr c : Set ℂ) → testMean μ Φ c = ∫ z, flowMean q w c z * Φ z := fun Φ K hKc hKp hKH hne hΦ =>
    kernel_of_cond hZ hhm hpair Φ (hi Φ) _ hG hZm (D := {c : Curve | K ⊆ (offTr c : Set ℂ)}) (N4_5ZV.measurableSet_compact_subset_offTr hKc)
      (StronglyMeasurable.integral_prod_right' (f := fun p : Curve × ℂ => flowMean q w p.1 p.2 * Φ p.2)
        (hflow.mul (Φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable).measurable (hball Φ K hKc hKp hKH hne hΦ)
  -- tests off the head, then all tests
  have hfar := far_head (G := ⨆ n, (hτ n).measurableSpace) (Z := Z) hq hw hfst hZ.aemeasurable hsnd hi hball hoff
  have hall := cross_core (Y := fun ψ => e.law[fun ω => h ω ψ | ⨆ n, (hτ n).measurableSpace])
    (A := fun ψ => e.law[fun ω => |h ω ψ| | ⨆ n, (hτ n).measurableSpace]) q hq w hw.1 hZ hhm hpair hsnd hthin hi
    (fun ψ => integrable_condExp) (fun ψ => integrable_condExp) (fun ψ => abs_cond _ (hi ψ))
    (fun ψ => condExp_condExp_of_le hσG hG) (fun s f => by
      have a := condExp_finsetSum (μ := e.law) (s := s) (f := fun j ω => h ω (f j)) (fun j _ => hi _) (⨆ n, (hτ n).measurableSpace)
      have e1 : (∑ j ∈ s, fun ω => h ω (f j)) = fun ω => h ω (∑ j ∈ s, f j) := by
        funext ω
        rw [Finset.sum_apply, ← map_sum]
      rw [e1] at a
      filter_upwards [a] with ω b
      rw [b, Finset.sum_apply]) hfar φ
  -- the conditional character
  set g : Curve → ℂ := fun c => charGaussian (testMean μ φ c) (greenCov (offTr c) φ φ) with hg
  have hgm : Measurable g := measurable_charGaussian.comp ((measurable_testMean φ).prodMk (N4_5M.measurable_cov_offTr φ φ))
  have hcG : e.law[fun ω => cis (h ω φ) | ⨆ n, (hτ n).measurableSpace] =ᵐ[e.law] fun ω => g (Z ω) := by
    filter_upwards [green_head hq hw hC hF r hτ hRm (fun n => hτm n.le_succ) hle hRl hRt hcase' hhm φ, hall] with ω a b
    rw [a, b]
  have hci : Integrable (fun ω => cis (h ω φ)) e.law :=
    Integrable.of_bound ((measurable_cis φ).comp hhm).aestronglyMeasurable 1 (Eventually.of_forall fun ω => N4_5L.norm_cis_le _)
  have hZc : e.law[fun ω => cis (h ω φ) | MeasurableSpace.comap Z inferInstance] =ᵐ[e.law] fun ω => g (Z ω) := by
    refine (condExp_condExp_of_le hσG hG).symm.trans ((condExp_congr_ae hcG).trans ?_)
    exact (condExp_of_stronglyMeasurable (f := fun ω => g (Z ω)) hσ (hgm.comp (comap_measurable Z)).stronglyMeasurable
      (integrable_condExp.congr hcG)).eventuallyEq
  have hker := cond_fun hZ hhm hpair (measurable_cis φ).stronglyMeasurable hci
  have hkm : Measurable fun c => ∫ u, cis (u φ) ∂μ.condKernel c :=
    ((measurable_cis φ).stronglyMeasurable.integral_kernel (κ := μ.condKernel)).measurable
  rw [hfst]
  refine (ae_map_iff hZ.aemeasurable (measurableSet_eq_fun hkm hgm)).2 ?_
  filter_upwards [hker, hZc] with ω a b
  exact a.symm.trans b

/-- **The head of the boundary line is a record with a density**, for each valid prefix stop. -/
theorem rec_head (hq : flowing q) (hl : w.legal) (hS : S.Valid) :
    ∃ g : Curve → ℂ → ℝ, Rec (w.field q) (fun h => headOf S (graphPath q w h)) Curve.finiteTrace g := by
  have hw : w.ready := N5_2.ready_of_legal hl
  have hG : FieldGraph q w (graphPath q w) := N47_3Fin.graph_spec hq.1 hw.1
  have hP : IsProbabilityMeasure (w.field q) := (N78_Mco.gff_word q w).1
  set L : HField → Curve := fun h => headOf S (graphPath q w h) with hLd
  have hL : Measurable L := (head_meas hS).comp hG.1
  have hthr : Measurable fun x : Curve × HField => (headOf S x.1, x.2) := ((head_meas hS).comp measurable_fst).prodMk measurable_snd
  have hpair : (w.field q).map (fun h => (L h, id h)) = (paired q w).map fun x => (headOf S x.1, x.2) := by
    rw [N78_Mst.paired_eq hq.1 hw.1 hG]
    exact (Measure.map_map hthr (hG.1.prodMk measurable_id)).symm
  set μ := (paired q w).map fun x => (headOf S x.1, x.2) with hμ
  have hμP : IsProbabilityMeasure μ := by
    rw [← hpair]
    exact (Measure.isProbabilityMeasure_map_iff (hL.prodMk measurable_id).aemeasurable).2 inferInstance
  have hint : ∀ φ : HTest, Integrable (fun h : HField => h φ) (w.field q) := N78_Mli.gff_int (N78_Msp.mean_harmonic q w)
  have hfst : μ.map Prod.fst = (w.field q).map L := fst_law hL measurable_id hpair
  obtain ⟨M, -, k, -⟩ := N43_5Fin.kern_of_char (P := w.field q) (m := w.mean q) rfl (N43_5Fin.mean_word q w) hint hL (F := L) hL.aemeasurable rfl
    (S := Curve.finiteTrace) (fun O hO _ => N78_Mse.curve_sets hO) (A := fun h => H \ (L h).finiteTrace)
    (ae_of_all _ fun h => ⟨QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _), rfl⟩) (fun φ => by
      have hci : Integrable (fun h : HField => cis (id h φ)) (w.field q) :=
        N42_1Fin.integrable_cis (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable
      have h1 := law_head hq.1 hq.2 hl hS hμ φ
      rw [hfst] at h1
      filter_upwards [cond_fun hL measurable_id hpair (measurable_cis φ).stronglyMeasurable hci, condExp_eq hL measurable_id hpair φ (hint φ),
        ae_of_ae_map hL.aemeasurable h1] with h a b c
      refine a.trans (c.trans ?_)
      exact congrArg (fun x => charGaussian x _) b.symm)
  obtain ⟨g, hg, -⟩ := N78_Mva.rec_of_kern hL (fun O hO => N78_Mse.curve_sets hO)
    (fun y => QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _)) k (by
      filter_upwards [N78_Mse.graph_thin hq.1 hq.2 hw hG, N79_1PosSta.ae_graph hq hw] with h a b
      refine ⟨N78_Mse.ThinIn.mono (preimage_mono (prefix_trace (head_prefix hS _))) a, N78_Mse.attached_curve ?_⟩
      rw [prefix_start (head_prefix hS _), b.2.1]
      exact N78_Mse.zero_not_half)
  exact ⟨g, hg⟩

end IGBlueprint.Lib.N78_Mxu
