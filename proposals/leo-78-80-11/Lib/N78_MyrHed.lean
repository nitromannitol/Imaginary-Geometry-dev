import IGBlueprint.Lib.N78_MxuLaw
import IGBlueprint.Lib.N78_MvaFol
import IGBlueprint.Lib.N4_5ZM

/-!
# Node 78.1, `VanishStep`, 2: the harmonic part of the head alone

`test_head`: given the head, the mean of the field on a test supported in a compact connected set off the head is that of `flowMean` (the first half of
`N78_Mxu.law_head`). `head_mean`: so the density of ANY record of the head is, off the hull of the head, the mean `stageMean` of the stage at the time of the head.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Myr

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Kmn IGBlueprint.Lib.N78_Kmv IGBlueprint.Lib.N78_Mxu
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N78_Mva (Rec)
open IGBlueprint.Lib.N7_3Fin (Facts)
open QuantumZipper (fwdHull)

variable {q : ℝ} {w : Word} {S : PrefixStop}

/-- **The mean given the head**, on a compact connected set off the head. -/
theorem test_head (hq : 0 < q) (hq4 : q < 4) (hl : w.legal) (hS : S.Valid) {μ : Measure (Curve × HField)} [IsProbabilityMeasure μ]
    (hμ : μ = (paired q w).map fun x => (headOf S x.1, x.2)) (Φ : HTest) (K : Set ℂ) (hKc : IsCompact K) (hKp : IsPreconnected K) (hKH : K ⊆ points hWin)
    (hne : K.Nonempty) (hΦ : tsupport Φ ⊆ K) : ∀ᵐ c ∂μ.map Prod.fst, K ⊆ (offTr c : Set ℂ) → testMean μ Φ c = ∫ z, flowMean q w c z * Φ z := by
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
  have hsnd : μ.map Prod.snd = (paired q w).map Prod.snd := by
    rw [hμ, Measure.map_map measurable_snd hthr]; rfl
  have hm : Harmonic (points hWin) (w.mean q) := (N2_2Integrand.mean_ext w q).1
  have hi : ∀ ψ : HTest, Integrable (fun ω => h ω ψ) e.law := fun ψ => by
    have h1 := integrable_test hm (hsnd.trans (N37_3.paired_snd hq hw.1)) ψ
    rw [← hpair] at h1
    exact h1.comp_measurable (hZ.prodMk hhm)
  have hflow : Measurable fun p : Curve × ℂ => flowMean q w p.1 p.2 :=
    (N78_Kme.flowMeas q hq hq4).comp (measurable_const.prodMk measurable_id)
  obtain ⟨z₀, hz₀⟩ := hne
  exact kernel_of_cond hZ hhm hpair Φ (hi Φ) _ hG hZm (D := {c : Curve | K ⊆ (offTr c : Set ℂ)}) (N4_5ZV.measurableSet_compact_subset_offTr hKc)
    (StronglyMeasurable.integral_prod_right' (f := fun p : Curve × ℂ => flowMean q w p.1 p.2 * Φ p.2)
      (hflow.mul (Φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable).measurable
    (ball_head hq hw hC hF hrun hMC r hR hτ (fun n => hRm n.le_succ) (fun n => hτm n.le_succ) hle hRl hRt hcase' Φ hKc hKp hKH hz₀ hΦ)

/-- **The density of a record of the head** at a stage of the line. -/
theorem head_mean (hq : flowing q) (hl : w.legal) (hS : S.Valid) {g : Curve → ℂ → ℝ}
    (R : Rec (w.field q) (fun h => headOf S (graphPath q w h)) Curve.finiteTrace g) :
    ∀ᵐ h ∂w.field q, ∀ (a : Stage) (T : ℝ≥0), Facts w a → IsRunOf w a.path a → (T : ℝ≥0∞) < a.life → a.segment T = headOf S (graphPath q w h) →
      EqOn (g (headOf S (graphPath q w h))) (N4_5W.stageMean q w a T) (H \ fwdHull (drv a) T) := by
  have hw : w.ready := N5_2.ready_of_legal hl
  have hG : FieldGraph q w (graphPath q w) := N47_3Fin.graph_spec hq.1 hw.1
  have hgff := N78_Mco.gff_word q w
  have hP : IsProbabilityMeasure (w.field q) := hgff.1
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
  -- the mean of a bump, in two ways
  have h1 : ∀ᵐ h ∂w.field q, ∀ n i : ℕ, closedBall (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1)) ⊆ (offTr (L h) : Set ℂ) →
      ∫ z, g (L h) z * bmp n (TopologicalSpace.denseSeq ℂ i) z = ∫ z, flowMean q w (L h) z * bmp n (TopologicalSpace.denseSeq ℂ i) z := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
    set x := TopologicalSpace.denseSeq ℂ i
    have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_cases hx : closedBall x (1 / ((n : ℝ) + 1)) ⊆ points hWin
    · have a1 := test_head hq.1 hq.2 hl hS hμ (bmp n x) _ (isCompact_closedBall _ _) (convex_closedBall _ _).isPreconnected hx
        ⟨x, mem_closedBall_self hr.le⟩ (bmp_supp n x)
      rw [hfst] at a1
      have a2 := N42_1Fin.condExp_readSigma (P := w.field q) hL (hint (bmp n x))
      filter_upwards [ae_of_ae_map hL.aemeasurable a1, a2, condExp_eq hL measurable_id hpair (bmp n x) (hint _), R.kern.condExp_apply hgff (bmp n x), R.int]
        with h b1 b2 b3 b4 b5 hK
      rw [← N25_2.regular_apply b5, ← b1 hK]
      exact b4.symm.trans (b2.trans b3)
    · exact ae_of_all _ fun h hK => absurd (hK.trans sdiff_subset) hx
  filter_upwards [h1, R.harm] with h a b c T hF hR hT hs
  have hO : IsOpen (H \ fwdHull (drv c) T) := QuantumZipper.FwdHolo.isOpen_compl_fwdHull (cont_drv hF) T.coe_nonneg
  have hst : (RootData.stopped c T).path = L h := (stop_seg hF hT).trans hs
  have hoff : H \ fwdHull (drv c) T ⊆ (offTr (L h) : Set ℂ) := by
    rw [← hst, trace_stop hF hT, N4_5ZP.offAt_eq, ENNReal.toNNReal_coe]
    refine fun z hz => ⟨hz.1, fun h1 => hz.2 ?_⟩
    exact (N10_4Fin.hull_fill hF.gen hT).symm.subset ⟨hz.1, .inl (subset_closure h1)⟩
  have hflow : EqOn (flowMean q w (L h)) (N4_5W.stageMean q w c T) (H \ fwdHull (drv c) T) := fun z hz => by
    rw [← hst]; exact flowMean_open hF hR hT hz.1 hz.2
  have hcont : ContinuousOn (N4_5W.stageMean q w c T) (H \ fwdHull (drv c) T) :=
    N4_5ZM.continuousOn_stageMean q w (cont_drv hF) hF.zero T sdiff_subset fun x hx => hx.2
  refine fun z hz => (eq_of_bumps hO sdiff_subset (fun z hz => (b z (hoff hz)).1.continuousAt.continuousWithinAt)
    (hcont.congr hflow) (fun n i hK => a n i (hK.trans hoff)) hz).trans (hflow hz)

end IGBlueprint.Lib.N78_Myr
