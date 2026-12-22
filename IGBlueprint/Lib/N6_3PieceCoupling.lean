import IGBlueprint.Lib.N6_3CondAll
import IGBlueprint.Lib.N6_3CoverSet
import IGBlueprint.Lib.N6_3BWord
import IGBlueprint.Lib.N6_3MergeAC
import IGBlueprint.Lib.N6_3MergeLine
import IGBlueprint.Lib.N6_3MergeAfter
import IGBlueprint.Lib.N6_3FinishMiss
import IGBlueprint.Lib.N6_3DomOpen
import IGBlueprint.Lib.N6_3Line
import IGBlueprint.Lib.N7_1Norm

/-!
# Node 6.3: a merger coupling on each piece of the cover

IG.tex 2382-2413. For a legal word `w` with marks in `(-M, M)` and `y > M + 3`, alter the field on
`(y-e, y)` (the steps `altSteps k w y e` of `pairWord w (y-e) y a`, `a = -2 - L - R`). On the
paired law of the first line `A` (from `0`) and the field, with the second line `B` from `y` a
function of the field, the event that `B` lands on the chosen subarc of `A` and merges
(`N6_3MeetEvent.mergeEvent`) gives a merger coupling (`N6_3MergeAC.MergeCouplingAC`) on every
piece `E` of the cover:

* the law of `A` dominates the chord of `w` on `E` (frozen n6_1, through `N6_3Pair.restrict_ac_pair`);
* the merger event charges every positive event of `A` in `E` (`N6_3CondAll`, node 4.5 / 5.2 / 5.4);
* on the merger event the reversed lines share their terminal germ (`N6_3MergeLine`);
* the terminal germ of `B` on the strip-miss event is dominated by the terminal reference
  (frozen n6_1 and n3_2, through `N6_3DomOpen.dom_altered_open`).

The pocket field law is taken from the completed-pocket premise (advisor answer Q010), so the
excursion of `A` over `y` may close at infinity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N6_3PieceCoupling
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N6_3Box IGBlueprint.Lib.N6_3Interval
  IGBlueprint.Lib.N6_3Pair

/-- The steps of the altered field. -/
abbrev altSteps (k : ℝ) (w : Word) (y e : ℝ) : Steps :=
  N7_1H.stepsOf k (pairWord w (y - e) y (-2 - w.total .left - w.total .right))

/-- The end of a mapped curve. -/
theorem map_finish (C : Curve) {f : Sph → Sph} (hf : Continuous f) :
    (C.map f).finish = f C.finish := by
  rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) hf.continuousOn, N4_3Rep.finish_ofRaw,
    N17_2Chart.comp_apply]
  exact congrArg f (N1_2.run_eq_rep C 1).symm

/-- Translating a curve and back. -/
theorem map_translate_back (C : Curve) (y : ℝ) :
    (C.map (translate (y : ℂ))).map (translate (-(y : ℂ))) = C := by
  rw [N61_1.map_comp_curve (N5_2.continuous_translate _) (N5_2.continuous_translate _)]
  have h : translate (-(y : ℂ)) ∘ translate (y : ℂ) = id := by
    funext z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show ((z + (y : ℂ) + -(y : ℂ) : ℂ) : Sph) = (z : Sph)
      congr 1
      ring
  rw [h, N61_1.map_id_curve]

/-- The flow-line word of a ready word is ready. -/
theorem fw_ready {k : ℝ} (hk : 0 < k) {v : Word} (hv : v.ready) : (N7_1N.fw k v).ready := by
  obtain ⟨ho, hc, -⟩ := N7_1N.norm_word hk hv.1
  refine ⟨ho, fun h => hv.2 ?_⟩
  rw [N15_1.threshold_iff_cum] at h ⊢
  rwa [hc, hc] at h

/-- **A merger coupling on a piece of the cover**, given the pocket guard on the piece. -/
theorem piece_coupling {k : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k)
    (hcomp : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped k w) (L.stopped k v))
    {w : Word} (hw : w.legal)
    (hrev : (adjLaw k (w.total .left) (w.total .right)).map Curve.rev =
      N6_3.termRef k (w.total .right) (w.total .left))
    {M y e q1 q2 : ℝ} (hM : ∀ x ∈ w.marks, |x| < M) (hy : M + 3 < y) (he : 0 < e) (he1 : e < 1)
    {E : Set Curve} (hEsub : E ⊆ Miss (oneBox (y - e / 2) (2 * e)))
    [IsProbabilityMeasure (paired k ((altSteps k w y e).word k 0 0))]
    (hE : ∀ᵐ c ∂(paired k ((altSteps k w y e).word k 0 0)).fst, c ∈ E →
      PocketFields k ((altSteps k w y e).word k 0 0) c
        ((paired k ((altSteps k w y e).word k 0 0)).condKernel c) → ∃ p : Pocket,
      p.ofChord c ∧
      InteractingSLE.IsGFFWithBoundaryData
        ((paired k ((altSteps k w y e).word k 0 0)).condKernel c) (p.inPocket k)
        (N5_2.wordSteps k (N5_3.pocketWord p ((altSteps k w y e).word k 0 0) (-2))).value
        (N5_2.wordSteps k (N5_3.pocketWord p ((altSteps k w y e).word k 0 0) (-2))).changes ∧
      p.side = .right ∧ p.chart (realPt 1) = realPt y ∧
      p.first < q1 ∧ q1 < q2 ∧ q2 < p.last ∧ c.Simple ∧ c.finish = pole ∧
      realPt y ∉ c.trace ∧ Disjoint (c.run '' Icc q1 1) (realPt '' Icc (-M) (y - e))) :
    N6_3MergeAC.MergeCouplingAC k w E := by
  set b := altSteps k w y e with hbdef
  have hL : -2 < w.total .left := N6_3.total_gt hw .left
  have hR : -2 < w.total .right := N6_3.total_gt hw .right
  have hbv : b.valid := N7_1H.stepsOf_valid k _
  have hmk : ∀ x ∈ w.marks, x + 3 * e ≤ y := by
    intro x hx
    have := abs_lt.1 (hM x hx)
    linarith [this.2]
  have hM0 : 0 < M := lt_of_le_of_lt (abs_nonneg 0) (hM 0 (N6_3Pair.mem_marks.2 (Or.inl rfl)))
  have hw''r : (pairWord w (y - e) y (-2 - w.total .left - w.total .right)).ready := by
    refine N6_3Pair.ready_pair (N5_2.ready_of_legal hw) (by linarith) (by linarith) ?_
    intro x hx
    obtain ⟨c, hc⟩ := N6_3Pair.mem_range_xR.1 hx
    have := abs_lt.1 (hM x (N6_3Altered.right_mark hc))
    linarith [this.2]
  have hu : (b.word k 0 0).ready := fw_ready hk.1 hw''r
  obtain ⟨hv, hB⟩ := N6_3BWord.seed_ready (y := y) hk.1 hM (by linarith) he he1 hL hR
  haveI : IsProbabilityMeasure (paired k (b.word k 0 0)) :=
    N4_1.isProbabilityMeasure_paired hk.1 hu.1
  set P := paired k (b.word k 0 0) with hPdef
  -- the field and the two lines on the paired space
  have : IsProbabilityMeasure ((pairWord w (y - e) y (-2 - w.total .left - w.total .right)).field k) :=
    N7_1F.isProb_word k _
  have hh₀ : InteractingSLE.IsGFFWithBoundaryData
      ((pairWord w (y - e) y (-2 - w.total .left - w.total .right)).field k) id b.value
      (b.changes : Set ℝ) := by
    show InteractingSLE.IsGFFWithBoundaryData _ id
      ((pairWord w (y - e) y (-2 - w.total .left - w.total .right)).heights k)
      (N7_1H.marksF (pairWord w (y - e) y (-2 - w.total .left - w.total .right)) : Set ℝ)
    rw [N7_1H.coe_marksF]
    exact N7_1F.gff_word k _
  have hh : InteractingSLE.IsGFFWithBoundaryData P Prod.snd b.value b.changes :=
    N6_3PairedCoupling.gff_paired_zero hk hbv hh₀
  obtain ⟨A', hA'⟩ := N6_3Line.exists_boundaryLine hk.1 hbv 0 0 hh
  obtain ⟨B', hB'⟩ := N6_3Line.exists_boundaryLine hk.1 hbv y 0 hh
  have hid := N6_3PairedCoupling.ae_identify hk hA' hB'
  have hLaw := N5_2.recentered_word_law hk.1 hA' hB'
  rw [sub_zero] at hLaw
  -- the second line, recentred, as a function of the field
  have hBmm : Measurable fun z : Curve × HField => N6_3CondLine.secondLine k (b.word k y 0) y z.2 :=
    (N6_3CondLine.measurable_secondLine hk.1 hv.1 y).comp measurable_snd
  have hback : ∀ᵐ z ∂P, (B' z).map (translate (-(y : ℂ))) =
      N6_3CondLine.secondLine k (b.word k y 0) y z.2 := by
    filter_upwards [hid] with z hz
    rw [hz.2]
    exact map_translate_back _ y
  have hBlaw : P.map (fun z => (B' z).map (translate (-(y : ℂ)))) = chordal k (b.word k y 0) :=
    N6_3Line.law_boundaryLine hk.1 hB'
  have hBaem : AEMeasurable (fun z => (B' z).map (translate (-(y : ℂ)))) P :=
    hBmm.aemeasurable.congr (hback.mono fun z hz => hz.symm)
  have hBmlaw : P.map (fun z : Curve × HField => N6_3CondLine.secondLine k (b.word k y 0) y z.2) =
      chordal k (b.word k y 0) :=
    (Measure.map_congr hback).symm.trans hBlaw
  have hBmsimp : ∀ᵐ z ∂P, (N6_3CondLine.secondLine k (b.word k y 0) y z.2).Simple := by
    have h : ∀ᵐ C ∂P.map (fun z : Curve × HField =>
        N6_3CondLine.secondLine k (b.word k y 0) y z.2), C.Simple := by
      rw [hBmlaw]
      exact N5_2.ae_chordal_simple_ready hk hv
    exact MeasureTheory.ae_of_ae_map hBmm.aemeasurable h
  have hfin : ∀ᵐ z ∂P, ∀ n : ℕ,
      N6_3CondLine.secondLine k (b.word k y 0) y z.2 ∈ MissS (Strip (-M - y) (-e) (N6_3.rad n)) →
      (N6_3CondLine.secondLine k (b.word k y 0) y z.2).finish = pole := by
    rw [ae_all_iff]
    intro n
    have hn : (0 : ℝ) < N6_3.rad n := by
      unfold N6_3.rad
      positivity
    exact N6_3FinishMiss.ae_finish_of_missS hk.1 hcomp hM (by linarith) he he1 hn hL hR
      hBmm.aemeasurable hBmlaw
  -- the hypotheses of the conditional positivity
  have hBf : ∀ᵐ z ∂P,
      let C := graphPath k (b.word k y 0) (pullAdd hWin (fun x => x + (y : ℝ)) (fun _ => 0) z.2)
      (∃ n : ℕ, C ∈ MissS (Strip (-M - y) (-e) (N6_3.rad n))) →
        (C.map (translate ((y : ℝ) : ℂ))).finish = pole := by
    filter_upwards [hfin] with z hz
    intro C hC
    obtain ⟨n, hn⟩ := hC
    exact (map_finish _ (N5_2.continuous_translate _)).trans
      ((congrArg (translate ((y : ℝ) : ℂ)) (hz n hn)).trans rfl)
  have hmerge : ∀ᵐ z ∂P,
      let C := graphPath k (b.word k y 0) (pullAdd hWin (fun x => x + (y : ℝ)) (fun _ => 0) z.2)
      z.1.finish = pole → z.1.Simple → (C.map (translate ((y : ℝ) : ℂ))).Simple →
        ∀ sB rA : ℝ, sB ∈ unitInterval → rA ∈ unitInterval →
        (C.map (translate ((y : ℝ) : ℂ))).run sB = z.1.run rA →
        (C.map (translate ((y : ℝ) : ℂ))).run sB ≠ pole →
        (C.map (translate ((y : ℝ) : ℂ))).run sB ≠ (C.map (translate ((y : ℝ) : ℂ))).run 0 →
        (C.map (translate ((y : ℝ) : ℂ))).trace ⊆
          (C.map (translate ((y : ℝ) : ℂ))).run '' Icc 0 sB ∪ z.1.run '' Icc rA 1 ∪ {pole} := by
    filter_upwards [hid, N6_3MergeAfter.ae_trace_after_merge hk hbv hh hA' hB'] with z hz hm
    obtain ⟨hA, hB⟩ := hz
    rw [hA, hB] at hm
    exact hm
  have hposae := N6_3CondAll.ae_cond_merge_pos hk h41 hbv (sub_zero y) hu hv hB hLaw he hBf hmerge
    hE
  -- the coupling
  set Mset : Set (Curve × HField) := {z | (z.1, N6_3CondLine.secondLine k (b.word k y 0) y z.2) ∈
    N6_3MeetEvent.mergeEvent M y e} with hMset
  have hMm : MeasurableSet Mset :=
    (N6_3MeetEvent.measurableSet_mergeEvent M y e).preimage (measurable_fst.prodMk hBmm)
  have hac : (chordal k w).restrict E ≪ P.map Prod.fst := by
    have hfw : chordal k (b.word k 0 0) =
        chordal k (pairWord w (y - e) y (-2 - w.total .left - w.total .right)) :=
      (N7_1N.norm_word hk.1 hw''r.1).2.2
    rw [hPdef, N4_5ZT.paired_fst hk.1 hu.1, hfw]
    exact N6_3Pair.restrict_ac_pair hcomp (N5_2.ready_of_legal hw) he hmk _ hEsub
  refine ⟨Curve × HField, inferInstance, P, Prod.fst, fun z => (B' z).rev, Mset, measurable_fst,
    hac, fun S hS hSE h0 => N6_3CondPos.pos_of_condKernel hMm hposae hS hSE h0, ?_, ?_⟩
  · filter_upwards [hid, N6_3MergeLine.ae_germ_of_meet hk hbv hh hA' hB', hfin, hBmsimp] with
      z hz hg hf hs hzM G hG
    obtain ⟨hA, hB⟩ := hz
    obtain ⟨⟨n, hn⟩, hcf, hft⟩ := hzM
    have hBfin : (B' z).finish = pole := by
      rw [hB]
      exact (map_finish _ (N5_2.continuous_translate _)).trans
        ((congrArg (translate ((y : ℝ) : ℂ)) (hf n hn)).trans rfl)
    have hBs : (B' z).Simple := by
      rw [hB]
      exact N59_2.map_simple hs (N5_2.continuous_translate _) (N5_2L.translate_injective _)
    have hft' : (B' z).firstTime z.1.trace < 1 := by
      rw [hB]
      exact hft
    have hmeet : ¬ NoMeeting (A' z) (B' z) := by
      rw [hA]
      exact N6_3MeetEvent.not_noMeeting_of_firstTime (c := z.1) hBs hBfin hft'
    have hAf : (A' z).finish = pole := by
      rw [hA]
      exact hcf
    have h := hg hAf hBfin hmeet G hG
    rw [hA] at h
    exact h
  · intro G hG h0
    have hd := N6_3DomOpen.dom_altered_open hk.1 hcomp hM (by linarith) he he1 hL hR hrev hBaem
      hBlaw hG h0
    refine measure_mono_null_ae ?_ hd
    filter_upwards [hback] with z hz hzM
    obtain ⟨⟨n, hn⟩, -, -⟩ := hzM.1
    refine ⟨⟨n, ?_⟩, hzM.2⟩
    show (B' z).map (translate (-(y : ℂ))) ∈ MissS (Strip (-M - y) (-e) (N6_3.rad n))
    rw [hz]
    exact hn

/-- **A merger coupling on each piece of the cover**, with the field law of the pocket over `y`
from the completed-pocket premise (advisor answer Q010). -/
theorem cover_piece_coupling (hC : N6_3PocketRecords.CompletedPocketLaw) {k : ℝ} (hk : flowing k)
    (h41 : N4_6.Launch41 k)
    (hcomp : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped k w) (L.stopped k v))
    {w : Word} (hw : w.legal)
    (hrev : (adjLaw k (w.total .left) (w.total .right)).map Curve.rev =
      N6_3.termRef k (w.total .right) (w.total .left))
    {M y e q1 q2 : ℝ} (hM : ∀ x ∈ w.marks, |x| < M) (hy : M + 3 < y) (he : 0 < e) (he1 : e < 1) :
    N6_3MergeAC.MergeCouplingAC k w (N6_3CoverSet.coverSet M y e q1 q2) := by
  have hM0 : 0 < M := lt_of_le_of_lt (abs_nonneg 0) (hM 0 (N6_3Pair.mem_marks.2 (Or.inl rfl)))
  have hw''r : (pairWord w (y - e) y (-2 - w.total .left - w.total .right)).ready := by
    refine N6_3Pair.ready_pair (N5_2.ready_of_legal hw) (by linarith) (by linarith) ?_
    intro x hx
    obtain ⟨c, hc⟩ := N6_3Pair.mem_range_xR.1 hx
    have := abs_lt.1 (hM x (N6_3Altered.right_mark hc))
    linarith [this.2]
  have hu : ((altSteps k w y e).word k 0 0).ready := fw_ready hk.1 hw''r
  haveI : IsProbabilityMeasure (paired k ((altSteps k w y e).word k 0 0)) :=
    N4_1.isProbabilityMeasure_paired hk.1 hu.1
  have hfst : (paired k ((altSteps k w y e).word k 0 0)).fst =
      chordal k ((altSteps k w y e).word k 0 0) := N4_5ZT.paired_fst hk.1 hu.1
  have hsimp : ∀ᵐ c ∂(paired k ((altSteps k w y e).word k 0 0)).fst, c.Simple := by
    rw [hfst]
    exact N5_2.ae_chordal_simple_ready hk hu
  have hgff := N6_3PocketRecords.ae_completed_pocket_gff hC ⟨hk.1, hk.2.le⟩ hu
  refine piece_coupling (q1 := q1) (q2 := q2) hk h41 hcomp hw hrev hM hy he he1
    (fun c hc => hc.2.1) ?_
  filter_upwards [hsimp, hgff] with c hcs hg hc _
  obtain ⟨p, hp, hs, h0, h1, h12, h2, -, hcf, hy', hafter⟩ :=
    N6_3CoverSet.pocket_of_coverSet (by linarith) hcs hc
  exact ⟨p, hp, hg hcf p hp, hs, h0, h1, h12, h2, hcs, hcf, hy', hafter⟩

end IGBlueprint.Lib.N6_3PieceCoupling
