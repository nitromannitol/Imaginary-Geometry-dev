import IGBlueprint.Lib.N27_4_CutRestart
import IGBlueprint.Lib.N4_6PrefixStop
import IGBlueprint.Lib.N4_6Ver
import IGBlueprint.Lib.N27_1Range
import IGBlueprint.Lib.N22_1AeFst
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N7_4ActiveFresh
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N10_6Join
import InteractingSLE.Spec.Sec7.Lemma71BStop
import InteractingSLE.Spec.Sec7.PocketTraversalCoords

/-!
# Node 10.6: the restart at the stop

The stop of a prefix rule is, on the event that it is reached before the lifetime, a positive finite
time. This event is the disjoint union of the events `n < time ≤ n + 1`. On each of them the time is
a bounded stopping time of the driving filtration, the record at the stop is read from the recorded
history, and the lifted future has the chordal law of the word seen from the stop.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_6

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6Gen
open IGBlueprint.Lib.N4_6PrefixStop IGBlueprint.Lib.N4_6PrefixGeom
open InteractingSLE.LocalExt InteractingSLE.Sec2.Assembly InteractingSLE.Exist.Param12
open InteractingSLE.MartChar.RealFlow

section Kernels

/-- The chordal laws of ordered words depend measurably on the word. -/
theorem exists_chordal_kernel {k : ℝ} (hk : 0 < k) :
    ∃ L : Word → Measure Curve, Measurable L ∧ ∀ v : Word, v.ordered → L v = chordal k v := by
  obtain ⟨L, hL, hLe⟩ := exists_coupled_kernel
  let q : Stage × HField → Curve × HField := fun a => (Curve.ofRaw (PathMeasurable.raw a.1), a.2)
  have hq : Measurable q :=
    (PathMeasurable.measurable_path'.comp measurable_fst).prodMk measurable_snd
  refine ⟨fun v => ((L (k, v)).map q).map Prod.fst, (Measure.measurable_map _ measurable_fst).comp
    ((Measure.measurable_map q hq).comp (hL.comp (measurable_const.prodMk measurable_id))),
    fun v hv => ?_⟩
  have h1 : (L (k, v)).map q = paired k v := by
    rw [hLe k v hk hv]
    refine Measure.map_congr ?_
    filter_upwards [N4_1.ae_good2 hk hv] with a ha
    change (Curve.ofRaw (PathMeasurable.raw a.1), a.2) = (a.1.path, a.2)
    rw [PathMeasurable.path_eq_raw ha.1]
  change ((L (k, v)).map q).map Prod.fst = _
  rw [h1, N15_6.paired_fst hk hv]

theorem measurable_word_two (l r : ℝ) :
    Measurable fun z : ℝ × ℝ => Word.two l r z.1 z.2 := by
  apply StageLaw.measurable_of_comap
  have h1 : Measurable fun z : ℝ × ℝ => ([(-z.1, l)] : Marks) :=
    N42_1WordReads.measurable_cons_label (l := fun _ => []) (fun i => measurable_const)
      (measurable_fst.neg.prodMk measurable_const)
  have h2 : Measurable fun z : ℝ × ℝ => ([(z.2, r)] : Marks) :=
    N42_1WordReads.measurable_cons_label (l := fun _ => []) (fun i => measurable_const)
      (measurable_snd.prodMk measurable_const)
  exact h1.prodMk h2

variable {Ω X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- A conditional law on an event of a σ-algebra, from the conditional expectation kernel of this
σ-algebra. -/
theorem given_of_kernel_restrict {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {D : Set Ω}
    (hD : MeasurableSet[m] D) {F : Ω → X} (hF : Measurable[m] F) {G : Ω → Y}
    (hG : Measurable G) {K : X → Measure Y} (hK : AEMeasurable K ((P.restrict D).map F))
    (hKp : ∀ᵐ x ∂(P.restrict D).map F, IsProbabilityMeasure (K x))
    (h : ∀ᵐ ω ∂P, ω ∈ D → (condExpKernel P m ω).map G = K (F ω)) :
    Given (P.restrict D) F G K := by
  refine ⟨(hF.mono hm le_rfl).aemeasurable, hG.aemeasurable, hK, hKp, fun A B hA hB => ?_⟩
  have hS : MeasurableSet[m] (F ⁻¹' A ∩ D) := (hF hA).inter hD
  have hT : MeasurableSet (G ⁻¹' B) := hG hB
  have hd : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
    Measurable.prodMk (measurable_id'' hm) measurable_id
  have hAB : MeasurableSet {ω | F ω ∈ A ∧ G ω ∈ B} := (hm _ (hF hA)).inter hT
  have h1 : ((P.trim hm) ⊗ₘ condExpKernel P m) ((F ⁻¹' A ∩ D) ×ˢ (G ⁻¹' B)) =
      (P.restrict D) {ω | F ω ∈ A ∧ G ω ∈ B} := by
    rw [compProd_trim_condExpKernel hm, @Measure.map_apply Ω (Ω × Ω) mΩ (m.prod mΩ) P _ hd _
      (MeasurableSet.prod hS hT), Measure.restrict_apply hAB]
    congr 1
    ext ω
    exact ⟨fun hω => ⟨⟨hω.1.1, hω.2⟩, hω.1.2⟩, fun hω => ⟨⟨hω.1.1, hω.2⟩, hω.1.2⟩⟩
  rw [← h1, Measure.compProd_apply_prod hS hT,
    setLIntegral_trim hm (measurable_condExpKernel hT) hS, Measure.restrict_restrict (hm _ (hF hA))]
  refine lintegral_congr_ae ((ae_restrict_iff' (hm _ hS)).2 ?_)
  filter_upwards [h] with ω hω hωS
  rw [← hω hωS.2, Measure.map_apply hG hB]

/-- Conditional laws with a common kernel add up over countably many pieces. -/
theorem given_sum {ι : Type} [Countable ι] [MeasurableSpace Ω] {μ : ι → Measure Ω} {F : Ω → X}
    {G : Ω → Y} {K : X → Measure Y} (hF : Measurable F) (hG : Measurable G)
    (h : ∀ i, Given (μ i) F G K) : Given (Measure.sum μ) F G K := by
  have hm : (Measure.sum μ).map F = Measure.sum fun i => (μ i).map F :=
    Measure.map_sum hF.aemeasurable
  refine ⟨hF.aemeasurable, hG.aemeasurable, ?_, ?_, fun A B hA hB => ?_⟩
  · rw [hm]
    exact AEMeasurable.sum_measure fun i => (h i).2.2.1
  · rw [hm]
    exact Measure.ae_sum_iff.2 fun i => (h i).2.2.2.1
  · have hAB : MeasurableSet {ω | F ω ∈ A ∧ G ω ∈ B} := (hF hA).inter (hG hB)
    rw [Measure.sum_apply _ hAB, Measure.restrict_sum _ (hF hA), lintegral_sum_measure]
    exact tsum_congr fun i => (h i).2.2.2.2 A B hA hB

end Kernels

section Gaps

/-- The distance from the driver to the image of `b` on the right. -/
def gapR (f : ℝ≥0 → ℝ) (b : ℝ) (t : ℝ≥0) : ℝ := rightImg (fun s : ℝ => f s.toNNReal) b t - f t

/-- The distance from the image of `-b` on the left to the driver. -/
def gapL (f : ℝ≥0 → ℝ) (b : ℝ) (t : ℝ≥0) : ℝ := gapR (fun s => -f s) b t

theorem measurable_image_fix {X : Type} [mX : MeasurableSpace X] {f : X → ℝ≥0 → ℝ}
    (hf : ∀ t, Measurable fun x => f x t) (hc : ∀ x, Continuous (f x)) (b : ℝ) (t : ℝ≥0) :
    Measurable fun x => rightImg (fun s : ℝ => f x s.toNNReal) b t := by
  have h := Sec7.PocketTraversal.measurable_rightImg_realPath_of_measurable
    (𝓕 := Filtration.const ℝ≥0 mX le_rfl) (W := fun t x => f x t) hf hc
    (x := fun _ => b) measurable_const t
  exact h

theorem continuous_image_fix {g : ℝ≥0 → ℝ} (hg : Continuous g) (b : ℝ) :
    Continuous fun t : ℝ≥0 => rightImg (fun s : ℝ => g s.toNNReal) b t :=
  (continuousOn_rightImg (hg.comp continuous_real_toNNReal) b).comp_continuous
    NNReal.continuous_coe fun t => t.coe_nonneg

theorem measurable_gapR_fix {X : Type} [MeasurableSpace X] {f : X → ℝ≥0 → ℝ}
    (hf : ∀ t, Measurable fun x => f x t) (hc : ∀ x, Continuous (f x)) (b : ℝ) (t : ℝ≥0) :
    Measurable fun x => gapR (f x) b t := by
  unfold gapR
  exact (measurable_image_fix hf hc b t).sub (hf t)

theorem continuous_gapR {g : ℝ≥0 → ℝ} (hg : Continuous g) (b : ℝ) :
    Continuous fun t : ℝ≥0 => gapR g b t := by
  unfold gapR
  exact (continuous_image_fix hg b).sub hg

/-- A jointly measurable reading at a measurable time. -/
theorem measurable_read {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {F : ℝ≥0 → X → Y}
    (hF : Measurable (Function.uncurry F)) {τ : X → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun x => F (τ x) x :=
  hF.comp (hτ.prodMk measurable_id)

theorem measurable_gapR {X : Type} [MeasurableSpace X] {f : X → ℝ≥0 → ℝ}
    (hf : ∀ t, Measurable fun x => f x t) (hc : ∀ x, Continuous (f x)) (b : ℝ) {τ : X → ℝ≥0}
    (hτ : Measurable τ) : Measurable fun x => gapR (f x) b (τ x) :=
  measurable_read (F := fun (t : ℝ≥0) (x : X) => gapR (f x) b t)
    (measurable_uncurry_of_continuous_of_measurable
      (u := fun (t : ℝ≥0) (x : X) => gapR (f x) b t) (fun x => continuous_gapR (hc x) b)
      fun t => measurable_gapR_fix hf hc b t) hτ

/-- The gap at `t` only depends on the driver up to `t`. -/
theorem gapR_stop {f : ℝ≥0 → ℝ} (hf : Continuous f) (b : ℝ) (t : ℝ≥0) :
    gapR (fun s => f (min s t)) b t = gapR f b t := by
  have h1 : rightImg (fun s : ℝ => f (min s.toNNReal t)) b t =
      rightImg (fun s : ℝ => f s.toNNReal) b t := by
    refine Sec7.Lemma71B.rightImg_congr (hf.comp continuous_real_toNNReal) t.coe_nonneg
      (fun s hs => ?_) b
    change f (min s.toNNReal t) = f s.toNNReal
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  change rightImg (fun s : ℝ => f (min s.toNNReal t)) b t - f (min t t) = _
  rw [h1, min_self]
  rfl

theorem gapL_stop {f : ℝ≥0 → ℝ} (hf : Continuous f) (b : ℝ) (t : ℝ≥0) :
    gapL (fun s => f (min s t)) b t = gapL f b t :=
  gapR_stop (f := fun s => -f s) hf.neg b t

variable {a : Stage}

theorem imageOf_right (hW : Continuous a.W) (h0 : a.W 0 = 0) {b : ℝ} (hb : 0 ≤ b) (t : ℝ≥0) :
    a.imageOf .right b t = rightImg (fun s : ℝ => a.W s.toNNReal) b t := by
  have h1 : IsRightForceImage a.W b (a.imageOf .right b) :=
    Classical.epsilon_spec (p := IsRightForceImage a.W b)
      (Certify2426.existsUnique_isRightForceImage hW h0 hb).exists
  exact (Certify2426.isRightForceImage_iff.1 h1).2.2.2 t

theorem imageOf_left (hW : Continuous a.W) (h0 : a.W 0 = 0) {b : ℝ} (hb : 0 ≤ b) (t : ℝ≥0) :
    a.imageOf .left (-b) t = -rightImg (fun s : ℝ => -a.W s.toNNReal) b t := by
  have h1 : IsLeftForceImage a.W (-b) (a.imageOf .left (-b)) :=
    Classical.epsilon_spec (p := IsLeftForceImage a.W (-b))
      (Certify2426.existsUnique_isLeftForceImage hW h0 (neg_nonpos.2 hb)).exists
  have h2 := (Certify2426.isLeftForceImage_iff.1 h1).2.2.2 t
  rw [neg_neg] at h2
  exact h2

/-- The extremes are the gaps of the driver at the stop. -/
theorem extremes_eq (S : PrefixStop) (hW : Continuous a.W) (h0 : a.W 0 = 0) {b : ℝ}
    (hb : 0 ≤ b) :
    S.extremes b a = (S.cut a.path, gapL a.W b (S.time a), gapR a.W b (S.time a)) := by
  change (S.cut a.path, a.W (S.time a) - a.imageOf .left (-b) (S.time a),
    a.imageOf .right b (S.time a) - a.W (S.time a)) = _
  rw [imageOf_right hW h0 hb, imageOf_left hW h0 hb]
  have h1 : a.W (S.time a) - -rightImg (fun s : ℝ => -a.W s.toNNReal) b (S.time a) =
      gapL a.W b (S.time a) := by
    change _ = rightImg (fun s : ℝ => -a.W s.toNNReal) b (S.time a) - -a.W (S.time a)
    ring
  rw [h1]
  rfl

end Gaps

section Times

variable {a : Stage} {S : PrefixStop}

theorem pt_injective : Function.Injective pt := OnePoint.coe_injective

/-- The time of a stop is the only time before the lifetime at which the segment is the cut. -/
theorem time_eq (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (he : a.segment t = S.cut a.path) : S.time a = t := by
  have hm : t ∈ {t : ℝ≥0 | a.segment t = S.cut a.path} := he
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) hm) (le_csInf ⟨t, hm⟩ fun s hs => ?_)
  by_contra hlt
  have hlt := not_le.1 hlt
  have hs' : (s : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 hlt).trans ht
  have hs1 : a.segment s = S.cut a.path := hs
  have h1 : pt '' a.track s = pt '' a.track t :=
    (trace_segment_generated hg s).symm.trans
      ((congrArg Curve.trace (hs1.trans he.symm)).trans (trace_segment_generated hg t))
  exact hlt.ne (time_eq_of_track_eq hg hW h0 hs' ht (Set.image_injective.2 pt_injective h1))

/-- The segment up to the stop is the cut. -/
theorem cut_time (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) {ρ : ℝ}
    (h : a ∈ S.before ρ) (hpos : 0 < S.time a) : a.segment (S.time a) = S.cut a.path := by
  have hne : {t : ℝ≥0 | a.segment t = S.cut a.path}.Nonempty := by
    by_contra hn
    have h1 : S.time a = 0 := by
      change sInf {t : ℝ≥0 | a.segment t = S.cut a.path} = 0
      rw [Set.not_nonempty_iff_eq_empty.1 hn]
      exact NNReal.sInf_empty
    exact hpos.ne' h1
  obtain ⟨u, hu1, hu2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h.2.1
  obtain ⟨t, ht, htu⟩ := exists_lt_of_csInf_lt hne
    (show sInf {t : ℝ≥0 | a.segment t = S.cut a.path} < u from ENNReal.coe_lt_coe.1 hu1)
  have htl : (t : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 htu).trans hu2
  have h2 : S.time a = t := time_eq hg hW h0 htl ht
  rw [h2]
  exact ht

/-- Before the lifetime a segment is never the whole path. -/
theorem segment_ne_path (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) : a.segment t ≠ a.path := by
  intro he
  obtain ⟨u, hu1, hu2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have htu : t < u := ENNReal.coe_lt_coe.1 hu1
  have hL := clock_raw_pos_alive hg hW h0 (zero_le.trans_lt ht)
  have h1 : (a.segment u).trace ⊆ (a.segment t).trace := by
    rw [he]
    exact N2_3.trace_prefix (segment_prefix_path_alive hg hL u)
  rw [trace_segment_generated hg, trace_segment_generated hg] at h1
  have h2 : a.track u ⊆ a.track t := (Set.image_subset_image_iff pt_injective).1 h1
  have h3 : a.track t ⊆ a.track u := Set.image_mono (Icc_subset_Icc_right htu.le)
  exact htu.ne (time_eq_of_track_eq hg hW h0 ht hu2 (h3.antisymm h2))

/-- A segment that the rule leaves fixed is the cut of the path. -/
theorem before_of_segment (hS : S.Valid) (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) {ρ : ℝ} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (h1 : a.segment t ∈ S.hits) (h2 : S.cut (a.segment t) = a.segment t)
    (h3 : (a.segment t).finiteTrace ⊆ Metric.ball (0 : ℂ) ρ) :
    a ∈ S.before ρ ∧ a.segment t = S.cut a.path := by
  have hL := clock_raw_pos_alive hg hW h0 (zero_le.trans_lt ht)
  have hpre : (S.cut (a.segment t)).Prefix a.path := by
    rw [h2]
    exact segment_prefix_path_alive hg hL t
  have h4 := (hS.2.2 _ h1).2 a.path hpre
  have he : a.segment t = S.cut a.path := (h4.2.trans h2).symm
  refine ⟨⟨⟨h4.1, fun hc => segment_ne_path hg hW h0 ht (he.trans hc)⟩, ?_, ?_⟩, he⟩
  · rw [time_eq hg hW h0 ht he]
    exact ht
  · rw [← he]
    exact h3

theorem cut_fixed (hS : S.Valid) {c : Curve} (hc : c ∈ S.hits) :
    S.cut c ∈ S.hits ∧ S.cut (S.cut c) = S.cut c :=
  (hS.2.2 c hc).2 _ ⟨1, unitInterval.one_mem, StrongMarkov.part_zero_one' _⟩

/-- The time of the stop, read as a countable infimum of alive hits. -/
def codeTime (S : PrefixStop) (a : Stage) : ℝ≥0 := (aliveHitE S a).toNNReal

theorem measurable_codeTime (hS : S.Valid) : Measurable (codeTime S) :=
  (measurable_aliveHitE hS).ennreal_toNNReal

theorem codeTime_of_cut (hS : S.Valid) (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hp : a.path ∈ S.hits)
    (he : a.segment t = S.cut a.path) : codeTime S a = t := by
  unfold codeTime
  rw [aliveHitE_eq_of_cut hS hg hW h0 ht hp he, ENNReal.toNNReal_coe]

theorem codeTime_eq (hS : S.Valid) (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {ρ : ℝ} (h : a ∈ S.before ρ) (hpos : 0 < S.time a) : codeTime S a = S.time a :=
  codeTime_of_cut hS hg hW h0 h.2.1 h.1.1 (cut_time hg hW h0 h hpos)

/-- The record at the stop, read from Borel codes. -/
def codeRec (w : Word) (S : PrefixStop) (b : ℝ) (a : Stage) : CutPair × Word :=
  ((N42_1StageCurve.segment a (codeTime S a), gapL (StageLaw.reg a.W) b (codeTime S a),
    gapR (StageLaw.reg a.W) b (codeTime S a)), N42_1WordReads.rewordC a w (codeTime S a))

/-- The lifted future of the stop, read from Borel codes. -/
def codeFut (S : PrefixStop) (a : Stage) : Curve := N62_4.futureCode a (codeTime S a)

theorem measurable_codeRec (hS : S.Valid) (w : Word) (b : ℝ) : Measurable (codeRec w S b) := by
  have hT := measurable_codeTime hS
  have hWm : ∀ t, Measurable fun a : Stage => StageLaw.reg a.W t := fun t =>
    measurable_pi_iff.1 (StageLaw.measurable_reg (X := fun s (a : Stage) => a.W s) fun s =>
      (N2_3.measurable_drive_W_at s).comp N2_3.measurable_toDrive) t
  have hWc : ∀ a : Stage, Continuous (StageLaw.reg a.W) := fun a => StageLaw.continuous_reg _
  have h1 : Measurable fun a : Stage => N42_1StageCurve.segment a (codeTime S a) := by
    have h := N42_1StageCurve.measurable_segment.comp ((measurable_id (α := Stage)).prodMk hT)
    simp only [Function.comp_def, id_eq] at h
    exact h
  have h2 : Measurable fun a : Stage => gapL (StageLaw.reg a.W) b (codeTime S a) := by
    unfold gapL
    exact measurable_gapR (f := fun (a : Stage) s => -StageLaw.reg a.W s) (fun t => (hWm t).neg)
      (fun a => (hWc a).neg) b hT
  have h3 : Measurable fun a : Stage => gapR (StageLaw.reg a.W) b (codeTime S a) :=
    measurable_gapR (f := fun (a : Stage) => StageLaw.reg a.W) hWm hWc b hT
  have h4 : Measurable fun a : Stage => N42_1WordReads.rewordC a w (codeTime S a) := by
    have h := N42_1WordReads.measurable_rewordC.comp
      (((measurable_id (α := Stage)).prodMk hT).prodMk (measurable_const (a := w)))
    simp only [Function.comp_def, id_eq] at h
    exact h
  unfold codeRec
  exact (h1.prodMk (h2.prodMk h3)).prodMk h4

theorem measurable_codeFut (hS : S.Valid) : Measurable (codeFut S) := by
  have h := N62_4.measurable_futureCode.comp
    ((measurable_id (α := Stage)).prodMk (measurable_codeTime hS))
  simp only [Function.comp_def, id_eq] at h
  unfold codeFut
  exact h

/-- The two gaps and the segment, read from a recorded history. -/
def histRec {nL nR : ℕ} (b : ℝ) (y : DrivingHist nL nR) : CutPair :=
  (histPrefix y, gapL (StageLaw.reg (histDrv y)) b (histTime y),
    gapR (StageLaw.reg (histDrv y)) b (histTime y))

theorem measurable_histRec (nL nR : ℕ) (b : ℝ) :
    Measurable (histRec (nL := nL) (nR := nR) b) := by
  have hWm : ∀ t, Measurable fun y : DrivingHist nL nR => StageLaw.reg (histDrv y) t := fun t =>
    measurable_pi_iff.1 (StageLaw.measurable_reg (X := fun s (y : DrivingHist nL nR) => histDrv y s)
      measurable_histDrv_apply) t
  have hWc : ∀ y : DrivingHist nL nR, Continuous (StageLaw.reg (histDrv y)) := fun y =>
    StageLaw.continuous_reg _
  have h2 : Measurable fun y : DrivingHist nL nR =>
      gapL (StageLaw.reg (histDrv y)) b (histTime y) :=
    measurable_gapR (f := fun (y : DrivingHist nL nR) s => -StageLaw.reg (histDrv y) s)
      (fun t => (hWm t).neg) (fun y => (hWc y).neg) b measurable_histTime
  exact (measurable_histPrefix _ _).prodMk (h2.prodMk (measurable_gapR hWm hWc b measurable_histTime))

/-- The curves that the rule leaves fixed and that stay in the ball. -/
def fixedIn (S : PrefixStop) (ρ : ℝ) : Set Curve :=
  {c | c ∈ S.hits ∧ S.cut c = c ∧ c.finiteTrace ⊆ Metric.ball (0 : ℂ) ρ}

theorem measurableSet_fixedIn (hS : S.Valid) (ρ : ℝ) : MeasurableSet (fixedIn S ρ) :=
  hS.1.inter ((measurableSet_eq_fun hS.2.1 measurable_id).inter
    (N27_1.measurableSet_finiteTrace_subset_ball ρ))

end Times

section Model

variable {k : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
  {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

/-- The stop with time in `(n, n + 1]`: the codes of the record and of the future are the actual
ones, and the future has the chordal law of the word at the stop. -/
theorem slice_model (hk : 0 < k) (hw : w.ordered)
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h) {S : PrefixStop}
    (hS : S.Valid) {b : ℝ} (hb : 0 ≤ b) (ρ : ℝ)
    (hpos : ∀ᵐ ω ∂P, stageOfC w W VL VR ζ ω ∈ S.before ρ → 0 < S.time (stageOfC w W VL VR ζ ω))
    (n : ℕ) :
    ∃ D : Set Ω,
      Given (P.restrict D) (fun ω => codeRec w S b (stageOfC w W VL VR ζ ω))
        (fun ω => codeFut S (stageOfC w W VL VR ζ ω)) (fun z => chordal k z.2) ∧
      ∀ᵐ ω ∂P,
        (ω ∈ D ↔ stageOfC w W VL VR ζ ω ∈ S.before ρ ∧
          (n : ℝ≥0) < codeTime S (stageOfC w W VL VR ζ ω) ∧
          codeTime S (stageOfC w W VL VR ζ ω) ≤ (n : ℝ≥0) + 1) ∧
        (ω ∈ D → codeRec w S b (stageOfC w W VL VR ζ ω) =
            record106 w S b (stageOfC w W VL VR ζ ω) ∧
          codeFut S (stageOfC w W VL VR ζ ω) = (stageOfC w W VL VR ζ ω).liftedFuture
            (S.time (stageOfC w W VL VR ζ ω))) := by
  have hX : IsMeasurableKilledDriving W VL VR ζ :=
    InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  let T : Ω → ℝ≥0 := fun ω => aliveHitN S ((n : ℝ≥0) + 1) (stageOfC w W VL VR ζ ω)
  have hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0) :=
    isStoppingTime_aliveHitN hk hC hX hS _
  obtain ⟨K, hKm, R, hR⟩ := restart_identified_with_history hk hw hC hX T hT
  obtain ⟨-, -, -, R', hRF', -, -⟩ := restart_at hk hC hX T hT
  have hD1 : MeasurableSet[hT.measurableSpace] {ω | (T ω : ℝ≥0∞) < ζ ω} := hRF' ▸ R'.mF
  have hD2 : MeasurableSet[hT.measurableSpace] {ω | (n : ℝ≥0) < T ω} := by
    have h1 := hT.measurableSet_gt' (n : ℝ≥0)
    have h2 : {ω | ((n : ℝ≥0) : WithTop ℝ≥0) < (T ω : WithTop ℝ≥0)} = {ω | (n : ℝ≥0) < T ω} := by
      ext ω
      exact WithTop.coe_lt_coe
    rw [← h2]
    exact h1
  have hPm : Measurable[hT.measurableSpace] fun ω => histPrefix (K ω) :=
    (measurable_histPrefix _ _).comp hKm
  let D : Set Ω := {ω | (T ω : ℝ≥0∞) < ζ ω} ∩
    ({ω | (n : ℝ≥0) < T ω} ∩ (fun ω => histPrefix (K ω)) ⁻¹' fixedIn S ρ)
  have hD : MeasurableSet[hT.measurableSpace] D :=
    hD1.inter (hD2.inter (hPm (measurableSet_fixedIn hS ρ)))
  have hDm : MeasurableSet D := R.le _ hD
  let F0 : Ω → CutPair × Word := fun ω => (histRec b (K ω), R.u ω)
  have hF0 : Measurable[hT.measurableSpace] F0 := ((measurable_histRec _ _ b).comp hKm).prodMk R.mu
  have hF0m : Measurable F0 := hF0.mono R.le le_rfl
  have key : ∀ᵐ ω ∂P,
      (ω ∈ D ↔ stageOfC w W VL VR ζ ω ∈ S.before ρ ∧
        (n : ℝ≥0) < codeTime S (stageOfC w W VL VR ζ ω) ∧
        codeTime S (stageOfC w W VL VR ζ ω) ≤ (n : ℝ≥0) + 1) ∧
      (ω ∈ D → (ω ∈ R.F ∧ (R.u ω).ordered) ∧
        F0 ω = codeRec w S b (stageOfC w W VL VR ζ ω) ∧
        (R.Y ω).1 = codeFut S (stageOfC w W VL VR ζ ω) ∧
        codeRec w S b (stageOfC w W VL VR ζ ω) = record106 w S b (stageOfC w W VL VR ζ ω) ∧
        codeFut S (stageOfC w W VL VR ζ ω) = (stageOfC w W VL VR ζ ω).liftedFuture
          (S.time (stageOfC w W VL VR ζ ω))) := by
    filter_upwards [hR, N4_6LandingStop.ae_stageOfC_gen hk hw hC, ae_good_stageOfC hk hC,
      hC.1.2.2.2.2, hpos] with ω hRω hg hgd hp hposω
    have hAg := generated_of_mem hg
    have hWc : Continuous (stageOfC w W VL VR ζ ω).W := hg.1.1.1
    have hW0 : (stageOfC w W VL VR ζ ω).W 0 = 0 := hg.1.2.1
    have hTn : T ω ≤ (n : ℝ≥0) + 1 := by
      have h1 := coe_aliveHitN S ((n : ℝ≥0) + 1) (stageOfC w W VL VR ζ ω)
      exact ENNReal.coe_le_coe.1 (h1.le.trans (min_le_right _ _))
    have hpre : 0 < T ω → (T ω : ℝ≥0∞) < ζ ω →
        histPrefix (K ω) = (stageOfC w W VL VR ζ ω).segment (T ω) := fun h0 hl => by
      rw [(hRω h0 hl).1]
      exact histPrefix_eq (T := T) hAg hp hgd h0 hl
    have fwd : ω ∈ D → stageOfC w W VL VR ζ ω ∈ S.before ρ ∧
        (stageOfC w W VL VR ζ ω).segment (T ω) = S.cut (stageOfC w W VL VR ζ ω).path := fun hω => by
      have h0 : 0 < T ω := zero_le.trans_lt hω.2.1
      have h1 : histPrefix (K ω) ∈ fixedIn S ρ := hω.2.2
      rw [hpre h0 hω.1] at h1
      exact before_of_segment hS hAg hWc hW0 hω.1 h1.1 h1.2.1 h1.2.2
    refine ⟨⟨fun hω => ?_, fun hω => ?_⟩, fun hω => ?_⟩
    · obtain ⟨h1, h2⟩ := fwd hω
      have h3 : codeTime S (stageOfC w W VL VR ζ ω) = T ω :=
        codeTime_of_cut hS hAg hWc hW0 hω.1 h1.1.1 h2
      rw [h3]
      exact ⟨h1, hω.2.1, hTn⟩
    · obtain ⟨h1, h2, h3⟩ := hω
      have h4 := hposω h1
      have h5 := cut_time hAg hWc hW0 h1 h4
      rw [codeTime_eq hS hAg hWc hW0 h1 h4] at h2 h3
      have h6 : T ω = S.time (stageOfC w W VL VR ζ ω) :=
        aliveHitN_eq_of_cut hS hAg hWc hW0 h1.2.1 h1.1.1 h5 h3
      have hl : (T ω : ℝ≥0∞) < ζ ω := by
        rw [h6]
        exact h1.2.1
      refine ⟨hl, ?_, ?_⟩
      · change (n : ℝ≥0) < T ω
        rw [h6]
        exact h2
      · change histPrefix (K ω) ∈ fixedIn S ρ
        rw [hpre (h6 ▸ h4) hl, h6, h5]
        exact ⟨(cut_fixed hS h1.1.1).1, (cut_fixed hS h1.1.1).2, h1.2.2⟩
    · obtain ⟨h1, h2⟩ := fwd hω
      have h0 : 0 < T ω := zero_le.trans_lt hω.2.1
      have hl : (T ω : ℝ≥0∞) < ζ ω := hω.1
      obtain ⟨hK, hDg, hDc, hD0, hDl, -, hRF, hRu, hRY⟩ := hRω h0 hl
      have hs := pvStage_driver_eq (T := T) hp hgd hl
      have hct : codeTime S (stageOfC w W VL VR ζ ω) = T ω :=
        codeTime_of_cut hS hAg hWc hW0 hl h1.1.1 h2
      have hst : S.time (stageOfC w W VL VR ζ ω) = T ω := time_eq hAg hWc hW0 hl h2
      have hdr : StageLaw.reg (histDrv (K ω)) =
          fun s => (stageOfC w W VL VR ζ ω).W (min s (T ω)) := by
        have h3 : histDrv (K ω) = fun s => (stageOfC w W VL VR ζ ω).W (min s (T ω)) := by
          funext s
          have hlt : ((min s (T ω) : ℝ≥0) : ℝ≥0∞) < ζ ω :=
            lt_of_le_of_lt (by exact_mod_cast min_le_right _ _) hl
          rw [hK, histDrv_stoppedHistory hp.2.2.2.1 hp.1 hl]
          exact (hgd.2.2 _ hlt).1.symm
        rw [h3]
        exact StageLaw.reg_eq (hWc.comp (continuous_id.min continuous_const))
      have hti : histTime (K ω) = T ω := by
        rw [hK]
        exact histTime_stoppedHistory _ T ω
      have hv1 : histRec b (K ω) = ((stageOfC w W VL VR ζ ω).segment (T ω),
          gapL (stageOfC w W VL VR ζ ω).W b (T ω), gapR (stageOfC w W VL VR ζ ω).W b (T ω)) := by
        unfold histRec
        rw [hpre h0 hl, hdr, hti, gapL_stop hWc, gapR_stop hWc]
      have hv2 : codeRec w S b (stageOfC w W VL VR ζ ω) =
          (((stageOfC w W VL VR ζ ω).segment (T ω), gapL (stageOfC w W VL VR ζ ω).W b (T ω),
            gapR (stageOfC w W VL VR ζ ω).W b (T ω)), (stageOfC w W VL VR ζ ω).reword w (T ω)) := by
        unfold codeRec
        rw [hct, StageLaw.reg_eq hWc, N42_1StageCurve.segment_eq _ _ (N4_3Start.eta_continuous hAg),
          N42_1WordReads.rewordC_eq hgd.1]
      have hv3 : record106 w S b (stageOfC w W VL VR ζ ω) =
          (((stageOfC w W VL VR ζ ω).segment (T ω), gapL (stageOfC w W VL VR ζ ω).W b (T ω),
            gapR (stageOfC w W VL VR ζ ω).W b (T ω)), (stageOfC w W VL VR ζ ω).reword w (T ω)) := by
        unfold record106
        rw [extremes_eq S hWc hW0 hb, hst, h2]
      have hf1 : codeFut S (stageOfC w W VL VR ζ ω) = (pvStage w W VL VR ζ T ω).path := by
        unfold codeFut
        rw [hct]
        exact N62_4.futureCode_eq hWc hDg hs hDl rfl
      have hf2 : (stageOfC w W VL VR ζ ω).liftedFuture (T ω) = (pvStage w W VL VR ζ T ω).path :=
        N4_6Lifted.liftedFuture_eq hAg hDg hWc hDc hW0 hD0 h0 hl hDl fun u _ => congrFun hs u
      refine ⟨⟨hRF, ?_⟩, ?_, ?_, hv2.trans hv3.symm, ?_⟩
      · rw [hRu]
        exact N27_4.ordered_reword_of_good hgd hl
      · rw [hv2, ← hv1, ← hRu]
      · rw [hf1, ← hf2]
        exact congrArg Prod.fst hRY
      · rw [hf1, hst, hf2]
  have hord : ∀ᵐ x ∂(P.restrict D).map F0, x.2.ordered :=
    (ae_map_iff hF0m.aemeasurable (measurable_snd N7_4.measurableSet_ordered_word)).2
      ((ae_restrict_iff' hDm).2 (key.mono fun ω hω hωD => (hω.2 hωD).1.2))
  obtain ⟨L, hL, hLe⟩ := exists_chordal_kernel hk
  have hG : Given (P.restrict D) F0 (fun ω => (R.Y ω).1) (fun z => chordal k z.2) := by
    refine given_of_kernel_restrict R.le hD hF0 (measurable_fst.comp R.mY) ?_ ?_ ?_
    · exact ⟨fun z => L z.2, hL.comp measurable_snd, hord.mono fun z hz => (hLe _ hz).symm⟩
    · exact hord.mono fun z hz => StageLaw.isProbabilityMeasure_chordal hk hz
    · filter_upwards [R.law, key] with ω hω hkey hωD
      have h1 := (hkey.2 hωD).1
      change (condExpKernel P hT.measurableSpace ω).map (Prod.fst ∘ R.Y) = chordal k (R.u ω)
      rw [← Measure.map_map measurable_fst R.mY, hω h1.1 h1.2, N15_6.paired_fst hk h1.2]
  refine ⟨D, N27_4.given_congr hG ?_ ?_, key.mono fun ω hω => ⟨hω.1, fun hωD => ?_⟩⟩
  · exact (ae_restrict_iff' hDm).2 (key.mono fun ω hω hωD => (hω.2 hωD).2.1)
  · exact (ae_restrict_iff' hDm).2 (key.mono fun ω hω hωD => (hω.2 hωD).2.2.1)
  · exact (hω.2 hωD).2.2.2

/-- The conditional law of the future at the stop on any space with a coupling. -/
theorem given_model (hk : 0 < k) (hw : w.ordered)
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h) {S : PrefixStop}
    (hS : S.Valid) {b : ℝ} (hb : 0 ≤ b) {ρ : ℝ}
    (hpos : ∀ᵐ ω ∂P, stageOfC w W VL VR ζ ω ∈ S.before ρ → 0 < S.time (stageOfC w W VL VR ζ ω))
    {E : Set Stage} (hE : MeasurableSet E)
    (hEa : ∀ᵐ ω ∂P, stageOfC w W VL VR ζ ω ∈ E ↔ stageOfC w W VL VR ζ ω ∈ S.before ρ)
    (hAm : Measurable (stageOfC w W VL VR ζ)) :
    Given (P.restrict (stageOfC w W VL VR ζ ⁻¹' E)) (codeRec w S b ∘ stageOfC w W VL VR ζ)
        (codeFut S ∘ stageOfC w W VL VR ζ) (fun z => chordal k z.2) ∧
      ∀ᵐ ω ∂P, stageOfC w W VL VR ζ ω ∈ S.before ρ →
        codeRec w S b (stageOfC w W VL VR ζ ω) = record106 w S b (stageOfC w W VL VR ζ ω) ∧
        codeFut S (stageOfC w W VL VR ζ ω) = (stageOfC w W VL VR ζ ω).liftedFuture
          (S.time (stageOfC w W VL VR ζ ω)) := by
  choose D hG hD using slice_model hk hw hC hS hb ρ hpos
  let U : ℕ → Set Ω := fun n => stageOfC w W VL VR ζ ⁻¹'
    (E ∩ {a | (n : ℝ≥0) < codeTime S a ∧ codeTime S a ≤ (n : ℝ≥0) + 1})
  have hcm := measurable_codeTime hS
  have hUm : ∀ n, MeasurableSet (U n) := fun n => by
    have e1 : MeasurableSet {a : Stage | (n : ℝ≥0) < codeTime S a} :=
      measurableSet_lt measurable_const hcm
    have e2 : MeasurableSet {a : Stage | codeTime S a ≤ (n : ℝ≥0) + 1} :=
      measurableSet_le hcm measurable_const
    exact hAm (hE.inter (e1.inter e2))
  have hDU : ∀ n, D n =ᵐ[P] U n := fun n => by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hD n, hEa] with ω h1 h2
    exact h1.1.trans (and_congr_left' h2.symm)
  have hidx : ∀ {t : ℝ≥0}, 0 < t → ∃ n : ℕ, (n : ℝ≥0) < t ∧ t ≤ (n : ℝ≥0) + 1 := fun {t} ht => by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 ht).ne'
    refine ⟨n, Nat.lt_ceil.1 (by omega), ?_⟩
    have h1 := Nat.le_ceil t
    rw [hn] at h1
    exact_mod_cast h1
  have hct : ∀ᵐ ω ∂P, stageOfC w W VL VR ζ ω ∈ S.before ρ →
      0 < codeTime S (stageOfC w W VL VR ζ ω) := by
    filter_upwards [N4_6LandingStop.ae_stageOfC_gen hk hw hC, hpos] with ω hg h1 h2
    rw [codeTime_eq hS (generated_of_mem hg) hg.1.1.1 hg.1.2.1 h2 (h1 h2)]
    exact h1 h2
  have hun : (⋃ n, U n) =ᵐ[P] stageOfC w W VL VR ζ ⁻¹' E := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hct, hEa] with ω h1 h2
    constructor
    · intro hω
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hω
      exact hn.1
    · intro hω
      obtain ⟨n, hn⟩ := hidx (h1 (h2.1 hω))
      exact Set.mem_iUnion.2 ⟨n, hω, hn⟩
  have hdis : Pairwise (Function.onFun Disjoint U) := fun i j hij => by
    refine Set.disjoint_left.2 fun ω hi hj => hij ?_
    have hle : ∀ {p q : ℕ}, ω ∈ U p → ω ∈ U q → p ≤ q := fun {p q} hp hq => by
      have h1 : ((p : ℕ) : ℝ≥0) < ((q + 1 : ℕ) : ℝ≥0) := by
        push_cast
        exact hp.2.1.trans_le hq.2.2
      exact Nat.lt_succ_iff.1 (Nat.cast_lt.1 h1)
    exact le_antisymm (hle hi hj) (hle hj hi)
  constructor
  · rw [← Measure.restrict_congr_set hun, Measure.restrict_iUnion hdis hUm]
    refine given_sum ((measurable_codeRec hS w b).comp hAm) ((measurable_codeFut hS).comp hAm)
      fun n => ?_
    rw [← Measure.restrict_congr_set (hDU n)]
    exact hG n
  · filter_upwards [ae_all_iff.2 hD, hct] with ω h1 h2 h3
    obtain ⟨n, hn⟩ := hidx (h2 h3)
    exact (h1 n).2 ((h1 n).1.2 ⟨h3, hn⟩)

end Model

/-- The conditional law of the future at the stop, read from the canonical coupling. -/
theorem given_stage_canon {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {S : PrefixStop}
    (hS : S.Valid) {b : ℝ} (hb : 0 ≤ b) {ρ : ℝ}
    (hN : NullMeasurableSet (S.before ρ) (stageLaw k w))
    (hpos : ∀ᵐ a ∂stageLaw k w, a ∈ S.before ρ → 0 < S.time a)
    {π : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens)}
    [IsProbabilityMeasure π] (hπ : CanonCond k (wdOf w) π) :
    Given ((stageLaw k w).restrict (S.before ρ)) (codeRec w S b) (codeFut S)
        (fun z => chordal k z.2) ∧
      ∀ᵐ a ∂stageLaw k w, a ∈ S.before ρ → codeRec w S b a = record106 w S b a ∧
        codeFut S a = a.liftedFuture (S.time a) := by
  haveI : StandardBorelSpace (ULift.{0} (XCode w.left.length w.right.length) ×
    LQGMetric.DistOn upperHalfPlaneOpens) := standardBorel_lift _ _
  haveI : IsProbabilityMeasure (liftμ.{0} π) := by unfold liftμ; infer_instance
  have hC := isOptionalHullCoupling_canon hk hπ
  let A : ULift.{0} (XCode w.left.length w.right.length) ×
      LQGMetric.DistOn upperHalfPlaneOpens → Stage :=
    stageOfC w (fun t p => Wl t p.1) (fun i t p => cvL p.1.down i t)
      (fun j t p => cvR p.1.down j t) (fun p => cζ p.1.down)
  have hAm : Measurable A := measurable_stageOfC hC
  have hJ : Measurable fun ω => ((A ω, (ω.2 : HField)) : Stage × HField) :=
    hAm.prodMk measurable_snd
  have hlaw : (liftμ.{0} π).map (fun ω => ((A ω, (ω.2 : HField)) : Stage × HField)) =
      coupled k w :=
    N2_3.isCoupledLaw_unique hk hw (isCoupledLaw_of_coupling hk hw hC) (N4_1.coupled_spec hk hw)
  have hAlaw : (liftμ.{0} π).map A = stageLaw k w := by
    rw [← N15_6.coupled_fst hk hw, ← hlaw, Measure.map_map measurable_fst hJ]
    rfl
  obtain ⟨E, -, hE, hEe⟩ := hN.exists_measurable_superset_ae_eq
  have hEa : ∀ᵐ ω ∂liftμ.{0} π, A ω ∈ E ↔ A ω ∈ S.before ρ := by
    refine ae_of_ae_map (p := fun a => a ∈ E ↔ a ∈ S.before ρ) hAm.aemeasurable ?_
    rw [hAlaw]
    exact Filter.eventuallyEqSet_iff.1 hEe
  have hpa : ∀ᵐ ω ∂liftμ.{0} π, A ω ∈ S.before ρ → 0 < S.time (A ω) := by
    refine ae_of_ae_map (p := fun a => a ∈ S.before ρ → 0 < S.time a) hAm.aemeasurable ?_
    rw [hAlaw]
    exact hpos
  obtain ⟨hG, hB⟩ := given_model hk hw hC hS hb hpa hE hEa hAm
  constructor
  · rw [← Measure.restrict_congr_set hEe, ← hAlaw, Measure.restrict_map hAm hE]
    exact (N27_4.given_map_iff hAm.aemeasurable (measurable_codeRec hS w b).aemeasurable
      (measurable_codeFut hS).aemeasurable).2 hG
  · have h1 : ∀ᵐ p ∂coupled k w, p.1 ∈ S.before ρ →
        codeRec w S b p.1 = record106 w S b p.1 ∧
          codeFut S p.1 = p.1.liftedFuture (S.time p.1) := by
      refine ae_coupled_of_canon hk hw hπ ?_
      have h2 : ∀ᵐ ω ∂liftμ.{0} π, (canonPair w (ω.1.down, ω.2)).1 ∈ S.before ρ →
          codeRec w S b (canonPair w (ω.1.down, ω.2)).1 =
              record106 w S b (canonPair w (ω.1.down, ω.2)).1 ∧
            codeFut S (canonPair w (ω.1.down, ω.2)).1 =
              (canonPair w (ω.1.down, ω.2)).1.liftedFuture
                (S.time (canonPair w (ω.1.down, ω.2)).1) := by
        filter_upwards [hB] with ω hω
        rw [← N27_4.stageOfC_canon w ω]
        exact hω
      rw [Exist.Param12.liftμ, Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at h2
      exact h2
    haveI : Nonempty HField := ⟨0⟩
    haveI := N4_1.isProbabilityMeasure_coupled hk hw
    rw [← N15_6.coupled_fst hk hw]
    exact N22_1.ae_fst_pred (A := fun a => a ∈ S.before ρ →
      codeRec w S b a = record106 w S b a ∧ codeFut S a = a.liftedFuture (S.time a)) h1

/-- The conditional law of the future at the stop. -/
theorem given_stage {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {S : PrefixStop}
    (hS : S.Valid) {b : ℝ} (hb : 0 ≤ b) {ρ : ℝ}
    (hN : NullMeasurableSet (S.before ρ) (stageLaw k w))
    (hpos : ∀ᵐ a ∂stageLaw k w, a ∈ S.before ρ → 0 < S.time a) :
    Given ((stageLaw k w).restrict (S.before ρ)) (codeRec w S b) (codeFut S)
        (fun z => chordal k z.2) ∧
      ∀ᵐ a ∂stageLaw k w, a ∈ S.before ρ → codeRec w S b a = record106 w S b a ∧
        codeFut S a = a.liftedFuture (S.time a) := by
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk hw
  exact given_stage_canon hk hw hS hb hN hpos hπ

/-- The future after the stop is a fresh curve of the word seen from there. -/
theorem restart106 {k b R ε H : ℝ} {l r : List ℝ} {w : Word} {S : PrefixStop}
    (hk : ordinary k) (hw : Input106 k l r w) (hb : Radius106 w b R)
    (hs : Cut106 k l r w b R ε H S) : Restart106 k w b R S := by
  obtain ⟨hV, hN, -, hA⟩ := hs
  have hA' : ∀ᵐ a ∂stageLaw k w, a ∈ S.before (R*b) → 0 < S.time a := by
    filter_upwards [(ae_restrict_iff'₀ hN).1 hA] with a h1 h2
    exact (h1 h2).1
  obtain ⟨hG, hE⟩ := given_stage hk.1 hw.2.1.1 hV hb.1.le hN hA'
  have hE' := (ae_restrict_iff'₀ hN).2 hE
  refine ⟨N27_4.given_congr hG (hE'.mono fun a h1 => h1.1) (hE'.mono fun a h1 => h1.2), ?_⟩
  have hem : AEMeasurable (S.extremes b) ((stageLaw k w).restrict (S.before (R*b))) :=
    ⟨fun a => (codeRec w S b a).1, measurable_fst.comp (measurable_codeRec hV w b),
      hE'.mono fun a h1 => (congrArg Prod.fst h1.1).symm⟩
  have hms : MeasurableSet {z : CutPair | 0 < z.2.1 ∧ 0 < z.2.2} :=
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
  have hgap : ∀ᵐ z ∂((stageLaw k w).restrict (S.before (R*b))).map (S.extremes b),
      0 < z.2.1 ∧ 0 < z.2.2 := by
    refine (ae_map_iff hem hms).2 (hA.mono fun a h1 => ?_)
    have h2 : comparableGaps ε (S.extremes b a).2.1 (S.extremes b a).2.2 := h1.2.2.2.1
    exact ⟨h2.1, h2.2.1⟩
  obtain ⟨L, hL, hLe⟩ := exists_chordal_kernel hk.1
  exact ⟨fun z => L (.two (w.total .left) (w.total .right) z.2.1 z.2.2),
    hL.comp ((measurable_word_two _ _).comp measurable_snd),
    hgap.mono fun z hz => (hLe _ (ordered_two hz.1.le hz.2.le)).symm⟩

end IGBlueprint.Lib.N10_6
