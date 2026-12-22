import IGBlueprint.Lib.N27_4_CutFiber
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N4_6RestartFamily
import IGBlueprint.Lib.N4_6HistoryRead
import IGBlueprint.Lib.N4_6LandingStop
import IGBlueprint.Lib.N42_1StageCurve
import IGBlueprint.Lib.N42_1WordReads

/-!
# Node 27.4: the law after a fixed cut

For a stage with one force point, started at the root, and a fixed time `r`, the lifted future and the
active field have, given the segment up to `r` and the position of the force point at `r`, the paired
law of the word with the force point at this position.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6Gen
open InteractingSLE.LocalExt InteractingSLE.Sec2.Assembly InteractingSLE.Exist.Param12

/-- A conditional law from the conditional expectation kernel of a σ-algebra that contains the
conditioning variable. -/
theorem given_of_kernel {Ω X Y : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω}
    [IsFiniteMeasure P] (hm : m ≤ mΩ) {F : Ω → X} (hF : Measurable[m] F) {G : Ω → Y}
    (hG : Measurable G) {K : X → Measure Y} (hK : AEMeasurable K (P.map F))
    (hKp : ∀ᵐ x ∂P.map F, IsProbabilityMeasure (K x))
    (h : ∀ᵐ ω ∂P, (condExpKernel P m ω).map G = K (F ω)) : Given P F G K := by
  refine ⟨(hF.mono hm le_rfl).aemeasurable, hG.aemeasurable, hK, hKp, fun A B hA hB => ?_⟩
  have hS : MeasurableSet[m] (F ⁻¹' A) := hF hA
  have hT : MeasurableSet (G ⁻¹' B) := hG hB
  have hd : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
    Measurable.prodMk (measurable_id'' hm) measurable_id
  have h1 : ((P.trim hm) ⊗ₘ condExpKernel P m) ((F ⁻¹' A) ×ˢ (G ⁻¹' B)) =
      P {ω | F ω ∈ A ∧ G ω ∈ B} := by
    rw [compProd_trim_condExpKernel hm, @Measure.map_apply Ω (Ω × Ω) mΩ (m.prod mΩ) P _ hd _
      (MeasurableSet.prod hS hT)]
    rfl
  rw [← h1, Measure.compProd_apply_prod hS hT,
    setLIntegral_trim hm (measurable_condExpKernel hT) hS]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h] with ω hω
  rw [← hω, Measure.map_apply hG hB]

/-- The first position on the side `s` of a word. -/
def firstPos (s : Side) (w : Word) : ℝ := ((w.atSide s).getD 0 (0, 0)).1

theorem measurable_firstPos (s : Side) : Measurable (firstPos s) :=
  measurable_fst.comp (N42_1WordReads.measurable_getD s 0)

/-- The position of the force point, seen from the driver, at the time `r`. -/
def cutPos (s : Side) (b : ℝ) (Q : Stage) (r : ℝ≥0) : ℝ := firstPos s (Q.reword (Word.one s 0 b) r)

theorem reword_one (s : Side) (b : ℝ) (Q : Stage) (r : ℝ≥0) :
    Q.reword (Word.one s 0 b) r = Word.one s (cutPos s b Q r) b := by
  cases s <;> rfl

theorem word_one_ordered_iff (s : Side) (y b : ℝ) : (Word.one s y b).ordered ↔ 0 ≤ s.sign * y := by
  cases s
  · constructor
    · intro h
      have h1 : y ≤ 0 := h.2.1 ⟨0, Nat.one_pos⟩
      simpa [Side.sign] using h1
    · intro h
      have h1 : y ≤ 0 := by simpa [Side.sign] using h
      refine ⟨fun i j _ => ?_, fun i => ?_, fun i => i.elim0, fun i => i.elim0⟩
      · rw [Subsingleton.elim (α := Fin 1) i j]
      · rw [Subsingleton.elim (α := Fin 1) i ⟨0, Nat.one_pos⟩]
        exact h1
  · constructor
    · intro h
      have h1 : 0 ≤ y := h.2.2.2 ⟨0, Nat.one_pos⟩
      simpa [Side.sign] using h1
    · intro h
      have h1 : 0 ≤ y := by simpa [Side.sign] using h
      refine ⟨fun i => i.elim0, fun i => i.elim0, fun i j _ => ?_, fun i => ?_⟩
      · rw [Subsingleton.elim (α := Fin 1) i j]
      · rw [Subsingleton.elim (α := Fin 1) i ⟨0, Nat.one_pos⟩]
        exact h1

theorem measurable_word_one (s : Side) (b : ℝ) : Measurable fun y : ℝ => Word.one s y b := by
  apply StageLaw.measurable_of_comap
  have hv : Measurable fun y : ℝ => (y, b) := measurable_id.prodMk measurable_const
  have h1 : Measurable fun y : ℝ => ([(y, b)] : Marks) :=
    N42_1WordReads.measurable_cons_label (l := fun _ => []) (fun i => measurable_const) hv
  have h0 : Measurable fun _ : ℝ => ([] : Marks) := measurable_const
  cases s
  · exact h1.prodMk h0
  · exact h0.prodMk h1

/-- The paired laws with one force point depend measurably on its position. -/
theorem exists_paired_one {k : ℝ} (hk : 0 < k) (s : Side) (b : ℝ) :
    ∃ L : ℝ → Measure (Curve × HField), Measurable L ∧
      ∀ y : ℝ, 0 ≤ s.sign * y → L y = paired k (Word.one s y b) := by
  obtain ⟨L, hL, hLe⟩ := exists_coupled_kernel
  let q : Stage × HField → Curve × HField := fun a => (Curve.ofRaw (PathMeasurable.raw a.1), a.2)
  have hq : Measurable q :=
    (PathMeasurable.measurable_path'.comp measurable_fst).prodMk measurable_snd
  refine ⟨fun y => (L (k, Word.one s y b)).map q, (Measure.measurable_map q hq).comp
    (hL.comp (measurable_const.prodMk (measurable_word_one s b))), fun y hy => ?_⟩
  have hw := (word_one_ordered_iff s y b).2 hy
  change (L (k, Word.one s y b)).map q = _
  rw [hLe k _ hk hw]
  refine Measure.map_congr ?_
  filter_upwards [N4_1.ae_good2 hk hw] with a ha
  change (Curve.ofRaw (PathMeasurable.raw a.1), a.2) = (a.1.path, a.2)
  rw [PathMeasurable.path_eq_raw ha.1]

/-- The past of the cut: the segment and the position of the force point. -/
def cutPast (s : Side) (b : ℝ) (r : ℝ≥0) (p : Stage × HField) : Curve × ℝ :=
  (p.1.segment r, cutPos s b p.1 r)

/-- The experiment after the cut: the lifted future and the active field. -/
def cutFuture (k : ℝ) (r : ℝ≥0) (p : Stage × HField) : Curve × HField :=
  (p.1.liftedFuture r, p.1.active k p.2 r)

/-- The segment and the position of the force point, read from Borel codes. -/
def cutPastCode (s : Side) (b : ℝ) (r : ℝ≥0) (p : Stage × HField) : Curve × ℝ :=
  (N42_1StageCurve.segment p.1 r, firstPos s (N42_1WordReads.rewordC p.1 (Word.one s 0 b) r))

/-- The lifted future and the active field, read from Borel codes. -/
def cutFutureCode (k : ℝ) (r : ℝ≥0) (p : Stage × HField) : Curve × HField :=
  (N62_4.futureCode p.1 r, N62_4.activeCode k p.1 p.2 r)

theorem measurable_cutPastCode (s : Side) (b : ℝ) (r : ℝ≥0) : Measurable (cutPastCode s b r) :=
  (N42_1StageCurve.measurable_segment.comp (measurable_fst.prodMk measurable_const)).prodMk
    ((measurable_firstPos s).comp (N42_1WordReads.measurable_rewordC.comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_const)))

private theorem measurable_pair_at {A C D F : Type} [MeasurableSpace A] [MeasurableSpace C]
    [MeasurableSpace D] [MeasurableSpace F] {f : A × ℝ≥0 → D} {g : (A × ℝ≥0) × C → F}
    (hf : Measurable f) (hg : Measurable g) (r : ℝ≥0) :
    Measurable fun p : A × C => (f (p.1, r), g ((p.1, r), p.2)) :=
  (hf.comp (measurable_fst.prodMk measurable_const)).prodMk
    (hg.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))

theorem measurable_cutFutureCode (k : ℝ) (r : ℝ≥0) : Measurable (cutFutureCode k r) := by
  have h1 := measurable_pair_at N62_4.measurable_futureCode (N62_4.measurable_activeCode k) r
  exact h1

theorem cutPastCode_eq {s : Side} {b : ℝ} {r : ℝ≥0} {Q : Stage} {h : HField} (hg : Q.generated)
    (hf : Q.toDrive.frozen (Word.one s 0 b)) :
    cutPastCode s b r (Q, h) = cutPast s b r (Q, h) := by
  change (N42_1StageCurve.segment Q r, firstPos s (N42_1WordReads.rewordC Q (Word.one s 0 b) r)) =
    (Q.segment r, firstPos s (Q.reword (Word.one s 0 b) r))
  rw [N42_1StageCurve.segment_eq _ _ (N4_3Start.eta_continuous hg), N42_1WordReads.rewordC_eq hf r]

theorem cutFutureCode_eq {k : ℝ} {r : ℝ≥0} (hr : 0 < r) {Q D : Stage} {h : HField}
    (hg : Q.generated) (hc : Continuous Q.W) (h0 : Q.W 0 = 0) (hl : (r : ℝ≥0∞) < Q.life)
    (hDg : D.generated) (hDc : Continuous D.W) (hD0 : D.W 0 = 0) (hDl : D.life = Q.life - r)
    (hDW : D.W = fun u => Q.W (r + u) - Q.W r) (hDη : D.η = StageLaw.ctrace D.toDrive) :
    cutFutureCode k r (Q, h) = cutFuture k r (Q, h) := by
  change (N62_4.futureCode Q r, N62_4.activeCode k Q h r) = (Q.liftedFuture r, Q.active k h r)
  rw [N62_4.futureCode_eq hc hDg hDW hDl hDη, N62_4.activeCode_eq hc h0,
    N4_6Lifted.liftedFuture_eq hg hDg hc hDc h0 hD0 hr hl hDl fun u _ => congrFun hDW u]

theorem reword_firstPos {s : Side} {b : ℝ} {w : Word} (hwe : w = Word.one s 0 b) (Q : Stage)
    (r : ℝ≥0) : Q.reword w r = Word.one s (firstPos s (Q.reword w r)) b := by
  subst hwe
  exact reword_one s b Q r

/-- The restarted experiment has the paired law of the word with the current force point. -/
theorem given_restart {k : ℝ} (hk : 0 < k) (s : Side) (b : ℝ) {nL nR : ℕ} {Ω : Type}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (R : Restart k nL nR m P) {K : Ω → DrivingHist nL nR}
    (hKm : Measurable[m] K)
    (hread : ∀ᵐ ω ∂P, ω ∈ R.F ∧ (R.u ω).ordered ∧ R.u ω = Word.one s (firstPos s (R.u ω)) b) :
    Given P (fun ω => (histPrefix (K ω), firstPos s (R.u ω))) R.Y
      (fun x => paired k (Word.one s x.2 b)) := by
  obtain ⟨L, hL, hLe⟩ := exists_paired_one hk s b
  have hF' : Measurable[m] fun ω => (histPrefix (K ω), firstPos s (R.u ω)) :=
    ((measurable_histPrefix _ _).comp hKm).prodMk ((measurable_firstPos s).comp R.mu)
  have hpos : ∀ᵐ ω ∂P, 0 ≤ s.sign * firstPos s (R.u ω) := by
    filter_upwards [hread] with ω hω
    have h1 := hω.2.1
    rw [hω.2.2] at h1
    exact (word_one_ordered_iff s _ b).1 h1
  have hF'm : Measurable fun ω => (histPrefix (K ω), firstPos s (R.u ω)) := hF'.mono R.le le_rfl
  have hpos' : ∀ᵐ x ∂P.map (fun ω => (histPrefix (K ω), firstPos s (R.u ω))),
      0 ≤ s.sign * x.2 := by
    have hms : MeasurableSet {x : Curve × ℝ | 0 ≤ s.sign * x.2} :=
      measurableSet_le measurable_const (measurable_snd.const_mul s.sign)
    exact (ae_map_iff hF'm.aemeasurable hms).2 hpos
  refine given_of_kernel R.le hF' R.mY ?_ ?_ ?_
  · exact ⟨fun x => L x.2, hL.comp measurable_snd, hpos'.mono fun x hx => (hLe x.2 hx).symm⟩
  · filter_upwards [hpos'] with x hx
    exact N4_1.isProbabilityMeasure_paired hk ((word_one_ordered_iff s _ b).2 hx)
  · filter_upwards [R.law, hread] with ω hω hr'
    rw [hω hr'.1 hr'.2.1, ← hr'.2.2]

section Model

variable {k : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
  {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

theorem reword_xL_eq (a : Stage) (w : Word) (t : ℝ≥0) (i : Fin (a.reword w t).left.length) :
    (a.reword w t).xL i =
      a.toDrive.left w (Fin.cast (by simp [Stage.reword]) i) t - a.W t :=
  congrArg Prod.fst
    (List.get_ofFn (fun i : Fin w.left.length => (a.toDrive.left w i t - a.W t, w.ρL i)) i)

theorem reword_xR_eq (a : Stage) (w : Word) (t : ℝ≥0) (i : Fin (a.reword w t).right.length) :
    (a.reword w t).xR i =
      a.toDrive.right w (Fin.cast (by simp [Stage.reword]) i) t - a.W t :=
  congrArg Prod.fst
    (List.get_ofFn (fun i : Fin w.right.length => (a.toDrive.right w i t - a.W t, w.ρR i)) i)

theorem ordered_reword_of_good {r : ℝ≥0} {ω : Ω}
    (hgd : StageLaw.Good k w (fun t => B t ω) (ζ ω) (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω)) (hl : (r : ℝ≥0∞) < ζ ω) :
    ((stageOfC w W VL VR ζ ω).reword w r).ordered := by
  have hq := hgd.2.1
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · have h1 := hq.2.2.2.2.2.2.1 r hl
      (show Fin.cast (by simp [Stage.reword]) i ≤ Fin.cast (by simp [Stage.reword]) j from hij)
    rw [reword_xL_eq, reword_xL_eq]
    exact sub_le_sub_right h1 _
  · have h1 := hq.2.2.2.2.2.2.2.1 r hl (Fin.cast (by simp [Stage.reword]) i)
    rw [reword_xL_eq]
    exact sub_nonpos.2 h1
  · have h1 := hq.2.2.2.2.2.2.2.2.2.1 r hl
      (show Fin.cast (by simp [Stage.reword]) i ≤ Fin.cast (by simp [Stage.reword]) j from hij)
    rw [reword_xR_eq, reword_xR_eq]
    exact sub_le_sub_right h1 _
  · have h1 := hq.2.2.2.2.2.2.2.2.1 r hl (Fin.cast (by simp [Stage.reword]) i)
    rw [reword_xR_eq]
    exact sub_nonneg.2 h1

/-- On any space with a coupling, the codes of the past and the future are the actual reads, and
the future has the paired law given the past. -/
theorem given_cut_model (hk : 0 < k) (s : Side) (b : ℝ) {r : ℝ≥0} (hr : 0 < r)
    (hwe : w = Word.one s 0 b) (hw : w.ordered)
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hlive : ∀ᵐ ω ∂P, (r : ℝ≥0∞) < ζ ω) :
    Given P (fun ω => cutPastCode s b r (stageOfC w W VL VR ζ ω, h ω))
        (fun ω => cutFutureCode k r (stageOfC w W VL VR ζ ω, h ω))
        (fun x => paired k (Word.one s x.2 b)) ∧
      ∀ᵐ ω ∂P, cutPastCode s b r (stageOfC w W VL VR ζ ω, h ω) =
          cutPast s b r (stageOfC w W VL VR ζ ω, h ω) ∧
        cutFutureCode k r (stageOfC w W VL VR ζ ω, h ω) =
          cutFuture k r (stageOfC w W VL VR ζ ω, h ω) := by
  have hX : IsMeasurableKilledDriving W VL VR ζ :=
    InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  have hT : IsStoppingTime (drivingFiltration P hX)
      fun ω => (((fun _ => r : Ω → ℝ≥0) ω : ℝ≥0) : WithTop ℝ≥0) := isStoppingTime_const _ _
  obtain ⟨K, hKm, R, hR⟩ := restart_identified_with_history hk hw hC hX (fun _ => r) hT
  have hread : ∀ᵐ ω ∂P,
      ((histPrefix (K ω), firstPos s (R.u ω)) = cutPast s b r (stageOfC w W VL VR ζ ω, h ω) ∧
        R.Y ω = cutFuture k r (stageOfC w W VL VR ζ ω, h ω)) ∧
      (cutPastCode s b r (stageOfC w W VL VR ζ ω, h ω) =
          cutPast s b r (stageOfC w W VL VR ζ ω, h ω) ∧
        cutFutureCode k r (stageOfC w W VL VR ζ ω, h ω) =
          cutFuture k r (stageOfC w W VL VR ζ ω, h ω)) ∧
      ω ∈ R.F ∧ (R.u ω).ordered ∧ R.u ω = Word.one s (firstPos s (R.u ω)) b := by
    filter_upwards [hR, N4_6LandingStop.ae_stageOfC_gen hk hw hC, ae_good_stageOfC hk hC, hC.1.2.2.2.2, hlive]
      with ω hRω hg hgd hp hl
    obtain ⟨hK, hDg, hDc, hD0, hDl, -, hRF, hRu, hRY⟩ := hRω hr hl
    have hAg := generated_of_mem hg
    have hs := pvStage_driver_eq (T := fun _ => r) hp hgd hl
    have hpre : histPrefix (K ω) = (stageOfC w W VL VR ζ ω).segment r := by
      rw [hK]
      exact histPrefix_eq (T := fun _ => r) hAg hp hgd hr hl
    have hRu' : R.u ω = (stageOfC w W VL VR ζ ω).reword w r := hRu
    have hfr : (stageOfC w W VL VR ζ ω).toDrive.frozen w := hgd.1
    refine ⟨⟨?_, hRY⟩, ⟨cutPastCode_eq hAg (hwe ▸ hfr),
      cutFutureCode_eq hr hAg hg.1.1.1 hg.1.2.1 hl hDg hDc hD0 hDl hs rfl⟩, hRF, ?_, ?_⟩
    · change (histPrefix (K ω), firstPos s (R.u ω)) = ((stageOfC w W VL VR ζ ω).segment r,
        firstPos s ((stageOfC w W VL VR ζ ω).reword (Word.one s 0 b) r))
      rw [hpre, hRu', ← hwe]
    · rw [hRu']
      exact ordered_reword_of_good hgd hl
    · rw [hRu']
      exact reword_firstPos hwe _ r
  exact ⟨given_congr (given_restart hk s b R hKm (hread.mono fun ω hω => hω.2.2))
    (hread.mono fun ω hω => hω.1.1.trans hω.2.1.1.symm)
    (hread.mono fun ω hω => hω.1.2.trans hω.2.1.2.symm), hread.mono fun ω hω => hω.2.1⟩

end Model

theorem stageOfC_canon (w : Word) (ω : ULift.{0} (XCode w.left.length w.right.length) ×
    LQGMetric.DistOn upperHalfPlaneOpens) :
    ((stageOfC w (fun t p => Wl t p.1) (fun i t p => cvL p.1.down i t)
      (fun j t p => cvR p.1.down j t) (fun p => cζ p.1.down) ω, (ω.2 : HField)) : Stage × HField) =
      canonPair w (ω.1.down, ω.2) := by
  unfold canonPair stageOfC stageN
  congr 1

/-- The conditional law, read from the canonical coupling. -/
theorem given_cut_canon {k : ℝ} (hk : 0 < k) (s : Side) (b : ℝ) {r : ℝ≥0} (hr : 0 < r) {w : Word}
    (hwe : w = Word.one s 0 b) (hw : w.ordered)
    (hlife : ∀ᵐ p ∂coupled k w, (r : ℝ≥0∞) < p.1.life)
    {π : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens)}
    [IsProbabilityMeasure π] (hπ : CanonCond k (wdOf w) π) :
    Given (coupled k w) (cutPast s b r) (cutFuture k r) (fun x => paired k (Word.one s x.2 b)) := by
  haveI : StandardBorelSpace (ULift.{0} (XCode w.left.length w.right.length) ×
    LQGMetric.DistOn upperHalfPlaneOpens) := standardBorel_lift _ _
  haveI : IsProbabilityMeasure (liftμ.{0} π) := by unfold liftμ; infer_instance
  have hC := isOptionalHullCoupling_canon hk hπ
  have hJ : Measurable fun ω : ULift.{0} (XCode w.left.length w.right.length) ×
      LQGMetric.DistOn upperHalfPlaneOpens =>
      ((stageOfC w (fun t p => Wl t p.1) (fun i t p => cvL p.1.down i t)
        (fun j t p => cvR p.1.down j t) (fun p => cζ p.1.down) ω, (ω.2 : HField)) : Stage × HField) :=
    (measurable_stageOfC hC).prodMk measurable_snd
  have hlaw : (liftμ.{0} π).map (fun ω =>
      ((stageOfC w (fun t p => Wl t p.1) (fun i t p => cvL p.1.down i t)
        (fun j t p => cvR p.1.down j t) (fun p => cζ p.1.down) ω, (ω.2 : HField)) : Stage × HField)) =
      coupled k w :=
    N2_3.isCoupledLaw_unique hk hw (isCoupledLaw_of_coupling hk hw hC) (N4_1.coupled_spec hk hw)
  have hlive := ae_of_ae_map hJ.aemeasurable (hlaw.symm ▸ hlife)
  obtain ⟨hG, hE⟩ := given_cut_model hk s b hr hwe hw hC hlive
  have hcode : Given (coupled k w) (cutPastCode s b r) (cutFutureCode k r)
      (fun x => paired k (Word.one s x.2 b)) := by
    rw [← hlaw]
    exact (given_map_iff hJ.aemeasurable (measurable_cutPastCode s b r).aemeasurable
      (measurable_cutFutureCode k r).aemeasurable).2 hG
  have hback : ∀ᵐ p ∂coupled k w, cutPastCode s b r p = cutPast s b r p ∧
      cutFutureCode k r p = cutFuture k r p := by
    refine ae_coupled_of_canon hk hw hπ ?_
    have h1 : ∀ᵐ ω ∂liftμ.{0} π,
        cutPastCode s b r (canonPair w (ω.1.down, ω.2)) = cutPast s b r (canonPair w (ω.1.down, ω.2)) ∧
        cutFutureCode k r (canonPair w (ω.1.down, ω.2)) =
          cutFuture k r (canonPair w (ω.1.down, ω.2)) := by
      filter_upwards [hE] with ω hω
      rw [← stageOfC_canon w ω]
      exact hω
    rw [Exist.Param12.liftμ, Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at h1
    exact h1
  exact given_congr hcode (hback.mono fun p hp => hp.1) (hback.mono fun p hp => hp.2)

/-- The conditional law of the experiment after a fixed cut. -/
theorem given_cut {k : ℝ} (hk : 0 < k) (s : Side) (b : ℝ) {r : ℝ≥0} (hr : 0 < r)
    (hlife : ∀ᵐ p ∂coupled k (Word.one s 0 b), (r : ℝ≥0∞) < p.1.life) :
    Given (coupled k (Word.one s 0 b)) (cutPast s b r) (cutFuture k r)
      (fun x => paired k (Word.one s x.2 b)) := by
  have hw : (Word.one s 0 b).ordered := (word_one_ordered_iff s 0 b).2 (by simp)
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := (Word.one s 0 b).ρL) (ρR := (Word.one s 0 b).ρR) hk hw
  exact given_cut_canon hk s b hr rfl hw hlife hπ

end IGBlueprint.Lib.N27_4
