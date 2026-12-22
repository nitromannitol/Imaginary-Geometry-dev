/-
Node 8.2, up side: the original pass, run until its last connector, keeps the geometric invariant of
7.3, and its finished arc is the last connector added to that state.
-/
import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2Mirror
import IGBlueprint.Lib.N8_2Totals
import IGBlueprint.Lib.N8_2FarInv
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N42_1Sampler
import IGBlueprint.Lib.N62_4HeldProbe

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint InteractingSLE IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3OnePass
open IGBlueprint.Lib.N8_2PassPrem (codedArc)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve)

/-- A ready word whose left total is at most `-2` has a left mark away from the origin. -/
private theorem ready_left_mark {w : Word} (hrdy : w.ready) (htot : w.total .left ≤ -2) :
    ∃ i : Fin w.left.length, w.xL i < 0 ∧ ∀ j : Fin w.left.length, j ≤ i := by
  have hlen : 0 < w.left.length := by
    by_contra h0
    have he : w.left = [] := List.eq_nil_of_length_eq_zero (by omega)
    have : w.total .left = 0 := by
      have : w.atSide .left = [] := he
      unfold Word.total
      rw [Finset.sum_eq_zero]
      intro i _
      exact absurd i.2 (by simp [this])
    linarith
  let i : Fin w.left.length := ⟨w.left.length - 1, by omega⟩
  have hmax : ∀ j : Fin w.left.length, j ≤ i := fun j => by
    have := j.2
    exact Fin.le_def.2 (by simp only [i]; omega)
  refine ⟨i, ?_, hmax⟩
  have hanti : Antitone w.xL := hrdy.1.1
  have hle : ∀ j, w.xL j ≤ 0 := hrdy.1.2.1
  refine lt_of_le_of_ne (hle i) fun h0 => hrdy.2 (Or.inl ?_)
  have hall : ∀ j : Fin w.left.length, w.xL j = 0 := fun j =>
    le_antisymm (hle j) (h0 ▸ hanti (hmax j))
  have hfil : Finset.univ.filter (fun j : Fin w.left.length => w.xL j = 0) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => hall j
  rw [hfil]
  exact htot

private theorem ready_site {w : Word} (hrdy : w.ready) (htot : w.total .left ≤ -2) :
    (w.sites .left ∩ Side.left.ray).Nonempty := by
  obtain ⟨i, hi, _⟩ := ready_left_mark hrdy htot
  refine ⟨w.xL i, ⟨w.ρL i, ?_⟩, ?_⟩
  · exact List.get_mem w.left i
  · show 0 < Side.left.sign * w.xL i
    simp only [Side.sign]
    linarith

private theorem ae_life_lt_top {k : ℝ} (hk : ordinary k) {w : Word} (hrdy : w.ready)
    (htot : w.total .left ≤ -2) (htotR : -2 < w.total .right) :
    ∀ᵐ h ∂w.field k, (sampleStage (k, w, h)).life < ⊤ := by
  obtain ⟨i, hi, hmax⟩ := ready_left_mark hrdy htot
  have hstage := N8_2Mirror.leftFiniteLife hk.1 w hrdy i hi hmax htot htotR
  have hm : Measurable (fun h : HField => (sampleStage (k, w, h), h)) :=
    (sampler_sampleStage.1.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id
  have hlaw : (w.field k).map (fun h : HField => sampleStage (k, w, h)) = stageLaw k w := by
    rw [← N15_6.coupled_fst hk.1 hrdy.1, ← N42_1Sampler.sampler_pair_law hk hrdy,
      Measure.map_map measurable_fst hm]
    rfl
  rw [← hlaw] at hstage
  exact ae_of_ae_map (measurable_fst.comp hm).aemeasurable hstage

/-- The pass started from the wall `w` with field `h`. -/
private def upPass (k : ℝ) (w : Wall) (h : HField) : Pass := ⟨k, .left, w, h⟩

private def upState (k : ℝ) (w : Wall) (j : ℕ) (h : HField) : CodedCursor × HField :=
  (stepCode k .left)^[j] (startState k w h)

private theorem measurable_start (k : ℝ) (w : Wall) : Measurable (startState k w) :=
  (measurable_const.prodMk (measurable_const.prodMk
    (measurable_const.prodMk measurable_const))).prodMk measurable_id

private theorem measurable_upState (k : ℝ) (w : Wall) (j : ℕ) : Measurable (upState k w j) :=
  ((measurable_stepCode k .left).iterate j).comp (measurable_start k w)

private def Matches (k : ℝ) (w : Wall) (h : HField) (j : ℕ) : Prop :=
  CursorGeom k .left w h ((upPass k w h).cursor j) ∧
  (upState k w j h).1.2.1 = ((upPass k w h).cursor j).w ∧
  (upState k w j h).1.2.2.1 = ((upPass k w h).cursor j).done ∧
  (upState k w j h).1.2.2.2 = ((upPass k w h).cursor j).past ∧
  (upState k w j h).2 = ((upPass k w h).cursor j).h ∧
  (((upPass k w h).cursor j).done = false →
    ∀ z : N42_1ChartRead.K, (upState k w j h).1.1 z = ((upPass k w h).cursor j).chart z)

private theorem given_unit {Y : Type} [MeasurableSpace Y] (P : Measure Y)
    [IsProbabilityMeasure P] : Given P (fun _ => ()) id (fun _ => P) := by
  refine ⟨measurable_const.aemeasurable, measurable_id.aemeasurable,
    measurable_const.aemeasurable, ae_of_all _ fun _ => inferInstance, ?_⟩
  intro A B _ _
  by_cases hx : () ∈ A
  · simp [hx, lintegral_const]
  · simp [hx]

private theorem ae_run {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) :
    (∀ n, Given (((passWord k .left w).field k).restrict
          {h | ((upPass k w h).cursor n).done = false})
        (fun h => ((), (upPass k w h).history n, ((upPass k w h).cursor n).w))
        (fun h => ((upPass k w h).cursor n).h) (fun z => z.2.2.field k)) ∧
      (∀ᵐ h ∂(passWord k .left w).field k, ∀ n, Matches k w h n) ∧
      (∀ᵐ h ∂(passWord k .left w).field k, ∀ n, ((upPass k w h).cursor n).done = false →
        sepSiteCount .left ((upPass k w h).cursor n).w + n ≤ w.steps.length) := by
  have hprob : IsProbabilityMeasure ((passWord k .left w).field k) :=
    isProbabilityMeasure_word_field hk.1 _
  set P := (passWord k .left w).field k with hP
  have hfresh := (one_pass_good_and_fresh (Ω := HField) (X := Unit) (P := P) hk .left
    (prior := fun _ => ()) (u_of := fun _ => w) measurable_const (upPass k w)
    (fun _ => rfl) (fun _ => rfl) (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => hw)
    (given_unit P)).2.2.1
  have hmatch : ∀ n : ℕ,
      (∀ᵐ h ∂P, ∀ j ≤ n, CursorGeom k .left w h ((upPass k w h).cursor j)) →
      (∀ᵐ h ∂P, ∀ j < n, ((upPass k w h).cursor j).done = false →
        ((upPass k w h).cursor j).w.ready →
        let a := sampleStage (k, ((upPass k w h).cursor j).w, ((upPass k w h).cursor j).h)
        a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧
        (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
          MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
          (∀ z ∈ QuantumZipper.H,
            a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
          a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
          a.zipChart a.life.toNNReal pole = pole) ∧
        a.toDrive.frozen ((upPass k w h).cursor j).w) →
      ∀ᵐ h ∂P, ∀ j ≤ n, Matches k w h j := by
    intro n hg hr
    filter_upwards [hg, hr] with h hg hr j hj
    have hcm := stepCode_matches_cursor hk (p := upPass k w h) rfl j
      (fun i hi => hg i (le_trans hi hj)) (fun i hi => hr i (lt_of_lt_of_le hi hj))
    exact ⟨hg j hj, hcm.2.1, hcm.2.2.1, hcm.2.2.2.1, hcm.2.2.2.2.1, hcm.2.2.2.2.2⟩
  have hInd : ∀ n : ℕ,
      (∀ᵐ h ∂P, ∀ j ≤ n, CursorGeom k .left w h ((upPass k w h).cursor j)) ∧
      (∀ᵐ h ∂P, ((upPass k w h).cursor n).done = false →
        sepSiteCount .left ((upPass k w h).cursor n).w + n ≤ w.steps.length) ∧
      (∀ᵐ h ∂P, ∀ j < n, ((upPass k w h).cursor j).done = false →
        ((upPass k w h).cursor j).w.ready →
        let a := sampleStage (k, ((upPass k w h).cursor j).w, ((upPass k w h).cursor j).h)
        a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧
        (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
          MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
          (∀ z ∈ QuantumZipper.H,
            a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
          a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
          a.zipChart a.life.toNNReal pole = pole) ∧
        a.toDrive.frozen ((upPass k w h).cursor j).w) := by
    intro n
    induction n with
    | zero =>
      refine ⟨Eventually.of_forall fun h j hj => ?_, Eventually.of_forall fun h _ => ?_,
        Eventually.of_forall fun _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
      · rw [Nat.eq_zero_of_le_zero hj]
        exact cursorGeom_beginPass hk .left hw h
      · simpa [upPass, Pass.cursor, Cursor.beginPass] using sepSiteCount_passWord_le k .left w
    | succ n ih =>
      obtain ⟨hg, hc, hr⟩ := ih
      have hm := hmatch n hg hr
      have hdone : AEMeasurable (fun h => ((upPass k w h).cursor n).done) P := by
        refine ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_fst.comp (measurable_upState k w n))))).aemeasurable).congr ?_
        filter_upwards [hm] with h hm
        exact (hm n le_rfl).2.2.1
      have hstep := ae_step_geom_and_count (Ω := HField) (X := Unit) (P := P) hk .left
        (prior := fun _ => ()) (upPass k w) (fun _ => rfl) (fun _ => rfl) n (hfresh n)
        (hg.mono fun h hg => hg n le_rfl) hc hdone
      refine ⟨?_, ?_, ?_⟩
      · filter_upwards [hg, hstep] with h hg hs j hj
        rcases Nat.of_le_succ hj with hj | hj
        · exact hg j hj
        · rw [hj]; exact hs.1
      · filter_upwards [hstep] with h hs using hs.2.1
      · filter_upwards [hr, hstep] with h hr hs j hj hd hrd
        rcases Nat.of_le_succ hj with hj | hj
        · exact hr j hj hd hrd
        · obtain rfl : j = n := Nat.succ.inj hj
          have h1 := hs.2.2 hd hrd
          exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2⟩
  have hM : ∀ᵐ h ∂P, ∀ n, Matches k w h n := by
    refine ae_all_iff.2 fun n => ?_
    exact (hmatch n (hInd n).1 (hInd n).2.2).mono fun h hm => hm n le_rfl
  have hcount : ∀ᵐ h ∂P, ∀ n, ((upPass k w h).cursor n).done = false →
      sepSiteCount .left ((upPass k w h).cursor n).w + n ≤ w.steps.length :=
    ae_all_iff.2 fun n => (hInd n).2.1
  exact ⟨hfresh, hM, hcount⟩

private theorem ae_cursor {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (htop : w.top < 0) :
    ∀ᵐ h ∂(passWord k .left w).field k, ∀ n, Matches k w h n ∧
      (((upPass k w h).cursor n).done = false →
        sepSiteCount .left ((upPass k w h).cursor n).w + n ≤ w.steps.length ∧
        (((upPass k w h).cursor n).w.ready →
          (sampleStage (k, ((upPass k w h).cursor n).w, ((upPass k w h).cursor n).h)).life ≠ ⊤)) := by
  have hprob : IsProbabilityMeasure ((passWord k .left w).field k) :=
    isProbabilityMeasure_word_field hk.1 _
  obtain ⟨hfresh, hM, hcount⟩ := ae_run hk hw
  set P := (passWord k .left w).field k with hP
  -- The totals of the cursor word are those of the initial word.
  have htot : ∀ᵐ h ∂P, ∀ n, ((upPass k w h).cursor n).w.total .left ≤ -2 ∧
      -2 < ((upPass k w h).cursor n).w.total .right := by
    filter_upwards [hM] with h hm n
    have hord : ∀ i, ((upPass k w h).cursor i).w.ordered := fun i => (hm i).1.word_ok.1
    have h0 : ((upPass k w h).cursor 0).w = passWord k .left w := rfl
    have htc := fun t => N8_2Totals.total_cursor (upPass k w h) hk.1 hord n t
    rw [htc .left, htc .right, h0, N8_2Totals.total_passWord_left k hw]
    have hR : (passWord k .left w).total .right = avoid k := by
      have : (passWord k .left w).atSide .right = [(0, avoid k)] := rfl
      unfold Word.total
      rw [this]
      simp
    rw [hR]
    refine ⟨by linarith, ?_⟩
    unfold avoid
    linarith [hk.1]
  have hfin : ∀ n, ∀ᵐ h ∂P, ((upPass k w h).cursor n).done = false →
      ((upPass k w h).cursor n).w.ready →
      (sampleStage (k, ((upPass k w h).cursor n).w, ((upPass k w h).cursor n).h)).life ≠ ⊤ := by
    intro n
    let Bad : Set (Word × HField) := {p | p.1.ready ∧ p.1.total .left ≤ -2 ∧
      -2 < p.1.total .right ∧ (sampleStage (k, p.1, p.2)).life = ⊤}
    have hsample : Measurable fun p : Word × HField => sampleStage (k, p.1, p.2) :=
      sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    have hBad : MeasurableSet Bad :=
      (measurableSet_word_ready.preimage measurable_fst).inter
        ((measurableSet_le ((N62_4.measurable_total .left).comp measurable_fst)
          measurable_const).inter
        ((measurableSet_lt measurable_const
          ((N62_4.measurable_total .right).comp measurable_fst)).inter
        (measurableSet_eq_fun (PathMeasurable.measurable_life.comp hsample) measurable_const)))
    let f : (Unit × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField → ℝ≥0∞ :=
      fun p => Bad.indicator 1 (p.1.2.2, p.2)
    have hf : Measurable f :=
      (measurable_const.indicator hBad).comp
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    have hzero := lintegral_comp_of_given (hfresh n) hf
    have hinner : ∀ w' : Word, ∫⁻ y, Bad.indicator (1 : Word × HField → ℝ≥0∞) (w', y)
        ∂w'.field k = 0 := by
      intro w'
      by_cases hc : w'.ready ∧ w'.total .left ≤ -2 ∧ -2 < w'.total .right
      · refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [ae_life_lt_top hk hc.1 hc.2.1 hc.2.2] with y hy
        exact indicator_of_notMem (fun hb : (w', y) ∈ Bad => hy.ne hb.2.2.2) _
      · refine (lintegral_congr fun y => ?_).trans lintegral_zero
        exact indicator_of_notMem
          (fun hb : (w', y) ∈ Bad => hc ⟨hb.1, hb.2.1, hb.2.2.1⟩) _
    simp only [f, hinner, lintegral_zero] at hzero
    have haem : AEMeasurable (fun h => Bad.indicator (1 : Word × HField → ℝ≥0∞)
        (((upPass k w h).cursor n).w, ((upPass k w h).cursor n).h))
        (P.restrict {h | ((upPass k w h).cursor n).done = false}) := by
      have hcode : Measurable fun h => Bad.indicator (1 : Word × HField → ℝ≥0∞)
          ((upState k w n h).1.2.1, (upState k w n h).2) :=
        (measurable_const.indicator hBad).comp
          ((measurable_fst.comp (measurable_snd.comp
            (measurable_fst.comp (measurable_upState k w n)))).prodMk
            (measurable_snd.comp (measurable_upState k w n)))
      refine hcode.aemeasurable.congr (ae_restrict_of_ae ?_)
      filter_upwards [hM] with h hm
      rw [(hm n).2.1, (hm n).2.2.2.2.1]
    have h0 := (lintegral_eq_zero_iff' haem).1 hzero
    have hE : NullMeasurableSet {h | ((upPass k w h).cursor n).done = false} P := by
      have hdm : AEMeasurable (fun h => ((upPass k w h).cursor n).done) P := by
        refine ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_fst.comp (measurable_upState k w n))))).aemeasurable).congr ?_
        filter_upwards [hM] with h hm
        exact (hm n).2.2.1
      exact hdm.nullMeasurableSet_preimage (measurableSet_singleton false)
    have h1 := (ae_restrict_iff'₀ hE).1 h0
    filter_upwards [h1, htot] with h h1 ht hd hrd hl
    have hmem : (((upPass k w h).cursor n).w, ((upPass k w h).cursor n).h) ∈ Bad :=
      ⟨hrd, (ht n).1, (ht n).2, hl⟩
    have := h1 hd
    rw [indicator_of_mem hmem] at this
    exact one_ne_zero this
  filter_upwards [hM, hcount, ae_all_iff.2 hfin] with h hm hc hf n
  exact ⟨hm n, fun hd => ⟨hc n hd, hf n hd⟩⟩

/-- The held state is an unheld state of the coded pass that has not finished. -/
private theorem ae_hold {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (htop : w.top < 0) :
    ∀ᵐ h ∂(passWord k .left w).field k, ∀ m, ∃ j ≤ m,
      (holdStep k)^[m] (startState k w h) = upState k w j h ∧
      Matches k w h j ∧ ((upPass k w h).cursor j).done = false ∧
      (lastConn (upState k w j h).1 ∨
        (j = m ∧ sepSiteCount .left ((upPass k w h).cursor j).w + j ≤ w.steps.length ∧
          ((upPass k w h).cursor j).w.total .left ≤ -2)) := by
  filter_upwards [ae_cursor hk hw htop] with h hc
  have htot : ∀ j, ((upPass k w h).cursor j).w.total .left ≤ -2 := by
    intro j
    have hord : ∀ i, ((upPass k w h).cursor i).w.ordered := fun i => (hc i).1.1.word_ok.1
    rw [N8_2Totals.total_cursor (upPass k w h) hk.1 hord j .left,
      show ((upPass k w h).cursor 0).w = passWord k .left w from rfl,
      N8_2Totals.total_passWord_left k hw]
    linarith
  have key : ∀ m, ∃ j ≤ m, (holdStep k)^[m] (startState k w h) = upState k w j h ∧
      ((upPass k w h).cursor j).done = false ∧ (lastConn (upState k w j h).1 ∨ j = m) := by
    intro m
    induction m with
    | zero => exact ⟨0, le_rfl, rfl, rfl, Or.inr rfl⟩
    | succ m ih =>
      obtain ⟨j, hj, he, hd, hcase⟩ := ih
      rw [Function.iterate_succ_apply', he]
      by_cases hl : lastConn (upState k w j h).1
      · exact ⟨j, le_trans hj (Nat.le_succ m), by simp [holdStep, hl], hd, Or.inl hl⟩
      obtain rfl : j = m := hcase.resolve_left hl
      refine ⟨j + 1, le_rfl, ?_, ?_, Or.inr rfl⟩
      · unfold holdStep upState
        rw [if_neg (by simpa only [upState] using hl), Function.iterate_succ_apply']
      have hsucc : (upPass k w h).cursor (j + 1) = ((upPass k w h).cursor j).step k .left := by
        unfold Pass.cursor
        rw [Function.iterate_succ_apply']
        rfl
      rw [hsucc]
      cases hd' : (((upPass k w h).cursor j).step k .left).done
      · rfl
      exfalso
      by_cases hr : ((upPass k w h).cursor j).w.ready
      · exact ((hc j).2 hd).2 hr (life_top_of_step_done hd hr hd')
      · have hE := sites_empty_of_step_done hd hr hd'
        have hM := (hc j).1
        refine hl ⟨by rw [hM.2.2.1, hd], by rw [hM.2.1]; exact hr, by rw [hM.2.1]; exact hE⟩
  intro m
  obtain ⟨j, hj, he, hd, hcase⟩ := key m
  exact ⟨j, hj, he, (hc j).1, hd, hcase.imp_right fun h' => ⟨h', ((hc j).2 hd).1, htot j⟩⟩

private theorem codeGeom_of_matches {k : ℝ} {w : Wall} {h : HField} {j : ℕ}
    (hm : Matches k w h j) (hd : ((upPass k w h).cursor j).done = false) :
    CodeGeom k w (upState k w j h).1 :=
  ⟨h, (upPass k w h).cursor j, hm.1, hd, hm.2.1.symm, hm.2.2.2.1.symm,
    fun x => (hm.2.2.2.2.2 hd x).symm⟩

theorem orig_geom {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (htop : w.top < 0) :
    ∀ᵐ h ∂(passWord k .left w).field k, ∀ m, CodeGeom k w (origState k w m h) := by
  filter_upwards [ae_hold hk hw htop] with h hh m
  obtain ⟨j, _, he, hm, hd, _⟩ := hh m
  unfold origState
  rw [he]
  exact codeGeom_of_matches hm hd

theorem orig_last {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (htop : w.top < 0) :
    ∀ᵐ h ∂(passWord k .left w).field k,
      lastConn (origState k w w.steps.length h) ∧ CodeGeom k w (origState k w w.steps.length h) ∧
      codedArc k .left (passWord k .left w) (w.steps.length + 1) h =
        (origState k w w.steps.length h).2.2.2.join
          (mapCurve (origState k w w.steps.length h).1 (alongRay .left)) := by
  filter_upwards [ae_hold hk hw htop] with h hh
  obtain ⟨j, hj, he, hm, hd, hcase⟩ := hh w.steps.length
  have hlast : lastConn (upState k w j h).1 := by
    rcases hcase with hl | ⟨hjm, hcount, htot⟩
    · exact hl
    have h0 : sepSiteCount .left ((upPass k w h).cursor j).w = 0 := by omega
    have hE : ((upPass k w h).cursor j).w.sites .left ∩ Side.left.ray = ∅ :=
      (ncard_eq_zero ((finite_sites _ _).subset inter_subset_left)).1 h0
    refine ⟨by rw [hm.2.2.1, hd], ?_, by rw [hm.2.1]; exact hE⟩
    rw [hm.2.1]
    intro hr
    exact (ready_site hr htot).ne_empty hE
  have hst : origState k w w.steps.length h = (upState k w j h).1 := by
    unfold origState; rw [he]
  rw [hst]
  refine ⟨hlast, codeGeom_of_matches hm hd, ?_⟩
  obtain ⟨hdn, hnr, hE⟩ := hlast
  have hstep : stepCode k .left (upState k w j h) =
      (((upState k w j h).1.1, (upState k w j h).1.2.1, true,
        (upState k w j h).1.2.2.2.join
          (mapCurve (upState k w j h).1.1 (alongRay .left))), (upState k w j h).2) := by
    have hform : upState k w j h = (((upState k w j h).1.1, (upState k w j h).1.2.1, false,
        (upState k w j h).1.2.2.2), (upState k w j h).2) := by
      rw [← hdn]
    conv_lhs => rw [hform]
    exact stepCode_empty hnr hE
  have hfix : stepCode k .left (stepCode k .left (upState k w j h)) =
      stepCode k .left (upState k w j h) := by
    rw [hstep]
    simp [stepCode]
  have hN : (stepCode k .left)^[w.steps.length + 1] (startState k w h) =
      stepCode k .left (upState k w j h) := by
    have hsplit : w.steps.length + 1 = (w.steps.length - j) + 1 + j := by omega
    rw [hsplit, Function.iterate_add_apply, Function.iterate_succ_apply]
    exact Function.iterate_fixed hfix _
  change ((stepCode k .left)^[w.steps.length + 1] (startState k w h)).1.2.2.2 = _
  rw [hN, hstep]

/-- The original held pass is never finished. -/
theorem orig_done {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (htop : w.top < 0) :
    ∀ᵐ h ∂(passWord k .left w).field k, ∀ m, (origState k w m h).2.2.1 = false := by
  filter_upwards [ae_hold hk hw htop] with h hh m
  obtain ⟨j, _, he, hm, hd, _⟩ := hh m
  unfold origState
  rw [he, hm.2.2.1, hd]

/-- The words of the original held pass keep the left total of the pass word. -/
theorem orig_total {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (htop : w.top < 0) :
    ∀ᵐ h ∂(passWord k .left w).field k, ∀ m,
      (origState k w m h).2.1.total .left = -2 + w.top := by
  filter_upwards [ae_hold hk hw htop, (ae_run hk hw).2.1] with h hh hM m
  obtain ⟨j, _, he, hm, _, _⟩ := hh m
  have hord : ∀ i, ((upPass k w h).cursor i).w.ordered := fun i => (hM i).1.word_ok.1
  have h0 : ((upPass k w h).cursor 0).w = passWord k .left w := rfl
  unfold origState
  rw [he, hm.2.1, N8_2Totals.total_cursor (upPass k w h) hk.1 hord j .left, h0,
    N8_2Totals.total_passWord_left k hw]

theorem measurableSet_lastConn :
    MeasurableSet {p : CodedCursor × HField | lastConn p.1} := by
  have hw : Measurable fun p : CodedCursor × HField => p.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hd : Measurable fun p : CodedCursor × HField => p.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  exact (hd (measurableSet_singleton false)).inter
    ((hw measurableSet_word_ready.compl).inter (hw (measurableSet_sites_ray_empty .left)))

open Classical in
theorem measurable_states (k : ℝ) (w : Wall) (c : ℝ) (m : ℕ) :
    Measurable (origState k w m) ∧ Measurable (farState k w c m) := by
  have hhold : Measurable (holdStep k) :=
    Measurable.ite measurableSet_lastConn measurable_id (measurable_stepCode k .left)
  have hdrop : Measurable fun p : CodedCursor × HField => (dropCur p.1, p.2) :=
    ((measurable_fst.comp measurable_fst).prodMk
      ((N8_2FarInv.measurable_dropFar.comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))).prodMk measurable_snd
  have hfar : Measurable (holdFar k) :=
    Measurable.ite (measurableSet_lastConn.preimage hdrop) measurable_id
      (measurable_stepCode k .left)
  exact ⟨measurable_fst.comp ((hhold.iterate m).comp (measurable_start k w)),
    measurable_fst.comp ((hfar.iterate m).comp (measurable_start k (w.changeTop c)))⟩

private theorem given_congr {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {F F' : Ω → X} {G G' : Ω → Y} {K : X → Measure Y}
    (h : Given P F G K) (hF : F =ᵐ[P] F') (hG : G =ᵐ[P] G') : Given P F' G' K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hmap : P.map F = P.map F' := Measure.map_congr hF
  refine ⟨h1.congr hF, h2.congr hG, hmap ▸ h3, hmap ▸ h4, fun A B hA hB => ?_⟩
  have e : {ω | F' ω ∈ A ∧ G' ω ∈ B} =ᵐ[P] {ω | F ω ∈ A ∧ G ω ∈ B} := by
    filter_upwards [hF, hG] with ω hf hg
    show (F' ω ∈ A ∧ G' ω ∈ B) = (F ω ∈ A ∧ G ω ∈ B)
    rw [hf, hg]
  have s : F ⁻¹' A =ᵐ[P] F' ⁻¹' A := by
    filter_upwards [hF] with ω hf
    show (F ω ∈ A) = (F' ω ∈ A)
    rw [hf]
  rw [measure_congr e, h5 A B hA hB, Measure.restrict_congr_set s]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hF] with ω hf
  rw [hf]

/-- **Markov property of the coded pass.** Before it is finished, the field after `n` steps has the
law of the word of the coded state, given the coded states up to step `n`. -/
theorem code_markov {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (n : ℕ) :
    Given (((passWord k .left w).field k).restrict
        {h | ((stepCode k .left)^[n] (startState k w h)).1.2.2.1 = false})
      (fun h j => ((stepCode k .left)^[min j n] (startState k w h)).1)
      (fun h => ((stepCode k .left)^[n] (startState k w h)).2)
      (fun zs => (zs n).2.1.field k) := by
  have hprob : IsProbabilityMeasure ((passWord k .left w).field k) :=
    isProbabilityMeasure_word_field hk.1 _
  obtain ⟨hfresh, hM, -⟩ := ae_run hk hw
  obtain ⟨code, hcode, hcodev⟩ := exists_chart_code
  set P := (passWord k .left w).field k with hP
  let φ : Unit × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word → ℕ → CodedCursor :=
    fun x j => (code (x.2.1 (min j n)).2.2.2, (x.2.1 (min j n)).2.1, (x.2.1 (min j n)).2.2.1,
      (x.2.1 (min j n)).1)
  have hhist : ∀ j, Measurable fun x : Unit × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word =>
      x.2.1 (min j n) := fun j =>
    (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  have hφ : Measurable φ := by
    refine Measurable.of_eval fun j => ?_
    have h4 := hcode.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (hhist j))))
    have h2 := measurable_fst.comp (measurable_snd.comp (hhist j))
    have h3 := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (hhist j)))
    have h1 := measurable_fst.comp (hhist j)
    exact Measurable.prodMk h4 (Measurable.prodMk h2 (Measurable.prodMk h3 h1))
  have hword : Measurable fun v : Word => v.field k := measurable_word_field k hk.1
  have hG := given_map_deterministic (P := P.restrict {h | ((upPass k w h).cursor n).done = false})
    (hfresh n) hφ (T := fun _ y => y) measurable_snd
    (K' := fun zs : ℕ → CodedCursor => (zs n).2.1.field k)
    (hword.comp (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply n)))).aemeasurable
    (ae_of_all _ fun z => isProbabilityMeasure_word_field hk.1 _)
    (ae_of_all _ fun h => by
      rw [Measure.map_id']
      show _ = ((upPass k w h).cursor (min (min n n) n)).w.field k
      rw [min_self, min_self])
  have hdm : MeasurableSet {h | (upState k w n h).1.2.2.1 = false} :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_fst.comp (measurable_upState k w n))))) (measurableSet_singleton false)
  have hae : {h | ((upPass k w h).cursor n).done = false} =ᵐ[P]
      {h | (upState k w n h).1.2.2.1 = false} := by
    filter_upwards [hM] with h hm
    show (((upPass k w h).cursor n).done = false) = ((upState k w n h).1.2.2.1 = false)
    rw [(hm n).2.2.1]
  have hE : NullMeasurableSet {h | ((upPass k w h).cursor n).done = false} P :=
    hdm.nullMeasurableSet.congr hae.symm
  show Given (P.restrict {h | (upState k w n h).1.2.2.1 = false})
    (fun h j => (upState k w (min j n) h).1) (fun h => (upState k w n h).2)
    (fun zs => (zs n).2.1.field k)
  rw [← Measure.restrict_congr_set hae]
  refine given_congr hG ?_ ?_
  · filter_upwards [ae_restrict_of_ae hM, ae_restrict_mem₀ hE] with h hm hd
    funext j
    have hdj : ((upPass k w h).cursor (min j n)).done = false := by
      refine Bool.eq_false_iff.2 fun ht => ?_
      have he := cursor_stay ht (min_le_right j n)
      have : ((upPass k w h).cursor n).done = false := hd
      rw [he, ht] at this
      exact Bool.noConfusion this
    obtain ⟨y, α, -, hc, -⟩ := (hm (min j n)).1.chart_spec hdj
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · refine ContinuousMap.ext fun z => ?_
      have hh : (upPass k w h).history n (min j n) =
          (upPass k w h).history (min j n) (min j n) := by
        show ((upPass k w h).cursor (min (min j n) n)).record =
          ((upPass k w h).cursor (min (min j n) (min j n))).record
        rw [min_eq_left (min_le_right j n), min_self]
      change code ((upPass k w h).history n (min j n)).2.2.2 z = _
      rw [hh]
      exact ((hcodev _ (history_chart_continuousOn hc) z).trans (history_chart z)).trans
        ((hm (min j n)).2.2.2.2.2 hdj z).symm
    · show ((upPass k w h).cursor (min (min j n) n)).w = (upState k w (min j n) h).1.2.1
      rw [min_eq_left (min_le_right j n)]
      exact (hm (min j n)).2.1.symm
    · show ((upPass k w h).cursor (min (min j n) n)).done = (upState k w (min j n) h).1.2.2.1
      rw [min_eq_left (min_le_right j n)]
      exact (hm (min j n)).2.2.1.symm
    · show ((upPass k w h).cursor (min (min j n) n)).past = (upState k w (min j n) h).1.2.2.2
      rw [min_eq_left (min_le_right j n)]
      exact (hm (min j n)).2.2.2.1.symm
  · filter_upwards [ae_restrict_of_ae hM] with h hm
    exact (hm n).2.2.2.2.1.symm

end IGBlueprint.Lib.N8_2Arc
