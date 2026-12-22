import IGBlueprint.Lib.N8_1FinGiv
import IGBlueprint.Lib.N8_1FinCv

/-!
# Node 8.1: a pass with fresh fields is a chain

`chain_of_fresh`: the cursors of a family of passes with fresh fields form a `Chain` whose state is the
arc, the word and the chart on the closed half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint
open IGBlueprint.Lib.N3_2 (fillChart)
open IGBlueprint.Lib.N7_3Fin (exists_kernel_of_given Emb translate_eq sign_sq realPt_mem)

/-- `ae_of_given` on an arbitrary set of observations. -/
theorem ae_of_given_on {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (h : Given P F G K) {R : Set X} {E : Set (X × Y)} (hE : MeasurableSet E)
    (he : ∀ x ∈ R, ∀ᵐ y ∂K x, (x, y) ∈ E) : ∀ᵐ ω ∂P, F ω ∈ R → (F ω, G ω) ∈ E := by
  obtain ⟨L, hL, hKL⟩ := exists_kernel_of_given h
  have hKL' := ae_of_ae_map h.1 hKL
  let N : Set X := {x | L x (Prod.mk x ⁻¹' Eᶜ) = 0}
  have hN : MeasurableSet N :=
    Kernel.measurable_kernel_prodMk_left hE.compl (measurableSet_singleton 0)
  have h1 := ae_of_given h (E := {z | z.1 ∈ N → z ∈ E}) ?_ ?_
  · filter_upwards [h1, hKL'] with ω h2 h3 h4
    refine h2 ?_
    show L (F ω) (Prod.mk (F ω) ⁻¹' Eᶜ) = 0
    rw [← h3]
    exact ae_iff.1 (he _ h4)
  · exact measurableSet_setOfPred.2 (Measurable.imp
      (measurableSet_setOfPred.1 (measurable_fst hN)) (measurableSet_setOfPred.1 hE))
  · filter_upwards [hKL'] with ω h3
    by_cases h4 : F ω ∈ N
    · have h5 : L (F ω) (Prod.mk (F ω) ⁻¹' Eᶜ) = 0 := h4
      rw [← h3] at h5
      have h6 : ∀ᵐ y ∂K (F ω), (F ω, y) ∈ E := ae_iff.2 h5
      exact h6.mono fun y hy _ => hy
    · exact Eventually.of_forall fun y hy => absurd hy h4

variable {k : ℝ} {s : Side}

theorem ae_field_reg {S : ℝ × Word × HField → Stage} (hS : Sampler S) (hk : ordinary k) {w : Word}
    (hw : w.ready) : ∀ᵐ y ∂w.field k, S (k, w, y) ∈ Reg := by
  have h1 : (coupled k w).map Prod.fst = stageLaw k w := N15_6.coupled_fst hk.1 hw.1
  have h2 : (coupled k w).map Prod.snd = w.field k := N37_3.coupled_snd hk.1 hw.1
  have h3 := ae_reg hk hw
  rw [← h1] at h3
  have h4 := ae_of_ae_map measurable_fst.aemeasurable h3
  have hm : MeasurableSet {y : HField | S (k, w, y) ∈ Reg} :=
    (hS.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) measurableSet_reg
  rw [← h2, ae_map_iff measurable_snd.aemeasurable hm]
  filter_upwards [h4, hS.2 k hk w hw] with p h5 h6
  show S (k, w, p.2) ∈ Reg
  rw [h6]
  exact h5

/-- The state of a cursor. -/
def st (c : Cursor) : St := (c.past, c.w, bk c.chart)

theorem emb_translate (x : ℝ) : Emb (translate (x : ℂ)) := by
  rw [translate_eq]
  exact Emb.aff one_pos x

theorem line_sub (s : Side) (w : Word) : (linePiece 0 (nxt s w)).trace ⊆ closure half := by
  rw [N7_3Fin.linePiece_eq, N19_2.trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  exact realPt_mem _

theorem along_sub (s : Side) : (alongRay s).trace ⊆ closure half := by
  rw [N7_3Fin.alongRay_trace]
  rintro _ (rfl | ⟨y, -, rfl⟩)
  · exact N17_2Chart.pole_mem
  · exact realPt_mem y

theorem arcOf_st {c : Cursor} (hc : ContinuousOn c.chart (closure half)) {d : Curve}
    (hd : d.trace ⊆ closure half) : arcOf (st c) d = c.past.join (d.map c.chart) := by
  show c.past.join (d.map (fillChart (bk c.chart))) = _
  rw [N17_2Chart.map_congr hd (fill_bk hc)]

theorem st_comp {c : Cursor} (hc : ContinuousOn c.chart (closure half)) {ζ : SphereMap}
    (hζ : MapsTo ζ (closure half) (closure half)) :
    bk (fillChart (st c).2.2 ∘ ζ) = bk (c.chart ∘ ζ) :=
  bk_congr fun _ hz => fill_bk hc (hζ hz)

/-- One step of the cursor, read on the states. -/
theorem step_st {c : Cursor} (hc : ContinuousOn c.chart (closure half)) (hd : ¬ c.done = true) :
    (c.w.ready → sampleStage (k, c.w, c.h) ∈ Reg →
      ((sampleStage (k, c.w, c.h)).life = ⊤ → (c.step k s).done = true ∧
        (c.step k s).past = arcOf (st c) (sampleStage (k, c.w, c.h)).path ∧
        (c.step k s).chart = c.chart) ∧
      ((sampleStage (k, c.w, c.h)).life ≠ ⊤ → ¬ (c.step k s).done = true ∧
        st (c.step k s) = actS (st c) (sampleStage (k, c.w, c.h)) ∧
        ContinuousOn (c.step k s).chart (closure half))) ∧
    (¬ c.w.ready →
      (sit s c.w = ∅ → (c.step k s).done = true ∧
        (c.step k s).past = arcOf (st c) (alongRay s) ∧ (c.step k s).chart = c.chart) ∧
      (sit s c.w ≠ ∅ → ¬ (c.step k s).done = true ∧ st (c.step k s) = conS k s (st c) ∧
        ContinuousOn (c.step k s).chart (closure half))) := by
  refine ⟨fun hr hR => ?_, fun hr => ?_⟩
  · obtain ⟨h1, h2⟩ := reg_facts hR
    have e : c.step k s = c.activeStep k := by
      unfold Cursor.step
      rw [ite_eq_right hd, ite_eq_left hr]
    rw [e]
    refine ⟨fun hl => ?_, fun hl => ?_⟩
    · have e1 : c.activeStep k = c.complete (sampleStage (k, c.w, c.h)).path := by
        unfold Cursor.activeStep
        simp only [hl, ite_true]
      rw [e1, arcOf_st hc h1]
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨h3, h4⟩ := h2 hl
      have e1 : c.activeStep k = ⟨c.chart ∘ (sampleStage (k, c.w, c.h)).zipChart
          (sampleStage (k, c.w, c.h)).life.toNNReal, (sampleStage (k, c.w, c.h)).reword c.w
          (sampleStage (k, c.w, c.h)).life.toNNReal, (sampleStage (k, c.w, c.h)).active k c.h
          (sampleStage (k, c.w, c.h)).life.toNNReal,
          c.past.join ((sampleStage (k, c.w, c.h)).path.map c.chart), false⟩ := by
        unfold Cursor.activeStep
        simp only [hl, ite_false]
      rw [e1]
      refine ⟨Bool.false_ne_true, ?_, hc.comp h3 h4⟩
      unfold actS
      rw [arcOf_st hc h1, st_comp hc h4]
      rfl
  · have e : c.step k s = c.connect k s := by
      unfold Cursor.step
      rw [ite_eq_right hd, ite_eq_right hr]
    rw [e]
    refine ⟨fun hl => ?_, fun hl => ?_⟩
    · have e1 : c.connect k s = c.complete (alongRay s) := by
        have hl' : c.w.sites s ∩ s.ray = ∅ := hl
        unfold Cursor.connect
        simp only [hl', ite_true]
      rw [e1, arcOf_st hc (along_sub s)]
      exact ⟨rfl, rfl, rfl⟩
    · have e1 : c.connect k s = ⟨c.chart ∘ translate ((nxt s c.w : ℝ) : ℂ), c.w.atNewRoot k (nxt s c.w),
          pullAdd hWin (fun z => z + ((nxt s c.w : ℝ) : ℂ)) (fun _ => 0) c.h,
          c.past.join ((linePiece 0 (nxt s c.w)).map c.chart), false⟩ := by
        have hl' : ¬ c.w.sites s ∩ s.ray = ∅ := hl
        unfold Cursor.connect
        simp only [hl', ite_false]
        rfl
      rw [e1]
      refine ⟨Bool.false_ne_true, ?_, hc.comp (emb_translate _).cont (emb_translate _).maps⟩
      unfold conS
      rw [show (st c).2.1 = c.w from rfl, arcOf_st hc (line_sub s c.w), st_comp hc (emb_translate _).maps]
      rfl

theorem cursor_succ (p : Pass) (n : ℕ) : p.cursor (n + 1) = (p.cursor n).step p.k p.side :=
  Function.iterate_succ_apply' _ _ _

theorem step_done {c : Cursor} (h : c.done = true) : c.step k s = c := ite_eq_left h

/-- The data of a record. -/
def rd (r : Curve × Word × Bool × (Sph → Sph)) : St := (r.1, r.2.1, bk r.2.2.2)

theorem rd_record (c : Cursor) : rd c.record = st c := by
  show (c.past, c.w, bk fun z => if z ∈ closure half then c.chart z else pole) = (c.past, c.w, bk c.chart)
  rw [bk_congr (g' := c.chart) fun z hz => ite_eq_left hz]

/-- **Fresh passes are chains.** -/
theorem chain_of_fresh {Ω X₀ Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀]
    [MeasurableSpace Z] [StandardBorelSpace Z] {P : Measure Ω} [IsFiniteMeasure P] (hk : ordinary k)
    (hS : Sampler sampleStage) {prior : Ω → X₀} {F : Ω → Pass} (hF : Pass.fresh P k prior F)
    (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s) {e : X₀ → Z} (he : Measurable e) :
    Chain sampleStage k s P (fun ω => e (prior ω)) (fun n ω => st ((F ω).cursor n))
      (fun n ω => ((F ω).cursor n).done = true) (fun n ω => ((F ω).cursor n).h)
      (fun n ω => ((F ω).cursor n).past) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  have hsucc : ∀ ω n, (F ω).cursor (n + 1) = ((F ω).cursor n).step k s := fun ω n => by
    rw [cursor_succ, hFk, hFs]
  have hset : ∀ n, {ω | ((F ω).cursor n).done = false} = {ω | ¬ ((F ω).cursor n).done = true} :=
    fun n => by ext ω; simp
  have gv : ∀ n, Given (P.restrict {ω | ¬ ((F ω).cursor n).done = true})
      (fun ω => (e (prior ω), st ((F ω).cursor n))) (fun ω => ((F ω).cursor n).h)
      (fun z => z.2.2.1.field k) := by
    intro n
    have h1 := hF.1 n
    rw [hset n] at h1
    have hg : Measurable fun x : X₀ × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word =>
        (e x.1, (((x.2.1 n).1, x.2.2, bk (x.2.1 n).2.2.2) : St)) := by
      have h2 : Measurable fun x : X₀ × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word => x.2.1 n :=
        (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)
      exact (he.comp measurable_fst).prodMk ((measurable_fst.comp h2).prodMk
        ((measurable_snd.comp measurable_snd).prodMk (measurable_bk.comp
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp h2))))))
    have h3 := given_coarsen h1 hg (K' := fun z => z.2.2.1.field k) fun x => rfl
    refine cast ?_ h3
    congr 1
    funext ω
    have h4 := rd_record ((F ω).cursor n)
    have h5 : (F ω).history n n = ((F ω).cursor n).record := by
      show ((F ω).cursor (min n n)).record = _
      rw [min_self]
    refine congrArg (Prod.mk _) ?_
    rw [← h4]
    show (((F ω).history n n).1, _, bk ((F ω).history n n).2.2.2) = _
    rw [h5]
    rfl
  -- almost surely all samples are regular
  have hreg : ∀ᵐ ω ∂P, ∀ n, ¬ ((F ω).cursor n).done = true → ((F ω).cursor n).w.ready →
      sampleStage (k, ((F ω).cursor n).w, ((F ω).cursor n).h) ∈ Reg := by
    refine ae_all_iff.2 fun n => ?_
    have hm : Measurable fun z : (Z × St) × HField => sampleStage (k, z.1.2.2.1, z.2) :=
      hS.1.comp (measurable_const.prodMk ((measurable_fst.comp (measurable_snd.comp
        (measurable_snd.comp measurable_fst))).prodMk measurable_snd))
    have h1 := ae_of_given_on (gv n) (R := {x | x.2.2.1.ready}) (hm measurableSet_reg)
      fun x hx => ae_field_reg hS hk hx
    have h2 : NullMeasurableSet {ω | ¬ ((F ω).cursor n).done = true} P := ?_
    · exact (ae_restrict_iff'₀ h2).1 h1
    rw [← hset n]
    have h2 := (measurable_pi_apply n).comp_aemeasurable (measurable_fst.comp_aemeasurable
      (measurable_snd.comp_aemeasurable hF.2.1))
    exact (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp_aemeasurable h2 |>.nullMeasurable
      (measurableSet_singleton false)
  have hcont : ∀ᵐ ω ∂P, ∀ n, ContinuousOn ((F ω).cursor n).chart (closure half) := by
    filter_upwards [hreg] with ω h n
    induction n with
    | zero => exact continuousOn_id
    | succ n ih =>
      rw [hsucc]
      by_cases hd : ((F ω).cursor n).done = true
      · rwa [step_done hd]
      · obtain ⟨h1, h2⟩ := step_st (k := k) (s := s) ih hd
        by_cases hr : ((F ω).cursor n).w.ready
        · obtain ⟨h3, h4⟩ := h1 hr (h n hd hr)
          by_cases hl : (sampleStage (k, ((F ω).cursor n).w, ((F ω).cursor n).h)).life = ⊤
          · rwa [(h3 hl).2.2]
          · exact (h4 hl).2.2
        · obtain ⟨h3, h4⟩ := h2 hr
          by_cases hl : sit s ((F ω).cursor n).w = ∅
          · rwa [(h3 hl).2.2]
          · exact (h4 hl).2.2
  refine ⟨fun n => ?_, gv, fun n => .of_forall fun ω hd => ?_, fun n => ?_, fun n => ?_⟩
  · have h2 := (measurable_pi_apply n).comp_aemeasurable (measurable_fst.comp_aemeasurable
      (measurable_snd.comp_aemeasurable hF.2.1))
    exact (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp_aemeasurable h2 |>.nullMeasurable
      (measurableSet_singleton true)
  · rw [hsucc, step_done hd]
    exact ⟨hd, rfl⟩
  · filter_upwards [hreg, hcont] with ω h1 h2 hd hr
    rw [hsucc]
    obtain ⟨h3, h4⟩ := (step_st (k := k) (s := s) (h2 n) hd).1 hr (h1 n hd hr)
    exact ⟨fun hl => ⟨(h3 hl).1, (h3 hl).2.1⟩, fun hl => ⟨(h4 hl).1, (h4 hl).2.1⟩⟩
  · filter_upwards [hreg, hcont] with ω h1 h2 hd hr
    rw [hsucc]
    obtain ⟨h3, h4⟩ := (step_st (k := k) (s := s) (h2 n) hd).2 hr
    exact ⟨fun hl => ⟨(h3 hl).1, (h3 hl).2.1⟩, fun hl => ⟨(h4 hl).1, (h4 hl).2.1⟩⟩

end IGBlueprint.Lib.N8_1Fin
