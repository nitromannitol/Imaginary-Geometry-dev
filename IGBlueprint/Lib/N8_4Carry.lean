import IGBlueprint.Lib.N8_4PassRefine
import IGBlueprint.Lib.N8_4SideWalk
import IGBlueprint.Lib.N8_1_AppendSync
import IGBlueprint.Lib.N8_1_FireLaw

/-! 8.4: what is carried through a coupled pass. The stage of a coarse word is read off the stage
of a finer listing of it, and the cut points of the remaining wall are carried with one extra
leading cut that shrinks to the origin. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_1StageAlign

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- The stage of the coarse word is a measurable function of the stage of the fine word, up to a
null set. -/
theorem aemeasurable_mergeStage {w'' w : Word} (repL : Fin w.left.length → Fin w''.left.length)
    (repR : Fin w.right.length → Fin w''.right.length) {μ : Measure Stage}
    (hμ : ∀ᵐ a ∂μ, Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) :
    AEMeasurable (mergeStage repL repR) μ := by
  let G : Set Stage := {a | decide (Continuous a.toDrive.W ∧ ∀ s i, Continuous (a.toDrive.V s i)) = true}
  have hobs : Measurable fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
    comap_measurable (m := inferInstance) _
  have hst : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) :=
    comap_measurable (m := inferInstance) _
  have hD : Measurable fun a : Stage =>
      (a.toDrive.W, a.toDrive.V, a.toDrive.life,
        decide (Continuous a.toDrive.W ∧ ∀ s i, Continuous (a.toDrive.V s i))) :=
    hobs.comp N2_3.measurable_toDrive
  have hW : Measurable fun a : Stage => a.toDrive.W := hD.fst
  have hV : Measurable fun a : Stage => a.toDrive.V := hD.snd.fst
  have hlife : Measurable fun a : Stage => a.toDrive.life := hD.snd.snd.fst
  have hG : MeasurableSet G := hD.snd.snd.snd (measurableSet_singleton true)
  have hmV : Measurable fun a : Stage =>
      mergeV w.left.length w.right.length (fun i => (repL i).val) (fun j => (repR j).val)
        a.toDrive.V := by
    refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => ?_
    cases s
    · by_cases h : i < w.left.length
      · simp only [mergeV, dif_pos h]
        exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hV)
      · simp only [mergeV, dif_neg h]
        exact measurable_const
    · by_cases h : i < w.right.length
      · simp only [mergeV, dif_pos h]
        exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hV)
      · simp only [mergeV, dif_neg h]
        exact measurable_const
  let g : Stage → Stage := fun a => if a ∈ G then mergeStage repL repR a else default
  have hg : Measurable g := by
    refine measurable_comap_iff.2 ?_
    have hdr : Measurable fun a => (g a).toDrive := by
      refine measurable_comap_iff.2 ?_
      have e : ((fun d : Drive =>
          (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) ∘
            fun a => (g a).toDrive) = fun a => if a ∈ G then
          (a.toDrive.W, mergeV w.left.length w.right.length (fun i => (repL i).val)
            (fun j => (repR j).val) a.toDrive.V, a.toDrive.life, true)
          else ((default : Stage).toDrive.W, (default : Stage).toDrive.V,
            (default : Stage).toDrive.life,
            decide (Continuous (default : Stage).toDrive.W ∧
              ∀ s i, Continuous ((default : Stage).toDrive.V s i))) := by
        funext a
        by_cases ha : a ∈ G
        · have hc : Continuous a.toDrive.W ∧ ∀ s i, Continuous (a.toDrive.V s i) := of_decide_eq_true ha
          have hc' : ∀ s i, Continuous (mergeV w.left.length w.right.length
              (fun i => (repL i).val) (fun j => (repR j).val) a.toDrive.V s i) := by
            intro s i
            cases s
            · simp only [mergeV]
              split_ifs
              exacts [hc.2 _ _, continuous_const]
            · simp only [mergeV]
              split_ifs
              exacts [hc.2 _ _, continuous_const]
          simp only [Function.comp_apply, g, if_pos ha]
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (decide_eq_true ⟨hc.1, hc'⟩)))
        · simp only [Function.comp_apply, g, if_neg ha]
      rw [e]
      exact Measurable.ite hG (hW.prodMk (hmV.prodMk (hlife.prodMk measurable_const)))
        measurable_const
    have hη : Measurable fun a => ((g a).η, decide (Continuous (g a).η)) := by
      have e : (fun a => ((g a).η, decide (Continuous (g a).η))) = fun a =>
          if a ∈ G then (a.η, decide (Continuous a.η))
          else ((default : Stage).η, decide (Continuous (default : Stage).η)) := by
        funext a
        by_cases ha : a ∈ G
        · simp only [g, if_pos ha]
          rfl
        · simp only [g, if_neg ha]
      rw [e]
      exact Measurable.ite hG hst.snd measurable_const
    exact hdr.prodMk hη
  refine hg.aemeasurable.congr (hμ.mono fun a ha => ?_)
  exact if_pos (show a ∈ G from decide_eq_true ha)

/-- The stage law of the coarse word is the image of the stage law of the fine word. -/
theorem stageLaw_mergeStage {k : ℝ} (hk : ordinary k) {s : Side} {w'' w : Word}
    (h : Merged w'' w) (hw : PassWordOK k s w'') (hr : w''.ready)
    (repL : Fin w.left.length → Fin w''.left.length)
    (repR : Fin w.right.length → Fin w''.right.length)
    (hxL : ∀ j, w''.xL (repL j) = w.xL j) (hxR : ∀ j, w''.xR (repR j) = w.xR j) :
    AEMeasurable (mergeStage repL repR) (stageLaw k w'') ∧
      stageLaw k w = (stageLaw k w'').map (mergeStage repL repR) := by
  have hm : AEMeasurable (mergeStage repL repR) (stageLaw k w'') :=
    aemeasurable_mergeStage repL repR ((FireLaw hk hw hr).2.mono fun a ha =>
      ⟨ha.2.1, ha.2.2.2.2.2.2.2.2.2.1⟩)
  obtain ⟨e, X, hXm, hlaw'', -, hlaw⟩ := merge_stageLaw hk.1 h repL repR hxL hxR
  refine ⟨hm, ?_⟩
  rw [hlaw, hlaw'', AEMeasurable.map_map_of_aemeasurable (hlaw'' ▸ hm) hXm.aemeasurable]
  rfl

theorem SideRefine.chart {s : Side} {a b : CodedCursor} (h : SideRefine s a b) : a.1 = b.1 := by
  have := congrArg Prod.fst h.2.2
  exact this

theorem SideRefine.rest {s : Side} {a b : CodedCursor} (h : SideRefine s a b) :
    a.2.2 = b.2.2 := by
  have := congrArg (fun c => c.2.2) h.2.2
  exact this

/-- The states after one fire of two listings of a word still differ only in the listing. -/
theorem refine_fire {k : ℝ} {s : Side} {p P : CodedCursor} (h : SideRefine s p P)
    (repL : Fin P.2.1.left.length → Fin p.2.1.left.length)
    (repR : Fin P.2.1.right.length → Fin p.2.1.right.length)
    (hxL : ∀ j, p.2.1.xL (repL j) = P.2.1.xL j) (hxR : ∀ j, p.2.1.xR (repR j) = P.2.1.xR j)
    (hL : s = Side.left → ∀ j, (repL j).val = j.val)
    (hR : s = Side.right → ∀ j, (repR j).val = j.val)
    {a : Stage} (ha : FireOK k s p.2.1 a) :
    SideRefine s (afterFire p a) (afterFire P (mergeStage repL repR a)) := by
  have h1 : p.1 = P.1 := h.chart
  have h3 : p.2.2.2 = P.2.2.2 := by rw [h.rest]
  obtain ⟨hm, hs, -⟩ := h
  by_cases hl : a.life = ⊤
  · have e1 : afterFire p a = (p.1, p.2.1, true,
        p.2.2.2.join (N42_1RecordOperations.mapCurve p.1
          (Curve.ofRaw (PathMeasurable.raw a)))) := if_pos hl
    have e2 : afterFire P (mergeStage repL repR a) = (P.1, P.2.1, true,
        P.2.2.2.join (N42_1RecordOperations.mapCurve P.1
          (Curve.ofRaw (PathMeasurable.raw a)))) := if_pos hl
    rw [e1, e2]
    refine ⟨hm, hs, ?_⟩
    change (p.1, P.2.1, true, _) = (P.1, P.2.1, true, _)
    rw [h1, h3]
  · set t := a.life.toNNReal with ht
    have htl : (t : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hl
    obtain ⟨-, -, -, -, -, -, hend, -, hfr⟩ := ha
    obtain ⟨hwf, -, -, hVL, hVR⟩ := hend t htl
    have hm' : Merged (a.reword p.2.1 t) ((mergeStage repL repR a).reword P.2.1 t) := by
      refine merged_reword hm repL repR hxL hxR a t (fun i j hij => ?_) (fun i j hij => ?_) hwf.1
      · rw [hVL i, hVL j, hij]
      · rw [hVR i, hVR j, hij]
    have e1 : afterFire p a = (N42_1RecordOperations.compCode
          (p.1, N42_1StageChartCode.chartCode a t), a.reword p.2.1 t, false,
        p.2.2.2.join (N42_1RecordOperations.mapCurve p.1
          (Curve.ofRaw (PathMeasurable.raw a)))) := by
      unfold afterFire
      rw [if_neg hl, N42_1WordReads.rewordC_eq hfr]
    have e2 : afterFire P (mergeStage repL repR a) =
        (N42_1RecordOperations.compCode (P.1, N42_1StageChartCode.chartCode a t),
          (mergeStage repL repR a).reword P.2.1 t, false,
        P.2.2.2.join (N42_1RecordOperations.mapCurve P.1
          (Curve.ofRaw (PathMeasurable.raw a)))) := by
      unfold afterFire
      rw [if_neg (show ¬(mergeStage repL repR a).life = ⊤ from hl),
        N42_1WordReads.rewordC_eq (merge_frozen hfr)]
      rfl
    rw [e1, e2]
    refine ⟨hm', reword_side hs repL repR hL hR a t, ?_⟩
    change (_, (mergeStage repL repR a).reword P.2.1 t, false, _) = (_, _, false, _)
    rw [h1, h3]

/-- Cut points of the walls followed: the arcs of the sequence carry one more leading cut, which
tends to the origin. -/
def SyncPre (s : Side) (u : Wall) (v : ℕ → Wall) (A : Curve) (D : ℕ → Curve) : Prop :=
  ∃ (m : ℕ) (L : Fin (m+1) → ℝ) (Z : Fin m → Sph) (Z0 : ℕ → Sph) (W : ℕ → Fin m → Sph),
    Cuts8 s u A L Z ∧ (∀ n, Cuts8 s (v n) (D n) (Fin.cons 0 L) (Fin.cons (Z0 n) (W n))) ∧
    L 0 = u.bottom ∧
    Tendsto Z0 atTop (𝓝 (pt 0)) ∧ ∀ j, Tendsto (fun n => W n j) atTop (𝓝 (Z j))

theorem syncPre_sub {s : Side} {u : Wall} {v : ℕ → Wall} {A : Curve} {D : ℕ → Curve}
    (h : SyncPre s u v A D) {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    SyncPre s u (fun n => v (f n)) A (fun n => D (f n)) := by
  obtain ⟨m, L, Z, Z0, W, hZ, hW, hL, h0, hlim⟩ := h
  exact ⟨m, L, Z, fun n => Z0 (f n), fun n => W (f n), hZ, fun n => hW _, hL, h0.comp hf,
    fun j => (hlim j).comp hf⟩

theorem syncPre_append {s : Side} {u : Wall} {v : ℕ → Wall} {A B : Curve} {C D : ℕ → Curve}
    {x : ℝ} (hs : SyncPre s u v A C) (ht : Tendsto C atTop (𝓝 A))
    (hb : Piece8 s u A B x) (hd : ∀ n, Piece8 s (v n) (C n) (D n) x) :
    SyncPre s u v (A.join B) (fun n => (C n).join (D n)) := by
  obtain ⟨m, L, Z, Z0, W, hZ, hW, hL, h0, hlim⟩ := hs
  refine ⟨m+1, Fin.snoc L x, Fin.snoc Z A.finish, Z0, fun n => Fin.snoc (W n) (C n).finish,
    AppendCuts hZ hb, fun n => ?_, ?_, h0, fun j => ?_⟩
  · rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_snoc_eq_snoc_cons]
    exact AppendCuts (hW n) (hd n)
  · exact (Fin.snoc_castSucc (α := fun _ => ℝ) x L 0).trans hL
  · induction j using Fin.lastCases with
    | last =>
        simp only [Fin.snoc_last]
        exact (N17_2Ends.continuous_finish.tendsto A).comp ht
    | cast j =>
        simp only [Fin.snoc_castSucc]
        exact hlim j

end IGBlueprint.Lib.N8_4
