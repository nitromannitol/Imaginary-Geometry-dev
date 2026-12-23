import IGBlueprint.Lib.N42_1FinWorks
import IGBlueprint.Lib.N42_1FinFib
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6Unzip

/-!
# Node 42.1: the state without its field

`Skel`: the state of the walk without the field, which is the transport of the first field through the
chart with the additive term `m` (`Skel.fld`). `skStep k u S r`: the next state read from the present one
and the record `r` of the strand. `same_step`: along good strands this is the step of the walk.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

structure Skel where
  f : SphereMap
  w : Word
  q : Curve
  done : Bool
  l : ℝ
  m : ℂ → ℝ
  log : WordLog
  idx : ℕ

/-- The current field. -/
def Skel.fld (S : Skel) (h : HField) : HField := pullAdd hWin (localCoord S.f) S.m h

def Skel.out (S : Skel) (h : HField) : Outward := ⟨⟨⟨S.f, S.w, S.fld h, S.q, S.done⟩, S.l, []⟩, S.log, S.idx⟩

/-- The outgoing word and the strand of a turn. -/
def Skel.turn (S : Skel) (k : ℝ) (i : BoundaryTurn) : Word := turnW k S.w (i.θ - S.l)

def Skel.strand (S : Skel) (k : ℝ) (i : BoundaryTurn) (h : HField) : Stage :=
  sampleStage (k, S.turn k i, shift (S.fld h) (i.θ * chi k))

/-- The data moved by an active piece with the record `r`. -/
def flowM (k : ℝ) (S : Skel) (a : Stage) (z : ℂ) : ℝ :=
  S.m (a.unzip a.life.toNNReal z) +
    chi k * N37_3.logTerm a.toDrive.realDriver a.life.toNNReal z

def usedB (i : BoundaryTurn) (S : Skel) (r : Stage × Bool) : Bool :=
  decide (i.test S.log (unread r) ≤ r.1.life)

def skFlow (k : ℝ) (S : Skel) (i : BoundaryTurn) (r : Stage × Bool) : Skel :=
  let a := r.1
  let log := S.log ++ [⟨i.θ, some a, none, a.life, r.2, a.life = ⊤ ∨ usedB i S r = true⟩]
  let idx := if a.life = ⊤ ∨ usedB i S r = true then S.idx + 1 else S.idx
  if a.life = ⊤ then ⟨S.f, S.w, S.q.join (a.path.map S.f), true, i.θ, S.m, log, idx⟩
  else ⟨S.f ∘ a.zipChart a.life.toNNReal, a.reword (S.turn k i) a.life.toNNReal,
    S.q.join ((a.segment a.life.toNNReal).map S.f), false, i.θ, flowM k S a, log, idx⟩

def skWalk (k : ℝ) (S : Skel) (i : BoundaryTurn) : Skel :=
  let c := (S.out 0).goAlong k i
  ⟨c.state.chart, c.state.w, c.state.past, c.state.done, c.state.last,
    if wtime (S.out 0) k i = ⊤ then S.m else fun z => S.m (z + (wend (S.out 0) k i : ℂ)), c.log, c.index⟩

def skStep (k : ℝ) (u : BoundaryPlan) (S : Skel) (r : Stage × Bool) : Skel :=
  if S.done = true ∨ u.length ≤ S.idx then S else
    match u[S.idx]? with
    | none => S
    | some i => if (S.turn k i).ready then skFlow k S i r else skWalk k S i

/-- The record of the strand of the current step. -/
def record (k : ℝ) (u : BoundaryPlan) (S : Skel) (h : HField) : Stage × Bool :=
  if S.done = true ∨ u.length ≤ S.idx then (zeroStage, false) else
    match u[S.idx]? with
    | none => (zeroStage, false)
    | some i => if (S.turn k i).ready then recT (i.test S.log) (S.strand k i h) else (zeroStage, false)

/-! ### Transport of fields -/

theorem pullAdd_congr {f g : ℂ → ℂ} {a b : ℂ → ℝ} (h1 : EqOn f g IGBlueprint.H) (h2 : EqOn a b IGBlueprint.H)
    (h : HField) : pullAdd hWin f a h = pullAdd hWin g b h := by
  have key : (PullAdd f a h : HField → Prop) = PullAdd g b h := by
    funext h'
    refine propext (forall_congr' fun φ => exists_congr fun ψ => ?_)
    have e1 : f '' points hWin = g '' points hWin := image_congr h1
    have e2 : ∀ z ∈ points hWin, deriv f z = deriv g z := fun z hz =>
      Filter.EventuallyEq.deriv_eq (h1.eventuallyEq_of_mem (hWin.isOpen.mem_nhds hz))
    have e3 : ∫ z, a z * φ z = ∫ z, b z * φ z := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ IGBlueprint.H
      · simp only [h2 hz]
      · have h0 : φ z = 0 := φ.zero_on_compl hz
        simp only [h0, mul_zero]
    rw [e1, e3]
    refine and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun z hz => ?_
    rw [e2 z hz, h1 hz]
  unfold pullAdd
  rw [key]

structure Conf (f : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ f IGBlueprint.H
  inj : InjOn f IGBlueprint.H
  maps : MapsTo f IGBlueprint.H IGBlueprint.H

theorem Conf.pullAdd_comp {f g : ℂ → ℂ} {a b : ℂ → ℝ} (hf : Conf f) (hg : Conf g)
    (ha : ContinuousOn a IGBlueprint.H) (hb : ContinuousOn b IGBlueprint.H) (h : HField) :
    pullAdd hWin g b (pullAdd hWin f a h) = pullAdd hWin (f ∘ g) (fun z => a (g z) + b z) h :=
  N4_6FieldCompose.pullAdd_comp hf.hol hf.inj hf.maps ha hg.hol hg.inj hg.maps hb h

theorem Geo.pt_coord {f : SphereMap} {q : Curve} (h : Geo f q) {z : ℂ} (hz : z ∈ IGBlueprint.H) :
    localCoord f z ∈ IGBlueprint.H ∧ f (pt z) = pt (localCoord f z) := by
  obtain ⟨⟨y, hy, hy'⟩, -⟩ := h.up ⟨z, hz, rfl⟩
  have h1 : localCoord f z = y := by
    show value (f (pt z)) = y
    rw [← hy']
    rfl
  rw [h1]
  exact ⟨hy, hy'.symm⟩

theorem Geo.conf {f : SphereMap} {q : Curve} (h : Geo f q) (hf : Hol f) : Conf (localCoord f) := by
  refine ⟨hf, fun z hz z' hz' he => ?_, fun z hz => (h.pt_coord hz).1⟩
  have h1 : f (pt z) = f (pt z') := by rw [(h.pt_coord hz).2, (h.pt_coord hz').2, he]
  exact OnePoint.coe_injective (h.inj ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩ h1)

theorem conf_shift (y : ℝ) : Conf fun z => z + (y : ℂ) := by
  refine ⟨differentiableOn_id.add_const _, fun z _ z' _ he => add_right_cancel he, fun z hz => ?_⟩
  show 0 < (z + (y : ℂ)).im
  rw [Complex.add_im, Complex.ofReal_im, add_zero]
  exact hz

/-! ### Good states -/

structure SSt (k : ℝ) (b : Steps) (u : BoundaryPlan) (S : Skel) : Prop where
  st : St k b u (S.out 0)
  cont : ContinuousOn S.m IGBlueprint.H

/-- The data carried by two states with the same current field. -/
structure Same (c c' : Outward) : Prop where
  f : c.state.chart = c'.state.chart
  w : c.state.w = c'.state.w
  q : c.state.past = c'.state.past
  done : c.state.done = c'.state.done
  l : c.state.last = c'.state.last
  log : c.log = c'.log
  idx : c.index = c'.index
  h : c.state.done = false → c.state.h = c'.state.h

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {S : Skel} {c c' : Outward} {i : BoundaryTurn} {h : HField}

theorem Same.st (e : Same c c') (h : St k b u c) : St k b u c' := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [e.q] at h1 h3
  rw [e.done] at h3
  rw [e.f, e.q, e.w, e.l, e.done] at h2
  exact ⟨h1, h2, h3⟩

theorem Same.info (e : Same c c') : c.info = c'.info := by
  unfold Outward.info Cursor.record
  rw [e.f, e.w, e.q, e.done, e.l, e.log, e.idx]

theorem Same.turn (e : Same c c') (θ : ℝ) : c.state.turn k θ = c'.state.turn k θ := by
  rw [turn_eq, turn_eq, e.w, e.l]

theorem Same.strand (e : Same c c') (hd : c.state.done = false) (θ : ℝ) :
    c.state.strand k θ = c'.state.strand k θ := by
  unfold SwitchState.strand
  rw [e.turn, e.h hd]

/-! ### The record of a good strand -/

theorem recT_good {v : Word} {a : Stage} (hg : StrandOK k v a) (T : Stage → ℝ≥0∞) :
    recT T a = (cutStage a (min (T a) a.life), decide (a.life ≤ T a)) := by
  rw [recT_eq T (regular_of hg.reg hg.pos)]
  unfold core
  refine Prod.ext rfl ?_
  exact decide_eq_decide.2 ⟨fun h => h.trans (min_le_left _ _), fun h => le_min h le_rfl⟩

theorem used_iff {v : Word} {a : Stage} (hg : StrandOK k v a) {T : Stage → ℝ≥0∞} (hT : OwnT T) :
    (cutStage a (min (T a) a.life)).life = ⊤ ∨ T (unread (recT T a)) ≤ (cutStage a (min (T a) a.life)).life ↔
      T a ≤ a.life := by
  rw [cutStage_life (min_le_right _ _)]
  rcases eq_or_ne (min (T a) a.life) ⊤ with h | h
  · have h1 : T a = ⊤ := top_le_iff.1 (h ▸ min_le_left _ _)
    have h2 : a.life = ⊤ := top_le_iff.1 (h ▸ min_le_right _ _)
    simp [h1, h2]
  · obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ≥0∞) = min (T a) a.life := ⟨_, ENNReal.coe_toNNReal h⟩
    have h1 := hT.read _ _ t (readAt_unread hg.reg.fr hg.reg.gen t)
    have h2 : min (t : ℝ≥0∞) a.life = min (T a) a.life := by rw [ht, min_assoc, min_self]
    rw [h2, ← recT_eq T (regular_of hg.reg hg.pos), ht] at h1
    simp only [h, false_or]
    rw [← h1]
    exact ⟨fun h' => h'.trans (min_le_right _ _), fun h' => le_min le_rfl h'⟩

theorem unzip_stopped {v : Word} {a : Stage} (hr : Reg v a) (t : ℝ≥0) :
    EqOn ((RootData.stopped a t).unzip t) (a.unzip t) IGBlueprint.H := by
  have hW : Continuous a.toDrive.realDriver := hr.fr.1.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by
    unfold Drive.realDriver
    rw [Real.toNNReal_zero]
    exact hr.zero
  have hW' : Continuous (RootData.stopped a t).toDrive.realDriver :=
    hr.fr.1.comp (continuous_const.min continuous_real_toNNReal)
  have hW0' : (RootData.stopped a t).toDrive.realDriver 0 = 0 := by
    show a.W (min t (Real.toNNReal 0)) = 0
    rw [Real.toNNReal_zero]
    exact (congrArg a.W (min_eq_right (bot_le : (0 : ℝ≥0) ≤ t))).trans hr.zero
  refine QuantumZipper.RegCont.fwdMapInv_congr hW' hW0' hW hW0 (T := t) (fun s hs => ?_)
    ⟨t.coe_nonneg, le_rfl⟩
  show a.W (min t s.toNNReal) = a.W s.toNNReal
  rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hs.2)]

theorem zipChart_stopped {v : Word} {a : Stage} (hr : Reg v a) (t : ℝ≥0) :
    (RootData.stopped a t).zipChart t = a.zipChart t := by
  have key : (fun f : SphereMap => ContinuousOn f (closure half) ∧
      ∀ z ∈ IGBlueprint.H, f (pt z) = pt ((RootData.stopped a t).unzip t z)) = fun f : SphereMap =>
      ContinuousOn f (closure half) ∧ ∀ z ∈ IGBlueprint.H, f (pt z) = pt (a.unzip t z) := by
    funext f
    refine propext (and_congr_right fun _ => forall₂_congr fun z hz => ?_)
    rw [unzip_stopped hr t hz]
  unfold Stage.zipChart
  rw [key]

theorem segment_stopped (a : Stage) (t : ℝ≥0) : (RootData.stopped a t).segment t = a.segment t := by
  unfold Stage.segment
  refine N17_2Chart.ofFun_congr fun u => ?_
  show pt (a.η (min t _)) = pt (a.η _)
  rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg u.2.2))]

theorem reword_stopped (a : Stage) (v : Word) (t : ℝ≥0) :
    (RootData.stopped a t).reword v t = a.reword v t := by
  unfold Stage.reword Drive.left Drive.right RootData.stopped Drive.stopW
  simp only [Function.comp_apply, min_self]

end IGBlueprint.Lib.N42_1Fin
