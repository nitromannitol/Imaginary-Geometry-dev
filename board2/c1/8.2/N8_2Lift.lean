import IGBlueprint.Lib.N8_2NewRoot

/-!
# Node 8.2, C1: the far lift commutes with the walk (C1 board draft, not compiled)

IG.tex 3263-3271 ("Couple through the start of that last connector ... finite iteration therefore
match the records"). The changed upward pass starts from the original word with one far left mark
(`N8_2Up.passWord_changeTop`). Records `(past, word, done, chart)` depend on the field only through
the sampled stages, so it suffices to follow one step at a time.

* `liftCursor C xf c`, `liftRec r xf c`: one more left mark `(xf, c)`; `record_lift` (definitional).
* `stepWith C k a`: the active step with a given stage; `activeStep_eq` (definitional).
* `CommonStage n a b`: same life, trace, driver, right forces and first `n` left forces.
  `zipChart_eq`, `path_eq`, `reword_eq` read these off.
* `record_stepWith_lift`: **an active step with common stages keeps the lift**, with the far mark
  moved to its force position relative to the driver (`N8_2Up.reword_farLeft`).
* `ready_farLeft_iff`: the lift is ready exactly when the original is.
* `connect_lift`: **a connector to an original site keeps the lift**: the far site does not move the
  nearest site (`sInf_abs_insert`, `abs_le_of_far`), and re-rooting keeps the far mark
  (`N8_2NewRoot.newRootFar`).
* `connect_lift_last`: at the last connector the original completes along the ray, while the lift
  crosses to the far mark and re-roots there (the extra arc, C2: `N8_2FarCum`, `N8_2Cap`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Lift

open IGBlueprint IGBlueprint.Lib N8_2Up

/-- The far lift of a cursor: one more left mark `(xf, c)`. -/
def liftCursor (C : Cursor) (xf c : ℝ) : Cursor := ⟨C.chart, farLeft C.w xf c, C.h, C.past, C.done⟩

/-- The far lift of a record. -/
def liftRec (r : Curve × Word × Bool × (Sph → Sph)) (xf c : ℝ) :
    Curve × Word × Bool × (Sph → Sph) :=
  (r.1, farLeft r.2.1 xf c, r.2.2.1, r.2.2.2)

theorem record_lift (C : Cursor) (xf c : ℝ) :
    (liftCursor C xf c).record = liftRec C.record xf c := rfl

/-- The active step with a given stage. -/
def stepWith (C : Cursor) (k : ℝ) (a : Stage) : Cursor :=
  if a.life = ⊤ then C.complete a.path
  else ⟨C.chart ∘ a.zipChart a.life.toNNReal, a.reword C.w a.life.toNNReal,
    a.active k C.h a.life.toNNReal, C.past.join (a.path.map C.chart), false⟩

theorem activeStep_eq (C : Cursor) (k : ℝ) :
    C.activeStep k = stepWith C k (sampleStage (k, C.w, C.h)) := rfl

/-- Two stages with the same life, trace, driver, right forces and first `n` left forces. -/
def CommonStage (n : ℕ) (a b : Stage) : Prop :=
  b.life = a.life ∧ b.η = a.η ∧ b.W = a.W ∧ b.V .right = a.V .right ∧
    ∀ i < n, b.V .left i = a.V .left i

theorem unzip_eq {a b : Stage} (hW : b.W = a.W) (t : ℝ≥0) : b.unzip t = a.unzip t := by
  unfold Stage.unzip Drive.realDriver
  rw [hW]

theorem zipChart_eq {a b : Stage} (hW : b.W = a.W) (t : ℝ≥0) : b.zipChart t = a.zipChart t := by
  unfold Stage.zipChart
  rw [unzip_eq hW t]

theorem path_eq {a b : Stage} (hl : b.life = a.life) (hη : b.η = a.η) : b.path = a.path := by
  have h1 : b.fromTime = a.fromTime := by
    funext u
    simp only [Stage.fromTime, Stage.endPoint, hl, hη]
  unfold Stage.path
  rw [h1]

/-- Common stages restart the original word in the same way. -/
theorem reword_eq {w : Word} {a b : Stage} (h : CommonStage w.left.length a b) (t : ℝ≥0) :
    b.reword w t = a.reword w t := by
  obtain ⟨-, -, hW, hR, hL⟩ := h
  have e : ∀ {L₁ L₂ R₁ R₂ : Marks}, L₁ = L₂ → R₁ = R₂ → Word.mk L₁ R₁ = Word.mk L₂ R₂ := by
    rintro _ _ _ _ rfl rfl
    rfl
  unfold Stage.reword
  refine e ?_ ?_
  · refine List.ofFn_inj.2 (funext fun i => ?_)
    simp only [Drive.left]
    rw [hL i.val i.isLt, hW]
  · refine List.ofFn_inj.2 (funext fun i => ?_)
    simp only [Drive.right]
    rw [hR, hW]

/-- **An active step with common stages keeps the lift.** -/
theorem record_stepWith_lift (C : Cursor) (k xf c : ℝ) {a b : Stage}
    (h : CommonStage C.w.left.length a b) :
    (stepWith (liftCursor C xf c) k b).record =
      liftRec (stepWith C k a).record
        (if a.life = ⊤ then xf else b.V .left C.w.left.length a.life.toNNReal - b.W a.life.toNNReal)
        c := by
  have hl := h.1
  have hp : b.path = a.path := path_eq h.1 h.2.1
  by_cases ht : a.life = ⊤
  · have ht' : b.life = ⊤ := hl.trans ht
    simp only [stepWith, if_pos ht, if_pos ht', hp]
    rfl
  · have ht' : ¬ b.life = ⊤ := fun h' => ht (hl.symm.trans h')
    simp only [stepWith, if_neg ht, if_neg ht', hp, hl]
    show (C.past.join (a.path.map C.chart), b.reword (farLeft C.w xf c) a.life.toNNReal, false,
        fun z => if z ∈ closure half then (C.chart ∘ b.zipChart a.life.toNNReal) z else pole) =
      (C.past.join (a.path.map C.chart),
        farLeft (a.reword C.w a.life.toNNReal)
          (b.V .left C.w.left.length a.life.toNNReal - b.W a.life.toNNReal) c, false,
        fun z => if z ∈ closure half then (C.chart ∘ a.zipChart a.life.toNNReal) z else pole)
    rw [reword_farLeft, reword_eq h, zipChart_eq h.2.2.1]

/-- A word with a far mark is ordered on the left exactly when its original prefix is. -/
theorem ready_of_farLeft {w : Word} {x c : ℝ} (hx0 : x < 0) (h : (farLeft w x c).ready) :
    w.ready := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  refine ⟨⟨?_, ?_, h3, h4⟩, fun hth => h5 ?_⟩
  · intro i j hij
    have hi : i.1 < (farLeft w x c).left.length := by
      have := i.isLt
      simp only [farLeft, List.length_append, List.length_singleton]
      omega
    have hj : j.1 < (farLeft w x c).left.length := by
      have := j.isLt
      simp only [farLeft, List.length_append, List.length_singleton]
      omega
    have := h1 (show (⟨i.1, hi⟩ : Fin (farLeft w x c).left.length) ≤ ⟨j.1, hj⟩ from hij)
    simpa only [Word.xL, List.get_eq_getElem, farLeft, List.getElem_append_left i.isLt,
      List.getElem_append_left j.isLt] using this
  · intro i
    have hi : i.1 < (farLeft w x c).left.length := by
      have := i.isLt
      simp only [farLeft, List.length_append, List.length_singleton]
      omega
    have := h2 ⟨i.1, hi⟩
    simpa only [Word.xL, List.get_eq_getElem, farLeft, List.getElem_append_left i.isLt] using this
  · rcases hth with hth | hth
    · exact Or.inl ((thresholdSum_append w.left (x, c) hx0.ne).trans_le hth)
    · exact Or.inr hth

/-- **The lift is ready exactly when the original is.** -/
theorem ready_farLeft_iff {w : Word} {x c : ℝ} (hx : ∀ p ∈ w.left, x ≤ p.1) (hx0 : x < 0) :
    (farLeft w x c).ready ↔ w.ready :=
  ⟨ready_of_farLeft hx0, fun hw => ready_farLeft hw hx hx0⟩

/-- **A connector to an original site keeps the lift.** -/
theorem connect_lift (C : Cursor) {k xf c : ℝ} (hk : 0 < k) (hc : c ≠ 0) (hxf : xf < 0)
    (hL : ∀ p ∈ C.w.left, xf < p.1) (hR : ∀ p ∈ C.w.right, xf < p.1)
    (hE : C.w.sites .left ∩ Side.left.ray ≠ ∅) {x : ℝ}
    (hxdef : Side.left.sign * sInf (abs '' (C.w.sites .left ∩ Side.left.ray)) = x) :
    (liftCursor C xf c).connect k .left = liftCursor (C.connect k .left) (xf - x) c := by
  have hne : (C.w.sites .left ∩ Side.left.ray).Nonempty := Set.nonempty_iff_ne_empty.2 hE
  have hE' : (farLeft C.w xf c).sites .left ∩ Side.left.ray =
      insert xf (C.w.sites .left ∩ Side.left.ray) := connectSites_farLeft C.w hxf c
  have hE'ne : (farLeft C.w xf c).sites .left ∩ Side.left.ray ≠ ∅ := by
    rw [hE']
    exact (Set.insert_nonempty _ _).ne_empty
  have hinf : sInf (abs '' ((farLeft C.w xf c).sites .left ∩ Side.left.ray)) =
      sInf (abs '' (C.w.sites .left ∩ Side.left.ray)) := by
    rw [hE']
    exact sInf_abs_insert hne (abs_le_of_far hL)
  -- the nearest site lies strictly between the far mark and zero
  obtain ⟨e, he⟩ := hne
  have hxneg : xf < x := by
    have hb : BddBelow (abs '' (C.w.sites .left ∩ Side.left.ray)) := ⟨0, by
      rintro _ ⟨e', -, rfl⟩
      exact abs_nonneg e'⟩
    have h1 : sInf (abs '' (C.w.sites .left ∩ Side.left.ray)) ≤ |e| := csInf_le hb ⟨e, he, rfl⟩
    have h2 : |e| < |xf| := by
      have := abs_le_of_far hL e he
      rcases this.lt_or_eq with h | h
      · exact h
      · exfalso
        have he0 : e < 0 := by
          have h3 : 0 < Side.left.sign * e := he.2
          simp only [Side.sign] at h3
          linarith
        obtain ⟨⟨b, hb'⟩, -⟩ := he
        rw [atSide_left'] at hb'
        have hlt : xf < e := hL _ hb'
        rw [abs_of_neg he0, abs_of_neg hxf] at h
        linarith
    rw [← hxdef]
    simp only [Side.sign, neg_mul, one_mul]
    rw [abs_of_neg hxf] at h2
    linarith
  have hroot : (farLeft C.w xf c).atNewRoot k x = farLeft (C.w.atNewRoot k x) (xf - x) c :=
    N8_2NewRoot.newRootFar k hk C.w xf c x hc hxf hxneg hL hR
  have hx' : Side.left.sign * sInf (abs '' ((farLeft C.w xf c).sites .left ∩ Side.left.ray)) =
      x := by
    rw [hinf, hxdef]
  simp only [Cursor.connect, liftCursor, if_neg hE'ne, if_neg hE, hx', hxdef, hroot]

/-- **The last connector.** The original has no left site and completes along the ray; the lift
crosses to the far mark and re-roots there. -/
theorem connect_lift_last (C : Cursor) {k xf c : ℝ} (hxf : xf < 0)
    (hE : C.w.sites .left ∩ Side.left.ray = ∅) :
    C.connect k .left = C.complete (alongRay .left) ∧
    (liftCursor C xf c).connect k .left =
      ⟨C.chart ∘ translate xf, (farLeft C.w xf c).atNewRoot k xf,
        pullAdd hWin (fun z => z + (xf : ℂ)) (fun _ => 0) C.h,
        C.past.join ((linePiece 0 xf).map C.chart), false⟩ := by
  have hE' : (farLeft C.w xf c).sites .left ∩ Side.left.ray = {xf} := by
    rw [connectSites_farLeft C.w hxf c, hE, insert_empty_eq]
  have hx : Side.left.sign * sInf (abs '' ((farLeft C.w xf c).sites .left ∩ Side.left.ray)) =
      xf := by
    rw [hE', Set.image_singleton, csInf_singleton, abs_of_neg hxf]
    simp only [Side.sign]
    ring
  have hne : (farLeft C.w xf c).sites .left ∩ Side.left.ray ≠ ∅ := by
    rw [hE']
    exact Set.singleton_ne_empty xf
  refine ⟨?_, ?_⟩
  · simp only [Cursor.connect, if_pos hE]
  · simp only [Cursor.connect, liftCursor, if_neg hne, hx]

end IGBlueprint.Lib.N8_2Lift
