import IGBlueprint.Lib.N7_3FinFit

/-!
# Node 7.3: the cursors of a pass

`St k s u h c`: the state of an unfinished cursor. It holds at the start (`st_begin`), and each step
keeps it and lowers the number of marks ahead, or finishes the pass (`st_step`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open N17_2Chart (aff)

/-- The state of an unfinished cursor. -/
structure St (k : ℝ) (s : Side) (u : Wall) (h : HField) (c : Cursor) : Prop where
  trav : Trav s c.chart c.past
  hgt : Hgt k s u c.chart (c.w.heights k)
  ord : c.w.ordered
  rel : FRel k s c.chart h c.h
  run : c.done = false

theorem trav_id (s : Side) : Trav s id (Curve.const (pt 0)) := by
  have htr : (Curve.const (pt 0)).trace = {pt 0} := DefectA06.trace_const _
  have h0 : ∀ z ∈ (Curve.const (pt 0)).trace, z = pt 0 := fun z hz => by
    rw [htr] at hz
    exact hz
  refine ⟨⟨h0 _ (start_mem _), ?_, ?_⟩, Or.inr rfl, Emb.id, ⟨id, fun _ _ => rfl,
    strictMono_id.strictMonoOn _⟩, ?_, h0 _ (finish_mem _)⟩
  · rw [htr]
    rintro _ rfl
    rw [← realPt_zero]
    exact realPt_mem 0
  · rw [htr, disjoint_singleton_left, ← realPt_zero, mem_opp]
    simp
  · rw [image_id, htr, shut_eq, union_singleton]

theorem passWord_ordered {k : ℝ} {s : Side} {u : Wall} (hu : u.valid) : (passWord k s u).ordered := by
  unfold passWord
  rw [change_steps hu]
  obtain ⟨h1, h2⟩ := (valid_iff u).1 hu
  have hpw : ∀ s : Side, (((⟨-2 + u.bottom, u.steps⟩ : Wall).marks s).Pairwise fun a b =>
      s.sign * a.1 ≤ s.sign * b.1) ∧ ∀ m ∈ (⟨-2 + u.bottom, u.steps⟩ : Wall).marks s,
        0 ≤ s.sign * m.1 := by
    intro s
    unfold Wall.marks
    have h3 : ∀ m ∈ u.steps.map (fun x : ℝ × ℝ => (s.sign * x.1, x.2)), 0 ≤ s.sign * m.1 := by
      intro m hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
      show 0 ≤ s.sign * (s.sign * x.1)
      rw [← mul_assoc, sign_sq, one_mul]
      exact (h2 x hx).le
    refine ⟨List.pairwise_cons.2 ⟨fun m hm => ?_, ?_⟩, ?_⟩
    · rw [mul_zero]
      exact h3 m hm
    · refine List.pairwise_map.2 (h1.imp fun {a b} hab => ?_)
      show s.sign * (s.sign * a.1) ≤ s.sign * (s.sign * b.1)
      rw [← mul_assoc, ← mul_assoc, sign_sq, one_mul, one_mul]
      exact hab.le
    · intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · simp
      · exact h3 m hm
  have hget : ∀ {l : Marks} {r : ℝ × ℝ → ℝ × ℝ → Prop}, l.Pairwise r → (∀ a, r a a) →
      ∀ i j : Fin l.length, i ≤ j → r (l.get i) (l.get j) := by
    intro l r h hr i j hij
    rcases hij.eq_or_lt with rfl | hij
    · exact hr _
    · exact List.pairwise_iff_get.1 h i j hij
  cases s
  · obtain ⟨h3, h4⟩ := hpw .left
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
    · have := hget h3 (fun _ => le_rfl) i j hij
      simp only [Side.sign, neg_mul, one_mul, neg_le_neg_iff] at this
      exact this
    · have := h4 _ (List.get_mem _ i)
      simp only [Side.sign, neg_mul, one_mul] at this
      exact neg_nonneg.1 this
    · have h5 : ∀ i : Fin [((0 : ℝ), avoid k)].length, ([((0 : ℝ), avoid k)].get i).1 = 0 := by
        intro i
        have := List.get_mem _ i
        rw [List.mem_singleton] at this
        rw [this]
      exact ((h5 i).trans (h5 j).symm).le
    · have := List.get_mem [((0 : ℝ), avoid k)] i
      rw [List.mem_singleton] at this
      show 0 ≤ ([((0 : ℝ), avoid k)].get i).1
      rw [this]
  · obtain ⟨h3, h4⟩ := hpw .right
    refine ⟨fun i j _ => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · have h5 : ∀ i : Fin [((0 : ℝ), avoid k)].length, ([((0 : ℝ), avoid k)].get i).1 = 0 := by
        intro i
        have := List.get_mem _ i
        rw [List.mem_singleton] at this
        rw [this]
      exact ((h5 j).trans (h5 i).symm).le
    · have := List.get_mem [((0 : ℝ), avoid k)] i
      rw [List.mem_singleton] at this
      show ([((0 : ℝ), avoid k)].get i).1 ≤ 0
      rw [this]
    · have := hget h3 (fun _ => le_rfl) i j hij
      simp only [Side.sign, one_mul] at this
      exact this
    · have := h4 _ (List.get_mem _ i)
      simp only [Side.sign, one_mul] at this
      exact this

variable {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor}

theorem st_begin (hu : u.valid) : St k s u h (Cursor.beginPass k s u h) :=
  ⟨trav_id s, hgt_begin hu, passWord_ordered hu, FRel.refl h, rfl⟩

/-- The curve that finishes the pass from the cursor `c`. -/
def lastCurve (k : ℝ) (s : Side) (c : Cursor) : Curve :=
  if c.w.ready then (sampleStage (k, c.w, c.h)).path else alongRay s

/-- The cursor `c` is the last one before the end. -/
def isLast (k : ℝ) (s : Side) (c : Cursor) : Prop :=
  if c.w.ready then (sampleStage (k, c.w, c.h)).life = ⊤ else c.w.sites s ∩ s.ray = ∅

theorem step_last (hc : c.done = false) (hl : isLast k s c) :
    c.step k s = c.complete (lastCurve k s c) := by
  unfold isLast at hl
  unfold Cursor.step lastCurve
  rw [hc]
  by_cases hr : c.w.ready
  · simp only [hr, ite_true] at hl ⊢
    simp only [Bool.false_eq_true, ite_false]
    unfold Cursor.activeStep
    simp only [hl, ite_true]
  · simp only [hr, ite_false] at hl ⊢
    simp only [Bool.false_eq_true, ite_false]
    unfold Cursor.connect
    simp only [hl, ite_true]

/-- **One step.** -/
theorem st_step (hk : ordinary k) (hS : St k s u h c)
    (hfit : c.w.ready → Fit s c.w (sampleStage (k, c.w, c.h))) (hl : ¬ isLast k s c) :
    St k s u h (c.step k s) ∧ (ahead (c.step k s).w s).card < (ahead c.w s).card := by
  unfold isLast at hl
  unfold Cursor.step
  rw [hS.run]
  simp only [Bool.false_eq_true, ite_false]
  by_cases hr : c.w.ready
  · simp only [hr, ite_true] at hl ⊢
    have hF := hfit hr
    unfold Cursor.activeStep
    simp only [hl, ite_false]
    set a := sampleStage (k, c.w, c.h) with ha
    have hlt : a.life < ⊤ := lt_top_iff_ne_top.2 hl
    obtain ⟨x, hX, hw, ho⟩ := hF.stop_at hlt
    have ho' := ho hS.ord
    have hg : Hgt k s u (c.chart ∘ a.zipChart a.life.toNNReal)
        ((a.reword c.w a.life.toNNReal).heights k) := by
      rw [hw]
      exact hX.hgt hS.ord hS.trav hS.hgt hF.thin
    have hrel : FRel k s (c.chart ∘ a.zipChart a.life.toNNReal) h
        (a.active k c.h a.life.toNNReal) :=
      FRel.comp (f := c.chart) (ζ := a.zipChart a.life.toNNReal) hS.trav.emb hX.emb hS.rel
        (hX.frel c.h) fun y hy => hS.trav.of_opp (hX.emb.maps (realPt_mem y)) hy
    refine ⟨⟨hS.trav.comp hX.trav hF.simple, hg, ho', hrel, rfl⟩, ?_⟩
    have hthr := hg.thr hk ho' (hF.dies hlt).thr
    show (ahead (a.reword c.w a.life.toNNReal) s).card < _
    rw [hw] at hthr ho' ⊢
    exact hX.ahead_lt hS.ord hr hthr ho'
  · simp only [hr, ite_false] at hl ⊢
    unfold Cursor.connect
    simp only [hl, ite_false]
    have hthr := hS.hgt.thr hk hS.ord hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := conn_facts hk hS.ord hS.trav hS.hgt hthr hl
    obtain ⟨h6, -, -⟩ := trav_translate h1
    have h7 : FRel k s (translate ((nextMark c.w s : ℝ) : ℂ)) c.h
        (pullAdd hWin (fun z => z + ((nextMark c.w s : ℝ) : ℂ)) (fun _ => 0) c.h) := by
      have h8 := FRel.scale (k := k) (s := s) one_pos (nextMark c.w s) c.h
      rw [translate_eq]
      convert h8 using 2
      funext z
      simp
    exact ⟨⟨h2, h3, h4, FRel.comp (f := c.chart) (ζ := translate ((nextMark c.w s : ℝ) : ℂ))
      hS.trav.emb h6.emb hS.rel h7 fun y hy =>
        hS.trav.of_opp (h6.emb.maps (realPt_mem y)) hy, rfl⟩, h5⟩

end IGBlueprint.Lib.N7_3Fin
