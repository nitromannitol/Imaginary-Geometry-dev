import IGBlueprint.Lib.N78_MocRec
import IGBlueprint.Lib.N78_MocDef
import IGBlueprint.Lib.N62_5FinLeg
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N14_1OpeningMatch

/-!
# Node 78.1, the continuation: the word and the field seen from the chosen corner

`cont_meas`: the word `contWord`, the field `contField` and the corner are measurable where the seed line lands.
`corner_word`: where the seed line is continued, the word is ready and has no threshold on the side `chosen`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Moc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit Rnd)

section Word

open IGBlueprint.Lib.N43_3Fin (mea_right mea_left)
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)

variable {Ω : Type} [MeasurableSpace Ω]

open Classical in
/-- **The word of random steps at a random point is measurable** (`N43_3Fin.mea_stepWord` for a moving point). -/
theorem word_meas {B : Ω → Steps} (hv : ∀ ω, (B ω).valid) (hm : Measurable fun x : Ω × ℝ => (B x.1).value x.2) {p : ℕ → Ω → ℝ} {q : ℕ → Ω → Prop}
    (hp : ∀ j, Measurable (p j)) (hq : ∀ j, MeasurableSet {ω | q j ω}) (h : ∀ ω y, y ∈ (B ω).changes ↔ ∃ j, q j ω ∧ p j ω = y) (k : ℝ) {x : Ω → ℝ}
    (hx : Measurable x) : Measurable fun ω => (B ω).word k (x ω) 0 := by
  have hmark : Measurable (Function.uncurry fun ω y => N8_1Fin.jmark k (B ω).value (x ω) y) := by
    refine (measurable_snd.sub (hx.comp measurable_fst)).prodMk (Measurable.div_const ?_ _)
    exact (mea_right (B := fun x : Ω × ℝ => B x.1) (fun x => hv x.1) (hm.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)) measurable_snd).sub (mea_left (B := fun x : Ω × ℝ => B x.1) (fun x => hv x.1)
        (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_snd)
  have hjump : ∀ j, MeasurableSet {ω | q j ω ∧ leftLim (B ω).value (p j ω) ≠ rightLim (B ω).value (p j ω)} := fun j =>
    (hq j).inter (measurableSet_eq_fun (mea_left hv hm (hp j)) (mea_right hv hm (hp j))).compl
  have h1 : Measurable fun ω => ((B ω).word k (x ω) 0).right := by
    simp only [N8_1Fin.word_right]
    refine N42_1Fin.measurable_cons (measurable_const.prodMk ((((mea_right hv hm hx).add_const _).div_const
      _).sub_const _)) (N42_1Fin.measurable_map ?_ hmark)
    refine N42_1Fin.measurable_sort (p := p) (q := fun j ω => (q j ω ∧ leftLim (B ω).value (p j ω) ≠ rightLim (B ω).value (p j ω)) ∧
      x ω < p j ω) hp (fun j => (hjump j).inter (measurableSet_lt hx (hp j))) ?_
    intro ω y
    simp only [jumpSet, Finset.mem_filter, h]
    constructor
    · rintro ⟨⟨⟨j, h1, rfl⟩, h2⟩, h3⟩; exact ⟨j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    · rintro ⟨j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨⟨⟨j, h1, rfl⟩, h2⟩, h3⟩
  have h2 : Measurable fun ω => ((B ω).word k (x ω) 0).left := by
    simp only [N8_1Fin.word_left]
    refine N42_1Fin.measurable_cons (measurable_const.prodMk ((((mea_left hv hm hx).add_const _).neg.div_const
      _).sub_const _)) (N42_1Fin.measurable_reverse (N42_1Fin.measurable_map ?_ hmark))
    refine N42_1Fin.measurable_sort (p := p) (q := fun j ω => (q j ω ∧ leftLim (B ω).value (p j ω) ≠ rightLim (B ω).value (p j ω)) ∧
      p j ω < x ω) hp (fun j => (hjump j).inter (measurableSet_lt (hp j) hx)) ?_
    intro ω y
    simp only [jumpSet, Finset.mem_filter, h]
    constructor
    · rintro ⟨⟨⟨j, h1, rfl⟩, h2⟩, h3⟩; exact ⟨j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    · rintro ⟨j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨⟨⟨j, h1, rfl⟩, h2⟩, h3⟩
  exact N42_1Fin.measurable_word h2 h1

open Classical in
theorem rnd_word {E : Set Ω} {B : Ω → Steps} (h : Rnd E B) (hE : MeasurableSet E) (k : ℝ) {x : Ω → ℝ} (hx : Measurable x) :
    ∃ W : Ω → Word, Measurable W ∧ ∀ ω ∈ E, (B ω).word k (x ω) 0 = W ω := by
  obtain ⟨hv, ⟨f, hf, hfe⟩, ⟨p, q, hp, hq, hpq⟩⟩ := h
  let B' : Ω → Steps := fun ω => if ω ∈ E then B ω else ⟨fun _ => 0, ∅⟩
  have e1 : ∀ ω ∈ E, B' ω = B ω := fun ω hω => ite_eq_left hω
  have e2 : ∀ ω ∉ E, B' ω = ⟨fun _ => 0, ∅⟩ := fun ω hω => ite_eq_right hω
  refine ⟨fun ω => (B' ω).word k (x ω) 0, ?_, fun ω hω => by show _ = (B' ω).word k (x ω) 0; rw [e1 ω hω]⟩
  refine word_meas (B := B') (p := p) (q := fun j ω => ω ∈ E ∧ ω ∈ q j) (fun ω => ?_) ?_ hp (fun j => hE.inter (hq j)) (fun ω y => ?_) k hx
  · by_cases hω : ω ∈ E
    · rw [e1 ω hω]; exact hv ω hω
    · rw [e2 ω hω]; exact fun y _ => Eventually.of_forall fun _ => rfl
  · have e : (fun x : Ω × ℝ => (B' x.1).value x.2) = fun x => if x.1 ∈ E then f x else 0 := by
      funext x
      by_cases hω : x.1 ∈ E
      · rw [e1 _ hω, ite_eq_left hω]; exact hfe _ hω _
      · rw [e2 _ hω, ite_eq_right hω]
    rw [e]
    exact Measurable.ite (hE.preimage measurable_fst) hf measurable_const
  · by_cases hω : ω ∈ E
    · rw [e1 ω hω, hpq ω hω]; simp [hω]
    · rw [e2 ω hω]; simp [hω]

end Word

variable {q : ℝ} {w : Word} {z : ℂ}

theorem corner_field (q : ℝ) (f : HField) (x : ℝ) :
    pullAdd hWin (fun v => v + (x : ℂ)) (fun _ => 0 * chi q) f = moveField hWin (x : ℂ) 0 f := by
  unfold moveField; simp only [zero_mul]

/-- **The corner, the word and the field at the corner are measurable.** -/
theorem cont_meas {P : Measure HField} [IsFiniteMeasure P] (hrec : AEMeasurable (fun h => (arr q w z h).record) P)
    (hunz : AEMeasurable (fun h => (arr q w z h).unzipped) P)
    (hS : ∀ᵐ h ∂P, Slit (arr q w z h).stem z (arr q w z h).x (arr q w z h).port (arr q w z h).seam) :
    AEMeasurable (fun h => (arr q w z h).port (arr q w z h).chosen) P ∧ AEMeasurable (contWord q w z) P ∧ AEMeasurable (contField q w z) P := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  let A : HField → Arrival := arr q w z
  obtain ⟨G, hG0, hGm, hGs⟩ := ((hS.and hrec.ae_eq_mk).and hunz.ae_eq_mk).exists_measurable_mem
  have hG : ∀ᵐ g ∂P, g ∈ G := hG0
  have hrcm : Measurable (hrec.mk _) := hrec.measurable_mk
  have hS' : ∀ g ∈ G, Slit (A g).stem (A g).z (A g).x (A g).port (A g).seam ∧ (A g).stem = (hrec.mk _ g).1 ∧
      (A g).index = (hrec.mk _ g).2.1 ∧ (A g).seam = (hrec.mk _ g).2.2 := fun g hg => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hGs g hg
    have h2 : (A g).record = hrec.mk _ g := h2
    exact ⟨h1, congrArg Prod.fst h2, congrArg (fun y => y.2.1) h2, congrArg (fun y => y.2.2) h2⟩
  let n : HField → ℤ := fun g => (hrec.mk _ g).2.1
  have hn : Measurable n := (measurable_fst.comp measurable_snd).comp hrcm
  obtain ⟨l, r, hl, hr, hlr, hR⟩ := N62_7Fin.rnd_slit (k := q) (θ := 0) (b := N7_1H.stepsOf q w) (z := z) (h := fun g => g) (N7_1H.stepsOf_valid q w) hGm
    (measurable_fst.comp hrcm) ((measurable_snd.comp measurable_snd).comp hrcm) hS'
  let u : ℤ → HField → ℝ := fun m g => (N62_7Fin.side m).select (l g) (r g)
  have hu : ∀ m, Measurable (u m) := fun m => by
    show Measurable fun g => (N62_7Fin.side m).select (l g) (r g)
    cases N62_7Fin.side m
    · exact hl
    · exact hr
  have hc : ∀ g ∈ G, (A g).port (A g).chosen = u (n g) g := fun g hg => by
    have h1 : (A g).chosen = N62_7Fin.side (n g) := (N62_5Fin.side_trn (hS' g hg).2.2.1).1
    rw [h1]
    show _ = (N62_7Fin.side (n g)).select (l g) (r g)
    cases N62_7Fin.side (n g)
    · exact (hlr g hg).1
    · exact (hlr g hg).2
  have hpm : Measurable fun g => u (n g) g := N62_7Fin.glue hn hu
  refine ⟨⟨_, hpm, hG.mono hc⟩, ?_, ?_⟩
  · choose W hW hWe using fun m : ℤ => rnd_word (hR m) (hGm.inter (hn (measurableSet_singleton m))) q (hu m)
    refine ⟨fun g => W (n g) g, N62_7Fin.glue hn hW, hG.mono fun g hg => ?_⟩
    show (A g).slitData.word q ((A g).port (A g).chosen) 0 = _
    rw [hc g hg]
    exact hWe (n g) g ⟨hg, rfl⟩
  · refine ⟨_, N62_7Fin.meas_moveF.comp (hunz.measurable_mk.prodMk hpm), hG.mono fun g hg => ?_⟩
    show pullAdd hWin (fun v => v + (((A g).port (A g).chosen : ℝ) : ℂ)) (fun _ => 0 * chi q) (A g).unzipped = moveField hWin _ 0 _
    rw [corner_field, hc g hg, show (A g).unzipped = hunz.mk _ g from (hGs g hg).2]

/-! ### The word on the event `Goes` -/

theorem legal_value (hq : flowing q) (hw : w.legal) {y : ℝ} (hy : y ∉ (N7_1H.stepsOf q w).changes) :
    (0 < y → -lam q < (N7_1H.stepsOf q w).value y) ∧ (y < 0 → (N7_1H.stepsOf q w).value y < lam q) := by
  have hl := N62_7Fin.lam_pos hq
  have hy' : y ∉ w.marks := by rw [← N7_1H.coe_marksF]; exact hy
  have e : (N7_1H.stepsOf q w).value y = w.heights q y := rfl
  rw [e, N14_1.heights_of_unmarked_cum hw.1 q hy']
  constructor
  · intro h
    rw [ite_eq_right (not_lt.2 h.le)]
    nlinarith [hw.2 .right |y| (abs_nonneg _)]
  · intro h
    rw [ite_eq_left h]
    nlinarith [hw.2 .left |y| (abs_nonneg _)]

/-- The real point over `t`. -/
def hfr (a : Arrival) (t : ℝ) : ℝ := (value (a.stem.hydroChart (realPt t))).re

/-- **The word at the chosen corner is ready**, and it has no threshold on the side `chosen`. -/
theorem corner_word (hq : flowing q) (hw : w.legal) {h : HField} (S : Slit (arr q w z h).stem z (arr q w z h).x (arr q w z h).port (arr q w z h).seam)
    (hG : Goes (arr q w z h)) : (contWord q w z h).ready ∧ ∀ t, 0 ≤ t → -2 < (contWord q w z h).cum (arr q w z h).chosen t := by
  set a := arr q w z h with ha
  have hl := N62_7Fin.lam_pos hq
  have hb : a.b.valid := N7_1H.stepsOf_valid q w
  have hv : a.slitData.valid := N62_7Fin.slit_valid S hb
  obtain ⟨-, ht, hx⟩ := hG
  have hgen : ∀ t, t < a.corners.1 ∨ a.corners.2 < t → t ∉ a.slitData.changes → (0 < (hfr a t) → -lam q < a.slitData.value t) ∧
      ((hfr a t) < 0 → a.slitData.value t < lam q) := fun t h1 h2 => by
    have h7 : t ∉ Icc (a.port .left) (a.port .right) := fun h => by
      rcases h1 with h6 | h6
      · exact absurd h.1 (not_le.2 h6)
      · exact absurd h.2 (not_le.2 h6)
    have h8 : hfr a t ∉ a.b.changes := fun h' => h2
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, h', N62_7Fin.old_eq S h7 rfl⟩))))
    have e : a.slitData.value t = (N7_1H.stepsOf q w).value (hfr a t) := by
      show (if t < a.corners.1 ∨ a.corners.2 < t then (N7_1H.stepsOf q w).value (hfr a t) + 0 * chi q else _) = _
      rw [ite_eq_left h1, zero_mul, add_zero]
    rw [e]; exact legal_value hq hw h8
  have hout : ∀ t, (t < a.corners.1 → hfr a t < a.x) ∧ (a.corners.2 < t → a.x < hfr a t) := fun t => by
    have h := S.re_out (v := t)
    have e : hfr a t = (N59_2Fin.hf a.stem t).re := by unfold hfr; rw [S.f_real]; rfl
    rw [e]; exact h
  have hmid : a.corners.1 < a.seam ∧ a.seam < a.corners.2 := S.mid
  by_cases hi : a.index ≤ 0
  · have hc : a.chosen = .right := ite_eq_left hi
    have h0 : a.index = 0 := by
      have : a.turns = (-a.index).toNat := ite_eq_left hi
      omega
    have hx' : 0 < a.x := by rw [hc] at hx; simpa [Side.sign] using hx
    have e : contWord q w z h = a.slitData.word q a.corners.2 0 := by
      show a.slitData.word q (a.port a.chosen) 0 = _
      rw [hc]; rfl
    have h1 : ∀ t, 0 ≤ t → -2 < (a.slitData.word q a.corners.2 0).cum .right t := fun t ht => by
      have h1 := N5_2Fin.cum_right_lim (k := q) hq.1 hv a.corners.2 0 ht
      obtain ⟨y, ⟨h2, h3⟩, h4⟩ := ((N5_2Fin.eventually_limR hv (t + a.corners.2)).and self_mem_nhdsWithin).exists
      have h4 : t + a.corners.2 < y := h4
      have h5 := (hgen y (.inr (by linarith)) h2).1 (hx'.trans ((hout y).2 (by linarith)))
      rw [h3] at h5
      nlinarith
    have h2 : -2 < (a.slitData.word q a.corners.2 0).cum .left 0 := by
      have h1 := N5_2Fin.cum_left_lim (k := q) hq.1 hv a.corners.2 0 le_rfl
      rw [neg_zero, zero_add] at h1
      obtain ⟨y, ⟨-, h3⟩, h4⟩ := ((N5_2Fin.eventually_limL hv a.corners.2).and (Ioo_mem_nhdsLT hmid.2)).exists
      have h5 : a.slitData.value y = -lam q := by
        show (if y < a.corners.1 ∨ a.corners.2 < y then _ else arriveHeight q a.index (if y < a.seam then .left else .right)) = _
        rw [ite_eq_right (not_or.2 ⟨not_lt.2 (hmid.1.trans h4.1).le, not_lt.2 h4.2.le⟩), ite_eq_right (not_lt.2 h4.1.le), h0]
        show -lam q + ((0:ℤ):ℝ) * period q = _
        simp
      rw [← h3, h5] at h1
      nlinarith
    rw [e, hc]
    exact ⟨N61_1.ready_of (N5_2.word_ordered _ _ _ _) fun s => by cases s; exacts [h2, h1 0 le_rfl], h1⟩
  · have hc : a.chosen = .left := ite_eq_right hi
    have h0 : a.index = 1 := by
      have : a.turns = (a.index - 1).toNat := ite_eq_right hi
      omega
    have hx' : a.x < 0 := by
      rw [hc] at hx
      have : 0 < (-1 : ℝ) * a.x := hx
      linarith
    have e : contWord q w z h = a.slitData.word q a.corners.1 0 := by
      show a.slitData.word q (a.port a.chosen) 0 = _
      rw [hc]; rfl
    have h1 : ∀ t, 0 ≤ t → -2 < (a.slitData.word q a.corners.1 0).cum .left t := fun t ht => by
      have h1 := N5_2Fin.cum_left_lim (k := q) hq.1 hv a.corners.1 0 ht
      obtain ⟨y, ⟨h2, h3⟩, h4⟩ := ((N5_2Fin.eventually_limL hv (-t + a.corners.1)).and self_mem_nhdsWithin).exists
      have h4 : y < -t + a.corners.1 := h4
      have h5 := (hgen y (.inl (by linarith)) h2).2 (((hout y).1 (by linarith)).trans hx')
      rw [h3] at h5
      nlinarith
    have h2 : -2 < (a.slitData.word q a.corners.1 0).cum .right 0 := by
      have h1 := N5_2Fin.cum_right_lim (k := q) hq.1 hv a.corners.1 0 le_rfl
      rw [zero_add] at h1
      obtain ⟨y, ⟨-, h3⟩, h4⟩ := ((N5_2Fin.eventually_limR hv a.corners.1).and (Ioo_mem_nhdsGT hmid.1)).exists
      have h5 : a.slitData.value y = lam q := by
        show (if y < a.corners.1 ∨ a.corners.2 < y then _ else arriveHeight q a.index (if y < a.seam then .left else .right)) = _
        rw [ite_eq_right (not_or.2 ⟨not_lt.2 h4.1.le, not_lt.2 (h4.2.trans hmid.2).le⟩), ite_eq_left h4.2, h0]
        show lam q - period q + ((1:ℤ):ℝ) * period q = _
        push_cast; ring
      rw [← h3, h5] at h1
      nlinarith
    rw [e, hc]
    exact ⟨N61_1.ready_of (N5_2.word_ordered _ _ _ _) fun s => by cases s; exacts [h1 0 le_rfl, h2], h1⟩

end IGBlueprint.Lib.N78_Moc
