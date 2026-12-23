import IGBlueprint.Lib.N63_6FinHgt
import IGBlueprint.Lib.N33_1FinBdWord
import IGBlueprint.Lib.N33_1FinBd
import IGBlueprint.Lib.N42_1FinMRoot
import IGBlueprint.Lib.N43_3FinMeaF
import IGBlueprint.Lib.N7_3FinWallB
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N62_4DiskUniform
import IGBlueprint.Lib.N62_7FinRnd

/-!
# Node 63.6: the word of a window with marks

`word_congr_ae`: a word depends only on the values of its data off a finite set. `cn`: the word without spurious marks.
`roomSteps`: the heights of a word read in a real chart of an interval. `room_match`: the pulled-back word matches the word.
`meas_room`: it is measurable in the word and the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (limL limR limL_eq limR_eq eventually_limL eventually_limR)

theorem lim_congr {f g : ℝ → ℝ} {S : Set ℝ} (hS : S.Finite) (h : ∀ y ∉ S, f y = g y) (y : ℝ) :
    limL f y = limL g y ∧ limR f y = limR g y := by
  have h1 : ∀ᶠ z in 𝓝[≠] y, f z = g z := by
    have h2 : (S \ {y})ᶜ ∈ 𝓝 y := (hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z hz hzy
    exact h z fun hs => hz ⟨hs, hzy⟩
  have key : ∀ F : Filter ℝ, F ≤ 𝓝[≠] y → limUnder F f = limUnder F g := fun F hF => by
    unfold limUnder
    rw [Filter.map_congr (h1.filter_mono hF)]
  exact ⟨key _ (nhdsWithin_mono _ fun z hz => ne_of_lt hz), key _ (nhdsWithin_mono _ fun z hz => ne_of_gt hz)⟩

/-- **A word depends only on the values of its data off a finite set.** -/
theorem word_congr_ae {b b' : Steps} (hb : b.valid) (hb' : b'.valid) {S : Set ℝ} (hS : S.Finite)
    (h : ∀ y ∉ S, b.value y = b'.value y) (k : ℝ) : b.word k 0 0 = b'.word k 0 0 := by
  have hl : limL b.value = limL b'.value := funext fun y => (lim_congr hS h y).1
  have hr : limR b.value = limR b'.value := funext fun y => (lim_congr hS h y).2
  have hJ : InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes =
      InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b'.value b'.changes := by
    ext y
    simp only [InteractingSLE.PiecewiseConstantBoundaryData.jumpSet, Finset.mem_filter]
    change y ∈ b.changes ∧ limL b.value y ≠ limR b.value y ↔ y ∈ b'.changes ∧ limL b'.value y ≠ limR b'.value y
    rw [hl, hr]
    constructor
    · rintro ⟨-, h2⟩
      exact ⟨by_contra fun hn => h2 ((N5_2Fin.lim_eq_of_notMem hb' hn).1.trans (N5_2Fin.lim_eq_of_notMem hb' hn).2.symm), h2⟩
    · rintro ⟨-, h2⟩
      rw [← hl, ← hr] at h2
      exact ⟨by_contra fun hn => h2 ((N5_2Fin.lim_eq_of_notMem hb hn).1.trans (N5_2Fin.lim_eq_of_notMem hb hn).2.symm),
        by rwa [← hl, ← hr]⟩
  obtain ⟨v, J⟩ := b
  obtain ⟨v', J'⟩ := b'
  rw [N14_1.word_eq_wordOf, N14_1.word_eq_wordOf]
  simp only at hJ hl hr
  rw [hJ]
  generalize InteractingSLE.PiecewiseConstantBoundaryData.jumpSet v' J' = T
  have hl' : InteractingSLE.PiecewiseConstantBoundaryData.leftLim v = InteractingSLE.PiecewiseConstantBoundaryData.leftLim v' := hl
  have hr' : InteractingSLE.PiecewiseConstantBoundaryData.rightLim v = InteractingSLE.PiecewiseConstantBoundaryData.rightLim v' := hr
  unfold N14_1.wordOf
  simp only [hl', hr']

/-! ### The word without spurious marks -/

/-- The heights of a word as data. -/
def hs (k : ℝ) (w : Word) : Steps := ⟨w.heights k, w.breaks⟩

/-- The word without spurious marks. -/
def cn (k : ℝ) (w : Word) : Word := w.atNewRoot k 0

theorem cn_eq (k : ℝ) (w : Word) : cn k w = (hs k w).word k 0 0 := rfl

theorem hs_valid (k : ℝ) (w : Word) : (hs k w).valid := N7_3Fin.breaks_valid w k

theorem cn_heights {k : ℝ} (hk : 0 < k) (w : Word) : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, (cn k w).heights k y = w.heights k y :=
  N33_1FinBd.word_heights hk (hs_valid k w)

theorem cn_paired {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) : paired k (cn k w) = paired k w := by
  obtain ⟨S, hS, h⟩ := cn_heights hk w
  exact N33_1FinBd.paired_eq_of_heights hk (N5_2.word_ordered _ _ _ _) hw hS h

theorem cn_ready {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready) : (cn k w).ready := by
  obtain ⟨S, hS, h⟩ := cn_heights hk w
  have hc : ∀ s r, 0 ≤ r → (cn k w).cum s r = w.cum s r := N8_4Fin.cum_of_heights hk (N5_2.word_ordered _ _ _ _) hw.1 hS h
  refine ⟨N5_2.word_ordered _ _ _ _, ?_⟩
  have hn := hw.2
  rw [N15_1.threshold_iff_cum] at hn ⊢
  rw [hc .left 0 le_rfl, hc .right 0 le_rfl]; exact hn

theorem meas_cn (k : ℝ) : Measurable (cn k) := N42_1Fin.measurable_atNewRoot measurable_id k measurable_const

theorem cn_cn {k : ℝ} (hk : 0 < k) (w : Word) : cn k (cn k w) = cn k w := by
  obtain ⟨S, hS, h⟩ := cn_heights hk w
  exact word_congr_ae (hs_valid k _) (hs_valid k _) hS h k

/-! ### The word read in a chart -/

/-- A real chart of an interval around the root. -/
structure Wl (r : ℝ → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  mono : StrictMonoOn r (Ioo (-c) c)
  cont : ContinuousOn r (Ioo (-c) c)
  zero : r 0 = 0

/-- The heights of `w` read through `r` on `(-c,c)`. -/
def roomSteps (k : ℝ) (w : Word) (r : ℝ → ℝ) (c : ℝ) : Steps :=
  ⟨fun y => if y ∈ Ioo (-c) c then w.heights k (r y) else 0,
    insert c (insert (-c) (if h : {y | y ∈ Ioo (-c) c ∧ r y ∈ w.breaks}.Finite then h.toFinset else ∅))⟩

variable {k c : ℝ} {w w' : Word} {r r' : ℝ → ℝ} {y : ℝ}

theorem Wl.fin (h : Wl r c) (w : Word) : {y | y ∈ Ioo (-c) c ∧ r y ∈ w.breaks}.Finite :=
  Set.Finite.of_finite_image (f := r) (w.breaks.finite_toSet.subset (by rintro _ ⟨y, hy, rfl⟩; exact hy.2))
    (h.mono.injOn.mono fun y hy => hy.1)

theorem Wl.mem (h : Wl r c) (w : Word) : y ∈ (roomSteps k w r c).changes ↔ y = c ∨ y = -c ∨ (y ∈ Ioo (-c) c ∧ r y ∈ w.breaks) := by
  unfold roomSteps
  rw [dite_eq_left (h.fin w)]
  simp

theorem Wl.right (h : Wl r c) (hy : y ∈ Ioo (-c) c) : Tendsto r (𝓝[>] y) (𝓝[>] (r y)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((h.cont.continuousAt (isOpen_Ioo.mem_nhds hy)).tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hy.2] with v hv using h.mono hy ⟨hy.1.trans hv.1, hv.2⟩ hv.1

theorem Wl.left (h : Wl r c) (hy : y ∈ Ioo (-c) c) : Tendsto r (𝓝[<] y) (𝓝[<] (r y)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((h.cont.continuousAt (isOpen_Ioo.mem_nhds hy)).tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hy.1] with v hv using h.mono ⟨hv.1, hv.2.trans hy.2⟩ hy hv.2

theorem Wl.lims (h : Wl r c) (k : ℝ) (w : Word) (hy : y ∈ Ioo (-c) c) :
    limL (roomSteps k w r c).value y = limL (w.heights k) (r y) ∧ limR (roomSteps k w r c).value y = limR (w.heights k) (r y) := by
  have hv := hs_valid k w
  constructor
  · refine limL_eq ?_
    filter_upwards [(h.left hy).eventually (eventually_limL hv (r y)), Ioo_mem_nhdsLT hy.1] with v h1 h2
    exact (ite_eq_left ⟨h2.1, h2.2.trans hy.2⟩).trans h1.2
  · refine limR_eq ?_
    filter_upwards [(h.right hy).eventually (eventually_limR hv (r y)), Ioo_mem_nhdsGT hy.2] with v h1 h2
    exact (ite_eq_left ⟨hy.1.trans h2.1, h2.2⟩).trans h1.2

theorem Wl.valid (h : Wl r c) (k : ℝ) (w : Word) : (roomSteps k w r c).valid := by
  intro y hy
  have hy' : ¬ (y = c ∨ y = -c ∨ (y ∈ Ioo (-c) c ∧ r y ∈ w.breaks)) := fun h' => hy ((h.mem w).2 h')
  by_cases h1 : y ∈ Ioo (-c) c
  · have h2 : r y ∉ w.breaks := fun h2 => hy' (.inr (.inr ⟨h1, h2⟩))
    have h3 := (h.cont.continuousAt (isOpen_Ioo.mem_nhds h1)).tendsto.eventually (hs_valid k w (r y) h2)
    filter_upwards [h3, isOpen_Ioo.mem_nhds h1] with v h4 h5
    show (if v ∈ Ioo (-c) c then _ else _) = if y ∈ Ioo (-c) c then _ else _
    rw [ite_eq_left h5, ite_eq_left h1]; exact h4
  · have h2 : y ∉ Icc (-c) c := fun h2 => by
      rcases h2.1.eq_or_lt with h3 | h3
      · exact hy' (.inr (.inl h3.symm))
      rcases h2.2.eq_or_lt with h4 | h4
      · exact hy' (.inl h4)
      · exact h1 ⟨h3, h4⟩
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h2] with v h5
    show (if v ∈ Ioo (-c) c then _ else _) = if y ∈ Ioo (-c) c then _ else _
    rw [ite_eq_right h1, ite_eq_right fun h6 => h5 (Ioo_subset_Icc_self h6)]

/-- The word read in the chart. -/
def rw' (k : ℝ) (w : Word) (r : ℝ → ℝ) (c : ℝ) : Word := (roomSteps k w r c).word k 0 0

/-- **The pulled-back word matches the word without spurious marks.** -/
theorem Wl.matches (h : Wl r c) (hk : 0 < k) (w : Word) (hy : y ∈ Ioo (-c) c) :
    (y ∈ (rw' k w r c).marks ↔ r y ∈ (cn k w).marks) ∧
      (y ∉ (rw' k w r c).marks → (rw' k w r c).heights k y = (cn k w).heights k (r y)) := by
  have h0 : (0:ℝ) ∈ Ioo (-c) c := ⟨by linarith [h.pos], h.pos⟩
  obtain ⟨e1, e2⟩ := h.lims k w hy
  have hz : y = 0 ↔ r y = 0 := by
    constructor
    · rintro rfl; exact h.zero
    · intro e; exact h.mono.injOn hy h0 (e.trans h.zero.symm)
  have hm : y ∈ (rw' k w r c).marks ↔ r y ∈ (cn k w).marks := by
    unfold rw'
    rw [N5_2Fin.word_marks (h.valid k w), cn_eq, N5_2Fin.word_marks (hs_valid k w), add_zero, add_zero, e1, e2]
    exact or_congr (by rw [hz]) Iff.rfl
  refine ⟨hm, fun hn => ?_⟩
  have h1 := N5_2Fin.word_heights hk (h.valid k w) 0 0 hn
  have h2 := N5_2Fin.word_heights hk (hs_valid k w) 0 0 (fun h' => hn (hm.2 h'))
  rw [add_zero] at h1 h2
  exact h1.trans (by rw [e2]; exact h2.symm)

/-- **The pulled-back word is ready.** -/
theorem Wl.ready (h : Wl r c) (hk : 0 < k) (hw : w.ready) : (rw' k w r c).ready := by
  have h0 : (0:ℝ) ∈ Ioo (-c) c := ⟨by linarith [h.pos], h.pos⟩
  obtain ⟨e1, e2⟩ := h.lims k w h0
  rw [h.zero] at e1 e2
  have hl : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  have hq : (cn k w).ready := cn_ready hk hw
  refine ⟨N5_2.word_ordered _ _ _ _, ?_⟩
  have hn := hq.2
  rw [N15_1.threshold_iff_cum] at hn ⊢
  have a1 := N5_2Fin.cum_left_lim hk (h.valid k w) 0 0 le_rfl
  have a2 := N5_2Fin.cum_left_lim hk (hs_valid k w) 0 0 le_rfl
  have b1 := N5_2Fin.cum_right_lim hk (h.valid k w) 0 0 le_rfl
  have b2 := N5_2Fin.cum_right_lim hk (hs_valid k w) 0 0 le_rfl
  simp only [neg_zero, add_zero] at a1 a2 b1 b2
  rw [e1] at a1; rw [e2] at b1
  have c1 : (rw' k w r c).cum .left 0 = (cn k w).cum .left 0 := by
    have := a1.trans a2.symm
    have := mul_left_cancel₀ (neg_ne_zero.2 hl.ne') this
    exact add_left_cancel this
  have c2 : (rw' k w r c).cum .right 0 = (cn k w).cum .right 0 :=
    add_left_cancel (mul_left_cancel₀ hl.ne' (b1.trans b2.symm))
  rw [c1, c2]; exact hn

/-- **Equal heights in the charts give equal pulled-back words.** -/
theorem Wl.eq (h : Wl r c) (h' : Wl r' c) {S : Set ℝ} (hS : S.Finite)
    (he : ∀ y ∈ Ioo (-c) c, y ∉ S → w.heights k (r y) = w'.heights k (r' y)) :
    rw' k w r c = rw' k w' r' c := by
  refine word_congr_ae (h.valid k w) (h'.valid k w') hS (fun y hy => ?_) k
  show (if y ∈ Ioo (-c) c then _ else _) = if y ∈ Ioo (-c) c then _ else _
  split_ifs with h1
  · exact he y h1 hy
  · rfl

theorem Wl.pre (h : Wl r c) {T : Set ℝ} (hT : T.Finite) : {y | y ∈ Ioo (-c) c ∧ r y ∈ T}.Finite :=
  Set.Finite.of_finite_image (f := r) (hT.subset (by rintro _ ⟨y, hy, rfl⟩; exact hy.2)) (h.mono.injOn.mono fun y hy => hy.1)

/-- **The pulled-back word is measurable.** -/
theorem meas_room {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {E : Set Ω} (hE : MeasurableSet E) (k c : ℝ)
    {V : Ω → Word} (hV : Measurable V) {r : Ω × ℝ → ℝ} (hr : Measurable r) (h : ∀ ω ∈ E, Wl (fun y => r (ω, y)) c) :
    ∃ W : Ω → Word, Measurable W ∧ ∀ ω ∈ E, rw' k (V ω) (fun y => r (ω, y)) c = W ω := by
  have hI : MeasurableSet {x : Ω × ℝ | x.2 ∈ Ioo (-c) c} := measurable_snd measurableSet_Ioo
  have hG : ∀ j, MeasurableSet {x : Ω × ℝ | (x.1 ∈ E ∧ x.2 ∈ Ioo (-c) c) ∧ N42_1Fin.bq V j x.1 ∧ r x = N42_1Fin.bp V j x.1} := fun j =>
    ((measurable_fst hE).inter hI).inter ((measurable_fst (N42_1Fin.measurableSet_bq hV j)).inter
      (measurableSet_eq_fun hr ((N42_1Fin.measurable_bp hV j).comp measurable_fst)))
  have hex := fun j => N7_3Fin.exists_of_graph (hG j) fun ω v v' hv hv' =>
    (h ω hv.1.1).mono.injOn hv.1.2 hv'.1.2 (hv.2.2.trans hv'.2.2.symm)
  choose g hg hgs using hex
  refine N62_7Fin.Rnd.word (E := E) (B := fun ω => roomSteps k (V ω) (fun y => r (ω, y)) c) ⟨fun ω hω => (h ω hω).valid k _,
    ⟨fun x => if x.2 ∈ Ioo (-c) c then (V x.1).heights k (r x) else 0,
      Measurable.ite hI (N42_1Fin.measurable_heights (hV.comp measurable_fst) k hr) measurable_const, fun ω _ t => rfl⟩,
    ⟨fun j => Nat.casesOn j (fun _ => c) fun j => Nat.casesOn j (fun _ => -c) fun j => g j,
     fun j => Nat.casesOn j univ fun j => Nat.casesOn j univ fun j =>
      {ω | (ω, g j ω) ∈ {x : Ω × ℝ | (x.1 ∈ E ∧ x.2 ∈ Ioo (-c) c) ∧ N42_1Fin.bq V j x.1 ∧ r x = N42_1Fin.bp V j x.1}}, ?_, ?_, ?_⟩⟩ hE k
  · rintro (_ | _ | j)
    · exact measurable_const
    · exact measurable_const
    · exact hg j
  · rintro (_ | _ | j)
    · exact MeasurableSet.univ
    · exact MeasurableSet.univ
    · exact (measurable_id.prodMk (hg j)) (hG j)
  · intro ω hω y
    rw [(h ω hω).mem]
    constructor
    · rintro (h1 | h1 | ⟨h1, h2⟩)
      · exact ⟨0, trivial, h1.symm⟩
      · exact ⟨1, trivial, h1.symm⟩
      · obtain ⟨j, h3, h4⟩ := (N42_1Fin.mem_breaks_iff ω _).1 h2
        have h5 : (ω, y) ∈ {x : Ω × ℝ | (x.1 ∈ E ∧ x.2 ∈ Ioo (-c) c) ∧ N42_1Fin.bq V j x.1 ∧ r x = N42_1Fin.bp V j x.1} :=
          ⟨⟨hω, h1⟩, h3, h4.symm⟩
        have h6 := hgs j ω y h5
        exact ⟨j+2, by rw [h6] at h5; exact h5, h6.symm⟩
    · rintro ⟨_ | _ | j, h1, h2⟩
      · exact .inl h2.symm
      · exact .inr (.inl h2.symm)
      · have h3 : g j ω = y := h2
        have h1 : (ω, g j ω) ∈ {x : Ω × ℝ | (x.1 ∈ E ∧ x.2 ∈ Ioo (-c) c) ∧ N42_1Fin.bq V j x.1 ∧ r x = N42_1Fin.bp V j x.1} := h1
        rw [h3] at h1
        exact .inr (.inr ⟨h1.1.2, (N42_1Fin.mem_breaks_iff ω _).2 ⟨j, h1.2.1, h1.2.2.symm⟩⟩)

end IGBlueprint.Lib.N63_6Fin
