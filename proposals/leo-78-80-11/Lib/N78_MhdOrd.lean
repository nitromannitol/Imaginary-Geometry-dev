import IGBlueprint.Lib.N78_MhdDef
import IGBlueprint.Lib.N79_1RulPasTop
import IGBlueprint.Lib.N79_1RulStyLan
import IGBlueprint.Lib.N78_2Support

/-!
# Node 78.1, `flowPart_misses`: what the order of a pair says about the held line

`Both`: the two lines of an ordered pair as arms. `separated_of`, `tame_of`: the marks are separated, and the held line is tame in the sense
of 79.1, so that `exists_stage` applies.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mhd

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N79_1RulHld (Arm Tame arm_of forbidden)
open IGBlueprint.Lib.N79_1Cross (ext)

variable {I : AnnularCut} {X A B : Curve} {e e' M Y Y' : ℝ}

theorem turn_pos : 0 < fullTurn := by unfold fullTurn; positivity

/-- Below its beginning the left edge is below an arm. -/
theorem base_down (P : Arm A e M Y) {y : ℝ} (hy : y < e) (h : pt ((y : ℂ) * Complex.I) ∉ A.trace) :
    (y : ℂ) * Complex.I ∈ downSet (ext A) := by
  have off : ∀ z : ℂ, z.re ≤ 0 → z.im = y → z ∉ range (ext A) := by
    intro z h1 h2 h3
    rcases P.range_iff.1 h3 with h4 | h4 | h4
    · linarith [h4.2]
    · obtain ⟨t, ht, h5⟩ := h4
      have h6 := (P.re t ht).1
      rw [h5] at h6
      have h7 : z.re = 0 := le_antisymm h1 h6
      exact h ⟨t, ht, by rw [h5]; exact congrArg pt (Complex.ext (by simp [h7]) (by simp [h2]))⟩
    · linarith [h4.1, P.wide]
  have hV : IsPreconnected {z : ℂ | z.re ≤ 0 ∧ z.im = y} :=
    (((convex_halfSpace_re_le 0).inter (convex_hyperplane Complex.imLm.isLinear y))).isPreconnected
  have h0 : ((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ downSet (ext A) := P.proper.mem_downSet_of_ray fun t ht h3 => by
    rcases P.range_iff.1 h3 with h4 | h4 | h4
    · have := h4.2; simp at this; linarith
    · obtain ⟨s, hs, h5⟩ := h4
      have h6 := (P.re s hs).1
      rw [h5] at h6
      have h6 : (0 : ℝ) ≤ (((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I - (t : ℂ) * Complex.I).re := h6
      simp at h6; linarith
    · have := h4.1; simp at this; linarith [P.wide]
  rcases IGBlueprint.Piece.side_of_preconnected P.proper hV (fun z hz => off z hz.1 hz.2) with h1 | h1
  · exact absurd h0 (Set.disjoint_left.1 P.proper.sides'.2.2.1 (h1 ⟨by simp, by simp⟩))
  · exact h1 ⟨by simp, by simp⟩

/-- Above its beginning the left edge is above an arm. -/
theorem base_up (P : Arm A e M Y) {y : ℝ} (hy : e < y) (h : pt ((y : ℂ) * Complex.I) ∉ A.trace) :
    (y : ℂ) * Complex.I ∈ upSet (ext A) := by
  have off : ∀ z : ℂ, z.re ≤ 0 → z.im = y → z ∉ range (ext A) := by
    intro z h1 h2 h3
    rcases P.range_iff.1 h3 with h4 | h4 | h4
    · linarith [h4.2]
    · obtain ⟨t, ht, h5⟩ := h4
      have h6 := (P.re t ht).1
      rw [h5] at h6
      have h7 : z.re = 0 := le_antisymm h1 h6
      exact h ⟨t, ht, by rw [h5]; exact congrArg pt (Complex.ext (by simp [h7]) (by simp [h2]))⟩
    · linarith [h4.1, P.wide]
  have hV : IsPreconnected {z : ℂ | z.re ≤ 0 ∧ z.im = y} :=
    (((convex_halfSpace_re_le 0).inter (convex_hyperplane Complex.imLm.isLinear y))).isPreconnected
  have h0 : ((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ upSet (ext A) := P.proper.mem_upSet_of_ray fun t ht h3 => by
    rcases P.range_iff.1 h3 with h4 | h4 | h4
    · have := h4.2; simp at this; linarith
    · obtain ⟨s, hs, h5⟩ := h4
      have h6 := (P.re s hs).1
      rw [h5] at h6
      have h6 : (0 : ℝ) ≤ (((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I + (t : ℂ) * Complex.I).re := h6
      simp at h6; linarith
    · have := h4.1; simp at this; linarith [P.wide]
  rcases IGBlueprint.Piece.side_of_preconnected P.proper hV (fun z hz => off z hz.1 hz.2) with h1 | h1
  · exact h1 ⟨by simp, by simp⟩
  · exact absurd (h1 ⟨by simp, by simp⟩) (Set.disjoint_left.1 P.proper.sides'.2.2.1 h0)

/-- The closed strip without the pole. -/
theorem closed_strip (hm : 0 < I.modulus) {x : Sph} (hx : x ∈ closure I.strip) (hp : x ≠ pole) :
    ∃ z : ℂ, x = pt z ∧ z.re ∈ Icc 0 I.modulus := by
  obtain ⟨z, rfl⟩ := N79_1RulHld.exists_pt hp
  refine ⟨z, rfl, ?_⟩
  have h : z ∈ closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := N79_1RulHld.closure_pt.1 hx
  have hc : IsClosed {z : ℂ | z.re ∈ Icc 0 I.modulus} := isClosed_Icc.preimage Complex.continuous_re
  have hs : {z : ℂ | z.re ∈ Ioo 0 I.modulus} ⊆ {z : ℂ | z.re ∈ Icc 0 I.modulus} := fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩
  exact closure_minimal hs hc h

theorem trace_strip (hm : 0 < I.modulus) (h : A.trace ⊆ closure I.strip) (hp : pole ∉ A.trace) :
    A.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge := by
  intro x hx
  obtain ⟨z, rfl, h1, h2⟩ := closed_strip hm (h hx) (fun h' => hp (h' ▸ hx))
  rcases h1.eq_or_lt with h1 | h1
  · exact Or.inl (Or.inr ⟨z, h1.symm, rfl⟩)
  rcases h2.eq_or_lt with h2 | h2
  · exact Or.inr ⟨z, h2, rfl⟩
  · exact Or.inl (Or.inl ⟨z, ⟨h1, h2⟩, rfl⟩)

/-- Both lines of an ordered pair are arms. -/
theorem arms_of (hm : 0 < I.modulus) (o : I.ordered (X, A)) :
    Arm X I.driver I.modulus (value X.finish).im ∧ Arm A I.force I.modulus (value A.finish).im := by
  obtain ⟨p1, p2⟩ := IGBlueprint.Piece.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ X A
      ⟨(o.1 false).1, (o.1 false).2.1, (o.1 false).2.2.1, (o.1 false).2.2.2.1⟩
      ⟨(o.1 true).1, (o.1 true).2.1, (o.1 true).2.2.1, (o.1 true).2.2.2.1⟩
      (fun j => ⟨(o.2.2 j).1, (o.2.2 j).2.1⟩)
  obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 false
  obtain ⟨r1, r2, r3, r4, r5, -⟩ := o.1 true
  exact ⟨arm_of (s := false) hm q1 q2 q3 q5 (trace_strip hm q4 p1), arm_of (s := true) hm r1 r2 r3 r5 (trace_strip hm r4 p2)⟩

/-- Lines with the same left ray share it. -/
theorem shared_of_left {a b : Passage} (ha : a.I = univ) (hb : b.I = univ) (h : ∀ t ≤ 0, a.pos t = b.pos t) : a.sharedAny b := by
  refine ⟨-2, by rw [ha]; trivial, -1, by rw [ha]; trivial, -2, by rw [hb]; trivial, -1, by rw [hb]; trivial, by norm_num, by norm_num, ?_⟩
  unfold Passage.piece
  refine N17_2Chart.ofFun_congr fun x => congrArg pt (h _ ?_)
  have := x.2.2
  linarith

/-- **The marks of an ordered pair are separated.** -/
theorem separated_of (hI : I.marked) (o : I.ordered (X, A)) : I.separated := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨P, Q⟩ := arms_of hm o
  obtain ⟨h1, h2⟩ := hI.2.2.2.2.2.2.1
  obtain ⟨-, -, n1, n2⟩ := o.2.2 0
  refine ⟨lt_of_le_of_ne h1 fun h => n1 (shared_of_left rfl rfl fun t ht => ?_), lt_of_le_of_ne h2 fun h => n2 (shared_of_left rfl rfl fun t ht => ?_)⟩
  · show deck 0 (ext X t) = deck 0 (ext A t)
    rw [P.ext_left ht, Q.ext_left ht, show I.force = I.driver by linarith]
  · show deck 0 (ext A t) = deck (0 + 1) (ext X t)
    rw [P.ext_left ht, Q.ext_left ht, show I.force = I.driver + fullTurn by linarith]
    simp only [deck]; push_cast; ring

theorem lower_trans {a b c : Passage} (hb : closure b.below ⊆ closure c.below) (hb' : closure b.above ⊆ closure a.above)
    (h : a.lower b) (h' : b.lower c) : a.lower c :=
  ⟨h.1.trans h'.1, h'.2.1.trans h.2.1, h.2.2.1.trans hb, h'.2.2.2.trans hb'⟩

theorem lower_two {a b c : Passage} (h : a.lower b) (h' : b.lower c) : a.lower c :=
  lower_trans (closure_mono h'.1) (closure_mono h.2.1) h h'

theorem translate_zero (a : Passage) : a.translate 0 = a := by
  unfold Passage.translate
  have : (deck 0 ∘ a.pos) = a.pos := funext fun t => by simp [deck]
  rw [this]

/-- A point of the left edge on an arm that is not a point of the openTrace, is the beginning. -/
theorem base_open (P : Arm A e M Y) {y : ℝ} (h : pt ((y : ℂ) * Complex.I) ∈ A.trace) (h' : pt ((y : ℂ) * Complex.I) ∉ A.openTrace) : y = e := by
  obtain ⟨t, ht, he⟩ := h
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    have h1 : pt ((e : ℂ) * Complex.I) = pt ((y : ℂ) * Complex.I) := P.start.symm.trans he
    have h2 := congrArg Complex.im (N79_1RulHld.pt_emb.injective h1)
    simpa using h2.symm
  rcases ht.2.eq_or_lt with h1 | h1
  · subst h1
    have h1 : pt ((M : ℂ) + (Y : ℂ) * Complex.I) = pt ((y : ℂ) * Complex.I) := P.finish.symm.trans he
    have h2 := congrArg Complex.re (N79_1RulHld.pt_emb.injective h1)
    simp at h2; linarith [P.wide]
  · exact absurd ⟨t, ⟨h0, h1⟩, he⟩ h'

/-- **The held line of an ordered pair is tame**, the first line held. -/
theorem tame_first (o : I.ordered (A, X)) : Tame I A true := by
  refine ⟨?_, fun y hy h => ?_⟩
  · have := lower_two (o.2.2 0).1 (o.2.2 0).2.1
    rwa [translate_zero, zero_add] at this
  · simp only [forbidden, ite_true] at hy
    refine Set.disjoint_left.1 o.2.1 ⟨h, fun h' => hy.2 ?_⟩ ⟨_, ⟨y, hy.1, rfl⟩, rfl⟩
    have h1 : pt ((y : ℂ) * Complex.I) = pt ((I.driver : ℂ) * Complex.I) := (mem_singleton_iff.1 h').trans (o.1 false).2.1
    have h2 := congrArg Complex.im (N79_1RulHld.pt_emb.injective h1)
    simpa using h2

/-- **The held line of an ordered pair is tame**, the second line held. -/
theorem tame_second (hI : I.marked) (o : I.ordered (X, A)) : Tame I A false := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨P, Q⟩ := arms_of hm o
  obtain ⟨s1, s2⟩ := separated_of hI o
  have tp := turn_pos
  have st : ∀ (j : ℤ) (s : Bool), pt (((if s then I.force else I.driver : ℝ) + fullTurn * j : ℝ) * Complex.I) ∈ A.trace →
      (if s then I.force else I.driver : ℝ) + fullTurn * j = I.force := fun j s h => by
    refine base_open Q h fun h' => (o.1 true).2.2.2.2.2 j s ?_
    have e1 : deck j (value (I.start s)) = (((if s then I.force else I.driver : ℝ) + fullTurn * j : ℝ) : ℂ) * Complex.I := by
      show deck j ((if s then I.force else I.driver : ℝ) * Complex.I) = _
      simp only [deck]; push_cast; ring
    rw [e1]; exact h'
  have offX : ∀ y ∈ Icc (I.force - fullTurn) I.force, y ≠ I.driver → pt ((y : ℂ) * Complex.I) ∉ X.trace := fun y hy hne h => by
    refine Set.disjoint_left.1 o.2.1 ⟨h, fun h' => hne ?_⟩ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have h1 : pt ((y : ℂ) * Complex.I) = pt ((I.driver : ℂ) * Complex.I) := (mem_singleton_iff.1 h').trans (o.1 false).2.1
    simpa using congrArg Complex.im (N79_1RulHld.pt_emb.injective h1)
  obtain ⟨l1, l2, -, -⟩ := o.2.2 0
  refine ⟨?_, fun y hy h => ?_⟩
  · have := lower_two l2 (o.2.2 (0 + 1)).1
    rwa [translate_zero, zero_add] at this
  · have hyA : (y : ℂ) * Complex.I ∈ range (ext A) := Q.range_iff.2 (Or.inr (Or.inl h))
    simp only [forbidden, Bool.false_eq_true, ite_false] at hy
    rcases hy with hy | hy
    · have hne : y ≠ I.driver := fun h1 => by
        have := st 0 false (by simpa [← h1] using h)
        simp at this; linarith
      have h1 := base_down P (lt_of_le_of_ne hy.2 hne) (offX y ⟨hy.1, by linarith [hy.2]⟩ hne)
      rw [translate_zero, translate_zero] at l1
      exact (mem_closure_upSet P.proper).1 (l1.2.2.2 hyA) h1
    · have hne : y ≠ I.driver + fullTurn := fun h1 => by
        have := st 1 false (by simpa [← h1] using h)
        simp at this; linarith
      have hne' : y ≠ I.force + fullTurn := fun h1 => by
        have := st 1 true (by simpa [← h1] using h)
        simp at this; linarith
      have hlt : I.driver + fullTurn < y := lt_of_le_of_ne hy.1 (Ne.symm hne)
      have P' := P.shift 1
      have h1 : (y : ℂ) * Complex.I ∈ upSet (ext (AnnularCut.liftShift X 1)) := by
        refine base_up P' (by push_cast; linarith) fun h2 => ?_
        rw [N79_1Rul.shift_trace] at h2
        obtain ⟨x, hx, hx'⟩ := h2
        obtain ⟨w, rfl⟩ := N79_1RulHld.exists_pt (fun h => P.pole (h ▸ hx) : x ≠ pole)
        have h5 : deck 1 w = (y : ℂ) * Complex.I := N79_1RulHld.pt_emb.injective hx'
        have h6 : w = ((y - fullTurn : ℝ) : ℂ) * Complex.I := by
          have : w = deck 1 w - fullTurn * Complex.I := by simp [deck]
          rw [this, h5]; push_cast; ring
        exact offX (y - fullTurn) ⟨by linarith, by linarith [hy.2]⟩ (by intro h; exact hne (by linarith)) (h6 ▸ hx)
      rw [N79_1RulHld.up_congr (P.range_shift 1)] at h1
      rw [translate_zero, zero_add] at l2
      have h2 : ProperLine (deck 1 ∘ ext X) := N29_2.properLine_deck P.proper 1
      exact (mem_closure_downSet h2).1 (l2.2.2.1 hyA) h1

end IGBlueprint.Lib.N78_Mhd
