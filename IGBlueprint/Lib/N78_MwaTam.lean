import IGBlueprint.Lib.N78_MokCnt
import IGBlueprint.Lib.N79_1RulPasTop
import IGBlueprint.Lib.N79_1RulStyLan
import IGBlueprint.Lib.N77_2FinCor
import IGBlueprint.Lib.N78_TrlFinLft

/-!
# Node 78.1, `GlueStep`: the two neighbours of the partner

`lo`, `hi`: the two copies of the held line on both sides of the partner. `Partner I A s B`: what `AnnularCut.ordered` asks of `B` alone, with
`lo` and `hi` only. `partner_of`, `ordered_of`: the two directions. `tame_of`: the held line is tame.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mwa
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mok
open IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Gap)

attribute [-instance] IGBlueprint.curveTopology

/-- **A held line with an ordered partner is tame.** The proof is that of `N78_Mok.full_countable`. -/
theorem tame_of {I : AnnularCut} (hI : I.marked) (hs : I.separated) {A X : Curve} {s : Bool}
    (o : I.ordered (if s then (A, X) else (X, A))) : Tame I A s := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hd : 0 < I.force - I.driver := hs.1
  have h2π : 0 < fullTurn := by unfold fullTurn; positivity
  have hpole := Root782.ordered_no_pole I _ o
  cases s
  · have o : I.ordered (X, A) := o
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := o.1 true
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := o.1 false
    simp only [ite_true, Bool.false_eq_true, ite_false] at a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
    have hA := strip_sub hm a4 hpole.2
    have PA := arm_of hm a1 a2 a3 a5 hA
    have PX := arm_of hm b1 b2 b3 b5 (strip_sub hm b4 hpole.1)
    simp only [ite_true, Bool.false_eq_true, ite_false] at PA PX
    have h0 := o.2.2 0
    have l1 : Below (ext X) (ext A) := by
      have h3 := h0.1
      have e : ∀ B : Curve, ((I.extendedLine B).translate 0).pos = ext B := fun B => by
        funext t; show deck 0 _ = _; simp only [deck, Int.cast_zero, mul_zero, zero_mul, add_zero]; rfl
      have h4 : downSet ((I.extendedLine X).translate 0).pos ⊆ downSet ((I.extendedLine A).translate 0).pos ∧
        upSet ((I.extendedLine A).translate 0).pos ⊆ upSet ((I.extendedLine X).translate 0).pos := ⟨h3.1, h3.2.1⟩
      rw [e, e] at h4; exact h4
    have l2 : Below (ext A) (deck 1 ∘ ext X) := by
      have h3 := h0.2.1
      have e : ((I.extendedLine A).translate 0).pos = ext A := by
        funext t; show deck 0 _ = _; simp only [deck, Int.cast_zero, mul_zero, zero_mul, add_zero]; rfl
      have h4 : downSet ((I.extendedLine A).translate 0).pos ⊆ downSet (deck (0 + 1) ∘ ext X) ∧
        upSet (deck (0 + 1) ∘ ext X) ⊆ upSet ((I.extendedLine A).translate 0).pos := ⟨h3.1, h3.2.1⟩
      rw [e] at h4; exact h4
    have l3 : Below (deck 1 ∘ ext X) (deck 1 ∘ ext A) := ⟨(o.2.2 1).1.1, (o.2.2 1).1.2.1⟩
    have hst : ∀ (j : ℤ) (y : ℝ), y = I.driver + fullTurn * j → pt ((y : ℂ) * Complex.I) ∉ A.trace := fun j y hy h => by
      have e : deck j (value (I.start false)) = (y : ℂ) * Complex.I := by
        rw [hy]; show (I.driver : ℂ) * Complex.I + _ = _; push_cast; ring
      refine not_start hm a2 a3 a6 j false ?_ (by rw [e]; simp) (by rw [e]; exact h)
      rw [e]; intro h5
      have h6 : (y : ℂ) * Complex.I = (I.force : ℂ) * Complex.I := OnePoint.coe_injective h5
      have h7 : y = I.force := by simpa using congrArg Complex.im h6
      have h8 := hs.2
      have h9 : fullTurn * (j : ℝ) = I.force - I.driver := by linarith
      rcases le_or_gt j 0 with h10 | h10
      · have : (j : ℝ) ≤ 0 := by exact_mod_cast h10
        nlinarith
      · have : (1 : ℝ) ≤ j := by exact_mod_cast h10
        nlinarith
    refine ⟨⟨(l2.trans l3).1, (l2.trans l3).2, ?_, ?_⟩, ?_⟩
    · exact ((o.2.2 0).2.1.2.2.1.trans (closure_mono l3.1)) |> fun h => by
        have e : ((I.extendedLine A).translate 0).pos = ext A := by
          funext t; show deck 0 _ = _; simp only [deck, Int.cast_zero, mul_zero, zero_mul, add_zero]; rfl
        have h' : range ((I.extendedLine A).translate 0).pos ⊆ closure (downSet (deck 1 ∘ ext A)) := h
        rw [e] at h'; exact h'
    · have h3 : range (deck 1 ∘ ext A) ⊆ closure (upSet (deck 1 ∘ ext X)) := (o.2.2 1).1.2.2.2
      exact h3.trans (closure_mono l2.2)
    · rintro y (hy | hy) hyA
      · have h3 : y ≠ I.driver := fun h => hst 0 y (by simp [h]) hyA
        have h4 : pt ((y : ℂ) * Complex.I) ∉ X.trace := fun h => by
          refine disjoint_left.1 o.2.1 ⟨h, fun h5 => h3 ?_⟩ ⟨_, ⟨y, ⟨hy.1, by linarith [hy.2]⟩, rfl⟩, rfl⟩
          have h6 : (y : ℂ) * Complex.I = (I.driver : ℂ) * Complex.I := OnePoint.coe_injective ((show _ = X.start from h5).trans b2)
          simpa using congrArg Complex.im h6
        obtain ⟨t, ht⟩ := PA.range_iff.2 (Or.inr (Or.inl hyA))
        exact l1.up PA.proper t (ht ▸ arm_down PX (lt_of_le_of_ne hy.2 h3) h4)
      · have h3 : y ≠ I.driver + fullTurn := fun h => hst 1 y (by simp [h]) hyA
        have h4 : pt ((y : ℂ) * Complex.I) ∉ (AnnularCut.liftShift X 1).trace := fun h => by
          rw [shift_trace] at h
          obtain ⟨x, hx, hx'⟩ := h
          obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 (fun h => hpole.1 (h ▸ hx) : x ≠ pole)
          have h5 : deck 1 w = (y : ℂ) * Complex.I := OnePoint.coe_injective hx'
          have h6 : w = ((y - fullTurn : ℝ) : ℂ) * Complex.I := by
            have : w = deck 1 w - fullTurn * Complex.I := by simp [deck]
            rw [this, h5]; push_cast; ring
          refine disjoint_left.1 o.2.1 ⟨hx, fun h7 => h3 ?_⟩ ⟨_, ⟨y - fullTurn, ⟨by linarith [hy.1, hs.2], by linarith [hy.2]⟩, rfl⟩, by rw [h6]; rfl⟩
          have h8 : w = (I.driver : ℂ) * Complex.I := OnePoint.coe_injective ((show _ = X.start from h7).trans b2)
          rw [h6] at h8
          have : y - fullTurn = I.driver := by simpa using congrArg Complex.im h8
          linarith
        have PX' := PX.shift 1
        have h5 := arm_up PX' (y := y) (lt_of_le_of_ne (by push_cast; linarith [hy.1]) (by push_cast; rw [mul_one]; exact h3.symm)) h4
        rw [up_congr (PX.range_shift 1)] at h5
        obtain ⟨t, ht⟩ := PA.range_iff.2 (Or.inr (Or.inl hyA))
        exact (N29_5Fin.range_notMem_sides PA.proper t).1 (ht ▸ l2.2 h5)
  · have o : I.ordered (A, X) := o
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := o.1 false
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := o.1 true
    simp only [ite_true, Bool.false_eq_true, ite_false] at a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
    have e : ∀ B : Curve, ((I.extendedLine B).translate 0).pos = ext B := fun B => by
      funext t; show deck 0 _ = _; simp only [deck, Int.cast_zero, mul_zero, zero_mul, add_zero]; rfl
    obtain ⟨c1, c2, -, -⟩ := o.2.2 0
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · have h3 : downSet ((I.extendedLine A).translate 0).pos ⊆ downSet (deck 1 ∘ ext A) := c1.1.trans c2.1
      rw [e] at h3; exact h3
    · have h3 : upSet (deck 1 ∘ ext A) ⊆ upSet ((I.extendedLine A).translate 0).pos := c2.2.1.trans c1.2.1
      rw [e] at h3; exact h3
    · have h3 : range ((I.extendedLine A).translate 0).pos ⊆ closure (downSet (deck 1 ∘ ext A)) := c1.2.2.1.trans (closure_mono c2.1)
      rw [e] at h3; exact h3
    · have h3 : range (deck 1 ∘ ext A) ⊆ closure (upSet ((I.extendedLine A).translate 0).pos) := c2.2.2.2.trans (closure_mono c1.2.1)
      rw [e] at h3; exact h3
    · rintro y ⟨hy, hy'⟩ hyA
      refine disjoint_left.1 o.2.1 ⟨hyA, fun h5 => hy' ?_⟩ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have h6 : (y : ℂ) * Complex.I = (I.driver : ℂ) * Complex.I := OnePoint.coe_injective ((show _ = A.start from h5).trans a2)
      show y = I.driver
      simpa using congrArg Complex.im h6


/-- The two copies of the held line next to its partner. -/
def lo (A : Curve) (s : Bool) : ℝ → ℂ := deck (if s then 0 else -1) ∘ ext A
def hi (A : Curve) (s : Bool) : ℝ → ℂ := deck (if s then 1 else 0) ∘ ext A

/-- What is asked of the partner. -/
structure Partner (I : AnnularCut) (A : Curve) (s : Bool) (B : Curve) : Prop where
  simple : B.Simple
  start : B.start = I.start s
  finish : B.finish ∈ I.oneEdge
  strip : B.trace ⊆ closure I.strip
  first : B.firstTime I.oneEdge = 1
  off : ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ B.openTrace
  base : s = false → Disjoint (B.trace \ {B.start}) (pt '' ((fun y : ℝ => y * Complex.I) '' Icc (I.force - fullTurn) I.force))
  b1 : Below (lo A s) (ext B)
  b2 : Below (ext B) (hi A s)
  n1 : ∀ u v : ℝ, u < v → ¬ ext B '' Icc u v ⊆ range (lo A s)
  n2 : ∀ u v : ℝ, u < v → ¬ ext B '' Icc u v ⊆ range (hi A s)

variable {I : AnnularCut} {A X B : Curve} {s : Bool}

/-- The held line is an arm. -/
theorem held_arm (hI : I.marked) (o : I.ordered (if s then (A, X) else (X, A))) :
    A.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge ∧ A.Simple ∧ A.start = I.start (!s) ∧ A.finish ∈ I.oneEdge ∧ A.firstTime I.oneEdge = 1 ∧
      Arm A (if !s then I.force else I.driver) I.modulus (value A.finish).im := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hpole := Root782.ordered_no_pole I _ o
  cases s
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := (show I.ordered (X, A) from o).1 true
    exact ⟨strip_sub hm a4 hpole.2, a1, a2, a3, a5, arm_of hm a1 a2 a3 a5 (strip_sub hm a4 hpole.2)⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := (show I.ordered (A, X) from o).1 false
    exact ⟨strip_sub hm a4 hpole.1, a1, a2, a3, a5, arm_of hm a1 a2 a3 a5 (strip_sub hm a4 hpole.1)⟩

theorem moving_pole (o : I.ordered (if s then (A, X) else (X, A))) : pole ∉ X.trace := by
  have hpole := Root782.ordered_no_pole I _ o
  cases s
  · exact hpole.1
  · exact hpole.2

/-- The partner is an arm. -/
theorem partner_arm (hm : 0 < I.modulus) (h1 : B.Simple) (h2 : B.start = I.start s) (h3 : B.finish ∈ I.oneEdge) (h4 : B.trace ⊆ closure I.strip)
    (h5 : B.firstTime I.oneEdge = 1) (hp : pole ∉ B.trace) : Arm B (if s then I.force else I.driver) I.modulus (value B.finish).im :=
  arm_of hm h1 h2 h3 h5 (strip_sub hm h4 hp)

theorem lo_proper (h : ProperLine (ext A)) : ProperLine (lo A s) := SeedM.proper_deck h _
theorem hi_proper (h : ProperLine (ext A)) : ProperLine (hi A s) := SeedM.proper_deck h _

theorem trans_zero (C : Curve) : ((I.extendedLine C).translate 0).pos = ext C := by
  funext t; show deck 0 _ = _; simp only [deck, Int.cast_zero, mul_zero, zero_mul, add_zero]; rfl

/-- **The conditions on the partner of an ordered pair.** -/
theorem partner_of (hI : I.marked) (o : I.ordered (if s then (A, X) else (X, A))) : Partner I A s X := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have pA := (held_arm hI o).2.2.2.2.2.proper
  have hp := moving_pole o
  have key : ∀ {f g : Passage}, ProperLine f.pos → ProperLine g.pos → f.I = univ → g.I = univ → ¬ f.sharedAny g →
      (∀ u v : ℝ, u < v → ¬ f.pos '' Icc u v ⊆ range g.pos) ∧ ∀ u v : ℝ, u < v → ¬ g.pos '' Icc u v ⊆ range f.pos := by
    intro f g hf hg If Ig hn
    refine ⟨fun u v huv h => hn (N77_2Fin.shared_of_sub hf hg If Ig huv h), fun u v huv h => ?_⟩
    obtain ⟨u', v', huv', h'⟩ := N77_2Fin.sub_symm hf hg huv h
    exact hn (N77_2Fin.shared_of_sub hf hg If Ig huv' h')
  cases s
  · have o : I.ordered (X, A) := o
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := o.1 false
    simp only [Bool.false_eq_true, ite_false] at b1 b2 b3 b4 b5 b6
    have pX := (partner_arm (s := false) hm b1 b2 b3 b4 b5 hp).proper
    have q := o.2.2 0
    have q' := o.2.2 (-1)
    simp only at q q'
    have e1 : ((I.extendedLine X).translate (-1 + 1)).pos = ext X := by
      rw [show (-1 + 1 : ℤ) = 0 by norm_num]; exact trans_zero X
    have r1 := key (f := (I.extendedLine X).translate 0) (g := (I.extendedLine A).translate 0) (by rw [trans_zero]; exact pX)
      (SeedM.proper_deck pA 0) rfl rfl q.2.2.1
    have r2 := key (f := (I.extendedLine A).translate (-1)) (g := (I.extendedLine X).translate (-1 + 1)) (SeedM.proper_deck pA (-1))
      (by rw [e1]; exact pX) rfl rfl q'.2.2.2
    rw [trans_zero X] at r1
    rw [e1] at r2
    have c1 : Below ((I.extendedLine X).translate 0).pos (hi A false) := ⟨q.1.1, q.1.2.1⟩
    have c2 : Below (lo A false) ((I.extendedLine X).translate (-1 + 1)).pos := ⟨q'.2.1.1, q'.2.1.2.1⟩
    rw [trans_zero X] at c1
    rw [e1] at c2
    exact ⟨b1, b2, b3, b4, b5, b6, fun _ => o.2.1, c2, c1, r2.2, r1.1⟩
  · have o : I.ordered (A, X) := o
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := o.1 true
    simp only [ite_true] at b1 b2 b3 b4 b5 b6
    have pX := (partner_arm (s := true) hm b1 b2 b3 b4 b5 hp).proper
    have q := o.2.2 0
    simp only at q
    have r1 := key (f := (I.extendedLine A).translate 0) (g := (I.extendedLine X).translate 0) (SeedM.proper_deck pA 0)
      (by rw [trans_zero]; exact pX) rfl rfl q.2.2.1
    have r2 := key (f := (I.extendedLine X).translate 0) (g := (I.extendedLine A).translate (0 + 1)) (by rw [trans_zero]; exact pX)
      (SeedM.proper_deck pA (0 + 1)) rfl rfl q.2.2.2
    rw [trans_zero X] at r1 r2
    have c1 : Below (lo A true) ((I.extendedLine X).translate 0).pos := ⟨q.1.1, q.1.2.1⟩
    have c2 : Below ((I.extendedLine X).translate 0).pos (hi A true) := ⟨q.2.1.1, q.2.1.2.1⟩
    rw [trans_zero X] at c1 c2
    exact ⟨b1, b2, b3, b4, b5, b6, fun h => absurd h (by decide), c1, c2, r1.2, r2.1⟩

/-- Order and common arcs of two translates. -/
theorem shifted {x y : ℝ → ℂ} {P Q : Passage} (hx : ProperLine x) (hy : ProperLine y) (j : ℤ) (hP : P.pos = deck j ∘ x) (hQ : Q.pos = deck j ∘ y)
    (hb : Below x y) (hn : ∀ u v : ℝ, u < v → ¬ x '' Icc u v ⊆ range y) : P.lower Q ∧ ¬ P.sharedAny Q := by
  have pP : ProperLine P.pos := hP ▸ SeedM.proper_deck hx j
  have pQ : ProperLine Q.pos := hQ ▸ SeedM.proper_deck hy j
  have b : Below P.pos Q.pos := by rw [hP, hQ]; exact SeedM.below_trans hx hy hb j
  obtain ⟨c1, c2⟩ := N77_2Fin.sides_closure pP pQ b
  refine ⟨⟨b.1, b.2, c1, c2⟩, N77_2Fin.not_shared pP.cont pQ.cont fun u v huv h => hn u v huv ?_⟩
  rw [hP, hQ, SeedM.sub_trans] at h
  exact h

/-- **The conditions suffice.** -/
theorem ordered_of (hI : I.marked) (o : I.ordered (if s then (A, X) else (X, A))) (P : Partner I A s B) (hp : pole ∉ B.trace) :
    I.ordered (if s then (A, B) else (B, A)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have pA := (held_arm hI o).2.2.2.2.2.proper
  have pB := (partner_arm hm P.simple P.start P.finish P.strip P.first hp).proper
  have n1' : ∀ u v : ℝ, u < v → ¬ lo A s '' Icc u v ⊆ range (ext B) := fun u v huv h => by
    obtain ⟨u', v', huv', h'⟩ := N77_2Fin.sub_symm pB (lo_proper pA) huv h
    exact P.n1 u' v' huv' h'
  have dd : ∀ (m n : ℤ) (f : ℝ → ℂ), deck m ∘ deck n ∘ f = deck (m + n) ∘ f := SeedM.deck_comp
  cases s
  · have o : I.ordered (X, A) := o
    refine ⟨fun e => ?_, P.base rfl, fun j => ?_⟩
    · cases e
      · exact ⟨P.simple, P.start, P.finish, P.strip, P.first, P.off⟩
      · exact o.1 true
    · have r1 := shifted (P := (I.extendedLine B).translate j) (Q := (I.extendedLine A).translate j) pB (hi_proper pA) j rfl
        (by show _ = deck j ∘ deck 0 ∘ ext A; rw [dd, add_zero]; rfl) P.b2 P.n2
      have r2 := shifted (P := (I.extendedLine A).translate j) (Q := (I.extendedLine B).translate (j + 1)) (lo_proper pA) pB (j + 1)
        (by show _ = deck (j + 1) ∘ deck (-1) ∘ ext A; rw [dd, add_neg_cancel_right]; rfl) rfl P.b1 n1'
      exact ⟨r1.1, r2.1, r1.2, r2.2⟩
  · have o : I.ordered (A, X) := o
    refine ⟨fun e => ?_, o.2.1, fun j => ?_⟩
    · cases e
      · exact o.1 false
      · exact ⟨P.simple, P.start, P.finish, P.strip, P.first, P.off⟩
    · have r1 := shifted (P := (I.extendedLine A).translate j) (Q := (I.extendedLine B).translate j) (lo_proper pA) pB j
        (by show _ = deck j ∘ deck 0 ∘ ext A; rw [dd, add_zero]; rfl) rfl P.b1 n1'
      have r2 := shifted (P := (I.extendedLine B).translate j) (Q := (I.extendedLine A).translate (j + 1)) pB (hi_proper pA) j rfl
        (by show _ = deck j ∘ deck 1 ∘ ext A; rw [dd]; rfl) P.b2 P.n2
      exact ⟨r1.1, r2.1, r1.2, r2.2⟩

end IGBlueprint.Lib.N78_Mwa
