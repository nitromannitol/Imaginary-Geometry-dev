import IGBlueprint.Lib.N78_MokTxt
import IGBlueprint.Lib.N79_1RulHldDet

/-!
# Node 78.1, one cut: the complete chambers of a held line are countable

`full_countable`: for a held line with an ordered partner (`N79_1Rul.hold_of_tame`). The line misses the forbidden parts of the left edge, since the
partner misses them and separates.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mok
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)

attribute [-instance] IGBlueprint.curveTopology

section Arm
variable {A : Curve} {e M Y : ℝ} (P : Arm A e M Y)
include P

theorem arm_seg {y : ℝ} (hy : y ≠ e) (hn : pt ((y : ℂ) * Complex.I) ∉ A.trace) :
    Disjoint ((fun s : ℝ => (s : ℂ) + (y : ℂ) * Complex.I) '' Icc (-1) 0) (range (ext A)) := by
  rw [disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ r
  rcases P.range_iff.1 r with ⟨-, h⟩ | h | ⟨h, -⟩
  · exact hy (by simpa using h)
  · rcases hs.2.eq_or_lt with h0 | h0
    · exact hn (by simpa [h0] using h)
    · obtain ⟨t, ht, h1⟩ := h
      have := (P.re t ht).1
      rw [h1] at this
      have h2 : (0 : ℝ) ≤ ((s : ℂ) + (y : ℂ) * Complex.I).re := this
      simp at h2; linarith
  · simp at h; linarith [P.wide, hs.2]

theorem arm_ray {t : ℝ} (r : ((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I ∈ range (ext A)) : t = e := by
  rcases P.range_iff.1 r with ⟨-, h⟩ | ⟨u, hu, h1⟩ | ⟨h, -⟩
  · simpa using h
  · have := (P.re u hu).1
    rw [h1] at this
    have h2 : (0 : ℝ) ≤ (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := this
    simp at h2; linarith
  · simp at h; linarith [P.wide]

/-- A point of the left edge above the start and off the line is above the line. -/
theorem arm_up {y : ℝ} (hy : e < y) (hn : pt ((y : ℂ) * Complex.I) ∉ A.trace) : (y : ℂ) * Complex.I ∈ upSet (ext A) := by
  refine Root782.side_up P.proper (isPreconnected_Icc.image _ (by fun_prop)) (arm_seg P hy.ne' hn) (z := ((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
    ⟨-1, ⟨le_rfl, by norm_num⟩, rfl⟩ (P.proper.mem_upSet_of_ray fun t ht r => ?_) ⟨0, ⟨by norm_num, le_rfl⟩, by simp⟩
  have := arm_ray P (t := y + t) (by convert r using 1; push_cast; ring)
  linarith

/-- A point of the left edge below the start and off the line is below the line. -/
theorem arm_down {y : ℝ} (hy : y < e) (hn : pt ((y : ℂ) * Complex.I) ∉ A.trace) : (y : ℂ) * Complex.I ∈ downSet (ext A) := by
  refine Root782.side_down P.proper (isPreconnected_Icc.image _ (by fun_prop)) (arm_seg P hy.ne hn) (z := ((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
    ⟨-1, ⟨le_rfl, by norm_num⟩, rfl⟩ (P.proper.mem_downSet_of_ray fun t ht r => ?_) ⟨0, ⟨by norm_num, le_rfl⟩, by simp⟩
  have := arm_ray P (t := y - t) (by convert r using 1; push_cast; ring)
  linarith

end Arm

theorem strip_sub {I : AnnularCut} (hm : 0 < I.modulus) {A : Curve} (h : A.trace ⊆ closure I.strip) (hp : pole ∉ A.trace) :
    A.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge := by
  have hc : IsClosed {z : ℂ | z.re ∈ Icc 0 I.modulus} := isClosed_Icc.preimage Complex.continuous_re
  have h1 : closure I.strip ⊆ insert pole (pt '' {z : ℂ | z.re ∈ Icc 0 I.modulus}) :=
    closure_minimal (fun x hx => Or.inr (image_mono (preimage_mono (f := Complex.re) (Ioo_subset_Icc_self (a := 0) (b := I.modulus))) hx)) (N5_2Fin.isClosed_insert_pole hc)
  intro x hx
  rcases h1 (h hx) with rfl | ⟨z, hz, rfl⟩
  · exact absurd hx hp
  rcases hz.1.eq_or_lt with h2 | h2
  · exact Or.inl (Or.inr ⟨z, h2.symm, rfl⟩)
  rcases hz.2.eq_or_lt with h3 | h3
  · exact Or.inr ⟨z, h3, rfl⟩
  · exact Or.inl (Or.inl ⟨z, ⟨h2, h3⟩, rfl⟩)

theorem not_start {I : AnnularCut} {A : Curve} {s : Bool} (hm : 0 < I.modulus) (h : A.start = I.start s) (hf : A.finish ∈ I.oneEdge)
    (ho : ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ A.openTrace) (j : ℤ) (e : Bool)
    (hne : pt (deck j (value (I.start e))) ≠ I.start s) (hre : (deck j (value (I.start e))).re = 0) :
    pt (deck j (value (I.start e))) ∉ A.trace := by
  rintro ⟨t, ht, h1⟩
  rcases ht.1.eq_or_lt with rfl | h2
  · exact hne (h1.symm.trans h)
  rcases ht.2.eq_or_lt with rfl | h3
  · obtain ⟨z, hz, h4⟩ := hf
    have h5 : z = deck j (value (I.start e)) := OnePoint.coe_injective (h4.trans h1)
    have hz : z.re = I.modulus := hz
    rw [h5, hre] at hz; exact hm.ne hz
  · exact ho j e ⟨t, ⟨h2, h3⟩, h1⟩

/-- **The complete chambers of a held line with an ordered partner are countable.** -/
theorem full_countable {I : AnnularCut} (hI : I.marked) (hs : I.separated) {A X : Curve} {s : Bool}
    (o : I.ordered (if s then (A, X) else (X, A))) : (full I A s).Countable := by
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
    refine (hold_of_tame (second := false) hm hs a1 a2 a3 a5 hA ⟨⟨(l2.trans l3).1, (l2.trans l3).2, ?_, ?_⟩, ?_⟩).1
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
    refine (hold_of_tame (second := true) hm hs a1 a2 a3 a5 (strip_sub hm a4 hpole.1) ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩).1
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

end IGBlueprint.Lib.N78_Mok
