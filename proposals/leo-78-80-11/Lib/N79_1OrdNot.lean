import IGBlueprint.Lib.N79_1OrdApt
import IGBlueprint.Lib.N79_1RulHldDet

/-!
# Node 79.1: lines which land at the same point are not ordered

`ends_of_ordered`: if two lines land and are ordered, then their landing points differ modulo turns. So `OrderedLines` says exactly that almost surely
the two lines do not land at the same point, which `Good` does not give, see `orderedLines_iff`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Ord

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1RulOrd IGBlueprint.Lib.N29_1 N79_1RulHld
open IGBlueprint.Lib.N79_1Cross (ext)

variable {A B : Curve} {e e' M Y Y' : ℝ}

/-- If the lower line is `A`, its end is not above the end of `B`. -/
theorem ends_le (P : Arm A e M Y) (Q : Arm B e' M Y') (h : range (ext B) ⊆ closure (upSet (ext A))) : Y ≤ Y' := by
  by_contra hlt
  have h1 := h ⟨1, rfl⟩
  refine (N29_5Fin.mem_closure_upSet P.proper).1 h1 (P.proper.mem_downSet_of_ray fun t ht => ?_)
  rintro ⟨u, hu⟩
  rw [Q.ext_right le_rfl] at hu
  have h2 : (ext A u).re = M := by rw [hu]; simp
  have h3 : 1 ≤ u := not_lt.1 fun h' => (P.re_lt h').ne h2
  rw [P.ext_right h3] at hu
  have h4 := congrArg Complex.im hu
  simp at h4
  linarith

/-- Lines with the same end share their continuation. -/
theorem shared_of_end {a b : Passage} (ha : a.I = univ) (hb : b.I = univ) (h : ∀ t, 1 ≤ t → a.pos t = b.pos t) : a.sharedAny b := by
  refine ⟨1, by rw [ha]; trivial, 2, by rw [ha]; trivial, 1, by rw [hb]; trivial, 2, by rw [hb]; trivial, by norm_num, by norm_num, ?_⟩
  unfold Passage.piece
  refine N17_2Chart.ofFun_congr fun x => congrArg pt (h _ ?_)
  have := x.2.1
  linarith

/-- The heights of the ends of translates of a lower and an upper line. -/
theorem ends_of_lower (P : Arm A e M Y) (Q : Arm B e' M Y') {i j : ℤ} {a b : Passage} (ha : a.pos = deck i ∘ ext A) (hb : b.pos = deck j ∘ ext B)
    (h : a.lower b) : Y + fullTurn * i ≤ Y' + fullTurn * j := by
  refine ends_le (P.shift i) (Q.shift j) ?_
  have h1 : range b.pos ⊆ closure (upSet a.pos) := h.2.2.2
  rw [Q.range_shift j, up_congr (P.range_shift i), ← ha, ← hb]
  exact h1

/-- **Ordered lines land at different points of the annulus.** -/
theorem ends_of_ordered {I : AnnularCut} (P : Arm A e I.modulus Y) (Q : Arm B e' I.modulus Y') (h : I.ordered (A, B)) (j : ℤ) :
    value A.finish ≠ deck j (value B.finish) := by
  intro he
  have h2π : 0 < fullTurn := N79_1Pos.turn_pos
  have hY : Y = Y' + fullTurn * j := by
    rw [P.finish, Q.finish] at he
    have := congrArg Complex.im he
    simpa [value, pt, deck] using this
  obtain ⟨h1, h2, h3, h4⟩ := h.2.2 0
  have k1 := ends_of_lower P Q (i := 0) (j := 0) rfl rfl h1
  have k2 := ends_of_lower Q P (i := 0) (j := 0 + 1) rfl rfl h2
  push_cast at k1 k2
  rw [hY] at k1 k2
  have m1 : (j : ℝ) ≤ 0 := by by_contra h'; nlinarith [not_le.1 h']
  have m2 : (-1 : ℝ) ≤ j := by by_contra h'; nlinarith [not_le.1 h']
  have m1 : j ≤ 0 := by exact_mod_cast m1
  have m2 : -1 ≤ j := by exact_mod_cast m2
  have tail : ∀ t, 1 ≤ t → ext A t = ext B t + fullTurn * j * Complex.I := fun t ht => by
    rw [P.ext_right ht, Q.ext_right ht, hY]; push_cast; ring
  rcases m1.eq_or_lt with h0 | h0
  · refine h3 (shared_of_end rfl rfl fun t ht => ?_)
    show deck 0 (ext A t) = deck 0 (ext B t)
    rw [tail t ht, h0]; simp
  · have h0 : j = -1 := by omega
    refine h4 (shared_of_end rfl rfl fun t ht => ?_)
    show deck 0 (ext B t) = deck (0 + 1) (ext A t)
    rw [tail t ht, h0]; simp [deck]

/-- **What `OrderedLines` says**: almost surely the two lines do not land at the same point of the annulus. -/
theorem orderedLines_iff (hA : OrderedApart) (p : PairParameters) (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) :
    OrderedLines p ↔ ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, ∀ A B : Curve, I.graphAt p h false A → I.graphAt p h true B →
      ∀ j : ℤ, value A.finish ≠ deck j (value B.finish) := by
  constructor
  · intro H I hI
    filter_upwards [H I hI] with h h1 A B gA gB
    have hM : 0 < I.modulus := hI.1.2.2.2.1
    exact ends_of_ordered (arm_of (s := false) hM gA.1 gA.2.1 gA.2.2.1 gA.2.2.2.1 gA.2.2.2.2.1)
      (arm_of (s := true) hM gB.1 gB.2.1 gB.2.2.1 gB.2.2.2.1 gB.2.2.2.2.1) (h1 A B gA gB)
  · intro H I hI
    filter_upwards [H I hI, hA p hp hL I hI.1 hI.2.1] with h h1 h2 A B gA gB
    exact h2 A B gA gB (h1 A B gA gB)

end IGBlueprint.Lib.N79_1Ord
