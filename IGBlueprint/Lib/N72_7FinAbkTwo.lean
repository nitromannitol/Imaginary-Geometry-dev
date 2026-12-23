import IGBlueprint.Lib.N72_7FinAbkPic
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N62_6FinLnk
import IGBlueprint.Lib.N47_2FinRad
import IGBlueprint.Lib.N1_1Pass

/-!
# Node 72.7, `AbsBankN`: the path before and after the collision

`AbkPic` is cut at the collision. `AbkOld`: the old bank and the path from `v` to `T`; it does not know `y`. `AbkNew`: the left wall and the path after `T` up to the time when
`y` is cut off. The lemmas here join two arcs which a path runs backwards.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_3Fin.Lap (dn)
open IGBlueprint.Lib.N23_1 (radialCoverInv)

namespace Abk

/-- The domain at the collision, seen from the time `v`. -/
def dT (p : ConeProfile) (x : DiskPair) (v : ℝ≥0) : Set Sph := pt '' (x.1.rest v).dom (T p x.1 - v)

/-- **The old bank near the collision point**: the arc `C` begins at `α` and the path from `v` to `T` runs it backwards. On its left are parts of the disc which the path has cut off,
with free points of the circle before `α`. -/
structure OldP (p : ConeProfile) (x : DiskPair) (t : ℝ) (v : ℝ≥0) (α ε r : ℝ) (C : Curve) : Prop where
  after : r ∈ Ioo t 1
  simple : C.Simple
  sub : C.trace ⊆ hb α ε
  start : C.start = realPt α
  bank : C.map (fun z => dn (radialCoverInv x.1.W v (value z))) = (banks p x .left).part t r
  back : BackwardsOn ((x.1.rest v).arc (T p x.1 - v)) (C.map ex)
  left : ∀ a ∈ (C.map ex).trace ∩ disc, ∃ U : Set Sph, IsPreconnected U ∧ U ⊆ disc \ ((x.1.rest v).arc (T p x.1 - v)).trace ∧ Disjoint U (dT p x v) ∧ a ∈ closure U ∧
    ∃ θ ∈ Ioo (x.1.W v) α, cpt θ ∈ closure U ∧ cpt θ ∉ ((x.1.rest v).arc (T p x.1 - v)).trace ∧ cpt θ ∉ closure (dT p x v)
  dense : (C.map ex).trace ⊆ closure ((C.map ex).trace ∩ disc)
  late : ((x.1.rest v).arc (T p x.1 - v)).run '' Icc (((x.1.rest v).arc (T p x.1 - v)).firstTime {(C.map ex).finish}) 1 ⊆ ex '' hb α ε

/-- **The left wall near the collision point**: the arc `C` ends at `α`; `s` is the time when `y` is cut off, `O` contains the pocket of `y`. -/
structure NewP (p : ConeProfile) (x : DiskPair) (t : ℝ) (v : ℝ≥0) (α ε₀ z₀ ε y : ℝ) (s : ℝ≥0) (l : ℝ) (C : Curve) (O : Set Sph) : Prop where
  time : T p x.1 - v ≤ s
  before_cut : ∀ s' < s, cis y ∈ closure ((x.1.rest v).dom s')
  free : cis z₀ ∈ closure (connectedComponentIn ((x.1.rest v).dom s \ (fun ζ : ℂ => Complex.exp (Complex.I * ζ)) '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ - α‖ ≤ ε₀}) 0) \ (x.1.rest v).trace s
  before : l ∈ Ioo (0 : ℝ) t
  simple : C.Simple
  sub : C.trace ⊆ hb α ε
  finish : C.finish = realPt α
  bank : C.map (fun z => dn (radialCoverInv x.1.W v (value z))) = (banks p x .left).part l t
  off : cpt y ∉ ((x.1.rest v).arc s).trace
  full : ∀ V : Set Sph, IsPreconnected V → V ⊆ disc \ ((x.1.rest v).arc s).trace → cpt y ∈ closure V → V ⊆ O
  inside : O ⊆ dT p x v
  back : BackwardsOn ((x.1.rest v).arc s) (C.map ex)
  fresh : ∀ a ∈ (C.map ex).trace, a ∈ ((x.1.rest v).arc (T p x.1 - v)).trace → a = cpt α
  left : ∀ a ∈ (C.map ex).trace ∩ disc, ∃ U : Set Sph, IsPreconnected U ∧ U ⊆ disc \ ((x.1.rest v).arc s).trace ∧ Disjoint U O ∧ a ∈ closure U ∧
    ∃ θ ∈ Ioo (x.1.W v) y, cpt θ ∈ closure U ∧ cpt θ ∉ ((x.1.rest v).arc s).trace ∧ cpt θ ∉ closure O
  dense : (C.map ex).trace ⊆ closure ((C.map ex).trace ∩ disc)
  pocket : closure O ⊆ ex '' hb α ε
  late : ∀ u ∈ Icc (T p x.1 - v) s, pt ((x.1.rest v).tip u) ∈ ex '' hb α ε
  stay : ∀ u ∈ Icc (T p x.1 - v) s, pt ((x.1.rest v).tip u) ∈ closure (dT p x v)

end Abk

/-- **Before the collision.** -/
def AbkOld : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start →
      ∃ v₁ < T p x.1, ∀ (v : ℚ≥0) (α : ℝ), v₁ < v → Abk.Ang p x d.lap.start v α → ∀ ε > 0, ∃ (r : ℝ) (C : Curve), Abk.OldP p x t v α ε r C

/-- **After the collision.** -/
def AbkNew : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start →
      ∃ v₁ < T p x.1, ∀ (v : ℚ≥0) (α : ℝ), v₁ < v → Abk.Ang p x d.lap.start v α →
        ∃ ε₀ > 0, ∃ z₀ ∈ Ioo (α + ε₀) (x.1.W v + 2 * π), ∀ ε > 0, ∃ y₁ > α, ∀ y : ℚ, α < y → (y : ℝ) < y₁ →
          ∃ (s : ℝ≥0) (l : ℝ) (C : Curve) (O : Set Sph), Abk.NewP p x t v α ε₀ z₀ ε y s l C O

namespace Abk

local notation "I" => unitInterval

/-- **The order of a part of a simple curve.** -/
theorem prec_part {J B : Curve} (hJ : J.Simple) (hB : B.Simple) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) (e : J.part a b = B) {x y : Sph}
    (hx : x ∈ B.trace) (hy : y ∈ B.trace) : (B.precedes x y ↔ J.precedes x y) ∧ J.firstTime {x} ∈ Icc a b := by
  have fJ : ∀ {u}, u ∈ I → J.firstTime {J.run u} = u := fun hu => N6_5Fin.first_run hJ hu
  have fB : ∀ {u}, u ∈ I → B.firstTime {B.run u} = u := fun hu => N6_5Fin.first_run hB hu
  have hsub : Icc a b ⊆ I := Icc_subset_Icc ha.1 hb.2
  have hBJ : B.trace ⊆ J.trace := by rw [← e, N15_1.trace_part J ha.1 hab hb.2]; exact image_mono hsub
  -- one direction, for all pairs
  have key : ∀ x ∈ B.trace, ∀ y ∈ B.trace, B.firstTime {x} ≤ B.firstTime {y} → J.firstTime {x} ≤ J.firstTime {y} ∧ J.firstTime {x} ∈ Icc a b := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [fB hu, fB hw] at h
    obtain ⟨q, hq, e1, e2⟩ := N62_6Fin.part_run J a b hab hw
    rw [e] at e1 e2
    obtain ⟨q', hq', e3⟩ : B.run u ∈ J.run '' Icc a q := e2 ▸ ⟨u, ⟨hu.1, h⟩, rfl⟩
    have h1 : q' ∈ Icc a b := ⟨hq'.1, hq'.2.trans hq.2⟩
    rw [e1, ← e3, fJ (hsub hq), fJ (hsub h1)]
    exact ⟨hq'.2, h1⟩
  refine ⟨⟨fun h => ⟨hBJ hx, hBJ hy, (key x hx y hy h.2.2).1⟩, fun h => ⟨hx, hy, ?_⟩⟩, (key x hx x hx le_rfl).2⟩
  by_contra hn
  have h1 := (key y hy x hx (not_le.1 hn).le).1
  have h2 : x = y := by rw [← N47_2Fin.first_run (hBJ hx), le_antisymm h.2.2 h1, N47_2Fin.first_run (hBJ hy)]
  exact hn (by rw [h2])

theorem ft_eq {c : Curve} {x y : Sph} (hx : x ∈ c.trace) (hy : y ∈ c.trace) (h : c.firstTime {x} = c.firstTime {y}) : x = y := by
  rw [← N47_2Fin.first_run hx, h, N47_2Fin.first_run hy]

/-- **Two arcs which a path runs backwards join to such an arc**, if the first arc is new after the time `b` and the second belongs to the past of `b`. -/
theorem back_join {Q A B : Curve} (hA : A.Simple) (hB : B.Simple) (e : A.finish = B.start) (hAQ : BackwardsOn Q A) {b : ℝ} (hb : b ∈ I)
    (hBQ : BackwardsOn (Q.part 0 b) B) (hf : ∀ a ∈ A.trace, a ∈ (Q.part 0 b).trace → a = B.start) :
    (A.join B).Simple ∧ (A.join B).trace = A.trace ∪ B.trace ∧ BackwardsOn Q (A.join B) := by
  have hs := N15_8Fin.start_mem B
  have hJ : (A.join B).Simple := N7_3Fin.simple_join e hA hB fun q h1 h2 => hf q h1 (hBQ.1 h2)
  have hJt := N7_3Fin.trace_join e
  obtain ⟨θ, hθ, e1, e2⟩ := N60_4Fin.join_split e
  set J := A.join B with hJd
  have hPt : (Q.part 0 b).trace = Q.run '' Icc 0 b := N15_1.trace_part Q le_rfl hb.1 hb.2
  have hPQ : (Q.part 0 b).trace ⊆ Q.trace := by rw [hPt]; exact image_mono (Icc_subset_Icc le_rfl hb.2)
  have h01 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hb0 : 0 < b := by
    refine lt_of_le_of_ne hb.1 fun h => ?_
    have h2 : ∀ z ∈ B.trace, z = Q.run 0 := fun z hz => by
      have h3 := hBQ.1 hz
      rw [hPt, ← h, Icc_self, image_singleton] at h3
      exact h3
    exact zero_ne_one (hB h01 h11 ((h2 _ hs).trans (h2 _ (N15_8Fin.finish_mem B)).symm))
  have ft : ∀ {z}, z ∈ (Q.part 0 b).trace → Q.firstTime {z} = b * (Q.part 0 b).firstTime {z} := fun hz => ft_part hb0 hb.2 hz
  have hAA : ∀ x ∈ A.trace, ∀ y ∈ A.trace, (A.precedes x y ↔ J.precedes x y) ∧ J.firstTime {x} ∈ Icc 0 θ := fun x hx y hy => prec_part hJ hA h01 hθ hθ.1 e1 hx hy
  have hBB : ∀ x ∈ B.trace, ∀ y ∈ B.trace, (B.precedes x y ↔ J.precedes x y) ∧ J.firstTime {x} ∈ Icc θ 1 := fun x hx y hy => prec_part hJ hB hθ h11 hθ.2 e2 hx hy
  have hQB : ∀ x ∈ B.trace, ∀ y ∈ B.trace, B.precedes x y ↔ Q.precedes y x := fun x hx y hy => by
    have hx' := hBQ.1 hx
    have hy' := hBQ.1 hy
    rw [hBQ.2 x hx y hy]
    unfold Curve.precedes
    rw [ft hx', ft hy', mul_le_mul_iff_right₀ hb0]
    simp only [hx', hy', hPQ hx', hPQ hy', true_and]
  have hJA : A.trace ⊆ J.trace := by rw [hJt]; exact subset_union_left
  have hJB : B.trace ⊆ J.trace := by rw [hJt]; exact subset_union_right
  -- a point of the first arc and a point of the second
  have cross : ∀ x ∈ A.trace, ∀ y ∈ B.trace, J.precedes x y ∧ Q.precedes y x := fun x hx y hy => by
    refine ⟨⟨hJA hx, hJB hy, (hAA x hx x hx).2.2.trans (hBB y hy y hy).2.1⟩, hPQ (hBQ.1 hy), hAQ.1 hx, ?_⟩
    by_cases h : x ∈ (Q.part 0 b).trace
    · rw [hf x hx h]
      exact ((hQB _ hs y hy).1 ⟨hs, hy, by
        rw [show B.firstTime {B.start} = 0 from N6_5Fin.first_run hB h01]; exact (N4_1.firstTime_mem B _).1⟩).2.2
    · have h1 : b < Q.firstTime {x} := by
        by_contra hn
        refine h ?_
        rw [hPt]
        exact ⟨_, ⟨(N4_1.firstTime_mem Q _).1, not_lt.1 hn⟩, N47_2Fin.first_run (hAQ.1 hx)⟩
      rw [ft (hBQ.1 hy)]
      exact (mul_le_of_le_one_right hb0.le (N4_1.firstTime_mem _ _).2).trans h1.le
  refine ⟨hJ, hJt, ?_, fun x hx y hy => ?_⟩
  · rw [hJt]; exact union_subset hAQ.1 (hBQ.1.trans hPQ)
  · rw [hJt] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [← (hAA x hx y hy).1]; exact hAQ.2 x hx y hy
    · exact iff_of_true (cross x hx y hy).1 (cross x hx y hy).2
    · obtain ⟨c1, c2⟩ := cross y hy x hx
      constructor
      · intro h
        have : x = y := ft_eq (hJB hx) (hJA hy) (le_antisymm h.2.2 c1.2.2)
        subst this; exact c2
      · intro h
        have : x = y := ft_eq c2.1 c2.2.1 (le_antisymm c2.2.2 h.2.2)
        subst this; exact c1
    · rw [← (hBB x hx y hy).1]; exact hQB x hx y hy

end Abk

end IGBlueprint.Lib.N72_7Fin
