import IGBlueprint.Lib.N46_3FinGdXSec
import IGBlueprint.Lib.N46_3FinGdXArc
import IGBlueprint.Lib.N46_3FinAsm

/-!
# Node 46.3, `GoodStep`: a label stays inside the strip

46.1 reads from the marked pair whether a lifted label is inside, for the stored section of the field. A test function may change this section.
`inside_stay`: nevertheless a lifted label inside stays inside, on the sheet of the new section, if its arms avoid the test function. Proof: at a small
scale the section does not change (`ae_scale`), and the walls and the arms move with the scale (`ae_inside`, `ae_arm`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N46_2Fin

variable {p : Seed}

/-- Translation at scale `2 ^ n`. -/
def tn (n : ℕ) (M : ℤ) : ℂ := -(n * Real.log 2 : ℂ) - (M : ℂ) * fullTurn * Complex.I

theorem tn_succ (n : ℕ) (M m : ℤ) : tn n M + tw m = tn (n + 1) (M + m) := by unfold tn tw; push_cast; ring

/-- The plane field at scale `2 ^ n`, with the integer of the section, and what moves with it. -/
structure Lvl (p : Seed) (u : ℂ) (y : WPField p.r) (n : ℕ) (M : ℤ) : Prop where
  rep : (dil p)^[n] y.rep = shift ((dyadicField p)^[n] y).rep (M * p.r)
  ins : ∀ x, stripInside p x y.rep ↔ stripInside p (x + tn n M) ((dyadicField p)^[n] y).rep
  one : range (regularArms p ((dyadicField p)^[n] y).rep (u + tn n M)).1.pos = (fun z => z / 2 ^ n) '' range (regularArms p y.rep u).1.pos
  two : range (regularArms p ((dyadicField p)^[n] y).rep (u + tn n M)).2.pos = (fun z => z / 2 ^ n) '' range (regularArms p y.rep u).2.pos

theorem ae_lvl (hp : p.good) (hq : p.q < 4) (u : ℂ) : ∀ᵐ y ∂wpField p.r, ∀ n, ∃ M, Lvl p u y n M := by
  have h1 : ∀ᵐ y ∂wpField p.r, ∀ n : ℕ, ∀ M : ℤ,
      (∀ x, stripInside p x ((dyadicField p)^[n] y).rep ↔ stripInside p (x + tw (mm p ((dyadicField p)^[n] y))) (dyadicField p ((dyadicField p)^[n] y)).rep) ∧
      range (regularArms p (dyadicField p ((dyadicField p)^[n] y)).rep (u + tn n M + tw (mm p ((dyadicField p)^[n] y)))).1.pos =
        (fun z => z / 2) '' range (regularArms p ((dyadicField p)^[n] y).rep (u + tn n M)).1.pos ∧
      range (regularArms p (dyadicField p ((dyadicField p)^[n] y)).rep (u + tn n M + tw (mm p ((dyadicField p)^[n] y)))).2.pos =
        (fun z => z / 2) '' range (regularArms p ((dyadicField p)^[n] y).rep (u + tn n M)).2.pos :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun M => ((dy_mp hp).iterate n).quasiMeasurePreserving.ae
      ((ae_inside hp hq).and ((ae_arm hp hq (u + tn n M) (period p.q / 4)).and (ae_arm hp hq (u + tn n M) (3 * period p.q / 4))))
  filter_upwards [h1] with y hy n
  induction n with
  | zero =>
    have h0 : tn 0 0 = 0 := by unfold tn; simp
    refine ⟨0, ?_, fun x => ?_, ?_, ?_⟩
    · show y.rep = shift y.rep _
      rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero]
    · rw [h0, add_zero]; rfl
    · rw [h0, add_zero]; simp
    · rw [h0, add_zero]; simp
  | succ n ih =>
    obtain ⟨M, a1, a2, a3, a4⟩ := ih
    obtain ⟨b1, b2, b3⟩ := hy n M
    have hi : ∀ S : Set ℂ, (fun z : ℂ => z / 2) '' ((fun z : ℂ => z / 2 ^ n) '' S) = (fun z : ℂ => z / 2 ^ (n + 1)) '' S := fun S => by
      rw [image_image]; congr 1; funext z; rw [pow_succ, div_div]
    refine ⟨M + mm p ((dyadicField p)^[n] y), ?_, fun x => ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', a1, dil_shift, dy_rep hp, N25_2Pin.shift_shift, Function.iterate_succ_apply']
      congr 1; push_cast; ring
    · rw [a2 x, b1, add_assoc, tn_succ, Function.iterate_succ_apply']
    · rw [← tn_succ, ← add_assoc, Function.iterate_succ_apply', b2, a3, hi]
    · rw [← tn_succ, ← add_assoc, Function.iterate_succ_apply', b3, a4, hi]

theorem dil_iter_shift (n : ℕ) (h : PlaneField) (c : ℝ) : (dil p)^[n] (shift h c) = shift ((dil p)^[n] h) c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, dil_shift, Function.iterate_succ_apply']

theorem dil_iter_add (n : ℕ) (h : PlaneField) (ψ : PlaneTest) : (dil p)^[n] (h + regular ⊤ ψ) = (dil p)^[n] h + regular ⊤ (sc n ψ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, dil_add, Function.iterate_succ_apply']
    unfold sc; rw [Function.iterate_succ_apply']

/-- A set and a test function at scale `2 ^ n`. -/
theorem sc_disj (n : ℕ) {S : Set ℂ} {ψ : PlaneTest} (h : Disjoint (closure S) (tsupport ψ)) :
    Disjoint (closure ((fun z => z / 2 ^ n) '' S)) (tsupport (sc n ψ)) := by
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have h1 : closure ((fun z : ℂ => z / 2 ^ n) '' S) ⊆ (fun z => 2 ^ n * z) ⁻¹' closure S := by
    refine closure_minimal ?_ (isClosed_closure.preimage (by fun_prop))
    rintro _ ⟨z, hz, rfl⟩
    show 2 ^ n * (z / 2 ^ n) ∈ closure S
    rw [mul_div_cancel₀ _ h2]; exact subset_closure hz
  rw [sc_supp, Set.disjoint_left]
  exact fun z hz hz' => Set.disjoint_left.1 h (h1 hz) hz'

/-- What 46.1 says about the reading of the strip. -/
def Rds (p : Seed) : Prop := ∀ u, Recovers (wpField p.r) (fun h : WPField p.r => regularPair p h.rep u) (fun h => decide (stripInside p u h.rep))

/-- **A label inside stays inside.** -/
theorem inside_stay (hp : p.good) (hq : p.q < 4) (H : Rds p) (u : ℂ) (ψ : PlaneTest) : ∀ᵐ y ∂wpField p.r, ∀ k : ℤ,
    (add ψ y).rep = shift (y.rep + regular ⊤ ψ) (k * p.r) → stripInside p u y.rep →
      Disjoint (closure (range (regularArms p y.rep u).1.pos ∪ range (regularArms p y.rep u).2.pos)) (tsupport ψ) →
        stripInside p (deck k u) (add ψ y).rep := by
  have hr := N21_2.seed_r_pos hp
  choose hm f hf hfe using H
  have h1 : ∀ᵐ y ∂wpField p.r, ∀ n : ℕ, ∀ M : ℤ, f (u + tn n M) (regularPair p ((dyadicField p)^[n] y).rep (u + tn n M)) =
      decide (stripInside p (u + tn n M) ((dyadicField p)^[n] y).rep) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun M => ((dy_mp hp).iterate n).quasiMeasurePreserving.ae (hfe (u + tn n M))
  have h2 : ∀ᵐ y ∂wpField p.r, ∀ n : ℕ, ∀ M : ℤ,
      Disjoint (closure (range (regularArms p ((dyadicField p)^[n] y).rep (u + tn n M)).1.pos ∪ range (regularArms p ((dyadicField p)^[n] y).rep (u + tn n M)).2.pos))
        (tsupport (sc n ψ)) → regularPair p (((dyadicField p)^[n] y).rep + regular ⊤ (sc n ψ)) (u + tn n M) = regularPair p ((dyadicField p)^[n] y).rep (u + tn n M) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun M => ((dy_mp hp).iterate n).quasiMeasurePreserving.ae (by
      have := locStep p hp hq (u + tn n M) 0 (sc n ψ)
      simp only [Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at this
      exact this)
  filter_upwards [h1, ae_add hr ψ h1, h2, ae_lvl hp hq u, ae_add hr ψ (ae_lvl hp hq u), ae_scale hp ψ] with y a1 a2 a3 a4 a5 ⟨n, hn⟩ k hk hin hd
  obtain ⟨M, b1, b2, b3, b4⟩ := a4 n
  obtain ⟨M', c1, c2, -, -⟩ := a5 n
  have e1 : M' = M + k := by
    rw [hk, dil_iter_shift, dil_iter_add, b1, ← shift_add_reg, ← hn, N25_2Pin.shift_shift,
      show (M : ℝ) * p.r + k * p.r = (M + k : ℤ) * p.r by push_cast; ring] at c1
    exact (shift_inj hr c1).symm
  have e2 : regularPair p ((dyadicField p)^[n] (add ψ y)).rep (u + tn n M) = regularPair p ((dyadicField p)^[n] y).rep (u + tn n M) := by
    rw [hn]
    refine a3 n M ?_
    rw [b3, b4, ← image_union]
    exact sc_disj n hd
  have e3 : stripInside p (u + tn n M) ((dyadicField p)^[n] (add ψ y)).rep := by
    have h3 := a2 n M
    rw [e2, a1 n M] at h3
    have h4 := (b2 u).1 hin
    simpa [h4] using h3.symm
  rw [c2]
  have e4 : deck k u + tn n M' = u + tn n M := by rw [deck_eq, e1]; unfold tn; push_cast; ring
  rw [e4]; exact e3

end IGBlueprint.Lib.N46_3Fin
