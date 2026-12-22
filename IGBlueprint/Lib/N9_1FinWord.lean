import IGBlueprint.Profiles
import IGBlueprint.Lib.N7_1Check

/-!
# Node 9.1: the reference word is legal

IG.tex 3534: "All sums are at least `t > -2`." For a valid profile the cumulative of the protected
word at radius `r ≥ 0` is `t + |u(r)|` on a required wall `u` (`t = κ/2 - 2`), and the constant
weight on the other wall.

* `telescope`: the increments of `f ∘ u` along a list of strictly increasing positions add up;
* `cum_required`, `cum_free`: the cumulatives of `Profile.wordFor`;
* **`legal_reference`**: the protected word of a valid profile is legal for every `k > 0`.
-/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N9_1Fin

open IGBlueprint IGBlueprint.Lib

/-- The value at `r` of the step function with the value `a` at first and the increments `l`. -/
def stepAt (a : ℝ) (l : Marks) (r : ℝ) : ℝ := a + (l.map fun x => if x.1 ≤ r then x.2 else 0).sum

/-- Its value just before `r`. -/
def stepBefore (a : ℝ) (l : Marks) (r : ℝ) : ℝ :=
  a + (l.map fun x => if x.1 < r then x.2 else 0).sum

theorem sum_far {l : Marks} {p : ℝ → Prop} [DecidablePred p] (h : ∀ y ∈ l, ¬p y.1)
    (F : ℝ × ℝ → ℝ) : (l.map fun x => if p x.1 then F x else 0).sum = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact ite_eq_right (h y hy)

/-- **Telescoping** along a list of strictly increasing positions. -/
theorem telescope (f : ℝ → ℝ) (r : ℝ) : ∀ (l : Marks) (a : ℝ),
    l.Pairwise (fun x y => x.1 < y.1) →
    f a + (l.map fun x => if x.1 ≤ r then f (stepAt a l x.1) - f (stepBefore a l x.1) else 0).sum =
      f (stepAt a l r)
  | [], a, _ => by simp [stepAt]
  | x :: t, a, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have e1 : stepAt a (x :: t) x.1 = a + x.2 := by
      unfold stepAt
      rw [List.map_cons, List.sum_cons, ite_eq_left le_rfl,
        sum_far (p := fun y => y ≤ x.1) (fun y hy => not_le.2 (h1 y hy)), add_zero]
    have e2 : stepBefore a (x :: t) x.1 = a := by
      unfold stepBefore
      rw [List.map_cons, List.sum_cons, ite_eq_right (lt_irrefl _),
        sum_far (p := fun y => y < x.1) (fun y hy => not_lt.2 (h1 y hy).le), add_zero, add_zero]
    have e3 : ∀ s, x.1 ≤ s → stepAt a (x :: t) s = stepAt (a + x.2) t s := fun s hs => by
      unfold stepAt
      rw [List.map_cons, List.sum_cons, ite_eq_left hs, add_assoc]
    have e4 : ∀ s, x.1 < s → stepBefore a (x :: t) s = stepBefore (a + x.2) t s := fun s hs => by
      unfold stepBefore
      rw [List.map_cons, List.sum_cons, ite_eq_left hs, add_assoc]
    rw [List.map_cons, List.sum_cons, e1, e2]
    by_cases hx : x.1 ≤ r
    · rw [ite_eq_left hx, e3 r hx, ← telescope f r t (a + x.2) h2]
      have : (t.map fun y => if y.1 ≤ r then
            f (stepAt a (x :: t) y.1) - f (stepBefore a (x :: t) y.1) else 0) =
          t.map fun y => if y.1 ≤ r then
            f (stepAt (a + x.2) t y.1) - f (stepBefore (a + x.2) t y.1) else 0 :=
        List.map_congr_left fun y hy => by rw [e3 _ (h1 y hy).le, e4 _ (h1 y hy)]
      rw [this]
      ring
    · have hr : ∀ y ∈ t, ¬y.1 ≤ r := fun y hy => not_le.2 ((not_le.1 hx).trans (h1 y hy))
      have e5 : stepAt a (x :: t) r = a := by
        unfold stepAt
        rw [List.map_cons, List.sum_cons, ite_eq_right hx, sum_far (p := fun y => y ≤ r) hr,
          add_zero, add_zero]
      rw [ite_eq_right hx, e5, sum_far (p := fun y => y ≤ r) hr, add_zero, add_zero]

theorem val_eq (u : Wall) (r : ℝ) : u.val r = stepAt u.bottom u.steps r := by
  unfold Wall.val stepAt
  exact congrArg (u.bottom + ·)
    (Fin.sum_univ_fun_getElem u.steps fun x => if x.1 ≤ r then x.2 else 0)

theorem prior_eq (u : Wall) (r : ℝ) : u.prior r = stepBefore u.bottom u.steps r := by
  unfold Wall.prior stepBefore
  exact congrArg (u.bottom + ·)
    (Fin.sum_univ_fun_getElem u.steps fun x => if x.1 < r then x.2 else 0)

theorem steps_sorted {u : Wall} (hu : u.valid) : u.steps.Pairwise fun x y => x.1 < y.1 :=
  List.pairwise_iff_get.2 fun _ _ h => hu.1 h

theorem steps_pos {u : Wall} (hu : u.valid) : ∀ x ∈ u.steps, 0 < x.1 := fun x hx => by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
  exact hu.2 i

/-! ### The cumulatives of a profile word -/

theorem atSide_wordFor (p : Profile) (k : ℝ) (f : ℝ → ℝ) (s : Side) :
    (p.wordFor k f).atSide s = p.wallWeights k f s := by cases s <;> rfl

theorem abs_sign_mul (s : Side) (x : ℝ) : |s.sign * x| = |x| := by
  cases s <;> simp [Side.sign]

/-- **The cumulative on a required wall** is the shifted reading of the wall. -/
theorem cum_required {p : Profile} {s : Side} (hs : p.required s) (hu : (p.wall s).valid)
    (k : ℝ) (f : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (p.wordFor k f).cum s r = avoid k + f ((p.wall s).val r) := by
  rw [N6_3.cum_eq', atSide_wordFor, Profile.wallWeights, ite_eq_left hs]
  unfold Wall.marks Wall.change
  rw [List.map_cons, List.sum_cons, abs_zero, ite_eq_left hr, List.map_map, List.map_map, val_eq,
    ← telescope (fun x => avoid k + f x) r (p.wall s).steps (p.wall s).bottom (steps_sorted hu)]
  refine congrArg (avoid k + f (p.wall s).bottom + ·)
    (congrArg List.sum (List.map_congr_left fun x hx => ?_))
  show (if |s.sign * x.1| ≤ r then _ else _) = _
  rw [abs_sign_mul, abs_of_pos (steps_pos hu x hx), ← val_eq, ← prior_eq]

/-- The cumulative on the other wall is its constant weight. -/
theorem cum_free {p : Profile} {s : Side} (hs : ¬p.required s) (k : ℝ) (f : ℝ → ℝ) {r : ℝ}
    (hr : 0 ≤ r) : (p.wordFor k f).cum s r = p.r := by
  rw [N6_3.cum_eq', atSide_wordFor, Profile.wallWeights, ite_eq_right hs]
  simp [hr]

/-- The marks of a wall are ordered outwards. -/
theorem weights_ordered {p : Profile} (hp : p.valid) (k : ℝ) (f : ℝ → ℝ) (s : Side) :
    (p.wallWeights k f s).Pairwise (fun a b => s.sign * a.1 ≤ s.sign * b.1) ∧
      ∀ m ∈ p.wallWeights k f s, 0 ≤ s.sign * m.1 := by
  have hsq : ∀ x : ℝ, s.sign * (s.sign * x) = x := fun x => by cases s <;> simp [Side.sign]
  unfold Profile.wallWeights
  by_cases hs : p.required s
  · rw [ite_eq_left hs]
    unfold Wall.marks Wall.change
    rw [List.map_map]
    have hpos := steps_pos (hp.1 s)
    refine ⟨List.pairwise_cons.2 ⟨fun b hb => ?_, ?_⟩, fun m hm => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
      show s.sign * 0 ≤ s.sign * (s.sign * x.1)
      rw [hsq, mul_zero]
      exact (hpos x hx).le
    · rw [List.pairwise_map]
      refine (steps_sorted (hp.1 s)).imp fun {a b} h => ?_
      show s.sign * (s.sign * a.1) ≤ s.sign * (s.sign * b.1)
      rw [hsq, hsq]
      exact h.le
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact (mul_zero _).ge
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
        show 0 ≤ s.sign * (s.sign * x.1)
        rw [hsq]
        exact (hpos x hx).le
  · rw [ite_eq_right hs]
    refine ⟨List.pairwise_singleton _ _, fun m hm => ?_⟩
    rw [List.mem_singleton.1 hm]
    exact (mul_zero _).ge

theorem ordered_wordFor {p : Profile} (hp : p.valid) (k : ℝ) (f : ℝ → ℝ) :
    (p.wordFor k f).ordered := by
  rw [N7_1K.ordered_iff]
  obtain ⟨hL, hL0⟩ := weights_ordered hp k f .left
  obtain ⟨hR, hR0⟩ := weights_ordered hp k f .right
  simp only [Side.sign, neg_mul, one_mul, neg_le_neg_iff, Left.nonneg_neg_iff] at hL hL0 hR hR0
  exact ⟨⟨hL, hL0⟩, hR, hR0⟩

/-- **The reference word of a valid profile is legal**: every cumulative on a required wall is at
least `κ/2 - 2 > -2`. -/
theorem legal_reference {k : ℝ} (hk : 0 < k) {p : Profile} (hp : p.valid) :
    (p.protectedWord k).legal := by
  refine ⟨ordered_wordFor hp k abs, fun s r hr => ?_⟩
  unfold Profile.protectedWord
  by_cases hs : p.required s
  · rw [cum_required hs (hp.1 s) k abs hr]
    have h := abs_nonneg ((p.wall s).val r)
    unfold avoid
    linarith
  · rw [cum_free hs k abs hr]
    exact hp.2 fun h => hs (Or.inl h)

end IGBlueprint.Lib.N9_1Fin
