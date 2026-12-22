import IGBlueprint.Lib.N22_1FinBase
import IGBlueprint.Lib.N22_1FinJoin

/-!
# Node 22.1: the pieces of a stop of the exit law

A stop `τ` of the exit law is cut into pieces by the label `lab`: a negative integer time `-n`
before `τ` and the turn of the ray at the time `-n`. On a piece the exit ray is the lift of the
plane ray read at the time `-n`, and `τ` agrees with the stop `pull` of the plane ray. Here are the
pointwise identities.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

/-- the record of the ray at a time -/
def rcd (τ : PlaneRay → ℝ) (e : PlaneRay) : ℝ × PlaneRay := (τ e, e.absolute (τ e))

/-- the first negative integer time before the stop, with sign changed -/
def lower (t : ℝ) : ℕ := ⌊-t⌋₊ + 1

theorem lower_lt (t : ℝ) : -(lower t : ℝ) < t := by
  have := Nat.lt_floor_add_one (-t)
  unfold lower; push_cast; linarith

/-- the label of a piece -/
def lab (y : ℝ × PlaneRay) : ℕ × ℤ := (lower y.1, turn (y.2.U (-(lower y.1 : ℝ))))

theorem measurable_lab : Measurable lab := by
  have h1 : Measurable fun y : ℝ × PlaneRay => lower y.1 :=
    (measurable_of_countable fun n : ℕ => n + 1).comp (Nat.measurable_floor.comp measurable_fst.neg)
  have h2 : Measurable fun z : ℕ × PlaneRay => turn (z.2.U (-(z.1 : ℝ))) :=
    measurable_from_prod_countable_right fun n => measurable_turnAt (-(n : ℝ))
  exact h1.prodMk (h2.comp (h1.prodMk measurable_snd))

/-- the plane record read from the record of the exit ray -/
def dec (p : Seed) (y : ℝ × PlaneRay) : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord :=
  (N20_0.planeContinuous y.2).record p.ρ y.1

theorem measurable_dec (p : Seed) : Measurable (dec p) :=
  N20_0.measurable_record_of_cont (R := fun y : ℝ × PlaneRay => N20_0.planeContinuous y.2)
    (N20_0.measurable_planeContinuous.comp measurable_snd) (fun _ => N20_0.planeContinuous_cont _)
    measurable_fst p.ρ

theorem dec_eq (p : Seed) {a : PlaneRay} (ha : a ∈ Good) (n : ℤ) (t : ℝ) :
    dec p (t, (a.addIndex n).absolute t) = a.record p.ρ t := by
  have h1 : N20_0.planeContinuous ((a.addIndex n).absolute t) = (a.addIndex n).absolute t := by
    have := good_absolute (N26_1Fin.good_addIndex ha n) t
    exact if_pos ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  have hc : ∀ u : ℝ, cis (u + n * fullTurn) = cis u := fun u => by
    have h2 : cis (n * fullTurn) = 1 := (N21_1.cis_eq_one_iff _).2 ⟨n, by unfold fullTurn; ring⟩
    rw [N21_2.cis_add, h2, mul_one]
  have hp : ((a.addIndex n).absolute t).past t = a.past t := by
    funext u
    show (cis (a.U (min t (min u t)) + n * fullTurn), a.X (min t (min u t)),
      a.η (min t (min u t))) = (cis (a.U (min u t)), a.X (min u t), a.η (min u t))
    rw [min_eq_right (min_le_right u t), hc]
  have hi : ((a.addIndex n).absolute t).initial p.ρ t = a.initial p.ρ t := by
    have h2 : ((a.addIndex n).absolute t).w t = a.w t := by
      show -fracTurn (a.U (min t t) + n * fullTurn) = -fracTurn (a.U t)
      unfold fracTurn
      rw [hc, min_self]
    have h3 : ((a.addIndex n).absolute t).v t = a.v t := by
      show ((a.addIndex n).absolute t).w t - a.X (min t t) = a.w t - a.X t
      rw [h2, min_self]
    unfold PlaneRay.initial
    rw [h2, h3]
  show (N20_0.planeContinuous ((a.addIndex n).absolute t)).record p.ρ t = _
  rw [h1]
  unfold PlaneRay.record
  rw [hp, hi]

section Point

variable {V : Window} {a : PlaneRay} {l : ℤ} {τ : PlaneRay → ℝ} {m : ℕ} {k : ℤ}

theorem rcd_eq (ht : τ ((a.addIndex l).exitRay V) ≤ a.exitTime V) :
    rcd τ ((a.addIndex l).exitRay V) =
      (τ ((a.addIndex l).exitRay V), (a.addIndex l).absolute (τ ((a.addIndex l).exitRay V))) := by
  unfold rcd
  congr 1
  unfold PlaneRay.exitRay
  rw [absolute_absolute_min]
  congr 1
  exact min_eq_left ht

/-- **On a piece the exit ray is the lift read at a fixed time.** -/
theorem piece_fwd (ht : τ ((a.addIndex l).exitRay V) ≤ a.exitTime V)
    (h : lab (rcd τ ((a.addIndex l).exitRay V)) = (m, k)) :
    -(m : ℝ) < τ ((a.addIndex l).exitRay V) ∧ a.addIndex l = lift k (-(m : ℝ)) a ∧
      pull V k (-(m : ℝ)) τ a = τ ((a.addIndex l).exitRay V) ∧
      l = k - turn (a.U (min (-(m : ℝ)) (pull V k (-(m : ℝ)) τ a))) := by
  rw [rcd_eq ht] at h
  set t := τ ((a.addIndex l).exitRay V) with ht'
  have h1 : lower t = m := congrArg Prod.fst h
  have h2 : turn (((a.addIndex l).absolute t).U (-(lower t : ℝ))) = k := congrArg Prod.snd h
  have h3 : -(m : ℝ) < t := by rw [← h1]; exact lower_lt t
  rw [h1] at h2
  have h4 : turn ((a.addIndex l).U (-(m : ℝ))) = k := by
    rw [← h2]; congr 1
    show a.U (-(m : ℝ)) + _ = a.U (min t (-(m : ℝ))) + _
    rw [min_eq_right h3.le]
  have h5 := addIndex_eq_lift h4
  have h6 : pull V k (-(m : ℝ)) τ a = t := by
    unfold pull
    rw [← h5, ← ht', max_eq_right h3.le, min_eq_right ht]
  refine ⟨h3, h5, h6, ?_⟩
  rw [h6, min_eq_left h3.le]
  have h7 : turn (a.U (-(m : ℝ))) + l = k := (turn_add _ _).symm.trans h4
  omega

/-- the record of the plane ray at the pulled stop, in the lift read at a fixed time -/
def prd (V : Window) (k : ℤ) (s : ℝ) (τ : PlaneRay → ℝ) (a : PlaneRay) : ℝ × PlaneRay :=
  (pull V k s τ a, (lift k (min s (pull V k s τ a)) a).absolute (pull V k s τ a))

theorem prd_fwd (ht : τ ((a.addIndex l).exitRay V) ≤ a.exitTime V)
    (h : lab (rcd τ ((a.addIndex l).exitRay V)) = (m, k)) :
    prd V k (-(m : ℝ)) τ a = rcd τ ((a.addIndex l).exitRay V) := by
  obtain ⟨h1, h2, h3, -⟩ := piece_fwd ht h
  unfold prd
  rw [rcd_eq ht, h3, min_eq_left h1.le, ← h2]

/-- the converse on the event that the integers agree -/
theorem prd_bwd (ht : τ ((a.addIndex l).exitRay V) ≤ a.exitTime V)
    (hl : l = k - turn (a.U (min (-(m : ℝ)) (pull V k (-(m : ℝ)) τ a))))
    (h : lab (prd V k (-(m : ℝ)) τ a) = (m, k)) :
    prd V k (-(m : ℝ)) τ a = rcd τ ((a.addIndex l).exitRay V) := by
  have h1 : lower (pull V k (-(m : ℝ)) τ a) = m := congrArg Prod.fst h
  have h3 : -(m : ℝ) < pull V k (-(m : ℝ)) τ a := by
    have := lower_lt (pull V k (-(m : ℝ)) τ a)
    rwa [h1] at this
  rw [min_eq_left h3.le] at hl
  have h5 : a.addIndex l = lift k (-(m : ℝ)) a := by rw [hl]; rfl
  have h6 : pull V k (-(m : ℝ)) τ a = τ ((a.addIndex l).exitRay V) := by
    have h7 : pull V k (-(m : ℝ)) τ a =
        min (a.exitTime V) (max (-(m : ℝ)) (τ ((a.addIndex l).exitRay V))) := by
      rw [h5]; rfl
    rw [h7] at h3 ⊢
    have h8 := h3.trans_le (min_le_right _ _)
    have h9 : -(m : ℝ) < τ ((a.addIndex l).exitRay V) := by
      rcases lt_max_iff.1 h8 with h | h
      · exact absurd h (lt_irrefl _)
      · exact h
    rw [max_eq_right h9.le, min_eq_right ht]
  unfold prd
  rw [min_eq_left h3.le, ← h5, h6, rcd_eq ht]

end Point

end IGBlueprint.Lib.N22_1Fin
