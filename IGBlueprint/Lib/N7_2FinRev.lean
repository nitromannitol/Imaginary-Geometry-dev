import IGBlueprint.Lib.N7_2FinDens
import IGBlueprint.Lib.N7_2FinWall

/-!
# Node 7.2: the exponents after the end exchange

`S.turn` is the shape with positions `-1/x` in reversed order, on the opposite sides, and `turnV σ`
the reversed partial sums. `lam_turn`, `ups_turn` compare the exponents of `changeEnds c` with those
of `c`: the terms with the inverse chart agree, and the side derivatives gain the powers
`reversalExponent k` of the increments.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib

variable {k : ℝ}

/-- The shape after the end exchange. -/
def Shp.turn (S : Shp) : Shp where
  n t := S.n t.opp
  x t i := -(S.x t.opp i.rev)⁻¹
  mem t i := by
    have := neg_inv_ray (S.mem t.opp i.rev)
    rwa [opp_opp] at this
  mono t := fun i j h => by
    simp only [abs_neg, abs_inv]
    exact (inv_lt_inv₀ (abs_pos.2 (ray_ne (S.mem _ _))) (abs_pos.2 (ray_ne (S.mem _ _)))).2
      (S.mono t.opp (Fin.rev_lt_rev.2 h))

/-- The partial sums after the end exchange. -/
def turnV {S : Shp} (σ : Vals S) : Vals S.turn := fun t j => σ t.opp j.rev

/-- The powers of the side derivatives in the reversal. -/
def resE (k : ℝ) (c : Curve) {n : ℕ} (x : Fin n → ℝ) (υ : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, reversalExponent k (jmp υ i) * Real.log (sideD c (x i))

theorem hExp_neg (hk : k ≠ 0) (b : ℝ) :
    hExponent k (-b) = hExponent k b + reversalExponent k b := by
  unfold hExponent reversalExponent; field_simp; ring

theorem lam_neg (hk : k ≠ 0) (c : Curve) {n : ℕ} (x : Fin n → ℝ) (υ : Fin (n + 1) → ℝ) :
    lamE k c x (fun j => -υ j) = lamE k c x υ + resE k c x υ := by
  have h : ∀ i, jmp (fun j => -υ j) i = -jmp υ i := fun i => by unfold jmp; ring
  unfold lamE resE
  simp only [h, hExp_neg hk, add_mul, Finset.sum_add_distrib, neg_mul_neg]
  ring

theorem res_neg (c : Curve) {n : ℕ} (x : Fin n → ℝ) (υ : Fin (n + 1) → ℝ) :
    resE k c x (fun j => -υ j) = -resE k c x υ := by
  have h : ∀ i, jmp (fun j => -υ j) i = -jmp υ i := fun i => by unfold jmp; ring
  unfold resE
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h]; unfold reversalExponent; ring

section Turn

variable {S : Shp} {c : Curve} {t : Side}

section Raw

variable {n : ℕ} {s : Side} {x : Fin n → ℝ}

theorem raw_lam (hk : k ≠ 0) (hN : Nrm c s) (hs : c.Simple) (hc : halfChord c)
    (hx : ∀ i, x i ∈ s.ray) (υ : Fin (n + 1) → ℝ) :
    lamE k (changeEnds c) (fun i => -(x i.rev)⁻¹) (fun j => υ j.rev) =
      lamE k c x υ + resE k c x υ := by
  have e1 : ∑ i : Fin n, hExponent k (jmp (fun j => υ j.rev) i) *
      Real.log (sideD (changeEnds c) (-(x i.rev)⁻¹)) =
      ∑ i, hExponent k (-jmp υ i) * Real.log (sideD c (x i)) := by
    rw [← Equiv.sum_comp Fin.revPerm fun i => hExponent k (-jmp υ i) * Real.log (sideD c (x i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hN.turn_d hs hc (hx _), jmp_rev]; rfl
  have e2 : ∑ i : Fin n, ∑ j : Fin n, (if i < j then
      jmp (fun j => υ j.rev) i * jmp (fun j => υ j.rev) j / (2 * k) *
        Real.log (1 - sideRatio (changeEnds c) (-(x i.rev)⁻¹) (-(x j.rev)⁻¹)) else 0) =
      ∑ i, ∑ j, if i < j then jmp υ i * jmp υ j / (2 * k) *
        Real.log (1 - sideRatio c (x i) (x j)) else 0 := by
    rw [Finset.sum_comm, ← Equiv.sum_comp Fin.revPerm fun i => ∑ j, if i < j then
      jmp υ i * jmp υ j / (2 * k) * Real.log (1 - sideRatio c (x i) (x j)) else 0]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (Equiv.sum_comp Fin.revPerm fun j =>
      if Fin.revPerm i < j then jmp υ (Fin.revPerm i) * jmp υ j / (2 * k) *
        Real.log (1 - sideRatio c (x (Fin.revPerm i)) (x j)) else 0)
    simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
    split_ifs with h
    · rw [jmp_rev, jmp_rev, hN.turn_ratio hs hc (hx i.rev) (hx j.rev)]
      ring
    · rfl
  unfold lamE resE
  rw [e1, e2]
  simp only [hExp_neg hk, add_mul, Finset.sum_add_distrib]
  ring

theorem raw_ups (hN : Nrm c s) (hs : c.Simple) (hc : halfChord c)
    (hx : ∀ i, x i ∈ s.ray) (υ : Fin (n + 1) → ℝ) :
    upsE k (changeEnds c) s.opp (fun i => -(x i.rev)⁻¹) (fun j => υ j.rev) = upsE k c s x υ := by
  have hg : ∀ i : Fin n, Real.log |gS (changeEnds c) s.opp (-(x i.rev)⁻¹)| =
      -Real.log |gS c s (x i.rev)| := fun i => by
    rw [(hN.turn hs hc).2 _ (hx i.rev), abs_neg, abs_inv, Real.log_inv]
  unfold upsE
  rw [← Equiv.sum_comp Fin.revPerm fun i => (hExponent k (υ i.succ) - hExponent k (υ i.castSucc)) *
    Real.log |gS c s (x i)|]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hg]
  simp only [Fin.rev_succ, Fin.rev_castSucc, Fin.revPerm_apply]
  ring

end Raw

/-- **The side derivatives and ratios after the exchange.** -/
theorem lam_turn (hk : k ≠ 0) (hN : Nrm c t.opp) (hs : c.Simple) (hc : halfChord c)
    (υ : Fin (S.n t.opp + 1) → ℝ) :
    lamE k (changeEnds c) (S.turn.x t) (fun j => υ j.rev) =
      lamE k c (S.x t.opp) υ + resE k c (S.x t.opp) υ :=
  raw_lam hk hN hs hc (S.mem t.opp) υ

/-- **The inverse chart terms after the exchange.** -/
theorem ups_turn (hN : Nrm c t.opp) (hs : c.Simple) (hc : halfChord c)
    (υ : Fin (S.n t.opp + 1) → ℝ) :
    upsE k (changeEnds c) t (S.turn.x t) (fun j => υ j.rev) = upsE k c t.opp (S.x t.opp) υ := by
  have := raw_ups (k := k) hN hs hc (S.mem t.opp) υ
  rw [opp_opp] at this
  exact this

/-- **The exponent of one shore after the exchange.** -/
theorem tE_turn (hk : k ≠ 0) (σ : Vals S) : ∃ κ : ℝ, ∀ c : Curve, Nrm c t.opp → c.Simple →
    halfChord c → tE k (changeEnds c) S.turn t (turnV σ) =
      tE k c S t.opp σ + resE k c (S.x t.opp) (σ t.opp) + κ := by
  refine ⟨cstE k (S.turn.x t) (turnV σ t) - cstE k (S.x t.opp) (σ t.opp), fun c hN hs hc => ?_⟩
  unfold tE
  rw [show lamE k (changeEnds c) (S.turn.x t) (turnV σ t) = _ from lam_turn hk hN hs hc (σ t.opp),
    show upsE k (changeEnds c) t (S.turn.x t) (turnV σ t) = _ from ups_turn hN hs hc (σ t.opp)]
  ring

end Turn

/-- A pocket on the opposite side for the turned curve. -/
theorem nrm_turn {c : Curve} {t : Side} (hN : Nrm c t.opp) (hs : c.Simple) (hc : halfChord c) :
    Nrm (changeEnds c) t := by
  have := (hN.turn hs hc).1
  rwa [opp_opp] at this

end IGBlueprint.Lib.N7_2Fin
