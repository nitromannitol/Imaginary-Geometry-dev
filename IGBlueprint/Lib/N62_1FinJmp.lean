import IGBlueprint.Lib.N62_1FinMrk
import IGBlueprint.Lib.N43_3FinGapC
import IGBlueprint.Lib.N27_6FinTer
import IGBlueprint.Lib.N27_6FinPoc

/-!
# Node 62.1, second clause: the jump law of a landed ray

`jumps`: for almost every field, if the ray lands at a regular point, then the terminal index exists and is the only mark, the two jumps
are in the window of 27.6, and the sum and the forward weights are as stated.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N62_2Fin

theorem flowing_dual {K : ℝ} (hK : narrow K) : flowing (dual K) := by
  have h0 : 0 < K := by linarith [hK.1]
  refine ⟨by unfold dual; positivity, ?_⟩
  unfold dual; rw [div_lt_iff₀ h0]; linarith [hK.1]

/-- The height of the wall in the chart. -/
theorem c_eq (a : Arrival) : a.c = a.b.value a.x + a.θ * chi a.k := rfl

/-- A wall gap is a jump. -/
theorem gap_jump {a : Arrival} {e : Side} {d : ℝ} {j : ℤ}
    (h : d = (pas a).offset + j * period a.k + e.select (-lam a.k) (lam a.k - period a.k) - a.b.value a.x) :
    e.sign * d = genuineJump a.k a.c j e.opp := by
  have ho : (pas a).offset = -a.θ * chi a.k := by
    show -a.θ * chi a.k - ((0 : ℤ) : ℝ) * _ = _
    rw [Int.cast_zero, zero_mul, sub_zero]
  rw [h, ho]
  unfold genuineJump arriveHeight
  rw [c_eq]
  cases e
  · show (-1 : ℝ) * (-a.θ * chi a.k + j * period a.k + -lam a.k - a.b.value a.x) =
      1 * (a.b.value a.x + a.θ * chi a.k - (-lam a.k + j * period a.k))
    ring
  · show (1 : ℝ) * (-a.θ * chi a.k + j * period a.k + (lam a.k - period a.k) - a.b.value a.x) =
      -1 * (a.b.value a.x + a.θ * chi a.k - (lam a.k - period a.k + j * period a.k))
    ring

/-- The two arithmetic clauses. -/
theorem arith (a : Arrival) (hk : 0 < a.k) :
    a.jump .left + a.jump .right = 2 * lam a.k - period a.k ∧ ∀ s, a.forwardWeight s = a.jump s / lam a.k - 2 := by
  have hl : lam a.k ≠ 0 := (N4_3.lam_pos hk).ne'
  constructor
  · show (-1 : ℝ) * (a.c - (lam a.k - period a.k + a.index * period a.k)) + 1 * (a.c - (-lam a.k + a.index * period a.k)) = _
    ring
  · intro s
    cases s
    · show (-1 : ℝ) * (a.c + (-(-1 : ℝ) * lam a.k - (lam a.k - period a.k + a.index * period a.k))) / lam a.k - 1 =
        (-1 : ℝ) * (a.c - (lam a.k - period a.k + a.index * period a.k)) / lam a.k - 2
      field_simp; ring
    · show (1 : ℝ) * (a.c + (-(1 : ℝ) * lam a.k - (-lam a.k + a.index * period a.k))) / lam a.k - 1 =
        (1 : ℝ) * (a.c - (-lam a.k + a.index * period a.k)) / lam a.k - 2
      field_simp; ring

/-- **The jump law of a landed ray.** -/
theorem jumps {k θ : ℝ} {b : Steps} {z : ℂ} (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ∀ᵐ h ∂b.law,
    let a : Arrival := ⟨k, θ, b, z, h⟩
    a.regularHit → a.jumpLaw := by
  filter_upwards [markStep (θ := θ) hk hb hz, indexStep k θ b z hk hb hz,
    N43_3Fin.ae_gap (θ := θ) N27_6Fin.geometry N27_6Fin.overshoot hk hb hz,
    landStep N31_2Fin.n31_2 k θ b z hk hb hz, ae_fine_half (θ := θ) hk hb hz] with h h1 h2 h3 ⟨q, hq, hl⟩ hf a hreg
  have hqx : q = realPt a.x := by
    have h4 : (Ray.limitPath hWin z (halfRay k θ b z h)).finish = q := (closeStep z _ q hz hf hq hl).2.1
    exact h4.symm.trans hreg.1.2.2
  have h5 := h3 a.x (by simpa using hreg.2) (hqx ▸ hl)
  -- the terminal index and the window
  obtain ⟨d, ⟨j, hj, hd⟩, hw⟩ := h5 .left
  obtain ⟨d', ⟨j', hj', hd'⟩, hw'⟩ := h5 .right
  have hm : a.marked j := h1 j hreg hj
  have hjj : j = j' := h2 j j' hm hj'
  subst hjj
  have hex : a.marked a.index := Classical.epsilon_spec ⟨j, hm⟩
  have hi : a.index = j := h2 a.index j hex hj
  have ha := arith a hk.1
  refine ⟨hex, fun n hn => by rw [hi]; exact h2 n j hn hj, fun s => ?_, ha.1, ha.2⟩
  rw [hi]
  cases s with
  | left =>
    have e := gap_jump (a := a) (e := .right) hd'
    rw [show genuineJump a.k a.c j .left = Side.right.sign * d' from e.symm]
    have := hw'
    constructor <;> [linarith [this.1]; linarith [this.2]]
  | right =>
    have e := gap_jump (a := a) (e := .left) hd
    rw [show genuineJump a.k a.c j .right = Side.left.sign * d from e.symm]
    have := hw
    constructor <;> [linarith [this.1]; linarith [this.2]]

end IGBlueprint.Lib.N62_1Fin
