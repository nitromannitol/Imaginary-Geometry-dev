import IGBlueprint.Lib.N79_1FedPteTxt
import IGBlueprint.Lib.N79_1FedPdm

/-!
# Node 79.1, part O1b of `LateDoorS`: the flat side of a door lies on one side of the tip

The door is on the past lowered by `k` turns, and `f` reads it in the cover of the domain after the time `s`. There the tip is the driver `r.W s`.

* `door_arc`: the flat side lies strictly between the turns `k` and `k + 1` of the force point `r.V 0 s`.
* **`doorSide : DoorSide`**: `0 < k * ((f ξ).re - r.W s)`. The flat side is on the right of the tip for `k > 0` and on the left for `k < 0`.
* `side_of_tip`: if a root `-y'` is on the tip side of the contact `ξ` (`0 < ((f ξ).re - r.W s) * (ξ + y')`), it is on the old side, `0 < k * (ξ + y')`.
* `side_agree`: such a root and a root with `Door.Side rot A t k` are on the same side of the contact.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPtb

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedPtd IGBlueprint.Lib.N79_1FedPdm
open IGBlueprint.Lib.N79_1Edge (rot)

/-- **Part O1b (deterministic): the side of the wall.** For all doors on the past lowered by `k` turns the flat side is on one side of the tip `r.W s` in the cover,
with the sign of `k`. -/
def DoorSide : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ r : Radial, Rn p I r →
  ∀ (x : ℝ) (s : ℝ≥0) (k : ℤ), k ≠ 0 → ∀ (o ρ : ℝ) (d : Door) (f : ℂ → ℂ) (a : ℂ → ℝ), d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ → After I r s d f a →
    ∀ ξ : ℝ, |ξ + d.c| < 2 * (d.ε : ℝ) → 0 < (k : ℝ) * ((f ξ).re - r.W s)

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {r : Radial} {s : ℝ≥0} {k : ℤ} {o ρ : ℝ} {d : Door} {f : ℂ → ℂ} {a : ℂ → ℝ}

/-- **The arc of the flat side**: between the turns `k` and `k + 1` of the force point. -/
theorem door_arc (hI : I.marked) (ht : TipRead I) (hr : Rn p I r) (hd : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hf : After I r s d f a) {ξ : ℝ}
    (h : |ξ + d.c| < 2 * (d.ε : ℝ)) : (f ξ).re ∈ Ioo (r.V 0 s + k * (2 * π)) (r.V 0 s + 2 * π + k * (2 * π)) := by
  have hs : ξ ∈ side d := mem_side.2 h
  have h2 := Real.two_pi_pos
  set j : ℤ := ⌊((f ξ).re - r.V 0 s) / (2 * π)⌋ with hj
  have h3 : (j : ℝ) * (2 * π) ≤ (f ξ).re - r.V 0 s := (le_div_iff₀ h2).1 (Int.floor_le _)
  have h4 : (f ξ).re - r.V 0 s < (j + 1) * (2 * π) := (div_lt_iff₀ h2).1 (Int.lt_floor_add_one _)
  obtain ⟨c, h5, h6, h7⟩ := arc_up hf hs (β := r.V 0 s + 2 * π + j * (2 * π)) (by linarith)
  have h8 : j = k := one_turn hI ht hr hd hf h5 h6 j fun w hw => ⟨by linarith [(h7 w hw).1], (h7 w hw).2⟩
  rw [h8] at h3 h4
  exact ⟨lt_of_le_of_ne (by linarith) (off_force hI ht hr hd hf hs k).symm, by linarith⟩

theorem door_side (hI : I.marked) (ht : TipRead I) (hr : Rn p I r) (hk : k ≠ 0) (hd : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hf : After I r s d f a) {ξ : ℝ}
    (h : |ξ + d.c| < 2 * (d.ε : ℝ)) : 0 < (k : ℝ) * ((f ξ).re - r.W s) := by
  obtain ⟨h1, h2⟩ := door_arc hI ht hr hd hf h
  have hgap : 0 ≤ r.V 0 s + 2 * π - r.W s ∧ r.V 0 s + 2 * π - r.W s ≤ 2 * π := hr.run.force.mem s
  have h3 := Real.two_pi_pos
  rcases lt_or_gt_of_ne hk with h0 | h0
  · have h4 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast h0
    exact mul_pos_of_neg_of_neg (by exact_mod_cast h0) (by nlinarith [hgap.2])
  · have h4 : (1 : ℝ) ≤ k := by exact_mod_cast h0
    exact mul_pos (by exact_mod_cast h0) (by nlinarith [hgap.1])

/-- **`DoorSide`.** -/
theorem doorSide : DoorSide := fun _ _ _ hI _ ht _ hr _ _ _ hk _ _ _ _ _ hd hf _ h => door_side hI ht hr hk hd hf h

/-- A root on the tip side of the contact is on the old side. -/
theorem side_of_tip (hI : I.marked) (ht : TipRead I) (hr : Rn p I r) (hk : k ≠ 0) (hd : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hf : After I r s d f a) {ξ y' : ℝ}
    (h : |ξ + d.c| < 2 * (d.ε : ℝ)) (hy : 0 < ((f ξ).re - r.W s) * (ξ + y')) : 0 < (k : ℝ) * (ξ + y') := by
  have h1 := mul_pos (door_side hI ht hr hk hd hf h) hy
  have h2 : 0 < ((f ξ).re - r.W s) ^ 2 * (k * (ξ + y')) := by
    have e : (k : ℝ) * ((f ξ).re - r.W s) * (((f ξ).re - r.W s) * (ξ + y')) = ((f ξ).re - r.W s) ^ 2 * (k * (ξ + y')) := by ring
    rwa [e] at h1
  exact pos_of_mul_pos_right h2 (sq_nonneg _)

/-- **The two roots are on the same side of the contact**: the root `-y` with `Door.Side` for the turn `k`, and a root `-y'` on the tip side. -/
theorem side_agree (hI : I.marked) (ht : TipRead I) (hr : Rn p I r) (hd : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hf : After I r s d f a) {A : Curve} {t ξ y' : ℝ} {y : ℚ}
    (hS : d.Side rot A t k y) (h : |ξ + d.c| < d.ε) (e : A.run t = rot (pt (d.Θ ξ))) (hy : 0 < ((f ξ).re - r.W s) * (ξ + y')) : 0 < (ξ + y) * (ξ + y') := by
  have h1 : 0 < (k : ℝ) * (ξ + y) := hS ξ h e
  have hk : k ≠ 0 := by rintro rfl; simp at h1
  have hε : (0 : ℝ) < d.ε := by exact_mod_cast hd.pos
  have h2 := mul_pos h1 (side_of_tip hI ht hr hk hd hf (by linarith) hy)
  have h3 : 0 < (k : ℝ) ^ 2 * ((ξ + y) * (ξ + y')) := by
    have e' : (k : ℝ) * (ξ + y) * (k * (ξ + y')) = (k : ℝ) ^ 2 * ((ξ + y) * (ξ + y')) := by ring
    rwa [e'] at h2
  exact pos_of_mul_pos_right h3 (sq_nonneg _)

end IGBlueprint.Lib.N79_1FedPtb
