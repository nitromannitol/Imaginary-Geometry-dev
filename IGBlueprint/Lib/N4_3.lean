import IGBlueprint.Lib.N4_3Start

/-!
# Node 4.3: the algebraic reduction

In the pole chart the two terminal weights of a fresh landing at `x ≠ 0` sum to
`κ - 6 - j`, where `j` is the height jump divided by `λ`, because `period κ / λ κ = 4 - κ`.
So the two bounds `κ/2 - 2 ≤ r_L, r_R` force `j ≤ -2` (`jump_le`). The point `x = 0` is the
launch: a curve starting there has no fresh landing at it (`not_fresh_zero`). `reduce` assembles
node 4.3 from these two facts, stated on the unfolded definitions of `S04Path` (this file must
not import that module).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N4_3

open IGBlueprint

theorem lam_pos {k : ℝ} (hk : 0 < k) : 0 < lam k := by
  show 0 < Real.pi / Real.sqrt k
  exact div_pos Real.pi_pos (Real.sqrt_pos.2 hk)

/-- `period κ / λ κ = 2 √κ χ = 4 - κ`. -/
theorem period_div_lam {k : ℝ} (hk : 0 < k) : period k / lam k = 4 - k := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  show 2 * π * (2 / Real.sqrt k - Real.sqrt k / 2) / (π / Real.sqrt k) = 4 - k
  rw [div_eq_iff (div_pos Real.pi_pos hs).ne']
  field_simp
  nlinarith [Real.sq_sqrt hk.le]

/-- For `x ≠ 0` the two terminal bounds force the jump to be at most `-2`. -/
theorem jump_le {k x hp hm : ℝ} (hk : 0 < k) (hx : x ≠ 0)
    (hL : avoid k ≤ -(hp + if 0 < x then period k else 0) / lam k - 1)
    (hR : avoid k ≤ (hm - if x < 0 then period k else 0) / lam k - 1) :
    (hp - hm) / lam k ≤ -2 := by
  have hP := period_div_lam hk
  unfold avoid at hL hR
  have e1 : -(hp + period k) / lam k = -(hp / lam k) - period k / lam k := by ring
  have e2 : (hm - period k) / lam k = hm / lam k - period k / lam k := by ring
  have e3 : -(hp + 0) / lam k = -(hp / lam k) := by ring
  have e4 : (hm - 0) / lam k = hm / lam k := by ring
  have e5 : (hp - hm) / lam k = hp / lam k - hm / lam k := by ring
  rw [e5]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_neg (not_lt.2 h.le), e3] at hL
    rw [if_pos h, e2, hP] at hR
    linarith
  · rw [if_pos h, e1, hP] at hL
    rw [if_neg (not_lt.2 h.le), e4] at hR
    linarith

/-- The body of `S04Path.FreshLanding`. -/
def Fresh (c : Curve) (x : ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ c.run b = realPt x ∧
    realPt x ∉ c.run '' Ico 0 b ∧ (c.part a b).Simple ∧ c.run '' Ioo a b ⊆ half ∧
    Disjoint (c.run '' Ioo a b) (c.run '' Icc 0 a)

/-- A curve launched at `0` has no fresh landing at `0`. -/
theorem not_fresh_zero {c : Curve} (h : c.start = realPt 0) : ¬ Fresh c 0 := by
  rintro ⟨a, b, ha, hab, -, -, hnot, -⟩
  exact hnot ⟨0, ⟨le_rfl, ha.trans_lt hab⟩, h⟩

/-- Node 4.3 from its two remaining inputs: the launch is at `0`, and for `x ≠ 0` a fresh
landing at `x` has both terminal weights at least `κ/2 - 2`. -/
theorem reduce {μ : Measure Curve} {k x : ℝ} (hk : 0 < k) (f : ℝ → ℝ)
    (hZ : ∀ᵐ c ∂μ, c.start = realPt 0)
    (hT : x ≠ 0 → ∀ᵐ c ∂μ, Fresh c x →
      avoid k ≤ -(limUnder (𝓝[>] x) f + if 0 < x then period k else 0) / lam k - 1 ∧
      avoid k ≤ (limUnder (𝓝[<] x) f - if x < 0 then period k else 0) / lam k - 1) :
    ∀ᵐ c ∂μ, Fresh c x →
      (limUnder (𝓝[>] x) f - limUnder (𝓝[<] x) f) / lam k ≤ -2 ∧
      avoid k ≤ -(limUnder (𝓝[>] x) f + if 0 < x then period k else 0) / lam k - 1 ∧
      avoid k ≤ (limUnder (𝓝[<] x) f - if x < 0 then period k else 0) / lam k - 1 := by
  by_cases hx : x = 0
  · subst hx
    filter_upwards [hZ] with c hc hF
    exact absurd hF (not_fresh_zero hc)
  · filter_upwards [hT hx] with c h hF
    obtain ⟨hL, hR⟩ := h hF
    exact ⟨jump_le hk hx hL hR, hL, hR⟩

/-- Node 4.3 from the measurability of the path map and the terminal bounds at `x ≠ 0`. -/
theorem reduce_chordal {k x : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered)
    (hp : AEMeasurable Stage.path (stageLaw k w))
    (hT : x ≠ 0 → ∀ᵐ c ∂chordal k w, Fresh c x →
      avoid k ≤ -(limUnder (𝓝[>] x) (w.heights k) + if 0 < x then period k else 0) / lam k - 1 ∧
      avoid k ≤ (limUnder (𝓝[<] x) (w.heights k) - if x < 0 then period k else 0) / lam k - 1) :
    ∀ᵐ c ∂chordal k w, Fresh c x →
      (limUnder (𝓝[>] x) (w.heights k) - limUnder (𝓝[<] x) (w.heights k)) / lam k ≤ -2 ∧
      avoid k ≤ -(limUnder (𝓝[>] x) (w.heights k) + if 0 < x then period k else 0) / lam k - 1 ∧
      avoid k ≤ (limUnder (𝓝[<] x) (w.heights k) - if x < 0 then period k else 0) / lam k - 1 :=
  reduce hk (w.heights k) (IGBlueprint.Lib.N4_3Start.ae_start hk hw hp) hT

end IGBlueprint.Lib.N4_3
