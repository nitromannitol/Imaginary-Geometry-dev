import IGBlueprint.Lib.N79_1FedPdsTop

/-!
# The correct part of `StayRule` of node 79.1: ordered roots

`StayRule` and `StayEdge` are false for `n = 1`, `y' < y` and for `n = -1`, `y < y'` (paper, `q > 2`): then the line of the larger angle starts on the right, and the two lines
can merge after a relative turn of `2π` and run together to a real point between the roots, where they separate. `stay_ordered`: with `n (y - y') ≤ 0` the rule holds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPds

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1FedPsd (flat flatLine)
open IGBlueprint.Lib.N79_1FedRwf (Apart)
open IGBlueprint.Lib.N79_1FedRwl (flat_valid flat_spec restrict_twice small_win small_le near_mono)
open IGBlueprint.Lib.N79_1Edge (halfD)
open IGBlueprint.Lib.N79_1FedCon (disc_le)
open IGBlueprint.AnnularCut (halfDisc)

variable {q : ℝ}

/-- `StayRule` with the additional hypothesis `n (y - y') ≤ 0`: the line of the larger angle does not start on the right. -/
def StayOrdered : Prop := ∀ q : ℝ, flowing q → ∀ (v : ℝ) (n : ℤ) (c ε y c' ε' y' : ℚ), 0 < ε → 0 < ε' → |(c' : ℝ) - c| + ε' ≤ ε → |(y : ℝ) - c| < ε → |(y' : ℝ) - c'| < ε' →
  ((flat (v - n * (2 * π * chi q))).word q (-(y : ℝ)) 0).ready → ((flat v).word q (-(y' : ℝ)) 0).ready → (n : ℝ) * ((y : ℝ) - y') ≤ 0 →
    ∀ᵐ h ∂(flat v).law,
      let g := restrictField (halfDisc c ε) h
      let L := flatLine q (v - n * (2 * π * chi q)) c ε y (shift g (-(n * (2 * π * chi q))))
      let L' := flatLine q v c' ε' y' (restrictField (halfDisc c' ε') g)
      ∀ σ₁ σ₂ : ℝ, 0 ≤ σ₁ → σ₁ < σ₂ → σ₂ < 1 → (∀ σ ∈ Icc σ₁ σ₂, L'.run σ ∈ L.trace) → ∃ σ₃, σ₂ < σ₃ ∧ σ₃ ≤ 1 ∧ ∀ σ ∈ Icc σ₂ σ₃, L'.run σ ∈ L.trace

/-- Two lines whose angles differ by whole turns have no common arc, if the larger angle is not on the right. -/
theorem turn_apart (hq : flowing q) {v x x' θ θ' : ℝ} {n : ℤ} (hn : n ≠ 0) (hθ : θ' = θ + n * (2 * π)) (h : ((flat v).word q x θ).ready)
    (h' : ((flat v).word q x' θ').ready) (hx : (n : ℝ) * (x' - x) ≤ 0) : ∀ᵐ g ∂(flat v).law, Apart ((flat v).line q x' θ' g) ((flat v).line q x θ g) := by
  have hp := Real.two_pi_pos
  rcases lt_or_gt_of_ne hn with h1 | h1
  · have m1 : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    exact (ordered_apart hq (show x ≤ x' by nlinarith) (by rw [hθ]; nlinarith) h' h).mono fun _ a => a.1
  · have m1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact (ordered_apart hq (show x' ≤ x by nlinarith) (by rw [hθ]; nlinarith) h h').mono fun _ a => a.2

/-- **`StayRule` for ordered roots.** -/
theorem stay_ordered : StayOrdered := by
  intro q hq v n c ε y c' ε' y' hε hε' hcc hy hy' hr hr' hord
  have hχ : 0 < chi q := N43_1Fin.chi_pos hq
  have hv := flat_valid v
  have r1 := flat_ready hq hr
  obtain ⟨t1, f1⟩ := flat_facts hq r1
  obtain ⟨t2, f2⟩ := flat_facts hq hr'
  have hS : halfD c' ε' ⊆ halfD c ε := image_mono fun ζ hζ => ⟨hζ.1, by simpa using small_le hcc (ζ := ζ) (r := 0) (by simpa using hζ.2)⟩
  have key : ∀ᵐ h ∂(flat v).law, ∀ σ₁ σ₂ : ℝ, 0 ≤ σ₁ → σ₁ < σ₂ → σ₂ < 1 →
      (∀ σ ∈ Icc σ₁ σ₂, (((flat v).line q (-(y' : ℝ)) 0 h).through (halfD c' ε')ᶜ).run σ ∈
        (((flat v).line q (-(y : ℝ)) (-(n * (2 * π * chi q)) / chi q) h).through (halfD c ε)ᶜ).trace) →
      ∃ σ₃, σ₂ < σ₃ ∧ σ₃ ≤ 1 ∧ ∀ σ ∈ Icc σ₂ σ₃, (((flat v).line q (-(y' : ℝ)) 0 h).through (halfD c' ε')ᶜ).run σ ∈
        (((flat v).line q (-(y : ℝ)) (-(n * (2 * π * chi q)) / chi q) h).through (halfD c ε)ᶜ).trace := by
    have hang : -(n * (2 * π * chi q)) / chi q = -(n * (2 * π)) := by field_simp
    have hpos : ∀ h, ((flat v).line q (-(y' : ℝ)) 0 h).start = pt ((-(y' : ℝ) : ℝ) : ℂ) → ((flat v).line q (-(y' : ℝ)) 0 h).trace ⊆ closure half →
        0 < ((flat v).line q (-(y' : ℝ)) 0 h).firstTime (halfD c' ε')ᶜ := fun h h1 h2 => N79Edges.firstTime_pos h1 h2 (N79_1Clo.neg_near hy')
    by_cases hn : n = 0
    · subst hn
      simp only [Int.cast_zero, zero_mul, neg_zero, zero_div] at r1 t1 f1 ⊢
      filter_upwards [f1, f2, N79_1Cov.pair_join hq hv hr' r1] with h a1 a2 a3 σ₁ σ₂ h0 h1 h2 hon
      exact go_on a3 t2 a2.1 a1.1 a2.2.1 a1.2.1 a1.2.2.2 hS (hpos h a2.2.2.1 a2.2.2.2) h0 h1 h2 hon
    · filter_upwards [f2, turn_apart hq hn (by rw [hang]; ring) r1 hr' (by linarith)] with h a2 a3 σ₁ σ₂ h0 h1 h2 hon
      exact (no_arc a3 (hpos h a2.2.2.1 a2.2.2.2) h0 h1 h2 hon).elim
  filter_upwards [key, flat_shift hq v _ hy hr, (flat_spec hq v hy' hr').2] with h k1 k2 k3
  simp only
  rw [k2, restrict_twice (small_win hcc) (disc_le _ _), k3]
  exact k1

end IGBlueprint.Lib.N79_1FedPds
