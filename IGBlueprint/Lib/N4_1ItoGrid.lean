import IGBlueprint.Lib.N4_1ItoTrade
import IGBlueprint.Lib.SemimartItoC

/-! Sum the local error against an increasing function of bounded
total increment. Its path dependence is arbitrary. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open Semimart
variable {Ω : Type*} {M Q D H G : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} {ω : Ω} {C : ℝ}

def tradeError (M Q D H G : ℝ≥0 → Ω → ℝ) (ω : Ω) (u v : ℝ≥0) : ℝ :=
  G v ω - G u ω - (D u ω * (M v ω - M u ω) + H u ω * (Q v ω - Q u ω))

theorem grid_trade_bound (hst : s ≤ t) {n : ℕ} (hn : n ≠ 0)
    {L : ℝ≥0 → ℝ} {e : ℝ}
    (he : ∀ i < n, let u := grid s t n i
                   let v := grid s t n (i+1)
                   |tradeError M Q D H G ω u v| ≤ C * |M v ω - M u ω|^3 + e * (L v - L u)) :
    |G t ω - G s ω - (trade M D s t n ω + trade Q H s t n ω)| ≤
      C * cubeSum (fun _ : Unit => M) s t () n ω + e * (L t - L s) := by
  have hg := Finset.sum_range_sub (fun i => G (grid s t n i) ω) n
  have hl := Finset.sum_range_sub (fun i => L (grid s t n i)) n
  rw [grid_zero,grid_self hst hn] at hg hl
  rw [← hg,← hl]
  unfold trade cubeSum
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i hi => he i (Finset.mem_range.mp hi)))

/-- The coarse bound holds for every pair of times and the refined
bound holds on all sufficiently short intervals of the given path. -/
def ControlledTrades (M Q D H G : ℝ≥0 → Ω → ℝ) (C B : ℝ) (ω : Ω) : Prop :=
  ∃ L : ℝ≥0 → ℝ, (∀ u v, u ≤ v → 0 ≤ L v - L u ∧ L v - L u ≤ B) ∧
    (∀ u v, u ≤ v → |tradeError M Q D H G ω u v| ≤
      C * |M v ω - M u ω|^3 + B * (L v - L u)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ≥0, u ≤ v → (v : ℝ) - u ≤ δ →
      |tradeError M Q D H G ω u v| ≤ C * |M v ω - M u ω|^3 + ε * (L v - L u)

theorem grid_trade_limit {B : ℝ} (hb : 0 ≤ B) (hst : s ≤ t)
    (h : ControlledTrades M Q D H G C B ω) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |G t ω - G s ω - (trade M D s t n ω + trade Q H s t n ω)| ≤
        C * cubeSum (fun _ : Unit => M) s t () n ω + ε := by
  obtain ⟨L,hl,-,hsmall⟩ := h
  intro ε hε
  let e := ε / (B+1)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨δ,hδ,hstep⟩ := hsmall e he
  filter_upwards [eventually_ne_atTop (0 : ℕ),
    (tendsto_order.1 (tendsto_mesh (s := s) (t := t))).2 δ hδ] with n hn hmesh
  have hle : e * (L t - L s) ≤ ε :=
    (mul_le_mul_of_nonneg_left ((hl _ _ hst).2.trans (le_add_of_nonneg_right zero_le_one)) he.le).trans
      (div_mul_cancel₀ ε (show B+1 ≠ 0 by positivity)).le
  refine le_trans (grid_trade_bound (L := L) (e := e) hst hn ?_) (add_le_add le_rfl hle)
  intro i _
  exact hstep _ _ (grid_mono n (Nat.le_succ i)) (by rw [grid_sub hst]; exact hmesh.le)

end IGBlueprint.Lib.N4_1
