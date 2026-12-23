import IGBlueprint.Lib.N57_1FinChd
import IGBlueprint.Lib.N9_1FinKit
import IGBlueprint.Lib.N15_1Gt4

/-!
# Node 69.1: a chord near its start

`early_two`: the chord with the word `(a; b)`, `a` not negative and `b` above the critical weight, has cuts at arbitrarily small times. This is the
argument of 57.1 for the word `(0; b)`: a larger `a` only pushes the left walk farther from the opposite ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.N17_1Fin IGBlueprint.Lib.N17_3Fin
open IGBlueprint.Lib.N57_1Fin (Early weights pair_far early_of early_map FarContact)
open QuantumZipper (chiC)

variable {K a b : ℝ}

/-- The left walk does not visit the opposite ray. -/
theorem open_weight (hK : narrow K) (ha : 0 ≤ a) :
    avoid (dual K) ≤ (sleLambda K * (a - crit K - 1) + ang .left * chiC (dual K)) / sleLambda (dual K) - 1 := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hl := N17_1Fin.lam_pos (dual_pos' hK0)
  have hl' := N17_1Fin.lam_pos hK0
  rw [← (weights hK).1]
  have h1 : sleLambda K * (0 - crit K - 1) ≤ sleLambda K * (a - crit K - 1) := mul_le_mul_of_nonneg_left (by linarith) hl'.le
  exact sub_le_sub_right (div_le_div_of_nonneg_right (by linarith) hl.le) 1

/-- **The chord with word `(a; b)`, `a` not negative and `b` above the critical weight.** -/
theorem early_two (hK : narrow K) (ha : 0 ≤ a) (hr : crit K < b) : ∀ᵐ c ∂adjLaw K a b, Early c := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hk := flow_dual hK
  have hk2 : 2 < dual K := by
    unfold dual; rw [lt_div_iff₀ hK0]; linarith [hK.2]
  have hc := crit_gt hK
  have hl : crit K < a := (crit_lt hK).trans_le ha
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_frame hK.1 (duo_valid (K := K) (l := a) (r := b))
    (N7_1.legal_adj (by linarith) (by linarith)) (duo_word hK0)
  obtain ⟨p1, p2⟩ := wall_legal hK .left hl.le hr.le (by simp) fun _ => hr
  obtain ⟨q1, q2⟩ := wall_legal hK .right hl.le hr.le (fun _ => hl) (by simp)
  have w1 := wall_word (K := K) (l := a) (r := b) .left
  have w2 := wall_word (K := K) (l := a) (r := b) .right
  obtain ⟨Γ, ζ, f1, f2⟩ := first_line hK F .left (by rw [w1]; exact N7_1.legal_adj p1 p2)
  obtain ⟨Δ, ξ, g1, g2⟩ := first_line hK F .right (by rw [w2]; exact N7_1.legal_adj q1 q2)
  have m1 := line_law hK p1 p2 w1 f1
  have hang : ang .right < ang .left := by simp [ang, Side.sign]; linarith [Real.pi_pos]
  obtain ⟨-, ⟨M, hM, hR⟩, -⟩ := N27_4Fin.pair_law hk F.valid hang (by rw [w1]; exact N7_1.legal_adj p1 p2)
    (by rw [w2]; exact N7_1.legal_adj q1 q2) f1 g1
  have e2 := (weights hK).2
  have hfar : ∀ᵐ ω ∂P, FarContact (lineOf Γ ζ ω) (lineOf Δ ξ ω) := by
    refine pair_far (b := (ang .left - ang .right) * chi (dual K) / lam (dual K) - 2) hk p1 (open_weight hK ha) p2 q2 ?_ ?_ m1 (R := lineOf Δ ξ)
      ⟨M, hM, hR.mono fun c h => by rw [← w2]; exact h.1⟩
    · rw [e2]; linarith [hk.2]
    · rw [e2]; unfold avoid; linarith
  have hhalf : ∀ᵐ ω ∂P, halfChord (X ω).path := by
    have h1 := N16_1Fin.ae_halfChord hK0 (show (-2 : ℝ) < a by linarith) (show -2 < b by linarith)
    rw [show adjLaw K a b = P.map fun ω => (X ω).path from F.law.symm] at h1
    exact ae_of_ae_map F.meas h1
  have hex := N17_2Rev.continuous_exchange
  have hpath : ∀ᵐ ω ∂P, Early (X ω).path := by
    filter_upwards [f2, g2, F.front (by linarith [hK.1]), hfar, hhalf] with ω a1 a2 ⟨L, R, a3, a4, a5⟩ a6 a7
    obtain rfl := front_line a1.1 ⟨a3.order.1, a3.order.2.2.1⟩ (a4 ▸ a1.2.2)
    obtain rfl := front_line a2.1 ⟨a3.order.2.1, a3.order.2.2.2.1⟩ (a5 ▸ a2.2.2)
    have h1 : Early ((X ω).path.map exchange) := by
      refine early_of a3.order ?_ ?_ a6
      · rw [N6_3Fin.map_start_of hex, a7.1]; exact N6_3.exchange_zero
      · rw [N6_3Fin.map_finish_of hex, a7.2.1]; exact N7_1C.exchange_pole
    have h2 := early_map hex.continuousOn (fun x _ y _ e => by
      rw [← N3_2.exchange_exchange x, ← N3_2.exchange_exchange y, e]) h1
    rwa [exch_exch] at h2
  have e : adjLaw K a b = P.map (F.meas.mk _) := F.law.symm.trans (Measure.map_congr F.meas.ae_eq_mk)
  rw [e]
  refine AeFactor.ae_map_of_ae F.meas.measurable_mk ?_
  filter_upwards [hpath, F.meas.ae_eq_mk] with ω h1 h2
  rw [← h2]; exact h1

end IGBlueprint.Lib.N69_1Fin
