import IGBlueprint.Lib.N76_6FinDefs
import IGBlueprint.Lib.N74_0Fin

/-!
# Node 76.6: reversal of the whole-plane trace

`n76_6_of`: the frozen statement from 74.0 and 74.3. `n76_6_of_fibre`: the same with 77.0 (`Fibre`) in place of 74.0. `low`: the case `q < 4` needs 74.0 only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N76_6Fin
open IGBlueprint
open IGBlueprint.Lib.N77_1Fin (Fibre)

/-- The wall in the middle of the sector. -/
def mid (q ρ : ℝ) : PairParameters := ⟨q, (ρ+2)*lam q, (ρ+2)*lam q/2⟩

theorem mid_good {q ρ : ℝ} (hq : 0 < q) (h4 : q < 4) (hρ : -2 < ρ) : (mid q ρ).good := by
  have h : 0 < (ρ+2)*lam q := mul_pos (by linarith) (N14_1.lam_pos' hq)
  exact ⟨⟨hq, h4⟩, half_pos h, half_lt_self h⟩

theorem mid_ρ {q ρ : ℝ} (hq : 0 < q) : (mid q ρ).ρ = ρ := by
  have h : lam q ≠ 0 := (N14_1.lam_pos' hq).ne'
  show (((ρ+2)*lam q-(ρ+2)*lam q/2)/lam q-2)+((ρ+2)*lam q/2/lam q-2)+2 = ρ
  field_simp
  ring

/-- The two marginals of an exchangeable coupling are invariant under the reversal. -/
theorem marginal_inv {M : Measure DirectedPair} {P : Measure Curve} (hc : Coupling M P P) (he : M.map swapReversed = M) :
    P.map invertedReverse = P := by
  have hi := N77_2Fin.meas_inv
  have h1 : M.map Prod.fst = P := hc.1
  have h2 : M.map Prod.snd = P := hc.2
  calc P.map invertedReverse = M.map (invertedReverse ∘ Prod.snd) := by rw [← h2, Measure.map_map hi measurable_snd]
    _ = (M.map swapReversed).map Prod.fst := by rw [Measure.map_map measurable_fst N74_0Fin.meas_swapReversed]; rfl
    _ = P := by rw [he, h1]

/-- **The case `q < 4`**, from 74.0 alone. -/
theorem low (h : Exchange) : LowStep := by
  intro q ρ μ hq h4 hρ
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  obtain ⟨h1, h2, h3⟩ := h (mid q ρ) (mid_good hq h4 hρ) (-Real.sqrt q*μ)
  have e1 : -(-Real.sqrt q*μ)/Real.sqrt (mid q ρ).q = μ := by
    show -(-Real.sqrt q*μ)/Real.sqrt q = μ
    field_simp
  have e2 : (-Real.sqrt q*μ)/Real.sqrt (mid q ρ).q = -μ := by
    show (-Real.sqrt q*μ)/Real.sqrt q = -μ
    field_simp
  rw [e1, mid_ρ hq] at h1 h3
  rw [e2] at h3
  have h5 : (wpTrace q ρ μ).map invertedReverse = wpTrace q ρ μ := marginal_inv h1 h2
  refine ⟨h5, ?_⟩
  have hc : Measurable conjugateCurve := N61_1.measurable_cmap N74_0Fin.continuous_star
  rw [← Measure.map_map hc N77_2Fin.meas_inv, h5]
  exact h3

/-- **The case `4 < q ≤ 8`**, from 74.3 and the reversal for the dual parameter. -/
theorem high (h : Counter) (hl : LowStep) : HighStep := by
  intro q ρ μ h4 h8 hρ
  rcases le_or_gt 0 ρ with h0 | h0
  · exact (h q ρ μ ⟨h4, h8⟩).1 h0
  · have hq : 0 < q := by linarith
    have hd : 0 < dual q := div_pos (by norm_num) hq
    refine (h q ρ μ ⟨h4, h8⟩).2 (by linarith) hρ h0 (hl _ _ _ hd ?_ ?_)
    · exact (div_lt_iff₀ hq).2 (by linarith)
    · have : 0 < (ρ+2)*lam q/lam (dual q) :=
        div_pos (mul_pos (by linarith) (N14_1.lam_pos' hq)) (N14_1.lam_pos' hd)
      linarith

/-- **Node 76.6** from 74.0 and 74.3. -/
theorem n76_6_of (h1 : IGBlueprint.Lib.N74_0Fin.Goal) (h2 : IGBlueprint.Lib.N76_6Fin.Counter) : IGBlueprint.Lib.N76_6Fin.Goal :=
  assembly (low h1) (high h2 (low h1))

/-- **Node 76.6** from 77.0 and 74.3. -/
theorem n76_6_of_fibre (h1 : Fibre) (h2 : IGBlueprint.Lib.N76_6Fin.Counter) : IGBlueprint.Lib.N76_6Fin.Goal :=
  n76_6_of (N74_0Fin.n74_0_of h1) h2

end IGBlueprint.Lib.N76_6Fin
