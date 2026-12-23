import IGBlueprint.Lib.ExtYuOneMark
import IGBlueprint.Lib.N6_5FinPin

/-!
# The one-mark reversal in the form used by node 6.5
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_5Fin
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYuOne

open IGBlueprint IGBlueprint.Lib

/-- `N6_5Fin.wY_rev` without its hypothesis `OneSided`. -/
theorem wY_rev_one {k m ρ : ℝ} (hk : flowing k) (hm : -2 < m) (hρ : -2 < m + ρ) :
    ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ∞ ∧ reverseLaw (chordal k (wY m ρ)) =
      K • (chordal k (wY m ρ).check).withDensity
        fun x => ENNReal.ofReal (Tv k (wY m ρ).right x) := by
  have hl := wY_legal hm hρ
  have hcl := N7_1K.legal_check hl
  have h := one_mark hk hm hρ
  have e : chordal k ⟨(wY m ρ).checkSide .right, []⟩ = chordal k (wY m ρ).check := by
    refine N14_1.chordal_eq_of_cum hk.1 ⟨hcl.1.1, hcl.1.2.1, fun i => i.elim0, fun i => i.elim0⟩
      hcl.1 fun s r hr => ?_
    cases s
    · rfl
    · rw [show (wY m ρ).check.cum .right r = 0 from
        check_const (s := .left) (fun r hr => (wY_cum m ρ hr).1) hr]
      rw [N5_3Fin.cum_list]; rfl
  have h' : IsTilt (reverseLaw (chordal k (wY m ρ))) (chordal k (wY m ρ).check)
      (sideTilt k (wY m ρ).right) := by rw [← e]; exact h
  exact smul_of_tilt ((ae_clear (flow_ordinary hk) hcl (wY m ρ)).mono fun x hx =>
    hx.tilt (k := k) .right) h'

end IGBlueprint.Lib.ExtYuOne
