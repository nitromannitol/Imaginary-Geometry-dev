import IGBlueprint.Lib.N27_4LandingAngle
import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4_TurnRead

/-!
# Node 27.4: the full-turn shift in the calibrated turn read vanishes (card 32)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)
open Sec2.Assembly Exist.Param12

theorem turn_lock {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {j : LocalRecSpec p} {w : Fld p.obsWin}
    {e : Side} (hw : w ∈ localRec_Bobs Ψ e j)
    {B : ℝ → ℝ} {m : ℤ}
    (hnear : ∀ᶠ v in 𝓝[<] (localRec_tRec Ψ j w),
      B v - (localRec_turn Ψ j w (localRec_invExt Ψ j w (value ((Ψ w).2.run v))) 0 +
        (m : ℝ) * fullTurn) = e.select 0 Real.pi)
    (hread : ∀ᶠ v in 𝓝[<] (localRec_tRec Ψ j w), ∀ q : ℚ, (q : ℝ) = v →
      secArgLift (Ψ w).2 q (localRec_tRec Ψ j w) = B v ∧
      localRec_turnLift Ψ j w q =
        localRec_turn Ψ j w (localRec_invExt Ψ j w (value ((Ψ w).2.run v))) 0) :
    m = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hM, -⟩ := hw
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hnear.and hread)
  obtain ⟨M, hMlt⟩ := exists_nat_one_div_lt (sub_pos.2 (show l < localRec_tRec Ψ j w from hl))
  obtain ⟨q, hq1, hq2, -, hq⟩ := hM M
  have hqI : (q : ℝ) ∈ Ioo l (localRec_tRec Ψ j w) := ⟨by linarith, hq2⟩
  obtain ⟨hn, hr⟩ := hsub hqI
  obtain ⟨h1, h2⟩ := hr q rfl
  rw [h1, h2] at hq
  have h3 : B q - localRec_turn Ψ j w
      (localRec_invExt Ψ j w (value ((Ψ w).2.run (q : ℝ)))) 0 - e.select 0 Real.pi =
      (m : ℝ) * fullTurn := by linarith
  rw [h3] at hq
  by_contra hm
  have h4 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have h5 : |(m : ℝ) * fullTurn| = |(m : ℝ)| * (2 * Real.pi) := by
    rw [abs_mul]
    unfold fullTurn
    rw [abs_of_pos Real.two_pi_pos]
  have h6 := mul_le_mul_of_nonneg_right h4 Real.two_pi_pos.le
  have h7 := Real.pi_gt_three
  linarith

end IGBlueprint.Lib.N27_4
