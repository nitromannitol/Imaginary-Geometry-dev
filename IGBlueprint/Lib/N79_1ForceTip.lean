import IGBlueprint.Lib.N79_1ForceWord
import IGBlueprint.Lib.N79_1WordInj
import IGBlueprint.Lib.N24_1FinFib
import IGBlueprint.Lib.N24_1FinThr

/-! 79.1, the radial tip of the word of the second reference line: it is simple, never returns and tends to the target.
The curve of the second line needs this from its driver. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1F

open IGBlueprint
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N23_1 (radialCoverTip)

variable {w v α β q : ℝ}

theorem forceWord_ends (hα : -2 < α) (hβ : -2 < β) (hx : w - v ∈ Icc 0 (2 * π)) :
    N79_1S.Ends (forceWord w v α β) := by
  refine ⟨forceWord_ordered hx, Nat.succ_pos _, fun n => ?_, fun n => ?_⟩
  · change -2 < ∑ i : Fin 3, if i.val < n then (forceWord w v α β).ρ i else 0
    rw [Fin.sum_univ_three]
    change -2 < (if 0 < n then α else 0) + (if 1 < n then 2 else 0) + (if 2 < n then β else 0)
    split_ifs <;> first | omega | linarith
  · change -2 < ∑ i : Fin 3, if n ≤ i.val then (forceWord w v α β).ρ i else 0
    rw [Fin.sum_univ_three]
    change -2 < (if n ≤ 0 then α else 0) + (if n ≤ 1 then 2 else 0) + (if n ≤ 2 then β else 0)
    split_ifs <;> first | omega | linarith

/-- What the curve of the second line needs from its radial driver. -/
theorem ae_forceWord (hq : flowing q) (hα : -2 < α) (hβ : -2 < β) (hx : w - v ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q 0 (forceWord w v α β), AllGen r.W ∧ Continuous (radialCoverTip r.W) ∧
      Function.Injective (radialCoverTip r.W) ∧
      (∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip r.W t) = radialTip r.W t) ∧
      Tendsto (radialTip r.W) atTop (𝓝 0) ∧ r.W 0 = v := by
  have hE := forceWord_ends hα hβ hx
  have ht : -2 < (forceWord w v α β).total := by
    have h := hE.pre 3
    rw [forceWord_total]
    change -2 < ∑ i : Fin 3, if i.val < 3 then (forceWord w v α β).ρ i else 0 at h
    simpa [Fin.sum_univ_three, forceWord, CircleWord.ρ] using h
  have h35 := (N35_2Fin.n35_2_of q 0 0 (forceWord w v α β) hq.1 hE.legal ht).1
  rw [zero_div] at h35
  filter_upwards [N79_1S.ae_simple2 ⟨hq.1, hq.2.le⟩ hE 0, h35,
    N24_1Fin.ae_solves (μ := 0) hq.1 hE.ord (N24_1Fin.not_killed_of_legal hE.legal)] with r hA h0 hs
  obtain ⟨hA, hinj⟩ := hA
  have e0 : RadSew.shiftW r.W 0 = r.W := funext fun u => by simp [RadSew.shiftW]
  have hg : ∀ t, diskGenerated r.W t := fun t => e0 ▸ hA.gen 0 t
  exact ⟨hA, N23_1.continuous_radialCoverTip_of_restarts hA.cont hg hA.gen hA.tip, hinj,
    fun t => N23_1.radialCoverTip_exp hA.cont (hg t), h0.2.2, hs.2.1⟩

#print axioms ae_forceWord

end IGBlueprint.Lib.N79_1F
