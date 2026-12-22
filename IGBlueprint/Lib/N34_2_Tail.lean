import IGBlueprint.S34InwardData

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

/-- 34.2/02. -/
theorem Tail (e : Inward) (he : e.chain) (s : ℝ) (i : ℤ) (t : ℝ≥0) (p : Seed) :
    let r := e.future s i
    r.frozen (e.word p s i) ∧ r.life = ⊤ ∧
    r.atCut (e.word p s i) t = e.word p (s+t) i ∧
    r.rest t = e.future (s+t) i := by
  intro r
  have hw : Continuous e.w := continuousOn_univ.1 he.2.1.1
  have hv : Continuous e.v := continuousOn_univ.1 he.2.1.2.1
  have hs : Continuous (fun u : ℝ≥0 => s + (u:ℝ)) := continuous_const.add NNReal.continuous_coe
  refine ⟨⟨(hw.comp hs).add continuous_const, ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
  · intro j
    cases j with
    | zero => exact (hv.comp hs).add continuous_const
    | succ n => exact continuous_const
  · intro j hj
    have hj' : 1 ≤ j := hj
    have h0 : j ≠ 0 := by omega
    funext u
    exact if_neg h0
  · intro u hu
    exact absurd (top_le_iff.1 hu) ENNReal.coe_ne_top
  · show Radial.mk _ _ _ = Radial.mk _ _ _
    congr 1
    · funext u
      show e.w (s + ((t+u : ℝ≥0):ℝ)) + i*fullTurn = e.w (s + (t:ℝ) + (u:ℝ)) + i*fullTurn
      rw [NNReal.coe_add, add_assoc]
    · funext j u
      show (if j = 0 then e.v (s + ((t+u : ℝ≥0):ℝ)) + i*fullTurn else 0) =
        (if j = 0 then e.v (s + (t:ℝ) + (u:ℝ)) + i*fullTurn else 0)
      rw [NNReal.coe_add, add_assoc]

end IGBlueprint.Lib.N34_2
