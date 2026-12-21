import IGBlueprint.Lib.N3_2IntermediateCapacityPath
import IGBlueprint.Lib.N3_2RetargetActualEntrance

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.Zhan.Retarget

/-- The true first-force record in the physical capacity clock
satisfies its ordinary integrated equation including the zero seed. -/
theorem force_integral_in_capacity {v A B : ℝ→ℝ} {S : ℝ}
    (hv : IsRate v S)
    (hB : ∀ t∈Icc 0 S,B t=B 0+∫ s in (0:ℝ)..t,v s*(2/(B s-A s))) :
    ∀ t∈Icc 0 (clk v S),B (invClk v t)=B (invClk v 0)+
      ∫ r in (0:ℝ)..t,2/(B (invClk v r)-A (invClk v r)) := by
  intro t ht
  let s := invClk v t
  have hs : s∈Icc 0 S := hv.invClk_mem ht
  have he := (hv.mono hs.1 hs.2).integral_clk_eq (fun r=>2/(B (invClk v r)-A (invClk v r)))
  rw [hv.clk_invClk ht] at he
  have hEq : (∫ u in (0:ℝ)..s,v u*(2/(B (invClk v (clk v u))-A (invClk v (clk v u)))))=
      ∫ u in (0:ℝ)..s,v u*(2/(B u-A u)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs.1] at hu
    rw [hv.invClk_clk ⟨hu.1,hu.2.trans hs.2⟩]
  rw [hEq] at he
  have hzero : invClk v 0=0 := by rw [←clk_zero v,hv.invClk_clk ⟨le_rfl,hv.nonneg⟩]
  rw [hzero,he]
  exact hB s hs

end IGBlueprint.Lib.N3_2
