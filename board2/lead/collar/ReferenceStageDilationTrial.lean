import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N61_1S
import IGBlueprint.Lib.N4_1AmbientAffineRead

set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE IGBlueprint
open scoped NNReal Real
namespace IGBlueprint.Lib.N4_1
open N61_1 N15_1M InteractingSLE.Sec7.Dilation

/-- Terminal force coordinates scale exactly with the actual dilated
stage, including zero gaps and the last closed force position. -/
theorem reword_sdil_eq {c : ℝ≥0} (hc : c≠0) (a : Stage) (w : Word) (T : ℝ≥0) :
    (sdil c a).reword (wdil (√(c:ℝ))⁻¹ w) (T/c)=wdil (√(c:ℝ))⁻¹ (a.reword w T) := by
  let k := (√(c:ℝ))⁻¹
  have ht : c*(T/c)=T := by rw [←mul_div_assoc,mul_div_cancel_left₀ _ hc]
  unfold Stage.reword wdil
  congr 1
  · rw [List.map_ofFn]
    apply List.ext_get
    · simp
    · intro n hn₁ hn₂
      simp only [List.get_ofFn,Prod.fst,Prod.snd]
      apply Prod.ext
      · change k*a.V .left n (c*(T/c))-k*a.W (c*(T/c))=
          k*(a.V .left n T-a.W T)
        rw [ht,mul_sub]
      · change (wdil k w).ρL _=w.ρL _
        rw [ρL_wdil]
        rfl
  · rw [List.map_ofFn]
    apply List.ext_get
    · simp
    · intro n hn₁ hn₂
      simp only [List.get_ofFn,Prod.fst,Prod.snd]
      apply Prod.ext
      · change k*a.V .right n (c*(T/c))-k*a.W (c*(T/c))=
          k*(a.V .right n T-a.W T)
        rw [ht,mul_sub]
      · change (wdil k w).ρR _=w.ρR _
        rw [ρR_wdil]
        rfl

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.reword_sdil_eq
