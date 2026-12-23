import IGBlueprint.Lib.N72_0FinDefs

/-!
# Node 72.0: the assembly

`assembly`: the corrected text from the five steps and 72.2. `germs_asm`: the clause `Germs` alone (72.1 and 72.8 use it).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin

open IGBlueprint.Lib.N57_2Fin (liftC Is)
open IGBlueprint.Lib.N72_2Fin (Before Stm72_2)
open IGBlueprint.Lib.N72_0Fin.Bas (Base avoid_low)

/-- The banks of the profile are the only ones. -/
theorem banks_eq {p : ConeProfile} {x : DiskPair} {Z : BankPair} (h : shape p x Z) : banks p x = Z :=
  N72_3Fin.uniqStep p x _ _ (Classical.epsilon_spec (p := shape p x) ⟨Z, h⟩) h

/-- **The corrected text from the steps.** -/
theorem assembly (h72 : Stm72_2) (s1 : BaseStep) (s2 : GermStep) (s3 : CutStep) (s4 : ShapeStep) (s5 : LateStep) : Stm72_0 := by
  intro p hp hr hc T hT z hz
  have h3 : ∀ᵐ x ∂markedLaw p, 8 ≤ p.K → Base p x.1 → ∃ T : ℝ≥0, ∀ s v, T < s → s < v → ∃ u < s, ∃ w ∈ Ioc s v, x.1.tip u = x.1.tip w := by
    by_cases hK : 8 ≤ p.K
    · filter_upwards [s3 p hp hc hK] with x h _ using h
    · exact ae_of_all _ fun _ h => absurd h hK
  filter_upwards [h72 p hp (avoid_low hp hc) T hT z hz, s1 p hp hc, s2 p hp hr hc, h3] with x x1 hB x2 x3
  obtain ⟨Z, hZ⟩ := hB.banks
  obtain ⟨hG, hN⟩ := x2 hB Z hZ
  have hS := s4 p T z x Z x1 hB hZ hN
  rw [banks_eq hS]
  refine ⟨hS, hG, s5 p T z x Z x1 hB hZ ?_⟩
  rcases lt_or_ge p.K 8 with hK | hK
  · exact Or.inl (hN hK)
  · exact Or.inr (x3 hK hB)

/-- **The clause `Germs` alone**, for all banks of the lift and for `banks p x`. -/
theorem germs_asm (h72 : Stm72_2) (s1 : BaseStep) (s2 : GermStep) (s4 : ShapeStep) {p : ConeProfile} (hp : p.good) (hr : p.a₀ ≤ p.r) (hc : avoid p.K ≤ p.c) :
    ∀ᵐ x ∂markedLaw p, Germs p x (banks p x) := by
  obtain ⟨n, hn, -⟩ := N65_3Fin.exists_list
  filter_upwards [h72 p hp (avoid_low hp hc) (fun _ => univ) (fun _ _ => Eventually.of_forall fun _ => mem_univ _) _ hn, s1 p hp hc, s2 p hp hr hc] with x x1 hB x2
  obtain ⟨Z, hZ⟩ := hB.banks
  obtain ⟨hG, hN⟩ := x2 hB Z hZ
  rw [banks_eq (s4 p _ _ x Z x1 hB hZ hN)]
  exact hG

end IGBlueprint.Lib.N72_0Fin
