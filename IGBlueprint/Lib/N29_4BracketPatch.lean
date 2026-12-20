import IGBlueprint.Lib.N29_4MomentContinuity
import IGBlueprint.Lib.N29_4FlatMart

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open InteractingSLE InteractingSLE.Ito

/-- A common conull modification of a bounded continuous martingale and
its actual increasing bracket. -/
theorem bounded_bracket_version {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {M N A : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M (usualAugmentation F P) P) (hN : Martingale N (usualAugmentation F P) P)
    {K L : ℝ} (h : ∀ᵐ x ∂P, Continuous (M · x) ∧ Continuous (A · x) ∧ Monotone (A · x) ∧
      (∀ t, |M t x| ≤ K ∧ |A t x| ≤ L) ∧ ∀ t, N t x = M t x^2-A t x) :
    ∃ M' A' : ℝ≥0 → Ω → ℝ, Martingale M' (usualAugmentation F P) P ∧
      Martingale (fun t x => M' t x^2-A' t x) (usualAugmentation F P) P ∧
      (∀ x, Continuous (M' · x)) ∧ (∀ x, Continuous (A' · x)) ∧ (∀ x, Monotone (A' · x)) ∧
      (∀ t x, |M' t x| ≤ max K 0) ∧ (∀ t x, |A' t x| ≤ max L 0) ∧
      ∀ᵐ x ∂P, ∀ t, M' t x = M t x ∧ A' t x = A t x := by
  let good : Set Ω := {x | Continuous (M · x) ∧ Continuous (A · x) ∧ Monotone (A · x) ∧
      (∀ t, |M t x| ≤ K ∧ |A t x| ≤ L) ∧ ∀ t, N t x = M t x^2-A t x}
  let D := toMeasurable P goodᶜ
  let G := Dᶜ
  have hD : P D = 0 := by dsimp [D]; rw [measure_toMeasurable]; exact ae_iff.1 h
  have hDm := measurableSet_toMeasurable P goodᶜ
  have hGm : MeasurableSet[usualAugmentation F P 0] G :=
    (measurableSet_usualAugmentation_of_null hDm hD 0).compl
  have hG : ∀ x ∈ G, x ∈ good := fun x hx => by
    by_contra hn
    exact hx (subset_toMeasurable _ _ hn)
  let M' := fun t => G.indicator (M t)
  let A' := fun t => G.indicator (A t)
  have hM' : Martingale M' (usualAugmentation F P) P :=
    Sec2.T24Bridge.martingale_indicator_initial hM hGm
  have hN' : Martingale (fun t => G.indicator (N t)) (usualAugmentation F P) P :=
    Sec2.T24Bridge.martingale_indicator_initial hN hGm
  have he : (fun t x => M' t x^2-A' t x) = fun t => G.indicator (N t) := by
    funext t x
    by_cases hx : x ∈ G
    · simp only [M',A',indicator_of_mem hx]
      exact ((hG x hx).2.2.2.2 t).symm
    · simp [M',A',hx]
  refine ⟨M',A',hM',he ▸ hN',?_,?_,?_,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ G
    · simpa [M',hx] using (hG x hx).1
    · simpa [M',hx] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  · intro x
    by_cases hx : x ∈ G
    · simpa [A',hx] using (hG x hx).2.1
    · simpa [A',hx] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  · intro x
    by_cases hx : x ∈ G
    · simpa [A',hx] using (hG x hx).2.2.1
    · simpa [A',hx] using (monotone_const : Monotone (fun _ : ℝ≥0 => (0 : ℝ)))
  · intro t x
    by_cases hx : x ∈ G
    · exact (by simpa [M',hx] using ((hG x hx).2.2.2.1 t).1.trans (le_max_left K 0))
    · simp [M',hx]
  · intro t x
    by_cases hx : x ∈ G
    · exact (by simpa [A',hx] using ((hG x hx).2.2.2.1 t).2.trans (le_max_left L 0))
    · simp [A',hx]
  · have hGa : ∀ᵐ x ∂P, x ∈ G := by rw [ae_iff]; simpa [G] using hD
    exact hGa.mono fun x hx t => by simp [M',A',hx]

end IGBlueprint.Lib.N29_4
