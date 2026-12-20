import IGBlueprint.Lib.N4_1ItoTrade
import IGBlueprint.Lib.N4_1ItoLimit

/-! Identification by predictable grid sums. This separates the
filtration argument from the pathwise estimates for a stopped chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {s t : ℝ≥0}

theorem trade_test {M Q D H G : ℝ≥0 → Ω → ℝ} {K L B : ℝ}
    (hm : Martingale M 𝓕 P) (hq : Martingale Q 𝓕 P)
    (hd : StronglyAdapted 𝓕 D) (hh : StronglyAdapted 𝓕 H)
    (hdK : ∀ t ω, |D t ω| ≤ K) (hhL : ∀ t ω, |H t ω| ≤ L)
    (hi : ∀ t, Integrable (G t) P) (hst : s ≤ t)
    {C : ℕ → Ω → ℝ} (hc : ∀ n, Integrable (C n) P)
    (hc' : Tendsto (fun n => ∫ ω, C n ω ∂P) atTop (𝓝 0))
    (hb : 0 ≤ B)
    (hbound : ∀ n, ∀ᵐ ω ∂P,
      |G t ω - G s ω - (trade M D s t n ω + trade Q H s t n ω)| ≤ C n ω + B)
    (hsmall : ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |G t ω - G s ω - (trade M D s t n ω + trade Q H s t n ω)| ≤ C n ω + ε)
    (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, G s ω ∂P = ∫ ω in A, G t ω ∂P := by
  let ξ := A.indicator (fun _ => (1 : ℝ))
  have hξ : StronglyMeasurable[𝓕 s] ξ := (measurable_const.indicator hA).stronglyMeasurable
  have hξb : ∀ ω, |ξ ω| ≤ 1 := by
    intro ω
    by_cases h : ω ∈ A <;> simp [ξ,h]
  have hm' := trade_zero hm hd hdK hst hξ hξb
  have hq' := trade_zero hq hh hhL hst hξ hξb
  let S := fun n ω => ξ ω * trade M D s t n ω + ξ ω * trade Q H s t n ω
  have hs (n) : Integrable (S n) P := (hm' n).1.add (hq' n).1
  have hz (n) : ∫ ω, S n ω ∂P = 0 := by
    unfold S
    rw [integral_add (hm' n).1 (hq' n).1,(hm' n).2,(hq' n).2,zero_add]
  let F := fun ω => ξ ω * (G t ω - G s ω)
  have hf : Integrable F P :=
    ((hi t).sub (hi s)).bdd_mul (hξ.mono (𝓕.le s)).aestronglyMeasurable (.of_forall hξb)
  have hle (n ω) : |F ω - S n ω| ≤
      |G t ω - G s ω - (trade M D s t n ω + trade Q H s t n ω)| := by
    unfold F S
    rw [← mul_add,← mul_sub,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hξb ω)
  have hzero := zero_of_approximate_integrals hf hs hz hc hc' hb
    (fun n => (hbound n).mono fun ω h => (hle n ω).trans h)
    (hsmall.mono fun ω h ε hε => (h ε hε).mono fun n hn => (hle n ω).trans hn)
  have he : F = A.indicator (fun ω => G t ω - G s ω) := by
    funext ω
    by_cases h : ω ∈ A <;> simp [F,ξ,h]
  rw [he,integral_indicator (𝓕.le s A hA),integral_sub (hi t).integrableOn
    (hi s).integrableOn,sub_eq_zero] at hzero
  exact hzero.symm

end IGBlueprint.Lib.N4_1
