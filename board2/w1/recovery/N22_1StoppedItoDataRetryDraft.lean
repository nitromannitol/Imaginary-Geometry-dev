import IGBlueprint.Lib.N21_3JointItoStop
import IGBlueprint.Lib.N21_3ItoFVAppend

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib Semimart N21_3

/-- Simultaneous localization of continuous martingales with their
mixed brackets. This is the bounded Itô input for the stopped
constant and two first modes. -/
theorem stopped_ItoData {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {M : ι→ℝ≥0→Ω→ℝ} {a : ι→ι→ℝ→Ω→ℝ} {K : ℝ} (hK : 0≤K)
    (hM : ∀ i,Martingale (M i) ℱ P) (hMc : ∀ i x,Continuous (M i · x))
    (hA : ∀ i j,Martingale (fun t x=>M i t x*M j t x-Semimart.Ab a i j t x) ℱ P)
    (ha : ∀ i j u x,|a i j u x|≤K) (han : ∀ i u x,0≤a i i u x)
    (ham : ∀ i j x,Measurable (a i j · x))
    {τ : Ω→ℝ≥0} (hτ : IsStoppingTime ℱ (fun x=>(τ x:WithTop ℝ≥0)))
    {S : Set Ω} (hS : MeasurableSet[ℱ 0] S)
    (hb : ∀ i t x,x∈S→|M i (min t (τ x)) x|≤K) :
    let N (i : ι) (t : ℝ≥0) := S.indicator (fun x=>M i (min t (τ x)) x)
    let A (i j : ι) (u : ℝ) := S.indicator (fun x=>trunc (τ x) (a i j · x) u)
    ItoData P ℱ (Mv N) N (fun _ _ _=>0) A K := by
  intro N A
  have hN (i : ι) : Martingale (N i) ℱ P :=
    martingale_indicator_of_zero (martingale_stopE (hM i) (hMc i) hτ) hS
  refine ⟨hK,hN,?_,?_,?_,?_,?_,?_,fun _ _ _=>by simp [hK],fun _ _=>measurable_const,?_,?_⟩
  · intro i t x
    by_cases hx:x∈S
    · simpa [N,hx] using hb i t x hx
    · simp [N,hx,hK]
  · intro i x
    by_cases hx:x∈S
    · simp only [N,indicator_of_mem hx]
      exact (hMc i x).comp (continuous_id.min continuous_const)
    · simp only [N,indicator_of_notMem hx]
      exact continuous_const
  · intro i j
    have hc (x : Ω) : Continuous (fun t : ℝ≥0=>Semimart.Ab a i j t x) :=
      (intervalIntegral.continuous_primitive (fun p q=>intervalIntegrable_of_bdd (ham i j x)
        (ha i j · x) p q) 0).comp NNReal.continuous_coe
    have hs := martingale_stopE (hA i j) (fun x=>((hMc i x).mul (hMc j x)).sub (hc x)) hτ
    have hh := martingale_indicator_of_zero hs hS
    convert hh using 1
    funext t x
    by_cases hx:x∈S
    · simp only [N,A,indicator_of_mem hx,Semimart.Ab]
      rw [integral_trunc (τ x) (ham i j x) hK (ha i j · x) t]
    · simp [N,A,Semimart.Ab,hx]
  · intro i j u x
    by_cases hx:x∈S
    · simpa [A,hx] using abs_trunc_le (τ x) hK (ha i j · x) u
    · simp [A,hx,hK]
  · intro i u x
    by_cases hx:x∈S
    · simp only [A,indicator_of_mem hx,trunc]
      split_ifs
      · exact han i u x
      · exact le_rfl
    · simp [A,hx]
  · intro i j x
    by_cases hx:x∈S
    · simpa [A,hx] using measurable_trunc (τ x) (ham i j x)
    · simp [A,hx]
  · intro t x
    ext i
    simp [Mv,Dv]
  · intro t
    letI := ℱ t
    exact (measurable_pi_iff.2 (fun i=>((hN i).1 t).measurable)).stronglyMeasurable

end IGBlueprint.Lib.N22_1
