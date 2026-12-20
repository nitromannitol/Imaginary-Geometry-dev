import IGBlueprint.Lib.N21_3SqMartLocalize

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N2_2Ito Semimart

theorem mode_ItoData_indicator {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : ι → ℝ≥0 → Ω → ℝ} {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ}
    (h : ItoData P F (Mv M) M (fun _ _ _=>0) a K)
    {S : Set Ω} (hS : MeasurableSet[F 0] S) :
    ItoData P F (Mv (fun i t=>S.indicator (M i t))) (fun i t=>S.indicator (M i t))
      (fun _ _ _=>0) (fun i j u=>S.indicator (a i j u)) K := by
  let M' (i : ι) (t : ℝ≥0) := S.indicator (M i t)
  let a' (i j : ι) (u : ℝ) := S.indicator (a i j u)
  refine ⟨h.K_nonneg,fun i=>martingale_indicator_of_zero (h.mart i) hS,?_,?_,?_,?_,?_,?_,
    fun _ _ _=>by simp [h.K_nonneg],fun _ _=>measurable_const,?_,?_⟩
  · intro i t x
    by_cases hx:x∈S <;> simp [M',hx,h.K_nonneg,h.bdd]
  · intro i x
    by_cases hx:x∈S
    · simpa [M',hx] using h.cont i x
    · simpa [M',hx] using (continuous_const : Continuous fun _ : ℝ≥0=>(0:ℝ))
  · intro i j
    have he : (fun t x=>M' i t x*M' j t x-Semimart.Ab a' i j t x)=
      (fun t=>S.indicator (fun x=>M i t x*M j t x-Semimart.Ab a i j t x)) := by
      funext t x
      by_cases hx:x∈S <;> simp [M',a',Semimart.Ab,hx]
    rw [he]
    exact martingale_indicator_of_zero (h.bracket i j) hS
  · intro i j u x
    by_cases hx:x∈S <;> simp [a',hx,h.K_nonneg,h.a_bdd]
  · intro i u x
    by_cases hx:x∈S <;> simp [a',hx,h.a_nonneg]
  · intro i j x
    by_cases hx:x∈S
    · simpa [a',hx] using h.a_meas i j x
    · simpa [a',hx] using (measurable_const : Measurable fun _ : ℝ=>(0:ℝ))
  · intro t x
    ext i
    simp [Mv,Dv]
  · intro t
    letI := F t
    exact (measurable_pi_iff.2 (fun i=>(((h.mart i).1 t).indicator (F.mono (zero_le : (0:ℝ≥0)≤t) _ hS)).measurable)).stronglyMeasurable

end IGBlueprint.Lib.N21_3
