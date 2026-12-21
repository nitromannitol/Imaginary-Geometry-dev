import IGBlueprint.Lib.N1_1Cond
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- A jointly measurable family which converges in probability in almost
every conditional fiber also converges under the observed joint law. -/
theorem given_tendstoInMeasure {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {H : Ω → X} {R : Ω → Y} {K : X → Measure Y}
    (hGiven : Given P H R K) {f : ℕ → X×Y → ℝ} {g : X×Y → ℝ} (hf : ∀ n,Measurable (f n)) (hg : Measurable g)
    (h : ∀ᵐ x ∂P.map H,TendstoInMeasure (K x) (fun n y => f n (x,y)) atTop (fun y => g (x,y))) :
    TendstoInMeasure P (fun n ω => f n (H ω,R ω)) atTop (fun ω => g (H ω,R ω)) := by
  obtain ⟨κ,hκ,hκK,hjoint⟩ := IGBlueprint.Lib.N1_1.map_pair_eq_compProd hGiven
  letI := hκ
  intro ε hε
  let E (n : ℕ) : Set (X×Y) := {p | ε ≤ edist (f n p) (g p)}
  have hEm (n : ℕ) : MeasurableSet (E n) := measurableSet_le measurable_const ((hf n).edist hg)
  have hEq (n : ℕ) : P {ω | ε ≤ edist (f n (H ω,R ω)) (g (H ω,R ω))}=
      ∫⁻ x,κ x (Prod.mk x ⁻¹' E n) ∂P.map H := by
    rw [← Measure.compProd_apply (hEm n),← hjoint,Measure.map_apply_of_aemeasurable (hGiven.1.prodMk hGiven.2.1) (hEm n)]
    rfl
  simp_rw [hEq]
  have hlim : ∀ᵐ x ∂P.map H,Tendsto (fun n => κ x (Prod.mk x ⁻¹' E n)) atTop (𝓝 0) := by
    filter_upwards [hκK,h] with x he hx
    rw [he]
    exact hx ε hε
  have hmeas (n : ℕ) : Measurable fun x => κ x (Prod.mk x ⁻¹' E n) := Kernel.measurable_kernel_prodMk_left (hEm n)
  have hbound (n : ℕ) : ∀ᵐ x ∂P.map H,κ x (Prod.mk x ⁻¹' E n) ≤ 1 := ae_of_all _ fun x => prob_le_one
  simpa using tendsto_lintegral_of_dominated_convergence (fun _ : X => (1:ℝ≥0∞)) hmeas hbound (by simp [measure_ne_top]) hlim

end IGBlueprint.Lib.N21_1Pair
