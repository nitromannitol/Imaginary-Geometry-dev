import IGBlueprint.Lib.N4_1ConditionalCovRead

/-! The actual finite stopped capacity and tested Poisson reads determine
the remaining Green form even when the stop is the original lifetime. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {N : Nest} {A : Launch}

/-- Continuity of the tested remaining bracket along announcing stops,
including a possibly terminal limit. -/
theorem vcov_tendsto_stop (hC : SignedCoupling q A.word P F X B h)
    {τ : ℕ → Ω → ℝ≥0∞} {σ : Ω → ℝ≥0∞} {ω : Ω}
    (hmono : Monotone (fun n => τ n ω)) (hle : ∀ n, τ n ω ≤ σ ω)
    (hlim : Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) (φ ψ : HTest) :
    Tendsto (fun n => vcov P X (τ n) φ ψ ω) atTop (𝓝 (vcov P X σ φ ψ ω)) := by
  let S (n : ℕ) := below (τ n) ω ∩ Ioi 0
  have hS : (⋃ n, S n) = below σ ω ∩ Ioi 0 := by
    ext u
    simp only [S,mem_iUnion,below,mem_inter_iff,mem_setOf_eq,mem_Ioi]
    constructor
    · rintro ⟨n,hn,hpos⟩
      exact ⟨hn.trans_le (hle n),hpos⟩
    · rintro ⟨hu,hpos⟩
      obtain ⟨n,hn⟩ := (hlim.eventually (lt_mem_nhds hu)).exists
      exact ⟨n,hn,hpos⟩
  have hmonoS : Monotone S := fun n m hnm u hu =>
    ⟨hu.1.trans_le (hmono hnm),hu.2⟩
  have hf : IntegrableOn (fun u => integrand P X φ ω u * integrand P X ψ ω u) (⋃ n,S n) := by
    rw [hS]
    exact integrableOn_mul hC φ ψ ω _ inter_subset_right
  have ht := tendsto_setIntegral_of_monotone (fun n => (measurableSet_below (τ n) ω).inter measurableSet_Ioi) hmonoS hf
  unfold vcov
  rw [hS] at ht
  exact tendsto_const_nhds.sub ht

end IGBlueprint.Lib.N4_1
