import IGBlueprint.Lib.ChartItoB
import InteractingSLE.Spec.ZhanGT4.DualTimeChangeBM

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # Splicing a stopped exponential martingale with a Brownian one

If `exp(H)` is a martingale, with `H` stopped at `σ` and `H - ν B_{·∧σ} + ν² (·∧σ)/2` bounded,
then continuing with Brownian increments after `σ` gives a martingale
`exp(H_t + ν (B_t - B_{t∧σ}) - ν² (t - t∧σ)/2)` (`martingale_splice`). -/

namespace IGBlueprint.Lib.ChartIto

open InteractingSLE InteractingSLE.ZhanGT4

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ}

theorem continuous_min_stop (σ : Ω → ℝ≥0) (ω : Ω) :
    Continuous fun t : ℝ≥0 => min t (σ ω) :=
  continuous_id.min continuous_const

/-- **The splice.** -/
theorem martingale_splice {P : Measure Ω} {Bt : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal 𝓗 Bt P) (hBc : ∀ ω, Continuous (Bt · ω)) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓗 fun ω => (σ ω : WithTop ℝ≥0)) (ν : ℝ) {H : ℝ≥0 → Ω → ℝ}
    (hHm : ∀ t, Measurable[𝓗 t] (H t)) (hHc : ∀ ω, Continuous (H · ω))
    (hHσ : ∀ t ω, H (min t (σ ω)) ω = H t ω) {CH : ℝ}
    (hHb : ∀ t ω, |H t ω - ν * Bt (min t (σ ω)) ω + ν ^ 2 * (min t (σ ω) : ℝ) / 2| ≤ CH)
    (hM : Martingale (fun t ω => Real.exp (H t ω)) 𝓗 P) :
    Martingale (fun t ω => Real.exp (H t ω + ν * (Bt t ω - Bt (min t (σ ω)) ω) -
      ν ^ 2 * ((t : ℝ) - (min t (σ ω) : ℝ)) / 2)) 𝓗 P := by
  have hP := hB.isProbabilityMeasure'
  set Rr : ℝ≥0 → Ω → ℝ := fun t ω =>
    Real.exp (H t ω - ν * Bt (min t (σ ω)) ω + ν ^ 2 * (min t (σ ω) : ℝ) / 2) with hRr
  have hBm : ∀ t, Measurable[𝓗 t] (Bt t) := hB.2.1
  have hBs : ∀ t, Measurable[𝓗 t] fun ω => Bt (min t (σ ω)) ω :=
    measurable_stopped hBm hBc hσ
  have hTs : ∀ t, Measurable[𝓗 t] fun ω => ((min t (σ ω) : ℝ≥0) : ℝ) :=
    measurable_stopped (X := fun t _ => (t : ℝ)) (fun _ => measurable_const)
      (fun _ => NNReal.continuous_coe) hσ
  have hRm : ∀ t, Measurable[𝓗 t] (Rr t) := fun t =>
    Real.continuous_exp.measurable.comp
      (((hHm t).sub (measurable_const.mul (hBs t))).add
        ((measurable_const.mul (hTs t)).div_const 2))
  have hRc : ∀ ω, Continuous (Rr · ω) := fun ω => by
    have h1 := (hBc ω).comp (continuous_min_stop σ ω)
    have h2 := NNReal.continuous_coe.comp (continuous_min_stop σ ω)
    have h3 := hHc ω
    exact Real.continuous_exp.comp ((h3.sub (continuous_const.mul h1)).add
      ((continuous_const.mul h2).div_const 2))
  have hRb : ∀ u ω, |Rr u ω| ≤ Real.exp CH := fun u ω => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hHb u ω))
  have hRp : IsStronglyProgressive 𝓗 Rr :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (hRm t).stronglyMeasurable) hRc
  have hRmin : ∀ u ω, Rr (min u (σ ω)) ω = Rr u ω := fun u ω => by
    simp only [hRr, min_assoc, min_self, hHσ, NNReal.coe_min]
  have hprod : ∀ t ω, Rr t ω * wald ν Bt (min t (σ ω)) ω = Real.exp (H t ω) := fun t ω => by
    simp only [hRr, wald, ← Real.exp_add, NNReal.coe_min]
    congr 1
    ring
  have h1 : ∀ {s t : ℝ≥0}, s ≤ t → ∀ {A : Set Ω}, MeasurableSet[𝓗 s] A →
      ∫ ω in A, Rr t ω * wald ν Bt (min t (σ ω)) ω ∂P =
        ∫ ω in A, Rr s ω * wald ν Bt (min s (σ ω)) ω ∂P := fun {s t} hst {A} hA => by
    simp only [hprod]
    exact (hM.setIntegral_eq hst hA).symm
  have hW := martingale_wald hB ν
  have hg : StronglyAdapted 𝓗 fun t ω => Rr t ω * wald ν Bt t ω := fun t =>
    ((hRm t).mul ((hW.stronglyAdapted t).measurable)).stronglyMeasurable
  have hint : ∀ t, Integrable (fun ω => Rr t ω * wald ν Bt t ω) P := fun t =>
    (hW.integrable t).bdd_mul ((hRm t).mono (𝓗.le t) le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hRb t ω)
  have hmart := QuantumZipper.ItoLite.martingale_of_setIntegral_eq_nnreal hg hint
    (fun s t hst A hA => (setIntegral_mul_wald_eq_of_stopped hB hBc hσ ν hRb hRm hRp hRmin
      h1 hst hA).symm)
  convert hmart using 1
  funext t ω
  simp only [hRr, wald, ← Real.exp_add, NNReal.coe_min]
  congr 1
  ring

end IGBlueprint.Lib.ChartIto
