import IGBlueprint.Lib.N28_2BankCoins
import IGBlueprint.Lib.N28_2TrialVariation
import IGBlueprint.Lib.N22_1GivenIntensity

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Realizing a measurable conditional success event with one
independent uniform coin preserves its exact unconditional mass. -/
theorem coin_success_mass {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (K : Kernel X Y) [IsMarkovKernel K]
    {D : Set Y} (hD : MeasurableSet D) :
    (P.prod bankCoin) {x | x.2<(K x.1 D).toReal}=∫⁻ x,K x D∂P := by
  have hS : MeasurableSet {x : X×ℝ | x.2<(K x.1 D).toReal} :=
    measurableSet_lt measurable_snd (((K.measurable_coe hD).ennreal_toReal).comp measurable_fst)
  rw [Measure.prod_apply hS]
  apply lintegral_congr
  intro x
  change bankCoin (Iio (K x D).toReal)=K x D
  exact bankCoin_lt measure_le_one

/-- A fixed positive local-code event has a uniform positive lower
bound after any perturbations of the local field whose total
variation tends to zero. The local code kernel remains fixed. -/
theorem local_trial_probability {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (Q : ℕ→Measure X) [∀ n,IsProbabilityMeasure (Q n)]
    (K : Kernel X Y) [IsMarkovKernel K] {D : Set Y} (hD : MeasurableSet D)
    (hPos : 0<∫⁻ x,K x D∂P)
    (hTV : Tendsto (fun n=>tv (Q n) P) atTop (𝓝 0)) :
    ∃ ε : ℝ≥0∞,0<ε ∧ ∀ᶠ n in atTop,ε≤∫⁻ x,K x D∂Q n := by
  let E : Set (X×ℝ) := {x | x.2<(K x.1 D).toReal}
  have hE : MeasurableSet E := measurableSet_lt measurable_snd
    (((K.measurable_coe hD).ennreal_toReal).comp measurable_fst)
  have hMass : 0<(P.prod bankCoin) E := by rw [coin_success_mass P K hD];exact hPos
  have hPos' : 0<((P.prod bankCoin) E).toReal := ENNReal.toReal_pos hMass.ne' (measure_ne_top _ _)
  have hVar (n : ℕ) : tv ((Q n).prod bankCoin) (P.prod bankCoin)≤tv (Q n) P := by
    have h := N25_2.tv_prod_slice (ν:=bankCoin) (H:=id) (H':=id) measurable_id measurable_id
      (c:=tv (Q n) P) fun t=>N25_2.tv_map_le (measurable_prodMk_right (b:=t))
    simpa only [Measure.map_id,Function.id_def] using h
  let ε := ENNReal.ofReal (((P.prod bankCoin) E).toReal/2)
  refine ⟨ε,ENNReal.ofReal_pos.2 (half_pos hPos'),?_⟩
  filter_upwards [hTV.eventually (eventually_lt_nhds (half_pos hPos'))] with n hn
  have hBound := (N25_2.le_tv (μ:=(Q n).prod bankCoin) (ν:=P.prod bankCoin) hE).trans (hVar n)
  have hReal : ((P.prod bankCoin) E).toReal/2≤(((Q n).prod bankCoin) E).toReal := by
    linarith [(abs_le.1 hBound).1]
  have he := ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _),coin_success_mass (Q n) K hD] at he
  exact he

end IGBlueprint.Lib.N28_2
