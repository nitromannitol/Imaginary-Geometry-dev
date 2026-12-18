import IGBlueprint.Lib.N21_1PairRandomForce

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- Integration of a continuous adapted drift up to a deterministic time is
measurable in the same filtration. -/
theorem measurable_adapted_integral_normed {Ω A E : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → A}
    (hm : ∀ u, Measurable[F u] (Y u)) (hc : ∀ ω, Continuous (Y · ω))
    {G : A → E} (hG : Continuous G) (t : ℝ≥0) :
    Measurable[F t] (fun ω => ∫ u in (0 : ℝ)..t, G (Y u.toNNReal ω)) := by
  let D (u : ℝ) (ω : Ω) : E := G (Y (min u.toNNReal t) ω)
  have hd (u : ℝ) : Measurable[F t] (D u) :=
    hG.measurable.comp ((hm _).mono (F.mono (min_le_right _ _)) le_rfl)
  letI : MeasurableSpace Ω := F t
  have hc' (ω : Ω) : Continuous (fun u => D u ω) :=
    hG.comp ((hc ω).comp (continuous_real_toNNReal.min continuous_const))
  have hm' : Measurable (Function.uncurry D) :=
    measurable_uncurry_of_continuous_of_measurable hc' hd
  have hi := hm'.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 (t : ℝ)))
  have he : (fun ω => ∫ u in (0 : ℝ)..t, G (Y u.toNNReal ω)) =
      fun ω => ∫ u, D u ω ∂volume.restrict (Ioc 0 (t : ℝ)) := by
    funext ω
    rw [intervalIntegral.integral_of_le (show 0 ≤ (t : ℝ) from t.2)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    simp only [D,min_eq_left (Real.toNNReal_le_iff_le_coe.2 hu.2)]
  rw [he]
  exact hi.measurable

theorem continuous_adapted_integral_normed {Ω A E : Type*} [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Y : ℝ≥0 → Ω → A}
    (hc : ∀ ω, Continuous (Y · ω)) {G : A → E} (hG : Continuous G) (ω : Ω) :
    Continuous (fun t : ℝ≥0 => ∫ u in (0 : ℝ)..t, G (Y u.toNNReal ω)) := by
  have hd : Continuous (fun u : ℝ => G (Y u.toNNReal ω)) :=
    hG.comp ((hc ω).comp continuous_real_toNNReal)
  exact (intervalIntegral.continuous_primitive (fun a b => hd.intervalIntegrable a b) 0).comp NNReal.continuous_coe

theorem measurable_adapted_integral {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hm : ∀ u, Measurable[F u] (Y u)) (hc : ∀ ω, Continuous (Y · ω))
    {G : ℝ → ℝ} (hG : Continuous G) (t : ℝ≥0) :
    Measurable[F t] (fun ω => ∫ u in (0 : ℝ)..t, G (Y u.toNNReal ω)) := measurable_adapted_integral_normed hm hc hG t

theorem continuous_adapted_integral {Ω : Type} {Y : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (Y · ω)) {G : ℝ → ℝ} (hG : Continuous G) (ω : Ω) :
    Continuous (fun t : ℝ≥0 => ∫ u in (0 : ℝ)..t, G (Y u.toNNReal ω)) := continuous_adapted_integral_normed hc hG ω

end IGBlueprint.Lib.N21_1Pair
