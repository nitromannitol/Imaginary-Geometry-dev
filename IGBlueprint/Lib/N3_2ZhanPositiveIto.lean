import InteractingSLE.Spec.ZhanGT4.DualSeedImageGirsanov

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The small-kappa two-time logarithm satisfies the stochastic
integral identity on every protected positive-time subinterval. -/
def IntermediatePositiveLogIto (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
    (B θ : ℝ≥0 → Ω → ℝ) (M : Ω → ℝ → ℝ) (S : Ω → ℝ≥0) : Prop :=
  ∀ ε t : ℝ≥0,0<ε→ε≤t→
    (fun ω=>M ω (min t (S ω))-M ω (min ε (S ω)))=ᵐ[P]
      fun ω=> -(Girsanov.stochIntegral P 𝓕 B θ t ω-Girsanov.stochIntegral P 𝓕 B θ ε ω)-
        (Girsanov.quadInt θ t ω-Girsanov.quadInt θ ε ω)/2

/-- Extend the actual positive-time logarithm through the entrance.
Following DualSeedImageDoleans, bounded noise supplies convergence
in measure of the chosen stochastic integral at zero. A subsequence
gives the exact almost-everywhere identity without a continuity
assumption on that version. -/
theorem intermediate_log_doleans_ae_of_positiveIto {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {B θ : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B 𝓕 P) (hθ : IsStronglyProgressive 𝓕 θ)
    {C : ℝ} (hb : ∀ u ω, |θ u ω| ≤ C) (hreg : Girsanov.IsRiemannRegular P θ)
    {M : Ω → ℝ → ℝ} {S : Ω → ℝ≥0}
    (hc : ∀ ω, ContinuousOn (M ω) (Icc 0 (S ω:ℝ)))
    (hIto : IntermediatePositiveLogIto P 𝓕 B θ M S) (t : ℝ≥0) :
    (fun ω => M ω (min t (S ω)) - M ω 0) =ᵐ[P]
      fun ω => -Girsanov.stochIntegral P 𝓕 B θ t ω - Girsanov.quadInt θ t ω / 2 := by
  by_cases ht : t = 0
  · subst t
    filter_upwards [seedStochIntegral_zero_ae hB hθ.stronglyAdapted hb hreg] with ω hω
    simp only [NNReal.coe_zero, min_eq_left (S ω).coe_nonneg, sub_self, hω,
      Girsanov.quadInt, intervalIntegral.integral_same, neg_zero, zero_div]
  have htp : 0 < t := lt_of_le_of_ne (zero_le (a := t)) (Ne.symm ht)
  let ε : ℕ → ℝ≥0 := fun k => t / (k + 1)
  have hεp : ∀ k, 0 < ε k := fun k => div_pos htp (by positivity)
  have hεt : ∀ k, ε k ≤ t := fun k => div_le_self (zero_le (a := t)) (le_add_of_nonneg_left (zero_le (a := (k : ℝ≥0))))
  have hε : Tendsto ε atTop (𝓝 0) := by
    have he := (tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).comp (tendsto_add_atTop_nat 1)
    have he' : Tendsto (fun k : ℕ => ((ε k : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, ε, NNReal.coe_div,
        NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using he
    exact NNReal.tendsto_coe.1 he'
  obtain ⟨ns, hns, hlim⟩ :=
    (tendstoInMeasure_seedStochIntegral_zero hB hθ.stronglyAdapted hb hreg hε).exists_seq_tendsto_ae
  have hids : ∀ᵐ ω ∂P, ∀ k, M ω (min t (S ω)) - M ω (min (ε (ns k)) (S ω)) =
      -(Girsanov.stochIntegral P 𝓕 B θ t ω - Girsanov.stochIntegral P 𝓕 B θ (ε (ns k)) ω) -
        (Girsanov.quadInt θ t ω - Girsanov.quadInt θ (ε (ns k)) ω) / 2 :=
    ae_all_iff.2 fun k => hIto _ _ (hεp _) (hεt _)
  filter_upwards [hlim, hids] with ω hω hidsω
  have he := hε.comp hns.tendsto_atTop
  have hn : Tendsto (fun k => M ω (min (ε (ns k)) (S ω))) atTop (𝓝 (M ω 0)) := by
    apply (hc ω 0 ⟨le_rfl, (S ω).coe_nonneg⟩).tendsto.comp
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have hecoe : Tendsto (fun k => (ε (ns k) : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, NNReal.coe_zero] using
          NNReal.continuous_coe.continuousAt.tendsto.comp he
      simpa only [min_eq_left (S ω).coe_nonneg] using
        hecoe.min (tendsto_const_nhds (x := (S ω : ℝ)))
    · exact Eventually.of_forall fun k => ⟨(min (ε (ns k)) (S ω)).coe_nonneg,
        by exact_mod_cast min_le_right (ε (ns k)) (S ω)⟩
  have hq : Tendsto (fun k => Girsanov.quadInt θ (ε (ns k)) ω) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Girsanov.quadInt, NNReal.coe_zero, intervalIntegral.integral_same] using
      (continuous_seedQuadInt hθ hb ω).continuousAt.tendsto.comp he
  have hleft := (tendsto_const_nhds (x := M ω (min (t : ℝ) (S ω)))).sub hn
  have hright := ((tendsto_const_nhds (x := Girsanov.stochIntegral P 𝓕 B θ t ω)).sub hω).neg.sub
    (((tendsto_const_nhds (x := Girsanov.quadInt θ t ω)).sub hq).div_const 2)
  have heq := tendsto_nhds_unique hleft (hright.congr fun k => (hidsω k).symm)
  simpa only [sub_zero] using heq

/-- The actual normalized stopped density has the complete
filtered Brownian law under its terminal change of measure. -/
theorem intermediate_girsanov_of_positiveIto {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {B θ : ℝ≥0→Ω→ℝ}
    (hB : IsFilteredBrownianReal 𝓕 B P)
    (hpred : IsStronglyPredictable 𝓕 θ) {C : ℝ}
    (hb : ∀ u ω,|θ u ω|≤C) (hr : Girsanov.IsRiemannRegular P θ)
    {M : Ω→ℝ→ℝ} {S : Ω→ℝ≥0}
    (hc : ∀ ω,ContinuousOn (M ω) (Icc 0 (S ω)))
    (hi : IntermediatePositiveLogIto P 𝓕 B θ M S)
    {U : ℝ≥0} (hSU : ∀ ω,S ω≤U) (htail : ∀ u ω,U≤u→θ u ω=0) :
    let Q := P.withDensity (fun ω=>ENNReal.ofReal (Real.exp (M ω (S ω)-M ω 0)))
    IsFilteredBrownianReal 𝓕 (Girsanov.girsanovProcess B θ) Q ∧
      MathFin.IsEquivProbMeasure P Q := by
  intro Q
  have hpre := Girsanov.isFilteredPreBrownian_of_isFilteredBrownianReal hB
  have hθ := hpred.isStronglyProgressive
  have hZ : (fun ω=>Real.exp (M ω (S ω)-M ω 0))=ᵐ[P] Girsanov.doleansDensity P 𝓕 B θ U := by
    filter_upwards [intermediate_log_doleans_ae_of_positiveIto hpre hθ hb hr hc hi U] with ω hω
    exact congrArg Real.exp (by simpa only [min_eq_right (NNReal.coe_le_coe.2 (hSU ω))] using hω)
  have hQ : Q=Girsanov.girsanovMeasure P 𝓕 B θ U :=
    withDensity_congr_ae (hZ.mono fun _ he=>congrArg ENNReal.ofReal he)
  rw [hQ]
  have : IsFilteredPreBrownian B 𝓕 P := hpre
  exact ⟨Girsanov.isFilteredBrownianReal_girsanov hB hθ hb hr htail,
    Girsanov.isEquivProbMeasure_girsanovMeasure hθ.stronglyAdapted hb hr U⟩

end IGBlueprint.Lib.N3_2
