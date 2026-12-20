import IGBlueprint.Lib.N4_1AmbientStopLimit

/-! The exact corrected block-average integrals along actual announcing
stopping times converge in probability to the integral at the limit. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} [Approximable F P] {B : ℝ≥0 → Ω → ℝ}

theorem ambient_announcing_integrals (hB : Martingale B F P) (hBc : ∀ ω, Continuous (B · ω))
    {g : Ω → ℝ → ℝ} {K : ℝ} (hg : IsIntegrand F g K)
    (hgm : Measurable fun p : Ω × ℝ => g p.1 p.2)
    {τ : ℕ → Ω → ℝ≥0∞} {σ : Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime F (τ n)) (hσ : IsStoppingTime F σ)
    (hmono : Monotone τ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω)))
    (hX : ∀ n, IsSqMart F P (stoppedProcess B (τ n)) (clockA (τ n)))
    (hY : IsSqMart F P (stoppedProcess B σ) (clockA σ)) :
    ∃ (I : ℕ → Ω → ℝ) (J : Ω → ℝ),
      (∀ n, MemLp (I n) 2 P) ∧ MemLp J 2 P ∧
      (∀ n, Tendsto (fun k => eLpNorm (predSum (stoppedProcess B (τ n)) g k-I n) 2 P) atTop (𝓝 0)) ∧
      Tendsto (fun k => eLpNorm (predSum (stoppedProcess B σ) g k-J) 2 P) atTop (𝓝 0) ∧
      TendstoInMeasure P I atTop J := by
  choose I hI hIL hIp using fun n => (hX n).exists_limit_predSum (hτ n).measurable' hg
  obtain ⟨J,hJ,hJL,-⟩ := hY.exists_limit_predSum hσ.measurable' hg
  refine ⟨I,J,hI,hJ,hIL,hJL,?_⟩
  refine ambient_integral_tendsto_stop hg hτ hmono hle hlim hI hJ (fun n => ?_)
    (fun n => integral_sq_ilim (hX n) (hτ n).measurable' hg (hIL n) (hI n))
    (integral_sq_ilim hY hσ.measurable' hg hJL hJ) (fun n => ?_)
  · exact ambient_integral_condExp hB hBc hg (hτ n) hσ (hle n) (hI n) hJ
      (fun k => (hX n).memLp_elemSum (hg.adapted k) (hg.abs_coef_le k))
      (fun k => hY.memLp_elemSum (hg.adapted k) (hg.abs_coef_le k)) (hIL n) hJL
  · have hset : MeasurableSet {p : Ω × ℝ | p.2 ∈ below (τ n) p.1 ∩ Ioi 0} :=
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        ((hτ n).measurable'.comp measurable_fst)).inter
        (measurableSet_lt measurable_const measurable_snd)
    apply Measurable.aestronglyMeasurable
    convert ((hgm.pow_const 2).indicator hset).stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable using 1
    funext ω
    rw [← integral_indicator ((measurableSet_below _ _).inter measurableSet_Ioi)]
    rfl

end IGBlueprint.Lib.N4_1
