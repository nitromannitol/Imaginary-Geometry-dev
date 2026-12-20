import IGBlueprint.Lib.N4_1ConditionalStopIntegral

/-! The bounded corrected innovation integral agrees with the limit of
its protected announcing-stop integrals. Vanishing after loss makes the
terminal value the same as its value at the loss time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {g : Ω → ℝ → ℝ} {K : ℝ}

/-- Orthogonality of the stopped stochastic integral to its conditional
increment; used both at announcing stops and when the coefficient has
vanished at every later time. -/
theorem ambient_integral_sq_difference {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {I J : Ω → ℝ} (hI : MemLp I 2 P) (hJ : MemLp J 2 P)
    (hcond : P[J | G] =ᵐ[P] I) :
    ∫ ω, (J ω-I ω)^2 ∂P = (∫ ω,J ω^2 ∂P)-(∫ ω,I ω^2 ∂P) := by
  letI := mΩ
  have hIm : AEStronglyMeasurable[G] I P := stronglyMeasurable_condExp.aestronglyMeasurable.congr hcond
  have hcross : ∫ ω, J ω*I ω ∂P = ∫ ω,I ω^2 ∂P := by
    rw [← integral_condExp hG]
    have hpull := condExp_mul_of_aestronglyMeasurable_right (m := G) hIm
      (hJ.integrable_mul hI) (hJ.integrable one_le_two)
    apply integral_congr_ae
    filter_upwards [hpull,hcond] with ω h1 h2
    change P[J*I | G] ω = _
    rw [h1,Pi.mul_apply,h2,pow_two]
  have he : (fun ω => (J ω-I ω)^2) = fun ω => J ω^2+I ω^2-2*(J ω*I ω) :=
    funext fun ω => by ring
  have hsum : Integrable (fun ω => J ω^2+I ω^2) P := hJ.integrable_sq.add hI.integrable_sq
  have hprod : Integrable (fun ω => 2*(J ω*I ω)) P := (hJ.integrable_mul hI).const_mul 2
  rw [he,integral_sub hsum hprod,integral_add hJ.integrable_sq hI.integrable_sq,integral_const_mul,hcross]
  ring

/-- Integrating the squared corrected coefficient over nondecreasing
stops converges to its energy at their limit. -/
theorem ambient_energy_tendsto_stop (hg : IsIntegrand F g K)
    {τ : ℕ → Ω → ℝ≥0∞} {σ : Ω → ℝ≥0∞}
    (hmono : Monotone τ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω)))
    (hm : ∀ n, AEStronglyMeasurable (fun ω => ∫ u in below (τ n) ω ∩ Ioi 0,g ω u^2) P) :
    Tendsto (fun n => ∫ ω, (∫ u in below (τ n) ω ∩ Ioi 0,g ω u^2) ∂P) atTop
      (𝓝 (∫ ω, (∫ u in below σ ω ∩ Ioi 0,g ω u^2) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => K) hm (integrable_const _)
    (fun n => ae_of_all _ fun ω => ?_) ?_
  · rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact (setIntegral_mono_set (hg.memLp ω).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ inter_subset_right)).trans (hg.bound ω)
  · filter_upwards [hlim] with ω hl
    let S (n : ℕ) := below (τ n) ω ∩ Ioi 0
    have hS : (⋃ n,S n) = below σ ω ∩ Ioi 0 := by
      ext u
      simp only [S,mem_iUnion,below,mem_inter_iff,mem_setOf_eq,mem_Ioi]
      constructor
      · rintro ⟨n,hn,hpos⟩
        exact ⟨hn.trans_le (hle n ω),hpos⟩
      · rintro ⟨hu,hpos⟩
        obtain ⟨n,hn⟩ := (hl.eventually (lt_mem_nhds hu)).exists
        exact ⟨n,hn,hpos⟩
    have hmS : Monotone S := fun n m hnm u hu => ⟨hu.1.trans_le (hmono hnm ω),hu.2⟩
    have hint : IntegrableOn (fun u => g ω u^2) (⋃ n,S n) := by
      rw [hS]
      exact (show IntegrableOn (fun u => g ω u^2) (Ioi 0) volume from (hg.memLp ω).integrable_sq).mono_set inter_subset_right
    have h := tendsto_setIntegral_of_monotone (fun n => (measurableSet_below (τ n) ω).inter measurableSet_Ioi)
      hmS hint
    rwa [hS] at h

/-- Convergence in probability of the corrected pointwise integrals along
their genuinely announcing stops. -/
theorem ambient_integral_tendsto_stop (hg : IsIntegrand F g K)
    {τ : ℕ → Ω → ℝ≥0∞} {σ : Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime F (τ n))
    (hmono : Monotone τ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω)))
    {I : ℕ → Ω → ℝ} {J : Ω → ℝ}
    (hI : ∀ n, MemLp (I n) 2 P) (hJ : MemLp J 2 P)
    (hcond : ∀ n, P[J | (hτ n).measurableSpace] =ᵐ[P] I n)
    (hvar : ∀ n, (∫ ω,(I n ω)^2 ∂P) = ∫ ω, (∫ u in below (τ n) ω ∩ Ioi 0,g ω u^2) ∂P)
    (hvarJ : (∫ ω,J ω^2 ∂P) = ∫ ω, (∫ u in below σ ω ∩ Ioi 0,g ω u^2) ∂P)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => ∫ u in below (τ n) ω ∩ Ioi 0,g ω u^2) P) :
    TendstoInMeasure P I atTop J := by
  have hv := ambient_energy_tendsto_stop hg hmono hle hlim hm
  have hd (n : ℕ) : ∫ ω,(I n ω-J ω)^2 ∂P =
      (∫ ω,J ω^2 ∂P)-(∫ ω,(I n ω)^2 ∂P) := by
    simp_rw [show ∀ ω, (I n ω-J ω)^2 = (J ω-I n ω)^2 from fun ω => by ring]
    exact ambient_integral_sq_difference (hτ n).measurableSpace_le (hI n) hJ (hcond n)
  have ht : Tendsto (fun n => ∫ ω,(I n ω-J ω)^2 ∂P) atTop (𝓝 0) := by
    simp_rw [hd,hvar,hvarJ]
    have hc : Tendsto (fun _ : ℕ => ∫ ω, (∫ u in below σ ω ∩ Ioi 0,g ω u^2) ∂P) atTop
        (𝓝 (∫ ω, (∫ u in below σ ω ∩ Ioi 0,g ω u^2) ∂P)) := tendsto_const_nhds
    simpa only [sub_self] using hc.sub hv
  apply tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => (hI n).aestronglyMeasurable) hJ.aestronglyMeasurable
  have he (n : ℕ) : eLpNorm (I n-J) 2 P = ENNReal.ofReal (Real.sqrt (∫ ω,(I n ω-J ω)^2 ∂P)) :=
    eLpNorm_two_eq_sqrt ((hI n).sub hJ)
  simp_rw [he]
  simpa only [Function.comp_def,Real.sqrt_zero,ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto (Real.sqrt 0)).comp ht.sqrt

end IGBlueprint.Lib.N4_1
