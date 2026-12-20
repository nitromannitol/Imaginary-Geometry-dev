import IGBlueprint.Lib.N2_2Act
import IGBlueprint.Lib.N2_2Act3

/-! A protected restarted harmonic mean is its pointwise stochastic
integral. The actual point-mean martingale and its two compensators
identify the integral by the moving-average isometry. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞}

/-- Exact identification of the protected pointwise mean from its
square and mixed compensators with the actual stopped innovation. -/
theorem protected_point_integral_eq (hX : IsSqMart F P X (clockA τ)) (hτ : Measurable τ)
    {g : Ω → ℝ → ℝ} {K : ℝ} (hg : IsIntegrand F g K)
    {I : Ω → ℝ} (hI : MemLp I 2 P)
    (hIL : Tendsto (fun n => eLpNorm (predSum X g n-I) 2 P) atTop (𝓝 0))
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P) {C : ℝ}
    (hMb : ∀ t, ∀ᵐ ω ∂P, |M t ω| ≤ C) {T : ℝ≥0}
    (hMf : ∀ t, T ≤ t → M t =ᵐ[P] M T)
    (hM0 : M 0 =ᵐ[P] 0)
    (hθ : ∀ ω b, IntegrableOn (g ω) (Ioc 0 b))
    (hD : ∀ t, Integrable (driftT g τ t) P)
    {Cross Square : ℝ≥0 → Ω → ℝ}
    (hCross : Martingale Cross F P)
    (hCrossRel : ∀ t, Cross t =ᵐ[P] fun ω => M t ω*X t ω-driftT g τ t ω)
    (hSquare : Martingale Square F P)
    (hSquareRel : ∀ t, Square t =ᵐ[P] fun ω => M t ω^2-driftT (fun ω u => g ω u^2) τ t ω)
    (henergy : ∀ᵐ ω ∂P, driftT (fun ω u => g ω u^2) τ T ω =
      ∫ u in below τ ω ∩ Ioi 0,g ω u^2) :
    M T =ᵐ[P] I := by
  have hZ : MemLp (M T) 2 P := MemLp.of_bound (hM.integrable T).aestronglyMeasurable C
    ((hMb T).mono fun _ h => by rwa [Real.norm_eq_abs])
  have hcross : HasCross F P (M T) X g τ := fun s t hst c hc Cc hcC =>
    integral_mul_cross hX hM hMb hMf hCross hCrossRel hst hc hcC
  have hpair := integral_mul_ilim hX hg hIL hI hZ hcross hθ hD
    (fun ω => memLp_restrict_Ioi (hg.memLp ω) (below τ ω)) (K' := K)
    (fun ω => (setIntegral_mono_set (hg.memLp ω).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ inter_subset_right)).trans (hg.bound ω))
  have hIvar := integral_sq_ilim hX hτ hg hIL hI
  have hMvar : (∫ ω, M T ω^2 ∂P) = ∫ ω, (∫ u in below τ ω ∩ Ioi 0,g ω u^2) ∂P := by
    have h₀ : ∫ ω, M 0 ω^2-driftT (fun ω u => g ω u^2) τ 0 ω ∂P = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [hM0] with ω hω
      simp [hω,driftT]
    have hT := integral_mul_martingale hSquare (zero_le : (0:ℝ≥0) ≤ T)
      (f := fun _ => 1) stronglyMeasurable_const (by simpa only [one_mul] using hSquare.integrable T)
    simp only [one_mul] at hT
    have hInt : Integrable (driftT (fun ω u => g ω u^2) τ T) P := by
      refine (hZ.integrable_sq.sub (hSquare.integrable T)).congr ?_
      filter_upwards [hSquareRel T] with ω hω
      simp only [Pi.sub_apply,hω]
      ring
    have hh := (integral_congr_ae (hSquareRel T)).symm.trans
      (hT.trans ((integral_congr_ae (hSquareRel 0)).trans h₀))
    rw [integral_sub hZ.integrable_sq hInt,sub_eq_zero] at hh
    exact hh.trans (integral_congr_ae henergy)
  have hsq : ∫ ω, (M T ω-I ω)^2 ∂P = 0 := by
    have he : (fun ω => (M T ω-I ω)^2) = fun ω => M T ω^2+I ω^2-2*(M T ω*I ω) :=
      funext fun ω => by ring
    have hsum : Integrable (fun ω => M T ω^2+I ω^2) P := hZ.integrable_sq.add hI.integrable_sq
    have hprod : Integrable (fun ω => 2*(M T ω*I ω)) P := (hZ.integrable_mul hI).const_mul 2
    rw [he,integral_sub hsum hprod,integral_add hZ.integrable_sq hI.integrable_sq,integral_const_mul,
      hMvar,hIvar,hpair]
    simp only [pow_two]
    ring
  have hz := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (M T ω-I ω)) (hZ.sub hI).integrable_sq).1 hsq
  exact hz.mono fun ω hω => sub_eq_zero.1 (by simpa using hω)

end IGBlueprint.Lib.N4_1
