import IGBlueprint.Lib.N4_1AmbientBoundedIntegrand
import IGBlueprint.Lib.N4_1AmbientClockEnergy

/-! The transported image Poisson coefficient is an admissible
old-clock integrand, by pathwise capacity-energy substitution and
measurability on past slabs. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito

theorem ambient_energy_of_cut (g : ℝ → ℝ) (σ : ℝ≥0)
    (hz : ∀ u > (σ:ℝ),g u = 0) :
    (∫ u in Ioi 0,g u^2) = ∫ u in Ioo 0 (σ:ℝ),g u^2 := by
  have he : (fun u => g u^2) =ᵐ[volume.restrict (Ioi 0)]
      (Ioc 0 (σ:ℝ)).indicator (fun u => g u^2) := by
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro u hu
    change g u^2 = (Ioc 0 (σ:ℝ)).indicator (fun u => g u^2) u
    by_cases h : u ≤ (σ:ℝ)
    · exact (indicator_of_mem (show u ∈ Ioc 0 (σ:ℝ) from ⟨hu,h⟩) (fun u => g u^2)).symm
    · rw [indicator_of_notMem (fun hh => h hh.2),hz u (lt_of_not_ge h),zero_pow two_ne_zero]
  rw [integral_congr_ae he,setIntegral_indicator measurableSet_Ioc,inter_eq_right.2 Ioc_subset_Ioi_self,
    integral_Ioc_eq_integral_Ioo]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {F G : Filtration ℝ≥0 mΩ}

theorem ambient_clock_integrand_of_cut
    {a d r p q : Ω → ℝ → ℝ} {σ η : Ω → ℝ≥0} {K : ℝ}
    (hp : IsIntegrand G p K)
    (hpcut : ∀ ω u, (η ω:ℝ) < u → p ω u = 0)
    (hqread : ∀ ω u, q ω u = p ω (a ω u)*d ω u)
    (hqmeas : ∀ ω, Measurable (q ω))
    (hqm : ∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun p => q p.2 (min p.1 (t:ℝ))))
    (ha : ∀ ω, StrictMono (a ω)) (ha0 : ∀ ω, a ω 0 = 0)
    (hac : ∀ ω, ContinuousOn (a ω) (Icc 0 (σ ω:ℝ)))
    (had : ∀ ω x, x ∈ Ioo 0 (σ ω:ℝ) → HasDerivAt (a ω) (d ω x^2) x)
    (hd : ∀ ω x, x ∈ Icc 0 (σ ω:ℝ) → 0 < d ω x)
    (hinv : ∀ ω, Function.LeftInverse (r ω) (a ω))
    (hr : ∀ ω, Function.RightInverse (r ω) (a ω))
    (hη : ∀ ω, (η ω:ℝ) = a ω (σ ω)) :
    IsIntegrand F q K := by
  have hqcut (ω : Ω) (u : ℝ) (hu : (σ ω:ℝ) < u) : q ω u = 0 := by
    rw [hqread,hpcut ω _ (by rw [hη]; exact ha ω hu),zero_mul]
  refine isIntegrand_of_slab (fun ω => ?_) (fun ω => ?_) hqm
  · have hi0 : IntegrableOn (fun u => p ω u^2) (Ioi 0) volume := (hp.memLp ω).integrable_sq
    have hi : IntervalIntegrable (fun u => p ω u ^ 2) volume 0 (η ω) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (η ω).coe_nonneg).2 (hi0.mono_set Ioc_subset_Ioi_self)
    have hchange := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (f := a ω) (f' := fun u => d ω u^2) (g := fun u => p ω u^2)
      (a := 0) (b := (σ ω:ℝ)) (by simpa only [uIcc_of_le (σ ω).coe_nonneg] using hac ω)
      (by simpa only [min_eq_left (σ ω).coe_nonneg,max_eq_right (σ ω).coe_nonneg] using had ω)
      (fun _ _ => sq_nonneg _)
    rw [ha0,← hη] at hchange
    have hqI : IntervalIntegrable (fun u => q ω u^2) volume 0 (σ ω) := by
      refine (hchange.2 hi).congr ?_
      intro u hu
      simp only [Function.comp_apply,hqread,mul_pow]
    have hqi : IntegrableOn (fun u => q ω u^2) (Ioc 0 (σ ω:ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (σ ω).coe_nonneg).1 hqI
    have hqLp : MemLp (q ω) 2 (volume.restrict (Ioc 0 (σ ω:ℝ))) :=
      (memLp_two_iff_integrable_sq (hqmeas ω).aestronglyMeasurable).2 hqi
    have he : q ω =ᵐ[volume.restrict (Ioi 0)] (Ioc 0 (σ ω:ℝ)).indicator (q ω) := by
      apply ae_restrict_of_forall_mem measurableSet_Ioi
      intro u hu
      by_cases h : u ≤ (σ ω:ℝ)
      · exact (indicator_of_mem (show u ∈ Ioc 0 (σ ω:ℝ) from ⟨hu,h⟩) _).symm
      · change q ω u = _
        rw [indicator_of_notMem (fun hh => h hh.2),hqcut ω u (lt_of_not_ge h)]
    exact (((memLp_indicator_iff_restrict measurableSet_Ioc).2 hqLp).mono_measure
      Measure.restrict_le_self).ae_eq he.symm
  · rw [ambient_energy_of_cut (q ω) (σ ω) (hqcut ω)]
    simp only [hqread]
    exact (ambient_clock_energy_read (ha ω) (ha0 ω) (hac ω) (had ω) (hd ω) (hinv ω) (hr ω) (p ω)).trans_le
      (by rw [← hη,← ambient_energy_of_cut (p ω) (η ω) (hpcut ω)]; exact hp.bound ω)

end IGBlueprint.Lib.N4_1
