import IGBlueprint.Lib.N2_2Act

/-! A bounded time-supported, jointly adapted Poisson discrepancy is
an admissible moving-average integrand, both pointwise and on the
spatial product probability space. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Avg
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}

/-- Joint measurability of each past slab gives adapted block averages,
without a boundedness assumption on the coefficient. -/
theorem ambient_avgB_adapted_of_slab {g : Ω → ℝ → ℝ}
    (hm : ∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun p => g p.2 (min p.1 (t:ℝ)))) (n i : ℕ) :
    StronglyMeasurable[F (gridT n i)] fun ω => avgB n (g ω) i := by
  let t := gridT n i
  letI mt : MeasurableSpace Ω := F t
  have hJ : Measurable (fun p : ℝ × Ω => g p.2 (min p.1 (t:ℝ))) := hm t
  have heq : (fun ω => avgB n (g ω) i) =
      fun ω => (∫ u in grid n (i-1)..grid n i,g ω (min u (t:ℝ)))/mesh n := by
    funext ω
    unfold avgB
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (grid_mono n (Nat.sub_le i 1))] at hu
    have hut : u ≤ t := by rw [show (t:ℝ) = grid n i from rfl]; exact hu.2
    change g ω u = g ω (min u (t:ℝ))
    rw [min_eq_left hut]
  rw [heq]
  apply Measurable.stronglyMeasurable
  apply Measurable.div_const
  simp only [intervalIntegral]
  have hm (a b : ℝ) : Measurable fun ω : Ω => ∫ u in Ioc a b,g ω (min u (t:ℝ)) := by
    convert ((hJ.indicator ((measurableSet_Ioc : MeasurableSet (Ioc a b)).preimage measurable_fst)).stronglyMeasurable.integral_prod_left' (μ := volume)).measurable using 1
    funext ω
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by
      by_cases hu : u ∈ Ioc a b <;> simp [Set.indicator,hu]
  exact (hm _ _).sub (hm _ _)

theorem isIntegrand_of_slab {g : Ω → ℝ → ℝ} {K : ℝ}
    (hLp : ∀ ω, MemLp (g ω) 2 (volume.restrict (Ioi 0)))
    (henergy : ∀ ω, ∫ u in Ioi 0, g ω u ^ 2 ≤ K)
    (hm : ∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun p => g p.2 (min p.1 (t:ℝ)))) :
    IsIntegrand F g K := ⟨hLp,henergy,ambient_avgB_adapted_of_slab hm⟩

/-- Bounded jointly measurable discrepancy on every past time slab,
vanishing past the deterministic bound. -/
theorem isIntegrand_of_bounded_slab {g : Ω → ℝ → ℝ} {K : ℝ} {T : ℝ≥0}
    (hK : 0 ≤ K) (hb : ∀ ω u, |g ω u| ≤ K)
    (hz : ∀ ω u, (T:ℝ) < u → g ω u = 0)
    (hm : ∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun p => g p.2 (min p.1 (t:ℝ)))) :
    IsIntegrand F g (K^2*(T:ℝ)) := by
  have hg (ω : Ω) : Measurable (g ω) := by
    letI : MeasurableSpace Ω := F T
    have h := hm T
    have h1 : Measurable fun u : ℝ => g ω (min u (T:ℝ)) :=
      h.comp (measurable_id.prodMk measurable_const)
    have he : g ω = fun u => if u ≤ (T:ℝ) then g ω (min u (T:ℝ)) else 0 := by
      funext u
      by_cases hu : u ≤ (T:ℝ)
      · rw [if_pos hu,min_eq_left hu]
      · rw [if_neg hu,hz ω u (lt_of_not_ge hu)]
    rw [he]
    exact Measurable.ite measurableSet_Iic h1 measurable_const
  have he (ω : Ω) : g ω =ᵐ[volume.restrict (Ioi 0)] (Ioc 0 (T:ℝ)).indicator (g ω) := by
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro u hu
    by_cases huT : u ≤ (T:ℝ)
    · exact (indicator_of_mem (show u ∈ Ioc 0 (T:ℝ) from ⟨hu,huT⟩) (g ω)).symm
    · change g ω u = (Ioc 0 (T:ℝ)).indicator (g ω) u
      rw [indicator_of_notMem fun h => huT h.2,hz ω u (lt_of_not_ge huT)]
  have hLp (ω : Ω) : MemLp (g ω) 2 (volume.restrict (Ioc 0 (T:ℝ))) := by
    letI : IsFiniteMeasure (volume.restrict (Ioc 0 (T:ℝ))) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    exact MemLp.of_bound (hg ω).aestronglyMeasurable K (ae_of_all _ fun u => by
      simpa only [Real.norm_eq_abs] using hb ω u)
  refine ⟨fun ω => ?_,fun ω => ?_,fun n i => ?_⟩
  · exact (((memLp_indicator_iff_restrict measurableSet_Ioc).2 (hLp ω)).mono_measure
      Measure.restrict_le_self).ae_eq (he ω).symm
  · have hs : (∫ u in Ioi 0,g ω u ^2) = ∫ u in Ioc 0 (T:ℝ),g ω u ^2 := by
      have he2 : (fun u => g ω u^2) =ᵐ[volume.restrict (Ioi 0)]
          (Ioc 0 (T:ℝ)).indicator (fun u => g ω u^2) := by
        filter_upwards [he ω] with u hu
        by_cases h : u ∈ Ioc 0 (T:ℝ)
        · simp [indicator_of_mem h]
        · rw [indicator_of_notMem h] at hu ⊢
          simp [hu]
      rw [integral_congr_ae he2]
      rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.2 Ioc_subset_Ioi_self]
    rw [hs]
    have hb' : (∫ u in Ioc 0 (T:ℝ),g ω u ^2) ≤ ∫ u in Ioc 0 (T:ℝ),K^2 := by
      refine setIntegral_mono (hLp ω).integrable_sq (integrableOn_const measure_Ioc_lt_top.ne) fun u => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb ω u) 2
    rwa [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,sub_zero,max_eq_left T.coe_nonneg,mul_comm] at hb'
  · exact ambient_avgB_adapted_of_slab hm n i

end IGBlueprint.Lib.N4_1
