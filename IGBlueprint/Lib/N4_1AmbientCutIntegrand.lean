import IGBlueprint.Lib.N4_1AmbientBoundedIntegrand
import IGBlueprint.Lib.N4_1AmbientClockPairing

/-! Cutting a jointly adapted coefficient at a finite stopping time
preserves admissibility and its deterministic energy bound. The same
energy bound gives integrability of its finite-time drift. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}

theorem ambient_isIntegrand_stop_cut {g : Ω → ℝ → ℝ} {K : ℝ} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0))) (hg : IsIntegrand F g K)
    (hm : ∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun p => g p.2 (min p.1 (t:ℝ)))) :
    IsIntegrand F (fun ω u => if u ≤ (σ ω:ℝ) then g ω u else 0) K := by
  let q (ω : Ω) (u : ℝ) := (Iic (σ ω:ℝ)).indicator (g ω) u
  have hq (ω : Ω) : MemLp (q ω) 2 (volume.restrict (Ioi 0)) :=
    (hg.memLp ω).indicator measurableSet_Iic
  refine isIntegrand_of_slab (fun ω => ?_) (fun ω => ?_) (fun t => ?_)
  · simpa only [q,indicator,mem_Iic] using hq ω
  · refine le_trans (setIntegral_mono (hq ω).integrable_sq (hg.memLp ω).integrable_sq
      (fun u => ?_)) (hg.bound ω)
    change (if u ≤ (σ ω:ℝ) then g ω u else 0)^2 ≤ g ω u^2
    split <;> simp [sq_nonneg]
  · letI mt : MeasurableSpace Ω := F t
    have hs := hσ.min_const t
    have hsM := hs.measurable.mono (hs.measurableSpace_le_of_le_const (fun ω => min_le_right _ _)) le_rfl
    have hsM' : Measurable fun ω => min (σ ω:ℝ) (t:ℝ) := by
      have h := NNReal.continuous_coe.measurable.comp hsM.untopA
      convert h using 1
      funext ω
      rw [← NNReal.coe_min]
      rfl
    have he : (fun p : ℝ × Ω => if min p.1 (t:ℝ) ≤ (σ p.2:ℝ) then g p.2 (min p.1 (t:ℝ)) else 0) =
      fun p => if min p.1 (t:ℝ) ≤ min (σ p.2:ℝ) (t:ℝ) then g p.2 (min p.1 (t:ℝ)) else 0 := by
      funext p
      by_cases hp : min p.1 (t:ℝ) ≤ (σ p.2:ℝ) <;> simp [le_min_iff,hp]
    rw [he]
    exact Measurable.ite (measurableSet_le (measurable_fst.min measurable_const) (hsM'.comp measurable_snd)) (hm t) measurable_const

theorem ambient_integrand_finite_drift {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → ℝ → ℝ} {K : ℝ} {τ : Ω → ℝ≥0∞} (hτ : Measurable τ)
    (hg : IsIntegrand F g K) (hm : Measurable (fun p : Ω × ℝ => g p.1 p.2)) :
    (∀ ω b, IntegrableOn (g ω) (Ioc 0 b)) ∧ (∀ t, Integrable (driftT g τ t) P) := by
  have hi (ω : Ω) (b : ℝ) : IntegrableOn (g ω) (Ioc 0 b) := by
    letI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) b)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    exact ((hg.memLp ω).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).integrable one_le_two
  refine ⟨hi,fun t => ?_⟩
  have htm : MeasurableSet {z : Ω × ℝ | z.2 ∈ Ioc 0 (t:ℝ) ∩ below τ z.1} :=
    (measurableSet_Ioc.preimage measurable_snd).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hτ.comp measurable_fst))
  have hmeas : Measurable (driftT g τ t) := by
    convert (hm.indicator htm).stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable using 1
    funext ω
    rw [driftT,← integral_indicator (measurableSet_Ioc.inter (measurableSet_below _ _))]
    rfl
  have hb (ω : Ω) : ‖driftT g τ t ω‖ ≤ (t:ℝ)+K := by
    let S := Ioc (0:ℝ) (t:ℝ) ∩ below τ ω
    have hS : S ⊆ Ioc (0:ℝ) (t:ℝ) := inter_subset_left
    have hS' : S ⊆ Ioi (0:ℝ) := hS.trans Ioc_subset_Ioi_self
    have hfinite : volume S ≠ ⊤ := ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono hS)
    have hsq : IntegrableOn (fun u => g ω u^2) S :=
      (show IntegrableOn (fun u => g ω u^2) (Ioi 0) volume from (hg.memLp ω).integrable_sq).mono_set hS'
    have hone : IntegrableOn (fun _ : ℝ => (1:ℝ)) S := integrableOn_const hfinite
    change ‖∫ u in S,g ω u‖ ≤ _
    calc
      ‖∫ u in S,g ω u‖ ≤ ∫ u in S,‖g ω u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in S, (1+g ω u^2) := by
        refine setIntegral_mono ((hi ω _).mono_set hS).norm
          (hone.add hsq) (fun u => ?_)
        rw [Real.norm_eq_abs,← sq_abs]
        nlinarith [sq_nonneg (|g ω u|-1)]
      _ = (volume S).toReal + ∫ u in S,g ω u^2 := by
        rw [integral_add hone hsq,
          setIntegral_const,smul_eq_mul,mul_one]
        rfl
      _ ≤ (t:ℝ)+K := by
        refine add_le_add ?_ ((setIntegral_mono_set (hg.memLp ω).integrable_sq
          (ae_of_all _ fun u => sq_nonneg _) (ae_of_all _ fun _ hu => hS' hu)).trans (hg.bound ω))
        have h := ENNReal.toReal_mono (measure_Ioc_lt_top (μ := volume)).ne (measure_mono (μ := volume) hS)
        change volume.real S ≤ volume.real (Ioc (0:ℝ) (t:ℝ)) at h
        rw [Real.volume_real_Ioc,sub_zero,max_eq_left t.coe_nonneg] at h
        exact h
  exact Integrable.of_bound hmeas.aestronglyMeasurable _ (ae_of_all _ hb)

end IGBlueprint.Lib.N4_1
