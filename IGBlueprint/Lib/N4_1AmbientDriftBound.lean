import IGBlueprint.Lib.N4_1AmbientBoundedIntegrand
import IGBlueprint.Lib.N4_1AmbientClockPairing

/-! Bounded jointly adapted coefficients have integrable stopped
finite-variation reads on each deterministic time slab. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsFiniteMeasure P] {σ : Ω → ℝ≥0} {g : Ω → ℝ → ℝ}

theorem ambient_bounded_drift_integrable
    (hσ : Measurable σ) {K : ℝ} (hK : 0≤K) (hb : ∀ ω u, |g ω u|≤K)
    (hm : ∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun p => g p.2 (min p.1 (t:ℝ)))) (t : ℝ≥0) :
    Integrable (driftT g (fun ω => (σ ω:ℝ≥0∞)) t) P := by
  have hj : Measurable (fun p : ℝ × Ω => g p.2 (min p.1 (t:ℝ))) :=
    (hm t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (F.le t))) le_rfl
  let S : Set (ℝ × Ω) := {p | p.1≤(σ p.2:ℝ)}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp (hσ.comp measurable_snd))
  have hread (ω : Ω) : driftT g (fun ω => (σ ω:ℝ≥0∞)) t ω =
      ∫ u in Ioc (0:ℝ) t, S.indicator (fun p => g p.2 (min p.1 (t:ℝ))) (u,ω) := by
    rw [ambient_driftT_finite,intervalIntegral.integral_of_le (min t (σ ω)).coe_nonneg]
    have he : Ioc (0:ℝ) (↑(min t (σ ω))) = Ioc 0 (t:ℝ) ∩ Iic (σ ω:ℝ) := by
      ext u
      simp [NNReal.coe_min,le_min_iff,and_assoc]
    rw [he,← setIntegral_indicator (measurableSet_Iic : MeasurableSet (Iic (σ ω:ℝ)))]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    simp [S,Set.indicator,min_eq_left hu.2]
  have hmeas : Measurable (driftT g (fun ω => (σ ω:ℝ≥0∞)) t) := by
    have h := (hj.indicator hS).stronglyMeasurable.integral_prod_left' (μ:=volume.restrict (Ioc 0 (t:ℝ)))
    rw [show driftT g (fun ω => (σ ω:ℝ≥0∞)) t = _ from funext hread]
    exact h.measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable (K*(t:ℝ)) (ae_of_all _ fun ω => ?_)
  rw [ambient_driftT_finite]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f:=g ω) (a:=0) (b:=((min t (σ ω):ℝ≥0):ℝ))
    (fun u _ => by simpa only [Real.norm_eq_abs] using hb ω u)
  exact h.trans (by rw [sub_zero,abs_of_nonneg (min t (σ ω)).coe_nonneg]; gcongr; exact min_le_left _ _)

end IGBlueprint.Lib.N4_1
