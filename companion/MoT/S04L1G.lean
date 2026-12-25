import MoT.S04L1D

/-!
# L1, part G: weak continuity in the drift and the starting point
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real BoundedContinuousFunction

namespace MoT.S04L1

/-- The density of the initial direction. -/
def dDen (v : ℝ) (p : ℝ × ℝ) (a : ℝ × ℝ) : ℝ :=
  Real.exp (p.1 * p.2 / v * Real.cos a.1) * Real.sin a.1 / (4 * π * shc (p.1 * p.2 / v))

theorem continuous_dDen (v : ℝ) : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => dDen v q.1 q.2 := by
  unfold dDen
  have hpi := Real.pi_pos
  refine Continuous.div (by fun_prop) (continuous_const.mul (continuous_shc.comp (by fun_prop))) fun q => ?_
  have := shc_pos (q.1.1 * q.1.2 / v)
  positivity

theorem dDen_nonneg (v : ℝ) (p : ℝ × ℝ) {a : ℝ × ℝ} (ha : a ∈ angles) : 0 ≤ dDen v p a := by
  have h1 := Real.sin_pos_of_mem_Ioo ha.1
  have h2 := shc_pos (p.1 * p.2 / v)
  have hpi := Real.pi_pos
  unfold dDen; positivity

theorem integral_condPosFrom (v : ℝ) (p : ℝ × ℝ) (F : HalfPath →ᵇ ℝ) :
    ∫ w, F w ∂condPosFrom v p.1 p.2 =
      ∫ q, dDen v p q.1 * F (pth v p.1 (p.2 • dir q.1) q.2) ∂(volume.restrict angles).prod W3 := by
  have hd : Measurable fun q : (ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) => p.2 • dir q.1 :=
    (continuous_dir.const_smul p.2).measurable.comp measurable_fst
  have hm : Measurable fun q : (ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) => pth v p.1 (p.2 • dir q.1) q.2 :=
    measurable_pth_comp v p.1 hd measurable_snd
  have hden : Measurable fun a : ℝ × ℝ => dDen v p a := ((continuous_dDen v).comp (by fun_prop : Continuous fun a => (p, a))).measurable
  have hden2 : Measurable fun q : (ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) => ENNReal.ofReal (dDen v p q.1) :=
    (hden.comp measurable_fst).ennreal_ofReal
  have e : dirLaw v p.1 p.2 = (volume.restrict angles).withDensity fun a => ENNReal.ofReal (dDen v p a) := rfl
  rw [condPosFrom_eq, integral_map hm.aemeasurable F.continuous.aestronglyMeasurable, e,
    prod_withDensity_left hden.ennreal_ofReal, integral_withDensity_eq_integral_toReal_smul hden2 (by simp)]
  have hae : ∀ᵐ q ∂(volume.restrict angles).prod W3, q.1 ∈ angles :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_angles)
  refine integral_congr_ae ?_
  filter_upwards [hae] with q hq
  rw [ENNReal.toReal_ofReal (dDen_nonneg v p hq), smul_eq_mul]

theorem continuous_pth (v : ℝ) (a : ℝ × ℝ) (w : HalfPath × HalfPath × HalfPath) :
    Continuous fun p : ℝ × ℝ => pth v p.1 (p.2 • dir a) w := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  simp only [Function.uncurry_def, pth, nrm, dir, Prod.smul_mk, smul_eq_mul, ContinuousMap.coe_mk]
  fun_prop

theorem continuous_integral_condPosFrom (v : ℝ) (F : HalfPath →ᵇ ℝ) :
    Continuous fun p : ℝ × ℝ => ∫ w, F w ∂condPosFrom v p.1 p.2 := by
  simp only [integral_condPosFrom]
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  have hK : IsCompact (Metric.closedBall p₀ 1 ×ˢ (Icc 0 π ×ˢ Icc (-π) π)) :=
    (isCompact_closedBall p₀ 1).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_dDen v).continuousOn
  have hsub : angles ⊆ Icc 0 π ×ˢ Icc (-π) π := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hae : ∀ᵐ q ∂(volume.restrict angles).prod W3, q.1 ∈ angles :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_angles)
  have hfin : IsFiniteMeasure (volume.restrict angles) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hsub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩
  refine continuousAt_of_dominated (bound := fun _ => C * ‖F‖) ?_ ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun p => ?_
    have hd : Measurable fun q : (ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) => p.2 • dir q.1 :=
      (continuous_dir.const_smul p.2).measurable.comp measurable_fst
    have hm : Measurable fun q : (ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) => pth v p.1 (p.2 • dir q.1) q.2 :=
      measurable_pth_comp v p.1 hd measurable_snd
    have hden : Measurable fun a : ℝ × ℝ => dDen v p a :=
      ((continuous_dDen v).comp (by fun_prop : Continuous fun a => (p, a))).measurable
    exact ((hden.comp measurable_fst).mul (F.continuous.measurable.comp hm)).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds p₀ one_pos] with p hp
    filter_upwards [hae] with q hq
    have h1 := hC (p, q.1) ⟨hp, hsub hq⟩
    rw [norm_mul]
    exact mul_le_mul h1 (F.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans h1)
  · refine Eventually.of_forall fun q => Continuous.continuousAt ?_
    exact ((continuous_dDen v).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p, q.1))).mul
      (F.continuous.comp (continuous_pth v q.1 q.2))

end MoT.S04L1
