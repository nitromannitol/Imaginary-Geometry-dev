import MoTWeld.Defs
import MoTWeld.SemicircleMeans
import MoTWeld.VagueDensity
import IGBlueprint.Lib.N76_1ScalarReadings

/-!
# The length of a shore of the strip after the addition of a continuous function

`stripAdd`: if a function `u`, continuous up to the real line, is added to a strip field, the length along all radii is multiplied by `e^{γu/2}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Real

namespace MoT.Weld.StripSum

/-- The density of the approximate length. -/
def den (γ : ℝ) (g : Fld quantumStrip) (ε y : ℝ) : ℝ := ε ^ (γ ^ 2 / 4) * Real.exp (γ * inwardAverage g y ε / 2)

theorem measurable_den (γ : ℝ) (g : Fld quantumStrip) (ε : ℝ) : Measurable (den γ g ε) := by
  have h : Measurable fun y : ℝ => inwardAverage g y ε := Lib.N76_1Readings.measurable_inwardAverage.comp
    (f := fun y : ℝ => (g, y, ε)) (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  exact (Real.measurable_exp.comp ((h.const_mul γ).div_const 2)).const_mul _

theorem den_nonneg (γ : ℝ) (g : Fld quantumStrip) {ε : ℝ} (hε : 0 < ε) (y : ℝ) : 0 ≤ den γ g ε y := by unfold den; positivity

theorem approx_eq (γ : ℝ) (g : Fld quantumStrip) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    stripLengthApprox γ g ε = weight volume (den γ g ε) := by unfold stripLengthApprox; rw [ite_eq_left hε]; rfl

theorem approx_int (γ : ℝ) (g : Fld quantumStrip) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (f : ℝ → ℝ) :
    ∫ y, f y ∂stripLengthApprox γ g ε = ∫ y, den γ g ε y * f y := by
  rw [approx_eq γ g hε]
  exact QuantumZipper.GoodSample.integral_withDensity_ofReal (measurable_den γ g ε) (den_nonneg γ g hε.1) f

theorem approx_integrable (γ : ℝ) (g : Fld quantumStrip) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf : Integrable fun y => den γ g ε y * f y) : Integrable f (stripLengthApprox γ g ε) := by
  rw [approx_eq γ g hε]
  unfold weight
  rw [integrable_withDensity_iff_integrable_smul' (measurable_den γ g ε).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine hf.congr (ae_of_all _ fun y => ?_)
  simp only [ENNReal.toReal_ofReal (den_nonneg γ g hε.1 y), smul_eq_mul]

/-- A function which is continuous on `K` times a continuous one supported in `K` is integrable. -/
theorem integrable_on {K : Set ℝ} (hK : IsCompact K) {a f : ℝ → ℝ} (ha : ContinuousOn a K) (hf : Continuous f) (hs : tsupport f ⊆ K) :
    Integrable fun y => a y * f y :=
  (integrableOn_iff_integrable_of_support_subset fun _ hy => hs (subset_tsupport _ (right_ne_zero_of_mul hy))).1
    ((ha.mul hf.continuousOn).integrableOn_compact hK)

section

theorem slice {a : ℝ → ℝ → ℝ} {K I : Set ℝ} (h : ContinuousOn (fun p : ℝ × ℝ => a p.1 p.2) (K ×ˢ I)) {ε : ℝ} (hε : ε ∈ I) :
    ContinuousOn (fun y => a y ε) K :=
  ContinuousOn.comp (g := fun p : ℝ × ℝ => a p.1 p.2) (f := fun y : ℝ => (y, ε)) h
    (continuous_id.prodMk continuous_const).continuousOn fun _ hy => ⟨hy, hε⟩

theorem exp_cont {K : Set ℝ} {a : ℝ → ℝ} (h : ContinuousOn a K) (c : ℝ) : ContinuousOn (fun y => Real.exp (c * a y)) K :=
  Real.continuous_exp.comp_continuousOn (continuousOn_const.mul h)

theorem den_cont (γ : ℝ) (g : Fld quantumStrip) {K : Set ℝ} {ε : ℝ} (h : ContinuousOn (fun y => inwardAverage g y ε) K) :
    ContinuousOn (den γ g ε) K :=
  continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul h).div_const 2))

theorem den_add (γ : ℝ) {g g' : Fld quantumStrip} {ε y s : ℝ} (h : inwardAverage g' y ε = inwardAverage g y ε + s) :
    den γ g' ε y = den γ g ε y * Real.exp (γ / 2 * s) := by
  unfold den
  rw [h, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- `s ε → v` uniformly on `K` gives `e^{c s ε} → e^{c v}` uniformly on `K`. -/
theorem exp_small {K : Set ℝ} (hK : IsCompact K) {v : ℝ → ℝ} (hv : ContinuousOn v K) {s : ℝ → ℝ → ℝ}
    (h : ∀ η > 0, ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∀ y ∈ K, |s y ε - v y| ≤ η) (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |Real.exp (c * s y ε) - Real.exp (c * v y)| ≤ η := by
  have hcE : Continuous fun t : ℝ => Real.exp (c * t) := by fun_prop
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hv
  obtain ⟨θ, hθ, hE⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -(C + 1)) (b := C + 1)).uniformContinuousOn_of_continuous hcE.continuousOn) η hη
  obtain ⟨δ, hδ, h1⟩ := h _ (lt_min (half_pos hθ) one_pos)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε y hy
  have h3 := h1 ε hε y hy
  have h4 := abs_le.1 (hC y hy)
  have h5 := abs_le.1 (h3.trans (min_le_right _ _))
  exact (hE _ ⟨by linarith [h5.1], by linarith [h5.2]⟩ _ ⟨by linarith, by linarith⟩
    ((h3.trans (min_le_left _ _)).trans_lt (half_lt_self hθ))).le

theorem tilt_step (γ : ℝ) {g : Fld quantumStrip} {u : ℂ → ℝ} (hu : ContinuousOn u {z | 0 ≤ z.im ∧ z.im < π}) (hP : InwardPatch g)
    {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Integrable f (stripLengthApprox γ g ε) ∧ Integrable (fun y => Real.exp (γ / 2 * sc u y ε) * f y) (stripLengthApprox γ g ε) ∧
        ∫ y, f y ∂stripLengthApprox γ (g + regular quantumStrip u) ε =
          ∫ y, Real.exp (γ / 2 * sc u y ε) * f y ∂stripLengthApprox γ g ε := by
  have hK : IsCompact (tsupport f) := hc.isCompact
  obtain ⟨δ, hδ, h1, h2⟩ := hP _ hK
  filter_upwards [Ioo_mem_nhdsGT hδ.1] with ε hε
  have hε1 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans_le hδ.2⟩
  have c3 := den_cont γ g (slice (a := inwardAverage g) h1 hε)
  have c4 := c3.mul (exp_cont ((slice (a := sc u) (sc_cont hu) hε1).mono (subset_univ (tsupport f))) (γ / 2))
  refine ⟨approx_integrable γ g hε1 (integrable_on hK c3 hf subset_rfl), approx_integrable γ g hε1 ?_, ?_⟩
  · exact (integrable_on hK c4 hf subset_rfl).congr (ae_of_all _ fun y => mul_assoc _ _ _)
  · rw [approx_int γ _ hε1, approx_int γ _ hε1]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show den γ (g + regular quantumStrip u) ε y * f y = den γ g ε y * (Real.exp (γ / 2 * sc u y ε) * f y)
    by_cases hy : y ∈ tsupport f
    · rw [den_add γ (strip_add hu hε1 (h2 y hy ε hε)).2, mul_assoc]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero, mul_zero]

/-- **Addition of a function which is continuous up to the shore.** If the strip field `g` has inward averages and the length `ν` along all
radii, then `g + u` has inward averages and the length `e^{γu/2} ν`. -/
theorem stripAdd :
    ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ (g : Fld quantumStrip) (ν : Measure ℝ) (u : ℂ → ℝ),
    ContinuousOn u {z | 0 ≤ z.im ∧ z.im < π} → InwardPatch g → StripLengthLimit γ g ν →
      InwardPatch (g + regular quantumStrip u) ∧
        StripLengthLimit γ (g + regular quantumStrip u) (weight ν fun y => Real.exp (γ / 2 * u y)) := by
  intro γ _ g ν u hu hP hL
  have hu0 := real_cont hu
  exact ⟨patch_add hu hP, vague_tilt isOpen_univ hL (exp_cont hu0.continuousOn (γ / 2)) (fun _ _ => (Real.exp_pos _).le)
    (fun ε y => Real.exp (γ / 2 * sc u y ε)) (fun _ hf hc _ => tilt_step γ hu hP hf hc)
    fun _ _ hK _ hη => exp_small hK hu0.continuousOn (fun _ hη' => sc_small hu hK hη') (γ / 2) hη⟩

end

end MoT.Weld.StripSum
