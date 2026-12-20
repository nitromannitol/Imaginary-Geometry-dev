import IGBlueprint.Lib.N4_1AmbientClockEnergy
import IGBlueprint.Lib.N2_2Act

/-! Exact mixed inner product of an image-clock coefficient and the
transported elementary original-clock coefficient. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito

theorem ambient_clock_pairing_read {s t σ : ℝ≥0} (hst : s ≤ t)
    {a d r : ℝ → ℝ} (ha : StrictMono a) (ha0 : a 0 = 0)
    (hac : ContinuousOn a (Icc 0 (σ:ℝ)))
    (had : ∀ x ∈ Ioo 0 (σ:ℝ), HasDerivAt a (d x^2) x)
    (hd : ∀ x ∈ Icc 0 (σ:ℝ), 0 < d x)
    (hinv : Function.LeftInverse r a) (hr : Function.RightInverse r a)
    (p : ℝ → ℝ) (c : ℝ)
    (hint : IntervalIntegrable (fun x => p (a x)*d x) volume 0 σ) :
    (∫ u in Ioo 0 (a σ), p u *
      (Ioc (a (min (s:ℝ) σ)) (a (min (t:ℝ) σ))).indicator (fun v => c/d (r v)) u) =
      c*((∫ x in (0:ℝ)..(min (t:ℝ) σ),p (a x)*d x) -
         (∫ x in (0:ℝ)..(min (s:ℝ) σ),p (a x)*d x)) := by
  have hσ : 0 ≤ a σ := by rw [← ha0]; exact ha.monotone σ.coe_nonneg
  let u := (a σ).toNNReal
  have hu : (u:ℝ) = a σ := Real.coe_toNNReal _ hσ
  have hi : IntervalIntegrable (fun x => (c*p (a x))*d x) volume 0 σ := by
    convert hint.const_mul c using 1
    funext x
    ring
  have h := ambient_clock_interval_read hst ha ha0 hac had hd hinv hr u (fun v => c*p v) hi
  rw [hu,hinv] at h
  simp only [min_assoc,min_left_comm,min_self] at h
  have hset : Ioc 0 (a σ) ∩ Iio (a σ) = Ioo 0 (a σ) := by
    ext v
    simp only [mem_inter_iff,mem_Ioc,mem_Iio,mem_Ioo]
    exact ⟨fun hv => ⟨hv.1.1,hv.2⟩,fun hv => ⟨⟨hv.1,hv.2.le⟩,hv.2⟩⟩
  rw [hset] at h
  have he (b : ℝ) : (∫ x in (0:ℝ)..b,c*p (a x)*d x) =
      c*(∫ x in (0:ℝ)..b,p (a x)*d x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [he,he,← mul_sub] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  by_cases hmem : v ∈ Ioc (a (min (s:ℝ) σ)) (a (min (t:ℝ) σ))
  · simp only [indicator_of_mem hmem]
    ring
  · simp only [indicator_of_notMem hmem,mul_zero]

theorem ambient_driftT_finite {Ω : Type*} (q : Ω → ℝ → ℝ) (σ : Ω → ℝ≥0)
    (t : ℝ≥0) (ω : Ω) :
    driftT q (fun ω => (σ ω:ℝ≥0∞)) t ω =
      ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),q ω u := by
  rw [driftT,intervalIntegral.integral_of_le (min t (σ ω)).coe_nonneg]
  apply setIntegral_congr_set
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ (σ ω:ℝ) :=
    ae_iff.2 (by simpa using (measure_singleton (σ ω:ℝ) (μ := volume)))
  filter_upwards [hne] with u hu
  simp only [mem_inter_iff,mem_Ioc,below,mem_setOf_eq,NNReal.coe_min,le_min_iff]
  apply propext
  constructor
  · rintro ⟨⟨h0,ht⟩,hs⟩
    exact ⟨h0,ht,((ENNReal.ofReal_lt_iff_lt_toReal h0.le ENNReal.coe_ne_top).1 hs).le⟩
  · rintro ⟨h0,ht,hs⟩
    exact ⟨⟨h0,ht⟩,(ENNReal.ofReal_lt_iff_lt_toReal h0.le ENNReal.coe_ne_top).2
      (lt_of_le_of_ne hs hu)⟩

end IGBlueprint.Lib.N4_1
