import IGBlueprint.Lib.N4_1AmbientClockChange
import IGBlueprint.Lib.N2_2Act

/-! The mixed bracket of an old elementary interval read in image
capacity is the reciprocal clock-speed coefficient on its image interval. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

open N2_2Ito

/-- The actual deterministic density for a sampled elementary interval
in a strictly increasing clock. The original process is stopped at `σ`. -/
theorem ambient_clock_interval_read {s t σ : ℝ≥0} (hst : s ≤ t)
    {a d r : ℝ → ℝ} (ha : StrictMono a) (ha0 : a 0 = 0)
    (hac : ContinuousOn a (Icc 0 (σ : ℝ)))
    (had : ∀ x ∈ Ioo 0 (σ : ℝ), HasDerivAt a (d x^2) x)
    (hd : ∀ x ∈ Icc 0 (σ : ℝ), 0 < d x)
    (hinv : Function.LeftInverse r a) (hr : Function.RightInverse r a)
    (u : ℝ≥0) (v : ℝ → ℝ)
    (hint : IntervalIntegrable (fun x => v (a x)*d x) volume 0 σ) :
    (∫ x in (0:ℝ)..min (min (r u) (t:ℝ)) (σ:ℝ), v (a x)*d x) -
      (∫ x in (0:ℝ)..min (min (r u) (s:ℝ)) (σ:ℝ), v (a x)*d x) =
      ∫ w in Ioc 0 (u:ℝ) ∩ Iio (a σ),
        (Ioc (a (min (s:ℝ) σ)) (a (min (t:ℝ) σ))).indicator (fun w => v w / d (r w)) w := by
  let x := min (min (r u) (s:ℝ)) (σ:ℝ)
  let y := min (min (r u) (t:ℝ)) (σ:ℝ)
  have hr0 : 0 ≤ r u := by
    apply (ha.le_iff_le).1
    rw [ha0,hr]
    exact u.coe_nonneg
  have hx0 : 0 ≤ x := le_min (le_min hr0 s.coe_nonneg) σ.coe_nonneg
  have hy0 : 0 ≤ y := le_min (le_min hr0 t.coe_nonneg) σ.coe_nonneg
  have hxy : x ≤ y := min_le_min_right _ (min_le_min_left _ (by exact_mod_cast hst))
  have hyσ : y ≤ σ := min_le_right _ _
  have hxσ : x ≤ σ := min_le_right _ _
  have hax : a x = min (u:ℝ) (a (min (s:ℝ) σ)) := by
    unfold x
    rw [min_assoc,ha.monotone.map_min,hr]
  have hay : a y = min (u:ℝ) (a (min (t:ℝ) σ)) := by
    unfold y
    rw [min_assoc,ha.monotone.map_min,hr]
  have hsub := ambient_clock_change hxy (hac.mono (Icc_subset_Icc hx0 hyσ))
    (fun z hz => had z ⟨hx0.trans_lt hz.1,hz.2.trans_le hyσ⟩)
    (fun z hz => hd z ⟨hx0.trans hz.1,hz.2.trans hyσ⟩)
    (fun z _ => hinv z) v
  have hxInt : IntervalIntegrable (fun z => v (a z)*d z) volume 0 x :=
    hint.mono_set (by rw [uIcc_of_le hx0,uIcc_of_le σ.coe_nonneg]; exact Icc_subset_Icc le_rfl hxσ)
  have hxyInt : IntervalIntegrable (fun z => v (a z)*d z) volume x y :=
    hint.mono_set (by rw [uIcc_of_le hxy,uIcc_of_le σ.coe_nonneg]; exact Icc_subset_Icc hx0 hyσ)
  change (∫ z in (0:ℝ)..y,v (a z)*d z) - (∫ z in (0:ℝ)..x,v (a z)*d z) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hxInt hxyInt,add_sub_cancel_left,hsub,
    intervalIntegral.integral_of_le (ha.monotone hxy),setIntegral_indicator measurableSet_Ioc]
  apply setIntegral_congr_set
  have hne : ∀ᵐ v : ℝ ∂volume, v ≠ a σ := by
    exact ae_iff.2 (by simpa using (measure_singleton (a (σ:ℝ)) (μ := volume)))
  filter_upwards [hne] with v hv
  rw [hax,hay]
  have hs0 : 0 ≤ a (min (s:ℝ) σ) := by rw [← ha0]; exact ha.monotone (le_min s.coe_nonneg σ.coe_nonneg)
  have hst' : a (min (s:ℝ) σ) ≤ a (min (t:ℝ) σ) := ha.monotone (min_le_min_right _ (by exact_mod_cast hst))
  have htσ : a (min (t:ℝ) σ) ≤ a σ := ha.monotone (min_le_right _ _)
  simp only [mem_Ioc,mem_inter_iff,mem_Iio,le_min_iff,lt_min_iff]
  apply propext
  constructor <;> intro h
  · have hvu : v ≤ (u:ℝ) := h.2.1
    have hvS : a (min (s:ℝ) σ) < v := by
      rcases lt_or_ge (u:ℝ) (a (min (s:ℝ) σ)) with hh | hh
      · rw [min_eq_left hh.le] at h
        linarith [h.1]
      · rw [min_eq_right hh] at h
        exact h.1
    exact ⟨⟨⟨hs0.trans_lt hvS,hvu⟩,lt_of_le_of_ne (h.2.2.trans htσ) hv⟩,hvS,h.2.2⟩
  · exact ⟨lt_of_le_of_lt (min_le_right _ _) h.2.1,h.1.1.2,h.2.2⟩

/-- Reciprocal speed density of a single elementary interval. -/
theorem ambient_clock_bracket_read {s t σ : ℝ≥0} (hst : s ≤ t)
    {a d r : ℝ → ℝ} (ha : StrictMono a) (ha0 : a 0 = 0)
    (hac : ContinuousOn a (Icc 0 (σ : ℝ)))
    (had : ∀ x ∈ Ioo 0 (σ : ℝ), HasDerivAt a (d x^2) x)
    (hdc : ContinuousOn d (Icc 0 (σ : ℝ)))
    (hd : ∀ x ∈ Icc 0 (σ : ℝ), 0 < d x)
    (hinv : Function.LeftInverse r a) (hr : Function.RightInverse r a)
    (u : ℝ≥0) (c : ℝ) :
    c * ((∫ x in (0:ℝ)..min (min (r u) (t:ℝ)) (σ:ℝ), d x) -
      ∫ x in (0:ℝ)..min (min (r u) (s:ℝ)) (σ:ℝ), d x) =
      ∫ v in Ioc 0 (u:ℝ) ∩ Iio (a σ),
        (Ioc (a (min (s:ℝ) σ)) (a (min (t:ℝ) σ))).indicator (fun v => c / d (r v)) v := by
  have hint := (hdc.intervalIntegrable_of_Icc (μ := volume) σ.coe_nonneg).const_mul c
  have h := ambient_clock_interval_read hst ha ha0 hac had hd hinv hr u (fun _ => c) hint
  simp only [intervalIntegral.integral_const_mul] at h
  rw [mul_sub]
  exact h

end IGBlueprint.Lib.N4_1
