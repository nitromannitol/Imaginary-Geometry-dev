import MoT.S12E1C

/-!
# 12-E1, part D: the change of time between two arcs of the same total length
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace MoT.S12E1

variable {K K' : Measure Sph} {C C' : Curve}

/-- The time on the second arc at the same length. -/
def shift (K K' : Measure Sph) (C C' : Curve) (t : ℝ) : ℝ := Function.invFunOn (len K' C') (Icc 0 1) (len K C t)

variable (h : Arc K C)

include h in
theorem time_ae : ∀ᵐ u ∂timeMeas K C, u ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_iff, show {u | u ∉ Ioo (0 : ℝ) 1} = (Ioo 0 1)ᶜ from rfl, timeMeas_apply h.simple measurableSet_Ioo.compl,
    compl_inter_self, image_empty, measure_empty]

include h in
/-- The time measure on the curve is the measure on the open arc. -/
theorem time_run : (timeMeas K C).map C.run = K.restrict (C.run '' Ioo 0 1) := by
  ext B hB
  rw [Measure.map_apply (cont_run C).measurable hB, timeMeas_apply h.simple ((cont_run C).measurable hB),
    Measure.restrict_apply hB, image_preimage_inter]

variable (h' : Arc K' C') (hT : len K C 1 = len K' C' 1)

include h h' hT

theorem shift_spec {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shift K K' C C' t ∈ Icc (0 : ℝ) 1 ∧ len K' C' (shift K K' C C' t) = len K C t :=
  have h1 := len_surj h' (hT ▸ (len_mono h).monotoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2)
  ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩

/-- The change of time is determined by the lengths. -/
theorem shift_eq {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (e : len K C t = len K' C' t') :
    shift K K' C C' t = t' :=
  have h1 := shift_spec h h' hT ht
  (len_mono h').injOn h1.1 ht' (h1.2.trans e)

theorem shift_zero : shift K K' C C' 0 = 0 :=
  shift_eq h h' hT ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ (by rw [len_zero, len_zero])

theorem shift_one : shift K K' C C' 1 = 1 :=
  shift_eq h h' hT ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ hT

theorem shift_mono : StrictMonoOn (shift K K' C C') (Icc 0 1) := fun a ha b hb hab => by
  rw [← (len_mono h').lt_iff_lt (shift_spec h h' hT ha).1 (shift_spec h h' hT hb).1,
    (shift_spec h h' hT ha).2, (shift_spec h h' hT hb).2]
  exact len_mono h ha hb hab

theorem shift_shift {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : shift K K' C C' (shift K' K C' C t) = t :=
  have h1 := shift_spec h' h hT.symm ht
  shift_eq h h' hT h1.1 ht h1.2

theorem shift_onto : shift K K' C C' '' Icc 0 1 = Icc 0 1 := by
  refine Subset.antisymm (image_subset_iff.2 fun t ht => (shift_spec h h' hT ht).1) fun t ht => ?_
  exact ⟨_, (shift_spec h' h hT.symm ht).1, shift_shift h h' hT ht⟩

theorem shift_cont : ContinuousOn (shift K K' C C') (Icc 0 1) := by
  have hm := shift_mono h h' hT
  let e := hm.orderIso _ _
  have h1 : Continuous fun t : Icc (0 : ℝ) 1 => ((e t : shift K K' C C' '' Icc 0 1) : ℝ) := by
    have : OrdConnected (shift K K' C C' '' Icc 0 1) := by
      rw [shift_onto h h' hT]; exact ordConnected_Icc
    exact continuous_subtype_val.comp e.continuous
  exact continuousOn_iff_continuous_domRestrict.2 h1

theorem shift_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : shift K K' C C' t ∈ Ioo (0 : ℝ) 1 := by
  have hm := shift_mono h h' hT
  have ht' := Ioo_subset_Icc_self ht
  constructor
  · rw [← shift_zero h h' hT]; exact hm ⟨le_rfl, zero_le_one⟩ ht' ht.1
  · rw [← shift_one h h' hT]; exact hm ht' ⟨zero_le_one, le_rfl⟩ ht.2

theorem shift_aem : AEMeasurable (shift K K' C C') (timeMeas K C) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (s := Icc (0 : ℝ) 1) (μ := timeMeas K C)
    ((time_ae h).mono fun _ hu => Ioo_subset_Icc_self hu)]
  exact (shift_cont h h' hT).aemeasurable measurableSet_Icc

/-- The measures on the times correspond. -/
theorem time_map : (timeMeas K C).map (shift K K' C C') = timeMeas K' C' := by
  have hm := shift_mono h h' hT
  have hM := shift_aem h h' hT
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, (timeMeas K C).map (shift K K' C C') (Iic (shift K K' C C' t)) =
      timeMeas K' C' (Iic (shift K K' C C' t)) := fun t ht => by
    have hs := shift_spec h h' hT ht
    rw [← len_eq h' hs.1.2, hs.2, len_eq h ht.2, Measure.map_apply_of_aemeasurable hM measurableSet_Iic]
    refine measure_congr ?_
    have h1 := time_ae h
    filter_upwards [h1] with u hu
    exact propext (hm.le_iff_le (Ioo_subset_Icc_self hu) ht)
  have hall : ∀ v : ℝ, v < 1 → (timeMeas K C).map (shift K K' C C') (Iic v) = timeMeas K' C' (Iic v) := by
    intro v hv
    rcases le_or_gt 0 v with h0 | h0
    · obtain ⟨t, ht, rfl⟩ : v ∈ shift K K' C C' '' Icc 0 1 := by rw [shift_onto h h' hT]; exact ⟨h0, hv.le⟩
      exact hI t ht
    · have hz : timeMeas K' C' (Iic 0) = 0 := by rw [← len_eq h' zero_le_one, len_zero]
      have h2 := hI 0 ⟨le_rfl, zero_le_one⟩
      rw [shift_zero h h' hT, hz] at h2
      rw [measure_mono_null (Iic_subset_Iic.2 h0.le) h2, measure_mono_null (Iic_subset_Iic.2 h0.le) hz]
  have hfin : ∀ v : ℝ, v < 1 → timeMeas K' C' (Iic v) < ⊤ := fun v hv => by
    rw [← len_eq h' hv.le]
    rcases le_or_gt 0 v with h0 | h0
    · exact len_fin h' hv
    · simp [len, Ioo_eq_empty (not_lt.2 h0.le)]
  -- the two measures agree below 1, and have no mass from 1 on
  let U : ℕ → Set ℝ := fun n => Iic (1 - 1 / ((n : ℝ) + 1))
  have hU1 : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) < 1 := fun n => sub_lt_self _ (by positivity)
  have hU : ⋃ n, U n = Iio 1 := by
    ext u; simp only [mem_iUnion, U, mem_Iic, mem_Iio]
    constructor
    · rintro ⟨n, hn⟩; exact hn.trans_lt (hU1 n)
    · intro hu
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hu)
      exact ⟨n, by linarith⟩
  have hr : ((timeMeas K C).map (shift K K' C C')).restrict (Iio 1) = (timeMeas K' C').restrict (Iio 1) := by
    rw [← hU, Measure.restrict_iUnion_congr]
    intro n
    have : IsFiniteMeasure (((timeMeas K C).map (shift K K' C C')).restrict (U n)) :=
      ⟨by rw [Measure.restrict_apply_univ, hall _ (hU1 n)]; exact hfin _ (hU1 n)⟩
    refine Measure.ext_of_Iic _ _ fun v => ?_
    rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic]
    exact hall _ (inf_le_right.trans_lt (hU1 n))
  have hs : ∀ (L : Measure ℝ), L (Iio 1)ᶜ = 0 → L = L.restrict (Iio 1) := fun L hL =>
    (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hL)).symm
  have e1 : timeMeas K' C' (Iio 1)ᶜ = 0 := by
    rw [timeMeas_apply h'.simple measurableSet_Iio.compl]
    have : (Iio (1 : ℝ))ᶜ ∩ Ioo 0 1 = ∅ := by
      ext u; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun hn hu => hn hu.2
    rw [this, image_empty, measure_empty]
  have e2 : (timeMeas K C).map (shift K K' C C') (Iio 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hM measurableSet_Iio.compl]
    have h1 := time_ae h
    exact measure_mono_null (fun u hu hu' => hu (shift_Ioo h h' hT hu').2) h1
  rw [hs _ e2, hr, ← hs _ e1]

end MoT.S12E1
