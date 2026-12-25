import MoT.S13VC
import MoT.S12E1C

/-!
# 13.V, part D: every chord carries a diffuse measure with full support; different beads have different labels

`lenOf`: the measure on the chord of the bead `i`, on the sphere. `arc`: it is an `S12E1.Arc`, so the length function is a homeomorphism
(`len_mono`, `len_surj`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0 MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal Classical

namespace MoT.S13V

variable {γ : ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData} {s : Side} {i : ℕ}

/-- The length on the chord of the bead `i`, as a measure on the sphere. -/
def lenOf (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) (i : ℕ) : Measure Sph :=
  (beadTime γ (d .left) .left i).map (crv r i).run

set_option linter.unusedSectionVars false

variable (hS : Seamed γ r d) (hi : (r i).isSome)
include hS hi

theorem time_side (s : Side) : beadTime γ (d .left) .left i = beadTime γ (d s) s i := by
  cases s
  exacts [rfl, time_eq hS hi]

omit hS hi in
theorem meas_run {c : Curve} (hc : c.Simple) {A : Set ℝ} (hA : MeasurableSet A) (hsub : A ⊆ Ioo 0 1) : MeasurableSet (c.run '' A) := by
  have h1 := (embed hc).measurableSet_image.2 (measurable_subtype_coe (p := (· ∈ Ioo (0 : ℝ) 1)) hA)
  convert h1 using 1
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, hsub ht⟩, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t.1, ht, rfl⟩

/-- Mass of an arc. -/
theorem lenOf_image {A : Set ℝ} (hA : MeasurableSet A) (hsub : A ⊆ Ioo 0 1) (s : Side) :
    lenOf γ r d i ((crv r i).run '' A) = beadTime γ (d s) s i A := by
  have hc := (hS.list .left).good i hi
  have hm := meas_run hc.1.1 hA hsub
  rw [lenOf, Measure.map_apply (cont_run _).measurable hm, time_side hS hi s]
  refine measure_congr ?_
  have h2 : ∀ᵐ t ∂beadTime γ (d s) s i, t ∈ Ioo (0 : ℝ) 1 := beadTime_out (hS.list s) i
  filter_upwards [h2] with t ht
  refine propext ⟨?_, fun h => ⟨t, h, rfl⟩⟩
  rintro ⟨u, hu, e⟩
  exact hc.1.1 (Ioo_subset_Icc_self (hsub hu)) (Ioo_subset_Icc_self ht) e ▸ hu

theorem atom (s : Side) (t : ℝ) : beadTime γ (d s) s i {t} = 0 := by
  rw [beadTime_apply (hS.list s) (measurableSet_singleton t)]
  refine ENNReal.tsum_eq_zero.2 fun m => ?_
  split_ifs with hm
  swap; · rfl
  have hp := ((hS.list s).piece m hm.1).2
  rw [bankTime_apply hp (measurableSet_singleton t)]
  by_cases h : ∃ x, 0 < x ∧ ((d s).piece m).u s.opp x = t
  · obtain ⟨x, hx, e⟩ := h
    refine measure_mono_null ?_ ((hS.diff s m hm.1).1 x)
    rintro y ⟨hy, hy'⟩
    exact (runs_in hp).2.2.2.2.1.injOn hy hx ((show _ = t from hy').trans e.symm)
  · refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro y ⟨hy, hy'⟩; exact h ⟨y, hy, hy'⟩

theorem mass_pos {t u : ℝ} (h0 : 0 ≤ t) (htu : t < u) (hu : u ≤ 1) : 0 < beadTime γ (d .left) .left i (Ioo t u) := by
  obtain ⟨hc, hz⟩ := (hS.list .left).good i hi
  obtain ⟨v, hv, hv'⟩ := off_dense hc hz .left h0 htu hu
  obtain ⟨m, x, hm, rfl, hx, rfl⟩ := (hS.list .left).at hi hv'
  have hp := ((hS.list .left).piece m hm).2
  have h1 : bankTime γ (d .left) .left m (Ioo t u) ≤ beadTime γ (d .left) .left ((d .left).idx m) (Ioo t u) := by
    rw [beadTime_apply (hS.list _) measurableSet_Ioo]
    refine le_of_eq_of_le ?_ (ENNReal.le_tsum m)
    rw [ite_eq_left ⟨hm, rfl⟩]
  refine lt_of_lt_of_le ?_ h1
  rw [bankTime_apply hp measurableSet_Ioo]
  exact (hS.diff .left m hm).2 _ (fun y hy => hy.1) ((runs_in hp).2.2.2.1.isOpen_inter_preimage isOpen_Ioi isOpen_Ioo) ⟨x, hx, hv⟩

theorem arc : Arc (lenOf γ r d i) (crv r i) where
  simple := ((hS.list .left).good i hi).1.1
  atom z := by
    rw [lenOf, Measure.map_apply (cont_run _).measurable (measurableSet_singleton z)]
    have h2 : ∀ᵐ t ∂beadTime γ (d .left) .left i, t ∈ Ioo (0 : ℝ) 1 := beadTime_out (hS.list _) i
    by_cases h : ∃ t ∈ Ioo (0 : ℝ) 1, (crv r i).run t = z
    · obtain ⟨t, ht, e⟩ := h
      refine measure_mono_null (t := {t} ∪ (Ioo 0 1)ᶜ) (fun u hu => ?_) (measure_union_null (atom hS hi .left t) h2)
      by_cases h' : u ∈ Ioo (0 : ℝ) 1
      · exact Or.inl (((hS.list .left).good i hi).1.1 (Ioo_subset_Icc_self h') (Ioo_subset_Icc_self ht) ((show _ = z from hu).trans e.symm))
      · exact Or.inr h'
    · exact measure_mono_null (fun u hu h' => h ⟨u, h', hu⟩) h2
  pos t u h0 h1 h2 := by
    rw [lenOf_image hS hi measurableSet_Ioo (Ioo_subset_Ioo h0 h2) .left]; exact mass_pos hS hi h0 h1 h2
  fin u hu := by
    rcases le_or_gt u 0 with h | h
    · simp [Ioo_eq_empty (not_lt.2 h)]
    rw [lenOf_image hS hi measurableSet_Ioo (Ioo_subset_Ioo le_rfl hu.le) .left]
    exact (measure_mono fun t ht => ht.2.le).trans_lt (time_fin hS hi .left hu)

theorem len_time (s : Side) {t : ℝ} (ht : t ≤ 1) : len (lenOf γ r d i) (crv r i) t = beadTime γ (d s) s i (Iic t) := by
  rw [len, lenOf_image hS hi measurableSet_Ioo (Ioo_subset_Ioo le_rfl ht) s]
  refine le_antisymm (measure_mono fun u hu => hu.2.le) ?_
  refine (measure_mono (t := Ioo 0 t ∪ ({t} ∪ (Ioo 0 1)ᶜ)) fun u hu => ?_).trans
    ((measure_union_le _ _).trans (by rw [measure_union_null (atom hS hi s t) (beadTime_out (hS.list s) i), add_zero]))
  rcases (show u ≤ t from hu).eq_or_lt with rfl | h
  · exact Or.inr (Or.inl rfl)
  · by_cases h' : u ∈ Ioo (0 : ℝ) 1
    exacts [Or.inl ⟨h'.1, h⟩, Or.inr (Or.inr h')]

theorem len_one (s : Side) : len (lenOf γ r d i) (crv r i) 1 = beadTime γ (d s) s i univ := by
  rw [len_time hS hi s le_rfl]
  refine le_antisymm (measure_mono (subset_univ _)) ?_
  have h0 : beadTime γ (d s) s i (Iic (1 : ℝ))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 fun t (ht : t ∈ Ioo (0 : ℝ) 1) => ht.2.le) (beadTime_out (hS.list s) i)
  rw [← measure_add_measure_compl (measurableSet_Iic (a := (1 : ℝ))) (μ := beadTime γ (d s) s i), h0, add_zero]

theorem pos_len (s : Side) {t : ℝ} (ht : t ≤ 1) : pos γ r d s i t = start γ r (d .left) .left i + len (lenOf γ r d i) (crv r i) t := by
  rw [pos, len_time hS hi s ht]
  cases s
  exacts [rfl, by rw [start_side hS hi]]

theorem total_pos : 0 < beadTime γ (d .left) .left i univ :=
  (mass_pos hS hi le_rfl one_pos le_rfl).trans_le (measure_mono (subset_univ _))

/-- Every value strictly inside the interval of the bead is the position of one time in `(0, 1)`. -/
theorem exists_time {y : ℝ≥0∞} (h1 : start γ r (d .left) .left i < y) (h2 : y < start γ r (d .left) .left i + beadTime γ (d .left) .left i univ) :
    ∃ t ∈ Ioo (0 : ℝ) 1, start γ r (d .left) .left i + len (lenOf γ r d i) (crv r i) t = y := by
  have hA := arc hS hi
  have hf := start_fin hS hi .left
  have h3 : y - start γ r (d .left) .left i ≤ len (lenOf γ r d i) (crv r i) 1 := by
    rw [len_one hS hi .left]; exact tsub_le_iff_left.2 h2.le
  obtain ⟨t, ht, e⟩ := len_surj hA h3
  have e' : start γ r (d .left) .left i + len (lenOf γ r d i) (crv r i) t = y := by rw [e, add_tsub_cancel_of_le h1.le]
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, e'⟩
  · rintro rfl; rw [len_zero, add_zero] at e'; exact h1.ne e'
  · rintro rfl; rw [len_one hS hi .left] at e'; exact h2.ne e'.symm

omit hi in
/-- **Different beads have different labels**, because one length is at one point only. -/
theorem labelled : Labelled r := by
  intro i j hi hj hij
  by_contra hne
  have hA := arc hS hi
  have hB := arc hS hj
  have hst : start γ r (d .left) .left i = start γ r (d .left) .left j := by unfold start; rw [hij]
  set a := start γ r (d .left) .left i with ha
  have haf : a < ⊤ := start_fin hS hi .left
  -- a small interval of lengths, attained in both beads
  obtain ⟨y, h1, h2⟩ := exists_between (ENNReal.lt_add_right haf.ne (lt_min (total_pos hS hi) (total_pos hS hj)).ne')
  obtain ⟨t, ht, et⟩ := exists_time hS hi h1 (h2.trans_le (add_le_add_right (min_le_left _ _) _))
  obtain ⟨hc, hz⟩ := (hS.list .left).good i hi
  obtain ⟨hc', hz'⟩ := (hS.list .left).good j hj
  obtain ⟨v, hv, hv'⟩ := off_dense hc hz .left le_rfl ht.1 ht.2.le
  obtain ⟨p, q, hpq, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (((isOpen_off .left (crv r i)).inter isOpen_Ioo).mem_nhds ⟨hv', hv⟩)
  obtain ⟨p', hp'⟩ := nonempty_Ioo.2 hpq.1
  have hI : Icc p' v ⊆ Off .left (crv r i) ∩ Ioo 0 t := fun u hu => hsub ⟨hp'.1.trans_le hu.1, hu.2.trans_lt hpq.2⟩
  have hu1 : ∀ u ∈ Icc p' v, u ∈ Icc (0 : ℝ) 1 := fun u hu => Ioo_subset_Icc_self (hI hu).1.1
  have L := len_mono hA
  have lt1 := L (hu1 p' ⟨le_rfl, hp'.2.le⟩) (hu1 v ⟨hp'.2.le, le_rfl⟩) hp'.2
  have lt0 : 0 < len (lenOf γ r d i) (crv r i) p' := by
    have := L ⟨le_rfl, zero_le_one⟩ (hu1 p' ⟨le_rfl, hp'.2.le⟩) (hI ⟨le_rfl, hp'.2.le⟩).2.1
    rwa [len_zero] at this
  have ltt : len (lenOf γ r d i) (crv r i) v < len (lenOf γ r d i) (crv r i) t := L (hu1 v ⟨hp'.2.le, le_rfl⟩) (Ioo_subset_Icc_self ht) hv.2
  have hbound : ∀ l : ℝ≥0∞, 0 < l → l ≤ len (lenOf γ r d i) (crv r i) v →
      ∃ w ∈ Ioo (0 : ℝ) 1, start γ r (d .left) .left j + len (lenOf γ r d j) (crv r j) w = a + l := fun l h0 h3 => by
    refine exists_time hS hj (hst ▸ ENNReal.lt_add_right haf.ne h0.ne') ?_
    rw [← hst]
    refine lt_of_le_of_lt (add_le_add_right (h3.trans ltt.le) a) (lt_of_eq_of_lt et (h2.trans_le (add_le_add_right (min_le_right _ _) _)))
  obtain ⟨w1, hw1, e1⟩ := hbound _ lt0 lt1.le
  obtain ⟨w2, hw2, e2⟩ := hbound _ (lt0.trans lt1) le_rfl
  rw [← hst] at e1 e2
  have e1' := (ENNReal.add_right_inj haf.ne).1 e1
  have e2' := (ENNReal.add_right_inj haf.ne).1 e2
  have M := len_mono hB
  have hw : w1 < w2 := (M.lt_iff_lt (Ioo_subset_Icc_self hw1) (Ioo_subset_Icc_self hw2)).1 (by rw [e1', e2']; exact lt1)
  obtain ⟨w, hw3, hw4⟩ := off_dense hc' hz' .right hw1.1.le hw hw2.2.le
  have g1 := M (Ioo_subset_Icc_self hw1) (Ioo_subset_Icc_self hw4.1) hw3.1
  have g2 := M (Ioo_subset_Icc_self hw4.1) (Ioo_subset_Icc_self hw2) hw3.2
  rw [e1'] at g1; rw [e2'] at g2
  -- the same length in the bead `i`
  obtain ⟨u, hu, eu⟩ := len_surj hA (g2.le.trans (L.monotoneOn (hu1 v ⟨hp'.2.le, le_rfl⟩) ⟨zero_le_one, le_rfl⟩ (hu1 v ⟨hp'.2.le, le_rfl⟩).2))
  have hu' : u ∈ Icc p' v := ⟨((L.lt_iff_lt (hu1 p' ⟨le_rfl, hp'.2.le⟩) hu).1 (by rw [eu]; exact g1)).le,
    ((L.lt_iff_lt hu (hu1 v ⟨hp'.2.le, le_rfl⟩)).1 (by rw [eu]; exact g2)).le⟩
  obtain ⟨m, x, hm, hmi, hx, ex⟩ := (hS.list .left).at hi (hI hu').1
  obtain ⟨m', y', hm', hmj, hy, ey⟩ := (hS.list .right).at hj hw4
  have b1 := bankPos_eq (γ := γ) (hS.list .left) hm hx
  have b2 := bankPos_eq (γ := γ) (hS.list .right) hm' hy
  rw [hmi, ex] at b1; rw [hmj, ey] at b2
  have c1 := pos_len hS hi .left hu.2
  have c2 := pos_len hS hj .right hw4.1.2.le
  rw [← ha, eu] at c1; rw [← hst] at c2
  have := (hS.seam.2.2 m m' x y' hm hm' hx hy).2 (b1.trans ((c1.trans c2.symm).trans b2.symm))
  exact hne (hmi.symm.trans (this.1.trans hmj))

end MoT.S13V
