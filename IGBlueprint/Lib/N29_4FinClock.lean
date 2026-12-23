import IGBlueprint.Lib.N29_4FinFlat

/-! # Node 29.4: the capacity clock and the integral of the Loewner field -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart
local notation "QH" => QuantumZipper.H

variable {a : HalfPath} {s t T : ℝ≥0} {M : ℝ} {v : ℂ} {W : ℝ≥0 → ℝ}

/-- A time at which the capacity is `u`. -/
def inv (a : HalfPath) (u : ℝ≥0) : ℝ≥0 := Function.invFun a.cap u

theorem cap_surj (ha : a.valid) {u : ℝ≥0} (hs : a.cap s ≤ u) (hu : u ≤ a.cap t) (hst : s ≤ t) :
    ∃ r ∈ Icc s t, a.cap r = u :=
  intermediate_value_Icc hst (cap_cont ha).continuousOn ⟨hs, hu⟩

theorem cap_inv (ha : a.valid) {u : ℝ≥0} (hu : u ≤ a.cap t) : a.cap (inv a u) = u := by
  obtain ⟨r, -, hr⟩ := cap_surj ha (s := 0) (by rw [cap_zero ha]; exact zero_le) hu zero_le
  exact Function.invFun_eq ⟨r, hr⟩

theorem hat_eq {E : Type*} {f : ℝ≥0 → E} (hfl : ∀ s t, a.cap s = a.cap t → f s = f t) (t : ℝ≥0) :
    f (inv a (a.cap t)) = f t := hfl _ _ (Function.invFun_eq ⟨t, rfl⟩)

theorem hat_cont {E : Type*} [TopologicalSpace E] {f : ℝ≥0 → E} (ha : a.valid)
    (hfl : ∀ s t, a.cap s = a.cap t → f s = f t) (hf : ContinuousOn f (Iic T)) :
    ContinuousOn (fun u : ℝ => f (inv a u.toNNReal)) (Icc 0 (a.cap T : ℝ)) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  obtain ⟨D, hD, hDe⟩ := (continuousOn_iff_isClosed.1 hf) C hC
  have hcap : Continuous fun t => (a.cap t : ℝ) := NNReal.continuous_coe.comp (cap_cont ha)
  have hcomp : IsCompact (Iic T) := by
    have : Iic T = Icc 0 T := by ext x; simp
    rw [this]; exact isCompact_Icc
  refine ⟨(fun t => (a.cap t : ℝ)) '' (D ∩ Iic T), ((hcomp.inter_left hD).image hcap).isClosed, ?_⟩
  ext u
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have hu : u.toNNReal ≤ a.cap T := Real.toNNReal_le_iff_le_coe.2 h2.2
    obtain ⟨r, hr, hru⟩ := cap_surj ha (s := 0) (by rw [cap_zero ha]; exact zero_le) hu zero_le
    have h3 : f r ∈ C := by
      rw [← hat_eq hfl r, hru]; exact h1
    have h4 : r ∈ D ∩ Iic T := by rw [← hDe]; exact ⟨h3, hr.2⟩
    exact ⟨r, h4, by simp only [hru, Real.coe_toNNReal _ h2.1]⟩
  · rintro ⟨⟨r, hr, rfl⟩, h2⟩
    refine ⟨?_, h2⟩
    have h3 : r ∈ f ⁻¹' C ∩ Iic T := by rw [hDe]; exact hr
    show f (inv a (a.cap r : ℝ).toNNReal) ∈ C
    rw [Real.toNNReal_coe, hat_eq hfl]; exact h3.1

theorem Kf_flat (ha : a.valid) (h : a.cap s = a.cap t) : Kf a s = Kf a t :=
  N29_3.fillH_eq_of_kappa_eq ha.1 ha.2.1
    (fun t hK => N29_3.two_mul_eq_hcap ha.1 ((n29_3 a ha).1 t) hK) h

theorem Gf_flat (ha : a.valid) (z : ℂ) (s t : ℝ≥0) (h : a.cap s = a.cap t) : Gf a s z = Gf a t z := by
  unfold Gf; rw [Kf_flat ha h]

theorem Kf_zero (ha : a.valid) : Kf a 0 = ∅ := N29_3.fillH_zero ha.2.1

theorem Gf_zero (ha : a.valid) {z : ℂ} (hz : 0 < z.im) : Gf a 0 z = z := by
  have h1 := mapOut ha 0
  rw [Kf_zero ha] at h1
  exact IsMapOut.eqOn isHPHull_empty h1 isMapOut_empty_id (show z ∈ QH \ ∅ from ⟨hz, id⟩)

/-- The Loewner field at a high point, in the capacity clock. -/
def Bh (a : HalfPath) (W : ℝ≥0 → ℝ) (v : ℂ) (u : ℝ) : ℂ :=
  2 / (Gf a (inv a u.toNNReal) v - W (inv a u.toNNReal))

/-- Its integral up to time `t`. -/
def Ih (a : HalfPath) (W : ℝ≥0 → ℝ) (v : ℂ) (t : ℝ≥0) : ℂ := ∫ u in (0 : ℝ)..(a.cap t), Bh a W v u

theorem Ih_zero (ha : a.valid) : Ih a W v 0 = 0 := by unfold Ih; rw [cap_zero ha]; simp

section
variable (ha : a.valid) (hW : Continuous W) (hWf : ∀ s t, a.cap s = a.cap t → W s = W t)
  (hM0 : 1 ≤ M) (hM : ∀ s ≤ T, ‖a.η s‖ ≤ M)

include ha hWf in
theorem Bh_cap (t : ℝ≥0) : Bh a W v (a.cap t) = 2 / (Gf a t v - W t) := by
  unfold Bh
  rw [Real.toNNReal_coe, hat_eq (f := fun s => Gf a s v) (fun s t h => Gf_flat ha v s t h) t,
    hat_eq hWf t]

include ha hM0 hM in
theorem den_low (hv : 50 * M ≤ v.im) (ht : t ≤ T) (x : ℝ) : 49 ≤ ‖Gf a t v - x‖ := by
  have h1 := im_far' ha hM0 (fun s hs => hM s (hs.trans ht)) le_rfl hv
  have h2 := im_le_norm_sub (y := Gf a t v) x
  linarith

include ha hW hWf hM0 hM in
theorem Bh_cont (hv : 50 * M ≤ v.im) : ContinuousOn (Bh a W v) (Icc 0 (a.cap T : ℝ)) := by
  have h1 : ContinuousOn (fun s => 2 / (Gf a s v - W s)) (Iic T) := by
    refine continuousOn_const.div ((Gf_cont ha hM0 hM hv).sub
      (Complex.continuous_ofReal.comp hW).continuousOn) fun s hs h => ?_
    have := den_low ha hM0 hM hv hs (W s)
    rw [h, norm_zero] at this; linarith
  exact hat_cont ha (f := fun s => 2 / (Gf a s v - W s))
    (fun s t h => by simp only [Gf_flat ha v s t h, hWf s t h]) h1

include ha in
theorem uIcc_sub (hst : s ≤ t) (ht : t ≤ T) :
    uIcc (a.cap s : ℝ) (a.cap t) ⊆ Icc 0 (a.cap T : ℝ) := by
  have h1 : (a.cap s : ℝ) ≤ a.cap t := by exact_mod_cast cap_mono ha hst
  have h2 : (a.cap t : ℝ) ≤ a.cap T := by exact_mod_cast cap_mono ha ht
  rw [uIcc_of_le h1]
  exact Icc_subset_Icc (NNReal.coe_nonneg _) h2

include ha hW hWf hM0 hM in
theorem Bh_int (hv : 50 * M ≤ v.im) (hst : s ≤ t) (ht : t ≤ T) :
    IntervalIntegrable (Bh a W v) volume (a.cap s) (a.cap t) :=
  ((Bh_cont ha hW hWf hM0 hM hv).mono (uIcc_sub ha hst ht)).intervalIntegrable

include ha hW hWf hM0 hM in
theorem Ih_sub (hv : 50 * M ≤ v.im) (hst : s ≤ t) (ht : t ≤ T) :
    Ih a W v t - Ih a W v s = ∫ u in (a.cap s : ℝ)..(a.cap t), Bh a W v u := by
  have h0 : ((a.cap 0 : ℝ≥0) : ℝ) = 0 := by rw [cap_zero ha]; rfl
  unfold Ih
  rw [intervalIntegral.integral_interval_sub_left]
  · rw [← h0]; exact Bh_int ha hW hWf hM0 hM hv zero_le ht
  · rw [← h0]; exact Bh_int ha hW hWf hM0 hM hv zero_le (hst.trans ht)

include ha hW hWf hM0 hM in
theorem Ih_norm (hv : 50 * M ≤ v.im) (hst : s ≤ t) (ht : t ≤ T) :
    ‖Ih a W v t - Ih a W v s‖ ≤ (a.cap t : ℝ) - a.cap s := by
  have h1 : (a.cap s : ℝ) ≤ a.cap t := by exact_mod_cast cap_mono ha hst
  rw [Ih_sub ha hW hWf hM0 hM hv hst ht]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (a.cap s : ℝ)) (b := a.cap t)
    (f := Bh a W v) (C := 1) fun u hu => by
      rw [uIoc_of_le h1] at hu
      have hu0 : 0 ≤ u := (NNReal.coe_nonneg _).trans hu.1.le
      obtain ⟨r, hr, hru⟩ := cap_surj ha (u := u.toNNReal) (s := s) (t := t)
        (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]; exact hu.1.le)
        (Real.toNNReal_le_iff_le_coe.2 hu.2) hst
      have h3 : u = a.cap r := by rw [hru, Real.coe_toNNReal _ hu0]
      rw [h3, Bh_cap ha hWf, norm_div, Complex.norm_ofNat]
      have := den_low ha hM0 hM hv (hr.2.trans ht) (W r)
      rw [div_le_one (by linarith)]; linarith
  rw [one_mul, abs_of_nonneg (sub_nonneg.2 h1)] at h2
  exact h2

include ha hW hWf hM0 hM in
/-- Mean value property of the imaginary part. -/
theorem Ih_mvt (hv : 50 * M ≤ v.im) (hst : s ≤ t) (ht : t ≤ T) :
    ∃ r ∈ Icc s t, (Ih a W v t).im - (Ih a W v s).im =
      (2 / (Gf a r v - W r)).im * ((a.cap t : ℝ) - a.cap s) := by
  have h1 : (a.cap s : ℝ) ≤ a.cap t := by exact_mod_cast cap_mono ha hst
  rcases h1.eq_or_lt with h | h
  · refine ⟨s, left_mem_Icc.2 hst, ?_⟩
    have h2 : Ih a W v t = Ih a W v s := by unfold Ih; rw [h]
    rw [h2, h]; ring
  have hc := (Bh_cont ha hW hWf hM0 hM hv).mono (uIcc_sub ha hst ht)
  obtain ⟨u, hu, he⟩ := exists_eq_interval_average h.ne (Complex.continuous_im.comp_continuousOn hc)
  rw [uIoo_of_le h.le] at hu
  have hu0 : 0 ≤ u := (NNReal.coe_nonneg _).trans hu.1.le
  obtain ⟨r, hr, hru⟩ := cap_surj ha (u := u.toNNReal) (s := s) (t := t)
    (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]; exact hu.1.le)
    (Real.toNNReal_le_iff_le_coe.2 hu.2.le) hst
  have h3 : u = a.cap r := by rw [hru, Real.coe_toNNReal _ hu0]
  refine ⟨r, hr, ?_⟩
  rw [interval_average_eq_div, h3, Function.comp_apply, Bh_cap ha hWf] at he
  rw [he, div_mul_cancel₀ _ (sub_pos.2 h).ne', ← Complex.sub_im, Ih_sub ha hW hWf hM0 hM hv hst ht]
  exact (Complex.imCLM.intervalIntegral_comp_comm (Bh_int ha hW hWf hM0 hM hv hst ht)).symm

end

end IGBlueprint.Lib.N29_4Fin
