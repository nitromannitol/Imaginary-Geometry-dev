import Mathlib

/-!
# 11.Y, part B: the length of `[-1,0]` as a function of the size of the bump

`ℓ(s) = ∫_{[-1,0]} e^{b s e} dν` grows at least linearly on bounded intervals, so the preimage of a Lebesgue null set is null.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S11M2

/-- The preimage of a null set under a function which grows at least with speed `c` on `S`. -/
theorem null_pre {ℓ : ℝ → ℝ} {S Z : Set ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ s ∈ S, ∀ s' ∈ S, s ≤ s' → c * (s' - s) ≤ ℓ s' - ℓ s) (hZ : volume Z = 0) : volume (S ∩ ℓ ⁻¹' Z) = 0 := by
  have h1 : ∀ s ∈ S, ∀ s' ∈ S, c * |s - s'| ≤ |ℓ s - ℓ s'| := fun s hs s' hs' => by
    rcases le_total s s' with hle | hle
    · rw [abs_sub_comm s, abs_sub_comm (ℓ s), abs_of_nonneg (sub_nonneg.2 hle)]
      exact (h s hs s' hs' hle).trans (le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.2 hle)]
      exact (h s' hs' s hs hle).trans (le_abs_self _)
  have hi : InjOn ℓ S := fun s hs s' hs' he => by
    have := h1 s hs s' hs'
    rw [he, sub_self, abs_zero] at this
    have h2 : |s - s'| ≤ 0 := nonpos_of_mul_nonpos_right this hc
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)
  set T := S ∩ ℓ ⁻¹' Z with hT
  have hTS : T ⊆ S := inter_subset_left
  let f := Function.invFunOn ℓ S
  have hf : ∀ s ∈ S, f (ℓ s) = s := fun s hs => hi.leftInvOn_invFunOn hs
  have hL : LipschitzOnWith (Real.toNNReal c⁻¹) f (ℓ '' T) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    rw [hf s (hTS hs), hf s' (hTS hs'), Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.2 hc.le), ← div_eq_inv_mul,
      le_div_iff₀ hc, mul_comm]
    exact h1 s (hTS hs) s' (hTS hs')
  have h2 := hL.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real] at h2
  have h3 : f '' (ℓ '' T) = T := by
    rw [image_image]
    exact (image_congr fun s hs => hf s (hTS hs)).trans (image_id _)
  have h4 : volume (ℓ '' T) = 0 := measure_mono_null (by rintro _ ⟨s, hs, rfl⟩; exact hs.2) hZ
  rw [h3, h4, mul_zero] at h2
  exact le_antisymm h2 zero_le

/-- The weighted length. -/
def wl (ν : Measure ℝ) (b : ℝ) (e : ℝ → ℝ) (s : ℝ) : ℝ≥0∞ := ∫⁻ x in Icc (-1) 0, ENNReal.ofReal (Real.exp (b * (s * e x))) ∂ν

variable {ν : Measure ℝ} {b : ℝ} {e : ℝ → ℝ}

theorem wl_fin (hf : ν (Icc (-1) 0) < ⊤) (hb : 0 < b) (h0 : ∀ x, 0 ≤ e x) (h1 : ∀ x, e x ≤ 1) (s : ℝ) : wl ν b e s < ⊤ := by
  refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (Real.exp (b * |s|))) measurableSet_Icc fun x _ => ?_).trans_lt ?_
  · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hb.le))
    calc s * e x ≤ |s| * e x := mul_le_mul_of_nonneg_right (le_abs_self s) (h0 x)
      _ ≤ |s| := mul_le_of_le_one_right (abs_nonneg s) (h1 x)
  · rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

/-- Linear growth: `J` is a set of positive length on which the bump is one. -/
theorem wl_grow (hb : 0 < b) (h0 : ∀ x, 0 ≤ e x) (hm : Measurable e) {J : Set ℝ} (hJ : MeasurableSet J)
    (hJ1 : ∀ x ∈ J, e x = 1) (hJs : J ⊆ Icc (-1) 0) {M s s' : ℝ} (hs : -M ≤ s) (hss : s ≤ s') :
    wl ν b e s + ENNReal.ofReal (b * Real.exp (-(b * M)) * (s' - s)) * ν J ≤ wl ν b e s' := by
  have hms : Measurable fun x => ENNReal.ofReal (Real.exp (b * (s * e x))) := by fun_prop
  have e1 : ENNReal.ofReal (b * Real.exp (-(b * M)) * (s' - s)) * ν J =
      ∫⁻ x in Icc (-1) 0, J.indicator (fun _ => ENNReal.ofReal (b * Real.exp (-(b * M)) * (s' - s))) x ∂ν := by
    rw [lintegral_indicator_const hJ, Measure.restrict_apply hJ, inter_eq_left.2 hJs]
  rw [e1, wl, wl, ← lintegral_add_left hms]
  refine lintegral_mono fun x => ?_
  have hle : b * (s * e x) ≤ b * (s' * e x) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hss (h0 x)) hb.le
  by_cases hx : x ∈ J
  · rw [indicator_of_mem hx, ← ENNReal.ofReal_add (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg hb.le (Real.exp_pos _).le) (sub_nonneg.2 hss))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hJ1 x hx, mul_one, mul_one]
    have h2 : Real.exp (b * s') = Real.exp (b * s) * Real.exp (b * (s' - s)) := by rw [← Real.exp_add]; ring_nf
    have h3 := Real.add_one_le_exp (b * (s' - s))
    have h4 : Real.exp (-(b * M)) ≤ Real.exp (b * s) := Real.exp_le_exp.2 (by nlinarith)
    have h5 : 0 ≤ b * (s' - s) := mul_nonneg hb.le (sub_nonneg.2 hss)
    calc Real.exp (b * s) + b * Real.exp (-(b * M)) * (s' - s) = Real.exp (b * s) + Real.exp (-(b * M)) * (b * (s' - s)) := by ring
      _ ≤ Real.exp (b * s) + Real.exp (b * s) * (b * (s' - s)) := by gcongr
      _ = Real.exp (b * s) * (b * (s' - s) + 1) := by ring
      _ ≤ _ := by rw [h2]; exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  · rw [indicator_of_notMem hx, add_zero]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hle)

/-- **The parameters `s` with a length in a null set form a null set.** -/
theorem wl_null (hf : ν (Icc (-1) 0) < ⊤) (hb : 0 < b) (h0 : ∀ x, 0 ≤ e x) (h1 : ∀ x, e x ≤ 1) (hm : Measurable e) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJ1 : ∀ x ∈ J, e x = 1) (hJs : J ⊆ Icc (-1) 0) (hJp : 0 < ν J) {Z : Set ℝ} (hZ : volume Z = 0) :
    ∀ᵐ s : ℝ, (wl ν b e s).toReal ∉ Z := by
  have hJf : ν J < ⊤ := (measure_mono hJs).trans_lt hf
  have key : ∀ M : ℕ, volume (Icc (-(M : ℝ)) M ∩ (fun s => (wl ν b e s).toReal) ⁻¹' Z) = 0 := fun M => by
    have hc : 0 < b * Real.exp (-(b * M)) * (ν J).toReal := by
      have := ENNReal.toReal_pos hJp.ne' hJf.ne
      positivity
    refine null_pre hc (fun s hs s' _ hss => ?_) hZ
    have h2 := wl_grow (ν := ν) hb h0 hm hJ hJ1 hJs hs.1 hss
    have h3 := ENNReal.toReal_mono (wl_fin hf hb h0 h1 s').ne h2
    rw [ENNReal.toReal_add (wl_fin hf hb h0 h1 s).ne (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJf).ne, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hb.le (Real.exp_pos _).le) (sub_nonneg.2 hss))] at h3
    show _ ≤ (wl ν b e s').toReal - (wl ν b e s).toReal
    nlinarith
  refine measure_mono_null ?_ (measure_iUnion_null key)
  intro s hs
  obtain ⟨M, hM⟩ := exists_nat_ge |s|
  exact mem_iUnion.2 ⟨M, abs_le.1 hM, not_not.1 hs⟩

end MoT.S11M2
