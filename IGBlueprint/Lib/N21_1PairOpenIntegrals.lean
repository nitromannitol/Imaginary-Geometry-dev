import IGBlueprint.Lib.N21_1PairBoundedSegment
import IGBlueprint.Lib.GapProps
import InteractingSLE.Spec.Sec2.CriticalAux

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2

/-- The exact radial equations are available through each strictly
earlier closed cut of the given open time interval. -/
def RawOpen (q μ : ℝ) (a : CircleWord) (B : Angle) (z : RawState a)
    (R : Radial) (T : ℝ≥0) : Prop :=
  ∀ t<T, RawPrefix q μ a B z R t

theorem RawOpen.noCollisionTime_of_abs_cot_bound {q μ : ℝ} {a : CircleWord} {B : Angle}
    {z : RawState a} {R : Radial} {T : ℝ≥0} (hT : 0 < T) (h : RawOpen q μ a B z R T)
    (i : a.Idx) {C : ℝ}
    (hI₀ : ∀ t<T, IntervalIntegrable (fun r : ℝ => Real.cot (R.gap a i r.toNNReal/2)) volume 0 t)
    (hbound : ∀ t<T, (∫ r in (0:ℝ)..t, |Real.cot (R.gap a i r.toNNReal/2)|)≤C) :
    noCollisionTime (R.gap a i) T := by
  let X := R.gap a i
  have hlocal (t : ℝ≥0) (ht : t<T) : noCollisionTime X t := ((h t ht) t le_rfl).2.2.1 i |>.1
  have hI : ∀ t : ℝ≥0, t<T →
      IntervalIntegrable (fun r : ℝ => Real.cot (X r.toNNReal/2)) volume 0 t := hI₀
  refine ⟨?_,?_,?_⟩
  · have hq (r : ℚ) : ∀ᵐ u ∂volume,
        (r:ℝ)<(T:ℝ) → 0≤u → u≤(r:ℝ) → X u.toNNReal∈Ioo 0 (2*π) := by
      by_cases hr : (r:ℝ)<(T:ℝ) ∧ 0≤(r:ℝ)
      · have ht : (r:ℝ).toNNReal<T := (Real.toNNReal_lt_iff_lt_coe hr.2).2 hr.1
        have hh := (ae_restrict_iff' measurableSet_Icc).1 (hlocal _ ht).1
        filter_upwards [hh] with u hu _ h0 hur
        exact hu ⟨h0,by rwa [Real.coe_toNNReal _ hr.2]⟩
      · exact ae_of_all _ fun u hrt h0 hur => (hr ⟨hrt,h0.trans hur⟩).elim
    have hall := ae_all_iff.2 hq
    have hne : ∀ᵐ r : ℝ ∂volume, r≠(T:ℝ) := by
      apply ae_iff.2
      change volume {r : ℝ | ¬r≠(T:ℝ)}=0
      have he : {r : ℝ | ¬r≠(T:ℝ)}={(T:ℝ)} := by ext r; simp
      rw [he]
      exact measure_singleton _
    filter_upwards [ae_restrict_of_ae hall,ae_restrict_of_ae hne,ae_restrict_mem measurableSet_Icc]
      with r hr hneq hmem
    obtain ⟨p,hp₁,hp₂⟩ := exists_rat_btwn (lt_of_le_of_ne hmem.2 hneq)
    exact hr p hp₂ hmem.1 hp₁.le
  · apply intervalIntegrable_of_forall_lt (q := 0) (K := C+(T:ℝ)) (by exact_mod_cast hT)
    · intro u h0 hu
      have hut : u.toNNReal<T := (Real.toNNReal_lt_iff_lt_coe h0).2 hu
      simpa only [Real.coe_toNNReal _ h0] using (hlocal _ hut).2.1
    · intro u h0 hu
      have hut : u.toNNReal<T := (Real.toNNReal_lt_iff_lt_coe h0).2 hu
      have hmono := intervalIntegral.integral_mono_ae_restrict (show (0:ℝ)≤u.toNNReal from (u.toNNReal).2)
        ((hlocal _ hut).2.1.abs : IntervalIntegrable (fun r : ℝ => |(X r.toNNReal)⁻¹|) volume 0 u.toNNReal)
        ((hI _ hut).abs.add intervalIntegrable_const) (by
          filter_upwards [(hlocal _ hut).1] with r hr
          rw [abs_of_nonneg (inv_nonneg.2 hr.1.le)]
          exact GapProps.inv_le_abs_cot hr)
      rw [intervalIntegral.integral_add (hI _ hut).abs intervalIntegrable_const] at hmono
      simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at hmono
      have hh := hbound _ hut
      change (∫ r in (0:ℝ)..(u.toNNReal:ℝ), |Real.cot (X r.toNNReal/2)|)≤C at hh
      rw [Real.coe_toNNReal _ h0] at hmono hh
      linarith
  · apply intervalIntegrable_of_forall_lt (q := 0) (K := C+(T:ℝ)) (by exact_mod_cast hT)
    · intro u h0 hu
      have hut : u.toNNReal<T := (Real.toNNReal_lt_iff_lt_coe h0).2 hu
      simpa only [Real.coe_toNNReal _ h0] using (hlocal _ hut).2.2
    · intro u h0 hu
      have hut : u.toNNReal<T := (Real.toNNReal_lt_iff_lt_coe h0).2 hu
      have hmono := intervalIntegral.integral_mono_ae_restrict (show (0:ℝ)≤u.toNNReal from (u.toNNReal).2)
        ((hlocal _ hut).2.2.abs : IntervalIntegrable (fun r : ℝ => |(2*π-X r.toNNReal)⁻¹|) volume 0 u.toNNReal)
        ((hI _ hut).abs.add intervalIntegrable_const) (by
          filter_upwards [(hlocal _ hut).1] with r hr
          rw [abs_of_nonneg (inv_nonneg.2 (sub_nonneg.2 hr.2.le))]
          exact GapProps.inv_sub_le_abs_cot hr)
      rw [intervalIntegral.integral_add (hI _ hut).abs intervalIntegrable_const] at hmono
      simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at hmono
      have hh := hbound _ hut
      change (∫ r in (0:ℝ)..(u.toNNReal:ℝ), |Real.cot (X r.toNNReal/2)|)≤C at hh
      rw [Real.coe_toNNReal _ h0] at hmono hh
      linarith

end IGBlueprint.Lib.N21_1Pair
