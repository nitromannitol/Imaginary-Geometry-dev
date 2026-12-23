import IGBlueprint.Lib.N62_7FinCov
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N62_7FinGeo

/-!
# Node 62.7: the lifts of the stem

`lm T m`: the lift of the stem from `0` on the sheet `m`, as a function of the clock of the stem. `lift_facts`: its curve is
simple, stays in the half-plane, projects to the stem, and the deck moves the sheets. `lift_part`: its final parts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin

/-- The lift of the stem on the sheet `m`. -/
def lm (T : ℝ → ℂ) (m : ℤ) (s : ℝ) : Sph := if s ≤ 0 then pt 0 else up (T s + m * (2 * π * Complex.I))

variable {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ} {T : ℝ → ℂ}

theorem lm_zero (m : ℤ) : lm T m 0 = pt 0 := ite_eq_left le_rfl
theorem lm_pos (m : ℤ) {s : ℝ} (hs : 0 < s) : lm T m s = up (T s + m * (2 * π * Complex.I)) := ite_eq_right (not_le.2 hs)

theorem sheet_re (T : ℂ) (m : ℤ) : (T + m * (2 * π * Complex.I)).re = T.re := by simp

theorem exp_sheet (T : ℂ) (m : ℤ) : Complex.exp (T + m * (2 * π * Complex.I)) = Complex.exp T := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

section
variable (S : Slit A z x e p) (hT : LogLift z A T)
include S

theorem Slit.run_closure {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : A.run s ∈ closure half := (S.trace_sub ⟨s, hs, rfl⟩).1

theorem Slit.run_pt {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : ∃ w : ℂ, 0 ≤ w.im ∧ A.run s = pt w := by
  have h := S.trace_sub ⟨s, hs, rfl⟩
  refine ⟨value (A.run s), ?_, (pt_value h.2).symm⟩
  exact closure_half_im (by rw [pt_value h.2]; exact h.1)

include hT

omit S in
/-- The curve does not return to its seed. -/
theorem LogLift.run_ne {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) : A.run s ≠ pt z := fun h => by
  have h1 := hT.exp s hs
  rw [h, bb_seed] at h1
  exact Complex.exp_ne_zero _ h1

theorem lm_cover (m : ℤ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : coverOut (-z⁻¹) (lm T m s) = A.run s := by
  rcases hs.1.eq_or_lt with h | h
  · rw [← h, lm_zero, cover_zero S.seed]; exact S.start.symm
  · obtain ⟨w, hw, hw'⟩ := S.run_pt hs
    rw [lm_pos m h, hw']
    refine cover_up S.seed hw ?_
    rw [exp_sheet, hT.exp s ⟨h, hs.2⟩, hw']

theorem lm_half (m : ℤ) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : lm T m s ∈ half := by
  rw [lm_pos m hs.1]
  refine up_half ?_
  rw [sheet_re]
  obtain ⟨w, hw, hw'⟩ := S.run_half ⟨hs.1.le, hs.2⟩
  have h1 := bb_norm_lt S.seed (show 0 < w.im from hw)
  have h2 : pt w = A.run s := hw'
  rw [h2, ← hT.exp s ⟨hs.1, hs.2.le⟩, Complex.norm_exp, Real.exp_lt_one_iff] at h1
  exact h1

theorem lm_cont (m : ℤ) : ContinuousOn (lm T m) (Icc 0 1) := by
  intro s hs
  rcases hs.1.eq_or_lt with h | h
  · subst h
    rw [← Ioc_insert_left zero_le_one, continuousWithinAt_insert_self]
    show Tendsto (lm T m) (𝓝[Ioc 0 1] 0) (𝓝 (lm T m 0))
    rw [lm_zero]
    have h1 : Tendsto (fun s => bb z (A.run s)) (𝓝[Ioc 0 1] 0) (𝓝 0) := by
      have h2 := (bb_cont S.seed).comp (continuous_run A).continuousOn fun s hs => S.run_closure hs
      have h3 := (h2 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
      have e1 : (bb z ∘ A.run) 0 = 0 := by
        show bb z (A.run 0) = 0
        rw [show A.run 0 = pt z from S.start, bb_seed]
      rw [e1] at h3; exact h3
    have h2 : Tendsto (fun s => (T s).re) (𝓝[Ioc 0 1] 0) atBot := by
      rw [← Real.tendsto_exp_comp_nhds_zero]
      have h3 := h1.norm
      rw [norm_zero] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [← hT.exp s hs, Complex.norm_exp]
    have h3 : Tendsto (fun s => ‖T s + m * (2 * π * Complex.I)‖) (𝓝[Ioc 0 1] 0) atTop := by
      refine tendsto_atTop_mono (fun s => ?_) (tendsto_neg_atBot_atTop.comp h2)
      show -(T s).re ≤ _
      rw [← sheet_re (T s) m]
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    refine (up_tendsto h3).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (lm_pos m hs.1).symm
  · have h1 : ContinuousWithinAt T (Icc 0 1) s :=
      (hT.cont s ⟨h, hs.2⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds h)] with t ht ht' using ⟨ht', ht.2⟩)
    have h2 : ContinuousWithinAt (fun s => up (T s + m * (2 * π * Complex.I))) (Icc 0 1) s :=
      up_cont.continuousAt.comp_continuousWithinAt (h1.add_const _)
    refine h2.congr_of_eventuallyEq ?_ (lm_pos m h)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with t ht using lm_pos m ht

omit S in
theorem lm_inj (m : ℤ) : InjOn (lm T m) (Icc 0 1) := by
  intro s hs s' hs' h
  rcases hs.1.eq_or_lt with h1 | h1 <;> rcases hs'.1.eq_or_lt with h2 | h2
  · rw [← h1, ← h2]
  · rw [← h1, lm_zero, lm_pos m h2] at h; exact absurd h.symm (up_ne _)
  · rw [← h2, lm_zero, lm_pos m h1] at h; exact absurd h (up_ne _)
  · rw [lm_pos m h1, lm_pos m h2] at h
    exact hT.inj ⟨h1, hs.2⟩ ⟨h2, hs'.2⟩ (add_right_cancel (up_inj h))

omit S hT in
theorem lm_shift (m n : ℤ) (s : ℝ) : coverShift n (lm T m s) = lm T (m+n) s := by
  unfold lm
  split_ifs with h
  · exact coverShift_zero n
  · rw [up_shift]
    congr 1
    push_cast; ring

/-- **The lift on one sheet.** -/
theorem lift_facts (m : ℤ) : (Curve.ofFun (lm T m)).Simple ∧ (Curve.ofFun (lm T m)).start = pt 0 ∧
    (Curve.ofFun (lm T m)).openTrace ⊆ half ∧ ContinuousOn (coverOut (-z⁻¹)) (Curve.ofFun (lm T m)).trace ∧
    (Curve.ofFun (lm T m)).map (coverOut (-z⁻¹)) = A := by
  have hc := lm_cont S hT m
  obtain ⟨φ, hφ⟩ := exists_clocked hc
  have hP : ContinuousOn (fun s => coverOut (-z⁻¹) (lm T m s)) (Icc 0 1) :=
    (continuous_run A).continuousOn.congr fun s hs => lm_cover S hT m hs
  refine ⟨hφ.simple (lm_inj hT m), by rw [hφ.start, lm_zero], ?_, ?_, ?_⟩
  · refine hφ.openTrace.trans ?_
    rintro _ ⟨s, hs, rfl⟩; exact lm_half S hT m hs
  · rw [hφ.trace]; exact contOn_image hc hP
  · rw [map_ofFun hc hP]
    conv_rhs => rw [← ofFun_run A]
    exact ofFun_congr (continuous_run A).continuousOn fun s hs => (lm_cover S hT m hs).symm

theorem lift_shift (m n : ℤ) : (Curve.ofFun (lm T m)).map (coverShift n) = Curve.ofFun (lm T (m+n)) := by
  rw [map_ofFun (lm_cont S hT m) ((continuous_coverShift n).comp_continuousOn (lm_cont S hT m))]
  exact ofFun_congr (lm_cont S hT (m+n)) fun s _ => (lm_shift m n s).symm

/-- **The final parts of the lift.** -/
theorem lift_part (m : ℤ) {τ : ℝ} (hτ : τ ∈ Ico (0:ℝ) 1) : ∃ t ∈ Ico (0:ℝ) 1,
    ((Curve.ofFun (lm T m)).part t 1).map (coverOut (-z⁻¹)) = A.part τ 1 ∧
      ((Curve.ofFun (lm T m)).part t 1).trace = lm T m '' Icc τ 1 ∧
      ((Curve.ofFun (lm T m)).part t 1).start = lm T m τ := by
  have hc := lm_cont S hT m
  obtain ⟨φ, hφ⟩ := exists_clocked hc
  have hs : StrictMonoOn φ (Icc 0 1) := hφ.strict fun a b ha hab hb =>
    ⟨b, ⟨hab.le, le_rfl⟩, fun h => hab.ne' (lm_inj hT m ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ h)⟩
  obtain ⟨h1, h2⟩ := part_ofFun hφ hs hτ
  have hd : 0 < 1 - τ := by linarith [hτ.2]
  have ha : MapsTo (fun r => τ + (1 - τ) * r) (Icc 0 1) (Icc 0 1) := fun r hr =>
    ⟨by nlinarith [hr.1, hτ.1], by nlinarith [hr.2]⟩
  have hc' : ContinuousOn (fun r => lm T m (τ + (1 - τ) * r)) (Icc 0 1) :=
    hc.comp (f := fun r => τ + (1 - τ) * r) (by fun_prop) ha
  obtain ⟨φ', hφ'⟩ := exists_clocked hc'
  have hA : ContinuousOn (fun r => A.run (τ + (1 - τ) * r)) (Icc 0 1) :=
    ((continuous_run A).comp (by fun_prop)).continuousOn
  have hP : ContinuousOn (fun r => coverOut (-z⁻¹) (lm T m (τ + (1 - τ) * r))) (Icc 0 1) :=
    hA.congr fun r hr => lm_cover S hT m (ha hr)
  refine ⟨φ τ, h1, ?_, ?_, ?_⟩
  · rw [h2, map_ofFun hc' hP, part_eq]
    exact ofFun_congr hA fun r hr => (lm_cover S hT m (ha hr)).symm
  · rw [h2, hφ'.trace]
    ext q
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨_, ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨(s - τ)/(1 - τ), ⟨div_nonneg (by linarith [hs.1]) hd.le, (div_le_one hd).2 (by linarith [hs.2])⟩, ?_⟩
      show lm T m (τ + (1 - τ) * ((s - τ)/(1 - τ))) = _
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  · rw [h2, hφ'.start]
    simp

end

end IGBlueprint.Lib.N62_7Fin
