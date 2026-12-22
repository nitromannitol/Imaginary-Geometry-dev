import IGBlueprint.Lib.N35_2FinNoExit
import IGBlueprint.Lib.N35_2FinReachB
import IGBlueprint.Lib.N6_1Gir
import IGBlueprint.Lib.N20_1LevelStop

/-!
# Node 35.2: the drift as a process

The drift `thq`, cut to its bound `C e^{-t/8}` and switched off as soon as the level `phE` has been
positive, is a progressive process of bounded energy which is left-continuous at almost every time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Girsanov

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {a : CircleWord} {q μ : ℝ} {m i₀ : a.Idx}

/-- The time spent by the level above zero, weighted by its height. -/
def ovr (a : CircleWord) (m i₀ : a.Idx) (X : Ω → Radial) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in (0 : ℝ)..t, max (phE a m i₀ (X ω) u.toNNReal) 0

/-- **The drift process.** -/
def thh (a : CircleWord) (q : ℝ) (m i₀ : a.Idx) (X : Ω → Radial) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ovr a m i₀ X t ω ≤ 0 then max (-bdq a q t) (min (bdq a q t) (thq a q m (X ω) t)) else 0

theorem abs_thh_le (t : ℝ≥0) (ω : Ω) : |thh a q m i₀ X t ω| ≤ bdq a q t := by
  have h0 := bdq_nonneg a q t
  unfold thh
  split_ifs
  · exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · rwa [abs_zero]

section Meas

variable (hXm : ∀ t, Measurable[𝓕 t] fun ω => (X ω).past t)
  (hXc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i))
include hXm hXc

theorem prog_gap (i : a.Idx) : IsStronglyProgressive 𝓕 fun t ω => (X ω).gap a i t := by
  refine StronglyAdapted.isStronglyProgressive_of_continuous (fun t => ?_) fun ω =>
    (((hXc ω).2 _).add continuous_const).sub (hXc ω).1
  obtain ⟨F, hF, he⟩ := measurable_gap_past a i (le_refl t)
  simp only [he]
  exact (hF.comp (hXm t)).stronglyMeasurable

omit hXm in
theorem continuous_maxph (ω : Ω) :
    Continuous fun u : ℝ => max (phE a m i₀ (X ω) u.toNNReal) 0 := by
  have hg : ∀ i, Continuous ((X ω).gap a i) := fun i =>
    (((hXc ω).2 _).add continuous_const).sub (hXc ω).1
  have : Continuous (phE a m i₀ (X ω)) :=
    ((hg m).sub (hg i₀)).sub (((Real.continuous_sin.comp ((hg m).div_const 2)).pow 2).mul
      (Real.continuous_exp.comp ((NNReal.continuous_coe.neg).div_const 8)))
  exact (this.comp continuous_real_toNNReal).max continuous_const

omit hXm hXc in
theorem prog_time (g : ℝ≥0 → ℝ) (hg : Measurable g) :
    IsStronglyProgressive 𝓕 fun t (_ : Ω) => g t := fun i => by
  have hm : Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)]
      fun p : Set.Iic i × Ω => g (p.1 : ℝ≥0) :=
    hg.comp (measurable_subtype_coe.comp (@measurable_fst _ _ _ (𝓕 i)))
  exact hm.stronglyMeasurable

theorem prog_ph : IsStronglyProgressive 𝓕 fun t ω => phE a m i₀ (X ω) t := fun i => by
  have h1 := (prog_gap (a := a) hXm hXc m i).measurable
  have h2 := (prog_gap (a := a) hXm hXc i₀ i).measurable
  have h3 := (prog_time (𝓕 := 𝓕) (fun t => Real.exp (-(t : ℝ) / 8)) (by fun_prop) i).measurable
  exact ((h1.sub h2).sub (((Real.measurable_sin.comp (h1.div_const 2)).pow_const 2).mul
    h3)).stronglyMeasurable

theorem prog_ovr : IsStronglyProgressive 𝓕 (ovr a m i₀ X) := by
  refine StronglyAdapted.isStronglyProgressive_of_continuous (fun t => ?_) fun ω => ?_
  · have hq : IsStronglyProgressive 𝓕 fun t ω => max (phE a m i₀ (X ω) t) 0 := fun i =>
      ((prog_ph (a := a) hXm hXc i).measurable.max measurable_const).stronglyMeasurable
    exact (InteractingSLE.ZhanGT4.A1Asm.measurable_integral_of_progressive hq t).stronglyMeasurable
  · exact LbHit.continuous_prim fun T _ => (continuous_maxph hXc ω).intervalIntegrable _ _

theorem prog_thq : IsStronglyProgressive 𝓕 fun t ω => thq a q m (X ω) t := fun i => by
  have hcot : Measurable fun x : ℝ => Real.cot (x / 2) := by
    have : (fun x : ℝ => Real.cot (x / 2)) = fun x => Real.cos (x / 2) / Real.sin (x / 2) :=
      funext fun x => Real.cot_eq_cos_div_sin _
    rw [this]; fun_prop
  have h1 := fun j => hcot.comp (prog_gap (a := a) hXm hXc j i).measurable
  exact ((Finset.measurable_sum Finset.univ fun j _ =>
    ((h1 j).sub (h1 m)).const_mul (a.ρ j / 2)).neg.div_const _).stronglyMeasurable

/-- The drift process is progressive. -/
theorem prog_thh : IsStronglyProgressive 𝓕 (thh a q m i₀ X) := fun i => by
  have h1 := (prog_ovr (a := a) (m := m) (i₀ := i₀) hXm hXc i).measurable
  have h2 := (prog_thq (a := a) (q := q) (m := m) hXm hXc i).measurable
  have h3 := (prog_time (𝓕 := 𝓕) (fun t => bdq a q t) (by unfold bdq; fun_prop) i).measurable
  exact (Measurable.ite (measurableSet_le h1 measurable_const) (h3.neg.max (h3.min h2))
    measurable_const).stronglyMeasurable

end Meas

/-! ### Energy -/

theorem energy_le (hq : 0 < q) (hp : IsStronglyProgressive 𝓕 (thh a q m i₀ X)) (ω : Ω) (t : ℝ≥0) :
    quadInt (thh a q m i₀ X) t ω ≤ 4 * (Rw a ^ 2 / q) := by
  have hb : ∀ u : ℝ, 0 ≤ u → thh a q m i₀ X u.toNNReal ω ^ 2 ≤
      Rw a ^ 2 / q * Real.exp (-u / 4) := fun u hu => by
    have h1 := abs_thh_le (X := X) (a := a) (q := q) (m := m) (i₀ := i₀) u.toNNReal ω
    rw [Real.coe_toNNReal _ hu] at h1
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    refine h2.trans_eq ?_
    unfold bdq
    rw [mul_pow, div_pow, Real.sq_sqrt hq.le, ← Real.exp_nat_mul]
    congr 2
    push_cast; ring
  have hd : ∀ u : ℝ, HasDerivAt (fun u => -4 * (Rw a ^ 2 / q) * Real.exp (-u / 4))
      (Rw a ^ 2 / q * Real.exp (-u / 4)) u := fun u =>
    ((((hasDerivAt_id' u).neg.div_const 4).exp).const_mul (-4 * (Rw a ^ 2 / q))).congr_deriv (by
      show -4 * (Rw a ^ 2 / q) * (Real.exp (-u / 4) * (-1 / 4)) = _
      ring)
  have hc : Continuous fun u : ℝ => Rw a ^ 2 / q * Real.exp (-u / 4) := by fun_prop
  have hR : 0 ≤ Rw a ^ 2 / q := by positivity
  have hint : IntervalIntegrable (fun u : ℝ => thh a q m i₀ X u.toNNReal ω ^ 2) volume 0 t :=
    N6_1.intervalIntegrable_of_bdd ((measurable_time_of_progressive hp ω).pow_const 2)
      (C := bdq a q 0 ^ 2) (fun u => by
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ((abs_thh_le _ ω).trans ?_) 2
        unfold bdq
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (div_nonneg (Rw_nonneg a) (Real.sqrt_nonneg _))
        have := (u.toNNReal).coe_nonneg
        linarith) _ _
  unfold quadInt
  refine (intervalIntegral.integral_mono_on t.coe_nonneg hint (hc.intervalIntegrable _ _)
    fun u hu => hb u hu.1).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable _ _)]
  have : 0 < Real.exp (-(t : ℝ) / 4) := Real.exp_pos _
  simp only [neg_zero, zero_div, Real.exp_zero]
  nlinarith

/-! ### Values before the level is positive -/

/-- While the level is nonpositive the drift process is the drift. -/
theorem thh_eq {N : Angle} {ω : Ω} (h : Run a q μ (X ω) N) (hm : ∀ i, i ≤ m) (hi : ∀ i, i₀ ≤ i)
    {T : ℝ≥0} (hT : ∀ u ≤ T, phE a m i₀ (X ω) u ≤ 0) {t : ℝ≥0} (ht : t ≤ T) :
    thh a q m i₀ X t ω = thq a q m (X ω) t := by
  have h0 : ovr a m i₀ X t ω = 0 := by
    unfold ovr
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
    · simp
    · rw [uIcc_of_le t.coe_nonneg] at hu
      exact max_eq_right (hT _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht))
  have h1 := abs_le.1 (abs_thq_le h hm hi (hT t ht))
  unfold thh
  rw [if_pos h0.le, min_eq_right h1.2, max_eq_right h1.1]

/-- The integrated drift process while the level is nonpositive. -/
theorem drift_thh_eq {N : Angle} {ω : Ω} (h : Run a q μ (X ω) N) (hm : ∀ i, i ≤ m)
    (hi : ∀ i, i₀ ≤ i) {T : ℝ≥0} (hT : ∀ u ≤ T, phE a m i₀ (X ω) u ≤ 0) {t : ℝ≥0} (ht : t ≤ T) :
    drift (thh a q m i₀ X) t ω = -Run.err a (X ω) m t / Real.sqrt q := by
  rw [← int_thq h m t]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le t.coe_nonneg] at hu
  exact thh_eq h hm hi hT ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht)

/-! ### Left continuity at almost every time -/

theorem continuousAt_cot_half {f : ℝ≥0 → ℝ} (hf : Continuous f) {u : ℝ≥0}
    (hu : f u ∈ Ioo 0 (2 * π)) : ContinuousAt (fun t => Real.cot (f t / 2)) u := by
  have e : (fun t => Real.cot (f t / 2)) = fun t => Real.cos (f t / 2) / Real.sin (f t / 2) :=
    funext fun t => Real.cot_eq_cos_div_sin _
  rw [e]
  exact ((Real.continuous_cos.comp (hf.div_const 2)).continuousAt).div
    ((Real.continuous_sin.comp (hf.div_const 2)).continuousAt) (N20_2.sin_half_pos hu).ne'

theorem riemann_thh {P : Measure Ω} (hXc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i))
    {N : Ω → Angle} (h : ∀ᵐ ω ∂P, Run a q μ (X ω) (N ω)) : IsRiemannRegular P (thh a q m i₀ X) := by
  filter_upwards [h] with ω hr
  have hae : ∀ᵐ u ∂(volume : Measure ℝ), 0 ≤ u → ∀ i, (X ω).gap a i u.toNNReal ∈ Ioo 0 (2 * π) := by
    have h1 : ∀ᵐ u ∂(volume : Measure ℝ), ∀ (i : a.Idx) (n : ℕ), u ∈ Icc (0 : ℝ) ((n : ℝ≥0) : ℝ) →
        (X ω).gap a i u.toNNReal ∈ Ioo 0 (2 * π) :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun n =>
        (ae_restrict_iff' measurableSet_Icc).1 (hr.nc i n).1
    filter_upwards [h1] with u hu hu0 i
    obtain ⟨n, hn⟩ := exists_nat_ge u
    exact hu i n ⟨hu0, by simpa using hn⟩
  have hcm := continuous_maxph (a := a) (m := m) (i₀ := i₀) hXc ω
  have hoc : Continuous (ovr a m i₀ X · ω) :=
    LbHit.continuous_prim fun T _ => hcm.intervalIntegrable _ _
  have hmono : ∀ {v u : ℝ≥0}, v ≤ u → ovr a m i₀ X v ω ≤ ovr a m i₀ X u ω := fun {v u} hvu =>
    intervalIntegral.integral_mono_interval le_rfl v.coe_nonneg hvu
      (ae_of_all _ fun u => le_max_right _ _) (hcm.intervalIntegrable _ _)
  filter_upwards [hae] with u hu
  rcases le_or_gt 0 u with hu0 | hu0
  · rcases le_or_gt (ovr a m i₀ X u.toNNReal ω) 0 with ho | ho
    · -- the switch is on up to this time
      have hthq : ContinuousAt (fun t => thq a q m (X ω) t) u.toNNReal := by
        have h1 := fun j => continuousAt_cot_half (hr.cont j) (hu hu0 j)
        exact ((tendsto_finset_sum _ fun j _ =>
          ((h1 j).sub (h1 m)).const_mul (a.ρ j / 2)).neg).div_const _
      have hbd : Continuous fun t : ℝ≥0 => bdq a q t := by unfold bdq; fun_prop
      have hcl : ContinuousAt (fun t : ℝ≥0 => max (-bdq a q t) (min (bdq a q t)
          (thq a q m (X ω) t))) u.toNNReal :=
        hbd.neg.continuousAt.max (hbd.continuousAt.min hthq)
      refine hcl.continuousWithinAt.congr (fun v hv => ?_) ?_
      · unfold thh; rw [if_pos ((hmono hv).trans ho)]
      · unfold thh; rw [if_pos ho]
    · -- the switch is off near this time
      refine ContinuousAt.continuousWithinAt ?_
      have hev : ∀ᶠ v in 𝓝 u.toNNReal, thh a q m i₀ X v ω = 0 := by
        filter_upwards [hoc.continuousAt.eventually (lt_mem_nhds ho)] with v hv
        unfold thh; rw [if_neg (not_le.2 hv)]
      exact (continuousAt_const (y := (0 : ℝ))).congr (hev.mono fun v hv => hv.symm)
  · rw [Real.toNNReal_of_nonpos hu0.le]
    have : (Iic (0 : ℝ≥0)) = {0} := by ext v; simp
    rw [this]
    exact continuousWithinAt_singleton

end IGBlueprint.Lib.N35_2Fin
