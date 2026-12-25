import InteractingSLE.Spec.Sec2.MartingaleSingularCover
import InteractingSLE.Frozen.Spec.AdaptedBefore

/-!
# Two pathwise facts for the law of the drive

A force path on one side of the driver is determined by its integral equation
(`eqOn_left_of_isForcePath`, `eqOn_right_of_isForcePath`), and a process adapted before a lifetime,
read at a time `min t τ` with `τ` a stopping time before the lifetime, is adapted
(`stronglyAdapted_stopped_of_adaptedBefore`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace IGBlueprint.PrintedIV

open InteractingSLE InteractingSLE.MartChar

/-- The last time before `t` at which a continuous function that ends positive is not positive. -/
lemma exists_last_nonpos {d : ℝ≥0 → ℝ} {t : ℝ≥0} (hd : ContinuousOn d (Icc 0 t))
    (h0 : d 0 ≤ 0) (ht : 0 < d t) :
    ∃ s < t, d s ≤ 0 ∧ ∀ r, s < r → r ≤ t → 0 < d r := by
  have hc : IsCompact (Icc 0 t ∩ d ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset
      (hd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨s, hs, hmax⟩ := hc.exists_isGreatest ⟨0, ⟨le_rfl, bot_le⟩, h0⟩
  have hst : s < t := by
    refine lt_of_le_of_ne hs.1.2 fun h => ?_
    have h2 : d s ≤ 0 := hs.2
    rw [h] at h2
    exact absurd h2 (not_le.2 ht)
  refine ⟨s, hst, hs.2, fun r hsr hrt => ?_⟩
  by_contra h
  exact absurd (hmax ⟨⟨bot_le, hrt⟩, not_lt.1 h⟩) (not_le.2 hsr)

private lemma two_div_le_two_div {a b : ℝ} (hab : a < b) (hb : b < 0) : 2 / b ≤ 2 / a := by
  have h : 1 / b ≤ 1 / a := (one_div_le_one_div_of_neg hb (hab.trans hb)).2 hab.le
  rw [div_eq_mul_one_div (2 : ℝ) b, div_eq_mul_one_div (2 : ℝ) a]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- A left force path is determined by its integral equation: if `v` lies below the driver on
`[0, τ]`, meets it on a null set and satisfies `v t = x + ∫ 2 / (v - w)`, then it agrees there with
every antitone force path `u` below the driver that starts at `x`. -/
theorem eqOn_left_of_isForcePath {w u v : ℝ≥0 → ℝ} {x : ℝ} {τ : ℝ≥0}
    (hu : IsForcePath w u) (huA : Antitone u) (huw : ∀ t, u t ≤ w t) (hu0 : u 0 = x)
    (hvc : ContinuousOn v (Iic τ)) (hvw : ∀ t ≤ τ, v t ≤ w t)
    (hint : ∀ t ≤ τ, IntervalIntegrable (fun s : ℝ => 2 / (v s.toNNReal - w s.toNNReal))
      volume 0 t)
    (heq : ∀ t ≤ τ, v t = x + ∫ s in (0 : ℝ)..t, 2 / (v s.toNNReal - w s.toNNReal))
    (hnull : volume {s : ℝ | s ∈ Icc (0 : ℝ) τ ∧ v s.toNNReal = w s.toNNReal} = 0) :
    ∀ t ≤ τ, u t = v t := by
  set f : ℝ → ℝ := fun s => 2 / (u s.toNNReal - w s.toNNReal) with hfdef
  set g : ℝ → ℝ := fun s => 2 / (v s.toNNReal - w s.toNNReal) with hgdef
  set D : ℝ≥0 → ℝ := forceDefect w u with hDdef
  have hfi : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b =>
    hu.intervalIntegrable_gap_all a b
  have hgi : ∀ a b : ℝ≥0, a ≤ τ → b ≤ τ → IntervalIntegrable g volume (a : ℝ) b :=
    fun a b ha hb => (hint a ha).symm.trans (hint b hb)
  have h0τ : (0 : ℝ≥0) ≤ τ := bot_le
  have hgi0 : ∀ a : ℝ≥0, a ≤ τ → IntervalIntegrable g volume (0 : ℝ) a :=
    fun a ha => hint a ha
  have hform : ∀ t ≤ τ, u t - v t = D t + ((∫ s in (0 : ℝ)..t, f s) - ∫ s in (0 : ℝ)..t, g s) := by
    intro t ht
    have h1 : D t = u t - x - ∫ s in (0 : ℝ)..t, f s := by
      rw [hDdef, hfdef, ← hu0]
      rfl
    have h2 : v t = x + ∫ s in (0 : ℝ)..t, g s := heq t ht
    rw [h1, h2]
    ring
  have hincr : ∀ a b : ℝ≥0, a ≤ τ → b ≤ τ → (u b - v b) - (u a - v a)
      = (D b - D a) + ∫ s in (a : ℝ)..b, (f s - g s) := by
    intro a b ha hb
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hfi 0 a) (hfi a b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hgi0 a ha) (hgi a b ha hb)
    rw [intervalIntegral.integral_sub (hfi a b) (hgi a b ha hb), hform a ha, hform b hb,
      ← h1, ← h2]
    ring
  have hdc : ContinuousOn (fun t => u t - v t) (Iic τ) := hu.1.continuousOn.sub hvc
  have h00 : u 0 - v 0 = 0 := by
    have h := heq 0 h0τ
    rw [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at h
    rw [hu0, h, sub_self]
  have hsub : ∀ t ≤ τ, Icc (0 : ℝ≥0) t ⊆ Iic τ := fun t ht r hr => hr.2.trans ht
  have hrange : ∀ s t : ℝ≥0, ∀ r : ℝ, r ∈ Icc (s : ℝ) t → r ≠ s →
      s < r.toNNReal ∧ r.toNNReal ≤ t ∧ 0 ≤ r := by
    intro s t r hr hrs
    have h1 : (s : ℝ) < r := lt_of_le_of_ne hr.1 (Ne.symm hrs)
    exact ⟨Real.lt_toNNReal_iff_coe_lt.2 h1, Real.toNNReal_le_iff_le_coe.2 hr.2,
      s.coe_nonneg.trans hr.1⟩
  intro t ht
  refine sub_eq_zero.1 (le_antisymm ?_ ?_)
  · by_contra hpos
    push Not at hpos
    obtain ⟨s, hst, hs0, hs⟩ := exists_last_nonpos (d := fun t => u t - v t)
      (hdc.mono (hsub t ht)) h00.le hpos
    have hsτ : s ≤ τ := hst.le.trans ht
    have hD : D t - D s ≤ 0 := by
      have h := hu.forceDefect_sub_mem_uIcc hst.le
      rw [uIcc_of_ge (sub_nonpos.2 (huA hst.le))] at h
      exact h.2
    have hae : ∀ᵐ r ∂volume.restrict (Icc (s : ℝ) t), f r ≤ g r := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hu.2.2.2, volume.ae_ne (s : ℝ)]
        with r hr1 hr2 hr
      obtain ⟨h1, h2, h3⟩ := hrange s t r hr hr2
      have hd : 0 < u r.toNNReal - v r.toNNReal := hs _ h1 h2
      have hne : u r.toNNReal ≠ w r.toNNReal := fun h => hr1 ⟨h3, h⟩
      have huw' : u r.toNNReal - w r.toNNReal < 0 := sub_neg.2 (lt_of_le_of_ne (huw _) hne)
      exact two_div_le_two_div (by linarith) huw'
    have hI : ∫ r in (s : ℝ)..t, (f r - g r) ≤ 0 := by
      rw [intervalIntegral.integral_sub (hfi s t) (hgi s t hsτ ht), sub_nonpos]
      exact intervalIntegral.integral_mono_ae_restrict (NNReal.coe_le_coe.2 hst.le) (hfi s t)
        (hgi s t hsτ ht) hae
    have h := hincr s t hsτ ht
    have hs0' : u s - v s ≤ 0 := hs0
    linarith
  · by_contra hneg
    push Not at hneg
    obtain ⟨s, hst, hs0, hs⟩ := exists_last_nonpos (d := fun t => -(u t - v t))
      (hdc.mono (hsub t ht)).neg (by rw [h00, neg_zero]) (neg_pos.2 hneg)
    have hsτ : s ≤ τ := hst.le.trans ht
    have hlt : ∀ r, s < r → r ≤ t → u r < v r := fun r h1 h2 => by
      have h : 0 < -(u r - v r) := hs r h1 h2
      linarith
    have hDc : EqOn D (fun _ => D t) (Ioc s t) := by
      intro a ha
      exact (hu.forceDefect_eq_of_forall_ne ha.2 fun r hr =>
        ne_of_lt (lt_of_lt_of_le (hlt r (ha.1.trans_le hr.1) hr.2) (hvw r (hr.2.trans ht)))).symm
    have hD : D s = D t := by
      have h := hDc.closure hu.continuous_forceDefect continuous_const
      rw [closure_Ioc hst.ne] at h
      exact h ⟨le_rfl, hst.le⟩
    have hae : ∀ᵐ r ∂volume.restrict (Icc (s : ℝ) t), g r ≤ f r := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull, volume.ae_ne (s : ℝ)]
        with r hr1 hr2 hr
      obtain ⟨h1, h2, h3⟩ := hrange s t r hr hr2
      have hd := hlt _ h1 h2
      have hrτ : r ∈ Icc (0 : ℝ) τ := ⟨h3, hr.2.trans (NNReal.coe_le_coe.2 ht)⟩
      have hne : v r.toNNReal ≠ w r.toNNReal := fun h => hr1 ⟨hrτ, h⟩
      have hvw' : v r.toNNReal - w r.toNNReal < 0 :=
        sub_neg.2 (lt_of_le_of_ne (hvw _ (h2.trans ht)) hne)
      exact two_div_le_two_div (by linarith) hvw'
    have hI : 0 ≤ ∫ r in (s : ℝ)..t, (f r - g r) := by
      rw [intervalIntegral.integral_sub (hfi s t) (hgi s t hsτ ht), sub_nonneg]
      exact intervalIntegral.integral_mono_ae_restrict (NNReal.coe_le_coe.2 hst.le)
        (hgi s t hsτ ht) (hfi s t) hae
    have h := hincr s t hsτ ht
    have hs0' : -(u s - v s) ≤ 0 := hs0
    linarith

/-- The right side of `eqOn_left_of_isForcePath`, by reflection. -/
theorem eqOn_right_of_isForcePath {w u v : ℝ≥0 → ℝ} {x : ℝ} {τ : ℝ≥0}
    (hu : IsForcePath w u) (huM : Monotone u) (huw : ∀ t, w t ≤ u t) (hu0 : u 0 = x)
    (hvc : ContinuousOn v (Iic τ)) (hvw : ∀ t ≤ τ, w t ≤ v t)
    (hint : ∀ t ≤ τ, IntervalIntegrable (fun s : ℝ => 2 / (v s.toNNReal - w s.toNNReal))
      volume 0 t)
    (heq : ∀ t ≤ τ, v t = x + ∫ s in (0 : ℝ)..t, 2 / (v s.toNNReal - w s.toNNReal))
    (hnull : volume {s : ℝ | s ∈ Icc (0 : ℝ) τ ∧ v s.toNNReal = w s.toNNReal} = 0) :
    ∀ t ≤ τ, u t = v t := by
  have hfun : (fun s : ℝ => 2 / (-v s.toNNReal - -w s.toNNReal))
      = fun s : ℝ => -(2 / (v s.toNNReal - w s.toNNReal)) := by
    funext s
    rw [show -v s.toNNReal - -w s.toNNReal = -(v s.toNNReal - w s.toNNReal) by ring, div_neg]
  intro t ht
  refine neg_inj.1 (eqOn_left_of_isForcePath (w := fun t => -w t) (u := fun t => -u t)
    (v := fun t => -v t) (x := -x) (τ := τ) hu.neg huM.neg (fun t => neg_le_neg (huw t))
    (by simp only [hu0]) hvc.neg (fun t ht => neg_le_neg (hvw t ht)) ?_ ?_ ?_ t ht)
  · intro t ht
    rw [hfun]
    exact (hint t ht).neg
  · intro t ht
    rw [hfun, intervalIntegral.integral_neg, heq t ht]
    ring
  · simp only [neg_inj]
    exact hnull

/-- A process adapted before `ζ`, read at `min t τ` for a stopping time `τ` that is before `ζ`
on an event of time `0` on which the path is continuous up to `τ`, is adapted. -/
theorem stronglyAdapted_stopped_of_adaptedBefore {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {ζ : Ω → ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ} (hX : AdaptedBefore 𝓕 ζ X)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0))) {G : Set Ω}
    (hG : MeasurableSet[𝓕 0] G) (hlt : ∀ ω ∈ G, (τ ω : ℝ≥0∞) < ζ ω)
    (hc : ∀ ω ∈ G, ContinuousOn (fun t => X t ω) (Iic (τ ω))) :
    StronglyAdapted 𝓕 (fun t => G.indicator fun ω => X (min t (τ ω)) ω) := by
  classical
  intro t
  refine Measurable.stronglyMeasurable ?_
  -- the time `min t τ` is measurable at time `t`
  have hm : Measurable[𝓕 t] fun ω => min t (τ ω) := by
    have h := (hτ.min_const t).measurable_of_le (i := t) (fun ω => min_le_right _ _)
    have h2 := (WithTop.measurable_untopD (0 : ℝ≥0)).comp h
    have he : (fun ω => min t (τ ω))
        = (WithTop.untopD (0 : ℝ≥0)) ∘ fun ω => min (τ ω : WithTop ℝ≥0) (t : WithTop ℝ≥0) := by
      funext ω
      rw [Function.comp_apply, ← WithTop.coe_min, WithTop.untopD_coe, min_comm]
    rw [he]
    exact h2
  set k : ℕ → Ω → ℕ := fun n ω => ⌊((min t (τ ω) : ℝ≥0) : ℝ) * 2 ^ n⌋₊ with hkdef
  set q : ℕ → ℕ → ℝ≥0 := fun n j => min (Real.toNNReal ((j : ℝ) / 2 ^ n)) t with hqdef
  set Y : ℝ≥0 → Ω → ℝ := fun s ω => if (s : ℝ≥0∞) < ζ ω then X s ω else 0 with hYdef
  have hY : ∀ s ≤ t, Measurable[𝓕 t] (Y s) := by
    intro s hs A hA
    have hlive : MeasurableSet[𝓕 s] {ω | (s : ℝ≥0∞) < ζ ω} := by
      have h := hX s univ MeasurableSet.univ
      simpa using h
    have he : Y s ⁻¹' A = {ω | (s : ℝ≥0∞) < ζ ω ∧ X s ω ∈ A}
        ∪ ({ω | (s : ℝ≥0∞) < ζ ω}ᶜ ∩ {_ω : Ω | (0 : ℝ) ∈ A}) := by
      ext ω
      by_cases h : (s : ℝ≥0∞) < ζ ω <;> simp [hYdef, h]
    rw [he]
    exact 𝓕.mono hs _ ((hX s A hA).union (hlive.compl.inter (MeasurableSet.const _)))
  have hGt : MeasurableSet[𝓕 t] G := 𝓕.mono bot_le _ hG
  have hkm : ∀ n, Measurable[𝓕 t] (k n) := fun n =>
    Nat.measurable_floor.comp ((measurable_coe_nnreal_real.comp hm).mul_const _)
  have hstep : ∀ n, Measurable[𝓕 t] (G.indicator fun ω => Y (q n (k n ω)) ω) := by
    intro n
    refine Measurable.indicator ?_ hGt
    intro A hA
    have he : (fun ω => Y (q n (k n ω)) ω) ⁻¹' A
        = ⋃ j : ℕ, (k n ⁻¹' {j}) ∩ (Y (q n j) ⁻¹' A) := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun h => ⟨k n ω, rfl, h⟩, fun ⟨j, hj, h⟩ => by rw [hj]; exact h⟩
    rw [he]
    exact MeasurableSet.iUnion fun j =>
      (hkm n (measurableSet_singleton j)).inter (hY _ (min_le_right _ _) hA)
  refine @measurable_of_tendsto_metrizable Ω ℝ (𝓕 t) _ _ _ _
    (fun n => G.indicator fun ω => Y (q n (k n ω)) ω) _ hstep (tendsto_pi_nhds.2 fun ω => ?_)
  by_cases hω : ω ∈ G
  swap
  · simp only [indicator_of_notMem hω]
    exact tendsto_const_nhds
  simp only [indicator_of_mem hω]
  set m : ℝ≥0 := min t (τ ω) with hmdef
  set d : ℕ → ℝ := fun n => (⌊(m : ℝ) * 2 ^ n⌋₊ : ℝ) / 2 ^ n with hddef
  have hdm : ∀ n, d n ≤ m := fun n => by
    rw [hddef]
    dsimp only
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have hq : ∀ n, q n (k n ω) = Real.toNNReal (d n) := by
    intro n
    have h : Real.toNNReal (d n) ≤ t :=
      (Real.toNNReal_le_iff_le_coe.2 (hdm n)).trans (min_le_left _ _)
    exact min_eq_left h
  have hdτ : ∀ n, Real.toNNReal (d n) ≤ τ ω := fun n =>
    (Real.toNNReal_le_iff_le_coe.2 (hdm n)).trans (min_le_right _ _)
  have hval : ∀ n, Y (q n (k n ω)) ω = X (Real.toNNReal (d n)) ω := by
    intro n
    rw [hq n]
    exact if_pos (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hdτ n)) (hlt ω hω))
  simp only [hval]
  have hd : Tendsto d atTop (𝓝 (m : ℝ)) :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) m.coe_nonneg).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hd' : Tendsto (fun n => Real.toNNReal (d n)) atTop (𝓝[Iic (τ ω)] m) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hdτ⟩
    have h := (continuous_real_toNNReal.tendsto (m : ℝ)).comp hd
    rwa [Real.toNNReal_coe] at h
  exact (hc ω hω m (Set.mem_Iic.2 (min_le_right _ _))).tendsto.comp hd'

end IGBlueprint.PrintedIV

end
