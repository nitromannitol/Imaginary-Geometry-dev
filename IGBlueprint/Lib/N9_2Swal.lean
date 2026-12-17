import IGBlueprint.Lib.N9_2Gap

/-!
# Node 9.2: no swallowing beyond a passive mark at `0⁺`

`hall_of_passive`: if `v ≥ 0` solves the passive Loewner equation `v = -W + ∫ 2/v` from `0`, with
`v > 0` on `(0, t]` and an integrable reciprocal (a right mark at `0⁺`, IG.tex 3578), then every
`y > 0` has a forward real solution on `[0, t]`: no point of `(0, ∞)` is swallowed.

The solution is Leo's tamed flow `QuantumZipper.RS.realTamed W c y` for a small `c`: it stays
above `y/2` while `|W| < y/2`, and above `v` afterwards (`no_cross`). For the latter,
`E = (z - v) · exp (∫ 2/(v max(z, c)))` is constant up to the first crossing, which is impossible
since `E(0) = y > 0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_2Swal

open IGBlueprint IGBlueprint.Lib.N9_2Unhit QuantumZipper

theorem drift_pos {c : ℝ} (hc : 0 < c) (z : ℝ) : 0 < RS.realDrift c z := by
  unfold RS.realDrift
  exact div_pos two_pos (hc.trans_le (le_max_right z c))

/-- **No crossing** of a passive solution by a tamed solution from `y > 0`. -/
theorem no_cross {W v z : ℝ → ℝ} {t y c s₀ : ℝ} (hc : 0 < c) (hy : 0 < y) (ht : 0 ≤ t)
    (hv : ContinuousOn v (Icc 0 t)) (hv0 : ∀ s ∈ Ioc (0 : ℝ) t, 0 < v s)
    (hvi : IntervalIntegrable (fun r => 2 / v r) volume 0 t)
    (hveq : ∀ s ∈ Icc (0 : ℝ) t, v s = -W s + ∫ r in (0 : ℝ)..s, 2 / v r)
    (hz : ContinuousOn z (Icc 0 t))
    (hzeq : ∀ s ∈ Icc (0 : ℝ) t, z s = y - W s + ∫ r in (0 : ℝ)..s, RS.realDrift c (z r))
    (hearly : ∀ s ∈ Icc (0 : ℝ) s₀, c ≤ z s) (hlate : ∀ s ∈ Icc s₀ t, c ≤ v s) :
    ∀ s ∈ Icc (0 : ℝ) t, v s < z s := by
  have hsub2 : ∀ s ∈ Icc (0 : ℝ) t, uIcc 0 s ⊆ Icc (0 : ℝ) t := fun s hs => by
    rw [uIcc_of_le hs.1]
    exact Icc_subset_Icc_right hs.2
  have hvi' : ∀ s ∈ Icc (0 : ℝ) t, IntervalIntegrable (fun r => 2 / v r) volume 0 s :=
    fun s hs => hvi.mono_set (by rw [uIcc_of_le ht]; exact hsub2 s hs)
  have hdc : ContinuousOn (fun r => RS.realDrift c (z r)) (Icc 0 t) :=
    (RS.lipschitz_realDrift hc).continuous.comp_continuousOn hz
  have hdi : ∀ s ∈ Icc (0 : ℝ) t,
      IntervalIntegrable (fun r => RS.realDrift c (z r)) volume 0 s :=
    fun s hs => (hdc.mono (hsub2 s hs)).intervalIntegrable
  have hzmax : ContinuousOn (fun r => max (z r) c) (Icc 0 t) :=
    (continuous_id.max continuous_const).comp_continuousOn hz
  have hmc : ContinuousOn (fun r => 1 / max (z r) c) (Icc 0 t) :=
    continuousOn_const.div hzmax fun r _ =>
      (hc.trans_le (le_max_right _ _)).ne'
  have hgi : ∀ s ∈ Icc (0 : ℝ) t,
      IntervalIntegrable (fun r => 2 / v r * (1 / max (z r) c)) volume 0 s :=
    fun s hs => (hvi' s hs).mul_continuousOn (hmc.mono (hsub2 s hs))
  have hD : ∀ s ∈ Icc (0 : ℝ) t,
      y + ∫ r in (0 : ℝ)..s, (RS.realDrift c (z r) - 2 / v r) = z s - v s := by
    intro s hs
    rw [intervalIntegral.integral_sub (hdi s hs) (hvi' s hs), hzeq s hs, hveq s hs]
    ring
  have hfOn : ContinuousOn (fun r => RS.realDrift c (z r) - 2 / v r) (Ioo 0 t) :=
    (hdc.mono Ioo_subset_Icc_self).sub (continuousOn_const.div (hv.mono Ioo_subset_Icc_self)
      fun r hr => (hv0 r ⟨hr.1, hr.2.le⟩).ne')
  have hgOn : ContinuousOn (fun r => 2 / v r * (1 / max (z r) c)) (Ioo 0 t) :=
    (continuousOn_const.div (hv.mono Ioo_subset_Icc_self)
      fun r hr => (hv0 r ⟨hr.1, hr.2.le⟩).ne').mul (hmc.mono Ioo_subset_Icc_self)
  intro s hs
  by_contra hcon
  have hcon' : z s - v s ≤ 0 := by linarith [not_lt.1 hcon]
  set S : Set ℝ := Icc (0 : ℝ) t ∩ (fun r => z r - v r) ⁻¹' Iic 0 with hSdef
  have hSc : IsClosed S := (hz.sub hv).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨s, hs, hcon'⟩
  have hSb : BddBelow S := ⟨0, fun r hr => hr.1.1⟩
  have ht1 := hSc.csInf_mem hSne hSb
  set t1 := sInf S with ht1def
  have ht1t : t1 ∈ Icc (0 : ℝ) t := ht1.1
  have ht1v : z t1 - v t1 ≤ 0 := ht1.2
  have hbefore : ∀ r ∈ Icc (0 : ℝ) t, r < t1 → v r < z r := by
    intro r hr hrt
    by_contra h
    have hmem : r ∈ S := ⟨hr, (show z r - v r ≤ 0 by linarith [not_lt.1 h])⟩
    exact absurd (csInf_le hSb hmem) (not_le.2 hrt)
  have hz0 : z 0 - v 0 = y := by
    have h1 := hzeq 0 ⟨le_rfl, ht⟩
    have h2 := hveq 0 ⟨le_rfl, ht⟩
    rw [intervalIntegral.integral_same] at h1 h2
    linarith
  have ht1pos : 0 < t1 := by
    rcases ht1t.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h3 := ht1v
      rw [← h] at h3
      linarith
  have hzc : ∀ r ∈ Ioo (0 : ℝ) t1, c ≤ z r := by
    intro r hr
    have hrt : r ∈ Icc (0 : ℝ) t := ⟨hr.1.le, hr.2.le.trans ht1t.2⟩
    by_cases hrs : r ≤ s₀
    · exact hearly r ⟨hr.1.le, hrs⟩
    · have h1 := hbefore r hrt hr.2
      have h2 := hlate r ⟨(not_le.1 hrs).le, hrt.2⟩
      linarith
  have hFc : ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, (RS.realDrift c (z r) - 2 / v r))
      (Icc 0 t1) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      ((intervalIntegrable_iff').1 ((hdi t1 ht1t).sub (hvi' t1 ht1t)))
    rwa [uIcc_of_le ht1pos.le] at h
  have hGc : ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, 2 / v r * (1 / max (z r) c))
      (Icc 0 t1) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      ((intervalIntegrable_iff').1 (hgi t1 ht1t))
    rwa [uIcc_of_le ht1pos.le] at h
  have hEc : ContinuousOn (fun s => (y + ∫ r in (0 : ℝ)..s, (RS.realDrift c (z r) - 2 / v r)) *
      Real.exp (∫ r in (0 : ℝ)..s, 2 / v r * (1 / max (z r) c))) (Icc 0 t1) :=
    (continuousOn_const.add hFc).mul (Real.continuous_exp.comp_continuousOn hGc)
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) t1, HasDerivAt (fun s =>
      (y + ∫ r in (0 : ℝ)..s, (RS.realDrift c (z r) - 2 / v r)) *
        Real.exp (∫ r in (0 : ℝ)..s, 2 / v r * (1 / max (z r) c))) 0 s := by
    intro s hs
    have hst : s ∈ Ioo (0 : ℝ) t := ⟨hs.1, hs.2.trans_le ht1t.2⟩
    have hsI : s ∈ Icc (0 : ℝ) t := Ioo_subset_Icc_self hst
    have hvs : 0 < v s := hv0 s ⟨hs.1, hst.2.le⟩
    have hzs : c ≤ z s := hzc s hs
    have hzpos : 0 < z s := hc.trans_le hzs
    have hF := intervalIntegral.integral_hasDerivAt_right ((hdi s hsI).sub (hvi' s hsI))
      (hfOn.stronglyMeasurableAtFilter isOpen_Ioo s hst)
      (hfOn.continuousAt (Ioo_mem_nhds hst.1 hst.2))
    have hG := intervalIntegral.integral_hasDerivAt_right (hgi s hsI)
      (hgOn.stronglyMeasurableAtFilter isOpen_Ioo s hst)
      (hgOn.continuousAt (Ioo_mem_nhds hst.1 hst.2))
    have h := (hF.const_add y).mul hG.exp
    refine h.congr_deriv ?_
    have hD' := hD s hsI
    have hm : max (z s) c = z s := max_eq_left hzs
    have hdr : RS.realDrift c (z s) = 2 / z s := RS.realDrift_of_le hzs
    have hz' := hzpos.ne'
    have hv' := hvs.ne'
    simp only [hD', hm, hdr]
    field_simp
    ring
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht1pos.le hEc hderiv
    (intervalIntegrable_const (c := (0 : ℝ)))
  simp only [intervalIntegral.integral_zero, intervalIntegral.integral_same, add_zero,
    Real.exp_zero, mul_one] at key
  rw [hD t1 ht1t] at key
  have hexp := Real.exp_pos (∫ r in (0 : ℝ)..t1, 2 / v r * (1 / max (z r) c))
  nlinarith

/-- **No swallowing beyond a passive mark at `0⁺`.** -/
theorem hall_of_passive {W v : ℝ → ℝ} {t : ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (hv : ContinuousOn v (Icc 0 t)) (hv0 : ∀ s ∈ Ioc (0 : ℝ) t, 0 < v s)
    (hvi : IntervalIntegrable (fun r => 2 / v r) volume 0 t)
    (hveq : ∀ s ∈ Icc (0 : ℝ) t, v s = -W s + ∫ r in (0 : ℝ)..s, 2 / v r) :
    ∀ y : ℝ, 0 < y → ∃ u : ℝ → ℝ, FwdSol W y t u := by
  intro y hy
  suffices h : ∃ c > 0, ∀ s ∈ Icc (0 : ℝ) t, c ≤ RS.realTamed W c y s by
    obtain ⟨c, hc, hge⟩ := h
    exact ⟨_, fwdSol_of_isForwardSol hW ht (RS.isForwardSol_realTamed hW hc ht hge)⟩
  have hz_ge : ∀ c > 0, ∀ s ∈ Icc (0 : ℝ) t, y - W s ≤ RS.realTamed W c y s := by
    intro c hc s hs
    rw [RS.realTamed_eq hW hc y hs.1]
    have : 0 ≤ ∫ r in (0 : ℝ)..s, RS.realDrift c (RS.realTamed W c y r) :=
      intervalIntegral.integral_nonneg hs.1 fun r _ => (drift_pos hc _).le
    linarith
  rcases ht.eq_or_lt with h0 | htpos
  · refine ⟨y / 2, by positivity, fun s hs => ?_⟩
    have hs0 : s = 0 := le_antisymm (hs.2.trans h0.ge) hs.1
    have h1 := hz_ge (y / 2) (by positivity) s hs
    subst hs0
    rw [hW0] at h1
    linarith
  obtain ⟨δ, hδ, hWδ⟩ := Metric.continuousAt_iff.1 hW.continuousAt (y / 2) (by positivity)
  have hs₀pos : 0 < min (δ / 2) (t / 2) := lt_min (by positivity) (by positivity)
  have hs₀t : min (δ / 2) (t / 2) < t := (min_le_right _ _).trans_lt (by linarith)
  have hWs : ∀ s ∈ Icc (0 : ℝ) (min (δ / 2) (t / 2)), |W s| < y / 2 := by
    intro s hs
    have h1 : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have h2 := hWδ h1
    rwa [Real.dist_eq, hW0, sub_zero] at h2
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hs₀t.le)
    (hv.mono (Icc_subset_Icc_left hs₀pos.le))
  have hm : 0 < v r₀ := hv0 r₀ ⟨hs₀pos.trans_le hr₀.1, hr₀.2⟩
  have hc : 0 < min (y / 2) (v r₀) := lt_min (by positivity) hm
  refine ⟨min (y / 2) (v r₀), hc, ?_⟩
  have hearly : ∀ s ∈ Icc (0 : ℝ) (min (δ / 2) (t / 2)),
      min (y / 2) (v r₀) ≤ RS.realTamed W (min (y / 2) (v r₀)) y s := by
    intro s hs
    have h1 := hz_ge _ hc s ⟨hs.1, hs.2.trans hs₀t.le⟩
    have h2 := (abs_lt.1 (hWs s hs)).2
    have h3 : min (y / 2) (v r₀) ≤ y / 2 := min_le_left _ _
    linarith
  have hlate : ∀ s ∈ Icc (min (δ / 2) (t / 2)) t, min (y / 2) (v r₀) ≤ v s := fun s hs =>
    (min_le_right _ _).trans (hmin hs)
  have hcross := no_cross hc hy ht hv hv0 hvi hveq (RS.continuousOn_realTamed hW hc ht y)
    (fun s hs => RS.realTamed_eq hW hc y hs.1) hearly hlate
  intro s hs
  by_cases hss : s ≤ min (δ / 2) (t / 2)
  · exact hearly s ⟨hs.1, hss⟩
  · exact (hlate s ⟨(not_le.1 hss).le, hs.2⟩).trans (hcross s hs).le

end IGBlueprint.Lib.N9_2Swal
