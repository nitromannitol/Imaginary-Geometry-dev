import IGBlueprint.Lib.N27_3FinPairDef
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N27_1FinLan
import IGBlueprint.Lib.N27_4FinTurn

/-!
# Node 27.3, piece K4: secants of an arc from the tip, read in a tip chart

`Tip.log_read'`: a log path which runs from the tip through a tip chart is the log chart along the arc.
`secant_split`: its normalized secant is the secant of the arc plus the argument of the divided difference
of the log chart. `turn_diag`: a pair lift with a given diagonal is the continuous pair argument up to one
number of turns. `strip_turn`: on a stretch on which the log path turns by less than `π` the correction
`expTurn` is continuous.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3K4

open IGBlueprint IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im
open IGBlueprint.Lib.N27_3Fin (Tip)

/-- An arc in the coordinate of a tip chart, read by a log path. -/
structure Arc (K : Set ℂ) (o : Opening) (G : ℂ → ℂ) (I : Set ℝ) (v q : ℝ → ℂ) (s₀ s₁ : ℝ) : Prop where
  log : LogArc I v
  lt : s₀ < s₁
  mem : s₁ ∈ I
  past : ∀ u ≤ s₀, Complex.exp (v u) ∈ K
  tip : Tendsto (Lg (capOf K) (mapOf K)) (𝓝[H] (o.a.w : ℂ)) (𝓝 (v s₀))
  cont : ContinuousOn q (Icc s₀ s₁)
  inj : InjOn q (Icc s₀ s₁)
  zero : q s₀ = 0
  up : ∀ t ∈ Ioc s₀ s₁, q t ∈ H
  read : ∀ t ∈ Ioc s₀ s₁, Complex.exp (v t) = phys K o (G (q t))

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} {I : Set ℝ} {v q : ℝ → ℂ}
  {s₀ s₁ : ℝ}

theorem Arc.sub (R : Arc K o G I v q s₀ s₁) : Icc s₀ s₁ ⊆ I := fun _ ht => R.log.low _ R.mem ht.2

theorem Arc.lim (R : Arc K o G I v q s₀ s₁) : Tendsto q (𝓝[>] s₀) (𝓝[H] 0) := by
  have hm : Ioc s₀ s₁ ∈ 𝓝[>] s₀ := Ioc_mem_nhdsGT R.lt
  refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset hm R.up⟩
  have := (R.cont s₀ ⟨le_rfl, R.lt.le⟩).tendsto
  rw [R.zero] at this
  exact this.mono_left (nhdsWithin_le_iff.2 (mem_of_superset hm Ioc_subset_Icc_self))

/-- The log path is the log chart along the arc. -/
theorem log_read (C : Tip K o G k₀ δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) (R : Arc K o G I v q s₀ s₁) :
    ∀ t ∈ Ioc s₀ s₁, v t = phiL K ℓ₁ (q t) := by
  have hφc := (C.phiL_diff L).continuousOn
  have hqc : ContinuousOn q (Ioc s₀ s₁) := R.cont.mono Ioc_subset_Icc_self
  have hexp : ∀ t ∈ Ioc s₀ s₁, Complex.exp (v t - phiL K ℓ₁ (q t)) = 1 := fun t ht => by
    rw [Complex.exp_sub, C.exp_phiL L (R.up t ht), ← R.read t ht, div_self (Complex.exp_ne_zero _)]
  have hint : ∀ t ∈ Ioc s₀ s₁, ∃ j : ℤ, v t - phiL K ℓ₁ (q t) = j * (2 * π * Complex.I) := fun t ht =>
    Complex.exp_eq_one_iff.1 (hexp t ht)
  have hc : ContinuousOn (fun t => v t - phiL K ℓ₁ (q t)) (Ioc s₀ s₁) :=
    (R.log.cont.mono fun t ht => R.sub (Ioc_subset_Icc_self ht)).sub (hφc.comp hqc R.up)
  have hτmem : Ioc s₀ s₁ ∈ 𝓝[>] s₀ := Ioc_mem_nhdsGT R.lt
  have hzet : Tendsto (zet ℓ₁) (𝓝[H] 0) (𝓝[H] (o.a.w : ℂ)) := by
    have hz0 : zet ℓ₁ 0 = (o.a.w : ℂ) := by
      unfold zet; rw [L.n1]; linear_combination (-(o.a.w : ℂ)) * Complex.I_sq
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => C.zet_mem L hz⟩
    have := (contAt_S0 L.zet_diff (zero_mem_S0 C.chart.pos)).tendsto
    rw [hz0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t => v t - phiL K ℓ₁ (q t)) (𝓝[>] s₀) (𝓝 0) := by
    have h1 : Tendsto v (𝓝[>] s₀) (𝓝 (v s₀)) :=
      ((R.log.cont.continuousAt (R.log.op.mem_nhds (R.sub ⟨le_rfl, R.lt.le⟩))).tendsto).mono_left
        nhdsWithin_le_nhds
    have := h1.sub ((R.tip.comp hzet).comp R.lim)
    rwa [sub_self] at this
  have hs := fun (a c : ℝ) (ha : a ∈ Ioc s₀ s₁) (hc' : c ∈ Ioc s₀ s₁) =>
    connected_turn_constant (x := a) (y := c) (convex_Ioc s₀ s₁).isPreconnected
    (Complex.continuous_im.comp_continuousOn hc) (fun t ht => by
      obtain ⟨j, hj⟩ := hint t ht
      refine ⟨j, ?_⟩
      show (v t - phiL K ℓ₁ (q t)).im = _
      rw [hj]; simp [fullTurn]) ha hc'
  intro t ht
  have h2 : (v t - phiL K ℓ₁ (q t)).im = 0 := by
    have h3 := (Complex.continuous_im.tendsto _).comp hlim
    rw [Complex.zero_im] at h3
    exact tendsto_nhds_unique (tendsto_const_nhds (x := (v t - phiL K ℓ₁ (q t)).im))
      (h3.congr' (by
        filter_upwards [hτmem] with u hu
        exact hs u t hu ht))
  have h3 : (v t - phiL K ℓ₁ (q t)).re = 0 := by
    have := congrArg norm (hexp t ht)
    rwa [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at this
  exact sub_eq_zero.1 (Complex.ext h3 h2)

theorem dom_conv (s₀ s₁ : ℝ) : Convex ℝ (secantDomain (Ioc s₀ s₁)) := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_Ioc _ _ hp.1 hq.1 ha hb hab, convex_Ioc _ _ hp.2.1 hq.2.1 ha hb hab, ?_⟩
  have h1 := hp.2.2
  have h2 := hq.2.2
  show a * p.1 + b * q.1 < a * p.2 + b * q.2
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this; linarith
  · nlinarith [mul_le_mul_of_nonneg_left h2.le hb]

/-- **The secant of the log path splits.** -/
theorem secant_split (C : Tip K o G k₀ δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) (R : Arc K o G I v q s₀ s₁)
    {Λ : ℂ × ℂ → ℝ} (hΛc : ContinuousOn Λ (H ×ˢ H))
    (hΛa : ∀ p ∈ (H ×ˢ H : Set (ℂ × ℂ)), ArgOf (Λ p) (N4_2.dd (phiL K ℓ₁) p.1 p.2))
    (hΛt : ∀ w ∈ Ioc s₀ s₁, Tendsto (fun z => Λ (z, q w)) (𝓝[H] 0) (𝓝 (logSecants I v s₀ w - (q w).arg)))
    {A : ℝ → ℝ → ℝ} (hA : liftedSecants (Icc s₀ s₁) q A) (hA0 : ∀ w ∈ Ioc s₀ s₁, A s₀ w = (q w).arg)
    {r w : ℝ} (hr : r ∈ Ioc s₀ s₁) (hw : w ∈ Ioc s₀ s₁) (hrw : r < w) :
    logSecants I v r w = Λ (q r, q w) + A r w := by
  have hlog := log_read C L R
  have hqc : ContinuousOn q (Ioc s₀ s₁) := R.cont.mono Ioc_subset_Icc_self
  set T := secantDomain (Ioc s₀ s₁) with hT
  have hTs : T ⊆ secantDomain I := fun p hp =>
    ⟨R.sub (Ioc_subset_Icc_self hp.1), R.sub (Ioc_subset_Icc_self hp.2.1), hp.2.2⟩
  have hTi : T ⊆ secantDomain (Icc s₀ s₁) := fun p hp =>
    ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2.1, hp.2.2⟩
  let R₀ : ℝ × ℝ → ℝ := fun p => Λ (q p.1, q p.2) + A p.1 p.2
  have hRc : ContinuousOn R₀ T := by
    refine ContinuousOn.add (hΛc.comp (f := fun p : ℝ × ℝ => (q p.1, q p.2))
      ((hqc.comp continuousOn_fst fun p hp => hp.1).prodMk (hqc.comp continuousOn_snd fun p hp => hp.2.1))
      fun p hp => ⟨R.up _ hp.1, R.up _ hp.2.1⟩) (hA.1.mono hTi)
  have hRa : ∀ p ∈ T, ArgOf (R₀ p) (v p.2 - v p.1) := by
    intro p hp
    have h4 := N27_2.arg_mul (hΛa (q p.1, q p.2) ⟨R.up _ hp.1, R.up _ hp.2.1⟩) (hA.2 p (hTi hp))
    have hne : q p.1 ≠ q p.2 := fun h => hp.2.2.ne
      (R.inj (Ioc_subset_Icc_self hp.1) (Ioc_subset_Icc_self hp.2.1) h)
    have e : N4_2.dd (phiL K ℓ₁) (q p.1) (q p.2) * (q p.2 - q p.1) = v p.2 - v p.1 := by
      rw [hlog _ hp.1, hlog _ hp.2.1]
      unfold N4_2.dd
      rw [ite_eq_right hne]
      have := sub_ne_zero.2 hne
      field_simp; ring
    rw [e] at h4
    exact h4
  have hSec := R.log.spec.1
  have hdc : ContinuousOn (fun p : ℝ × ℝ => logSecants I v p.1 p.2 - R₀ p) T := (hSec.1.mono hTs).sub hRc
  have hint : ∀ p ∈ T, ∃ j : ℤ, logSecants I v p.1 p.2 - R₀ p = j * fullTurn := fun p hp =>
    N27_1Fin.argOf_diff (hSec.2 p (hTs hp)) (hRa p hp)
  have hτmem : Ioo s₀ w ∈ 𝓝[>] s₀ := Ioo_mem_nhdsGT hw.1
  have h1 : Tendsto (fun u => logSecants I v u w) (𝓝[>] s₀) (𝓝 (logSecants I v s₀ w)) := by
    have h2 : ContinuousAt (Function.uncurry (logSecants I v)) (s₀, w) :=
      hSec.1.continuousAt (R.log.dom_open.mem_nhds
        ⟨R.sub ⟨le_rfl, R.lt.le⟩, R.sub (Ioc_subset_Icc_self hw), hw.1⟩)
    exact (h2.tendsto.comp ((by fun_prop : Continuous fun u : ℝ => (u, w)).tendsto s₀)).mono_left
      nhdsWithin_le_nhds
  have h3 := (hΛt w hw).comp R.lim
  have h4 : Tendsto (fun u => A u w) (𝓝[>] s₀) (𝓝 (q w).arg) := by
    rw [← hA0 w hw]
    have h5 : ContinuousWithinAt (Function.uncurry A) (secantDomain (Icc s₀ s₁)) (s₀, w) :=
      hA.1 _ ⟨⟨le_rfl, R.lt.le⟩, Ioc_subset_Icc_self hw, hw.1⟩
    refine Tendsto.comp (g := Function.uncurry A) (f := fun u : ℝ => (u, w)) h5.tendsto
      (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((by fun_prop : Continuous fun u : ℝ => (u, w)).tendsto s₀).mono_left nhdsWithin_le_nhds
    · filter_upwards [hτmem] with u hu
      exact ⟨⟨hu.1.le, hu.2.le.trans hw.2⟩, Ioc_subset_Icc_self hw, hu.2⟩
  have h5 : Tendsto (fun u => logSecants I v u w - R₀ (u, w)) (𝓝[>] s₀) (𝓝 0) := by
    have := h1.sub (h3.add h4)
    rwa [sub_add_cancel, sub_self] at this
  have h6 : logSecants I v r w - R₀ (r, w) = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds (x := logSecants I v r w - R₀ (r, w))) (h5.congr' ?_)
    filter_upwards [hτmem] with u hu
    exact connected_turn_constant (dom_conv s₀ s₁).isPreconnected hdc hint
      (x := (u, w)) (y := (r, w)) ⟨⟨hu.1, hu.2.le.trans hw.2⟩, hw, hu.2⟩ ⟨hr, hw, hrw⟩
  exact sub_eq_zero.1 h6

/-- **A pair lift with a given diagonal.** -/
theorem turn_diag {f : ℂ → ℂ} {a b : ℂ → ℝ} {t : ℂ → ℂ → ℝ} {Λ : ℂ × ℂ → ℝ} {m : ℤ}
    (hc : ContinuousOn Λ (H ×ˢ H)) (hl : ∀ p ∈ (H ×ˢ H : Set (ℂ × ℂ)), ArgOf (Λ p) (N4_2.dd f p.1 p.2))
    (hd : ∀ z ∈ H, Λ (z, z) = a z) (ht : PairLift H f t) (htd : ∀ z ∈ H, Tendsto (t z) (𝓝[≠] z) (𝓝 (b z)))
    (hab : ∀ z ∈ H, a z = b z + m * fullTurn) {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) (hzw : z ≠ w) :
    Λ (z, w) = t z w + m * fullTurn := by
  have hc' : ContinuousOn (fun w => Λ (z, w) - t z w) (H \ {z}) := by
    refine ContinuousOn.sub ?_ ?_
    · exact hc.comp (f := fun w : ℂ => (z, w)) (by fun_prop) fun w hw => ⟨hz, hw.1⟩
    · exact ht.1.comp (f := fun w : ℂ => (z, w)) (by fun_prop) fun w hw => ⟨hz, hw.1, fun h => hw.2 h.symm⟩
  have hint : ∀ w ∈ H \ {z}, ∃ j : ℤ, Λ (z, w) - t z w = j * fullTurn := fun w hw => by
    have hne : z ≠ w := fun h => hw.2 h.symm
    refine N27_1Fin.argOf_diff (hl (z, w) ⟨hz, hw.1⟩) ?_
    have h1 := (ht.2 z hz w hw.1 hne).1
    have e : N4_2.dd f z w = (f w - f z) / (w - z) := by
      unfold N4_2.dd
      rw [ite_eq_right hne, ← neg_sub (f w), ← neg_sub w, neg_div_neg_eq]
    rw [e]; exact h1
  have h1 : Tendsto (fun w => Λ (z, w) - t z w) (𝓝[≠] z) (𝓝 (a z - b z)) := by
    refine Tendsto.sub ?_ (htd z hz)
    have h2 : ContinuousAt Λ (z, z) := hc.continuousAt ((isOpen_H.prod isOpen_H).mem_nhds ⟨hz, hz⟩)
    have h3 := h2.tendsto.comp ((by fun_prop : Continuous fun w : ℂ => (z, w)).tendsto z)
    rw [hd z hz] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have h2 : Λ (z, w) - t z w = a z - b z := by
    refine tendsto_nhds_unique (tendsto_const_nhds (x := Λ (z, w) - t z w)) (h1.congr' ?_)
    have h3 : H ∈ 𝓝[≠] z := mem_nhdsWithin_of_mem_nhds (isOpen_H.mem_nhds hz)
    filter_upwards [h3, self_mem_nhdsWithin] with u hu hu'
    exact connected_turn_constant (N27_4Fin.punctured isOpen_H convex_H.isPreconnected hz) hc' hint ⟨hu, hu'⟩ ⟨hw, fun h => hzw h.symm⟩
  rw [hab z hz] at h2
  linarith

/-- The exponential slope is off the negative axis for steps in the strip. -/
theorem slope_slit {d : ℂ} (hd : |d.im| < π) : N4_2.dd Complex.exp d 0 ∈ Complex.slitPlane := by
  by_cases h0 : d = 0
  · subst h0; rw [dd_self]; simp
  by_contra h
  have hnm := h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  set s := N4_2.dd Complex.exp d 0 with hs
  have hs' : s = (s.re : ℂ) := Complex.ext rfl (by simp [h.2])
  have h1 : Complex.exp d - 1 = s.re * d := by
    rw [← hs', hs]; unfold N4_2.dd; rw [ite_eq_right h0, Complex.exp_zero, sub_zero]
    field_simp
  have h2 : Real.exp d.re * Real.sin d.im = s.re * d.im := by
    have := congrArg Complex.im h1
    simpa [Complex.exp_im] using this
  have h3 : Real.exp d.re * Real.cos d.im - 1 = s.re * d.re := by
    have := congrArg Complex.re h1
    simpa [Complex.exp_re] using this
  have h4 := abs_lt.1 hd
  have h5 := Real.exp_pos d.re
  rcases lt_trichotomy d.im 0 with h6 | h6 | h6
  · have h7 := Real.sin_neg_of_neg_of_neg_pi_lt h6 h4.1
    have h8 := mul_neg_of_pos_of_neg h5 h7
    nlinarith [h.1]
  · rw [h6, Real.cos_zero, mul_one] at h3
    have hre : d.re ≠ 0 := fun h9 => h0 (Complex.ext h9 h6)
    rcases lt_or_gt_of_ne hre with h9 | h9
    · have := Real.exp_lt_one_iff.2 h9
      nlinarith [h.1]
    · have := Real.one_lt_exp_iff.2 h9
      nlinarith [h.1]
  · have h7 := Real.sin_pos_of_pos_of_lt_pi h6 h4.2
    have h8 := mul_pos h5 h7
    nlinarith [h.1]

/-- **The correction `expTurn` along a stretch in the strip.** `Λ` is the pair argument of the log chart,
`M` the one of the physical chart. -/
theorem strip_turn (C : Tip K o G k₀ δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) (R : Arc K o G I v q s₀ s₁)
    {Λ M : ℂ × ℂ → ℝ} (hΛc : ContinuousOn Λ (H ×ˢ H))
    (hΛa : ∀ p ∈ (H ×ˢ H : Set (ℂ × ℂ)), ArgOf (Λ p) (N4_2.dd (phiL K ℓ₁) p.1 p.2))
    (hΛd : ∀ z ∈ H, Λ (z, z) = aC K ℓ₁ ℓ₂ ℓ₃ z - (phiL K ℓ₁ z).im) (hMc : ContinuousOn M (H ×ˢ H))
    (hMa : ∀ p ∈ (H ×ˢ H : Set (ℂ × ℂ)), ArgOf (M p) (N4_2.dd (fun u => phys K o (G u)) p.1 p.2))
    (hMd : ∀ z ∈ H, M (z, z) = aC K ℓ₁ ℓ₂ ℓ₃ z) {J : Set ℝ} (hJ : Convex ℝ J) (hJs : J ⊆ Ioc s₀ s₁)
    (hstrip : ∀ r ∈ J, ∀ w ∈ J, |(v w - v r).im| < π) {r w : ℝ} (hr : r ∈ J) (hw : w ∈ J) :
    M (q r, q w) = Λ (q r, q w) + expTurn (v r) (v w) := by
  have hlog := log_read C L R
  have hφd := C.phiL_diff L
  have hqc : ContinuousOn q J := R.cont.mono (hJs.trans Ioc_subset_Icc_self)
  have hvc : ContinuousOn v J := R.log.cont.mono fun t ht => R.sub (Ioc_subset_Icc_self (hJs ht))
  have hq2 : ContinuousOn (fun p : ℝ × ℝ => (q p.1, q p.2)) (J ×ˢ J) :=
    (hqc.comp continuousOn_fst fun p hp => hp.1).prodMk (hqc.comp continuousOn_snd fun p hp => hp.2)
  have hqm : MapsTo (fun p : ℝ × ℝ => (q p.1, q p.2)) (J ×ˢ J) (H ×ˢ H) := fun p hp =>
    ⟨R.up _ (hJs hp.1), R.up _ (hJs hp.2)⟩
  let N : ℝ × ℝ → ℝ := fun p => Λ (q p.1, q p.2) + expTurn (v p.1) (v p.2)
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => v p.1) (J ×ˢ J) := hvc.comp continuousOn_fst fun p hp => hp.1
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => v p.2) (J ×ˢ J) := hvc.comp continuousOn_snd fun p hp => hp.2
  have hNc : ContinuousOn N (J ×ˢ J) := by
    refine (hΛc.comp hq2 hqm).add ?_
    have e : (fun p : ℝ × ℝ => expTurn (v p.1) (v p.2)) = fun p =>
        (v p.1).im + (N4_2.dd Complex.exp (v p.2 - v p.1) 0).arg := funext fun p => expTurn_eq _ _
    rw [e]
    refine (Complex.continuous_im.comp_continuousOn hc1).add ?_
    have h1 : ContinuousOn (fun p : ℝ × ℝ => N4_2.dd Complex.exp (v p.2 - v p.1) 0) (J ×ˢ J) :=
      (N4_2.continuousOn_dd isOpen_univ Complex.differentiable_exp.differentiableOn).comp
        (f := fun p : ℝ × ℝ => (v p.2 - v p.1, (0 : ℂ)))
        ((hc2.sub hc1).prodMk continuousOn_const) fun p _ => ⟨mem_univ _, mem_univ _⟩
    exact Complex.continuousOn_arg.comp h1 fun p hp => slope_slit (hstrip _ hp.1 _ hp.2)
  have hNa : ∀ p ∈ (J ×ˢ J : Set (ℝ × ℝ)),
      ArgOf (N p) (N4_2.dd (fun u => phys K o (G u)) (q p.1) (q p.2)) := by
    intro p hp
    have hH : (q p.1, q p.2) ∈ (H ×ˢ H : Set (ℂ × ℂ)) := hqm hp
    have h1 := argOf_product (hΛa _ hH) (argOf_product (argOf_exp_im (v p.1))
      (N27_1Fin.argOf_arg (w := N4_2.dd Complex.exp (v p.2 - v p.1) 0)
        (Complex.slitPlane_ne_zero (slope_slit (hstrip _ hp.1 _ hp.2)))))
    have e : N p = Λ (q p.1, q p.2) + ((v p.1).im + (N4_2.dd Complex.exp (v p.2 - v p.1) 0).arg) := by
      show Λ _ + expTurn _ _ = _; rw [expTurn_eq]
    rw [e]
    dsimp only at h1
    convert h1 using 1
    rw [← dd_exp, hlog _ (hJs hp.1), hlog _ (hJs hp.2)]
    by_cases he : q p.1 = q p.2
    · rw [he, dd_self, dd_self, dd_self]
      have h2 := ((hφd.differentiableAt (isOpen_H.mem_nhds hH.2)).hasDerivAt).cexp
      have h3 := (h2.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_H.mem_nhds hH.2)
        fun u hu => (C.exp_phiL L hu).symm)).deriv
      rw [h3]; simp [mul_comm]
    · have hne : phiL K ℓ₁ (q p.1) ≠ phiL K ℓ₁ (q p.2) := (C.phiL_inj L).ne hH.1 hH.2 he
      unfold N4_2.dd
      rw [ite_eq_right he, ite_eq_right he, ite_eq_right hne]
      show (phys K o (G (q p.1)) - phys K o (G (q p.2))) / _ = _
      rw [← C.exp_phiL L hH.1, ← C.exp_phiL L hH.2]
      field_simp [sub_ne_zero.2 hne, sub_ne_zero.2 he]
  have h1 := connected_turn_constant (hJ.prod hJ).isPreconnected ((hMc.comp hq2 hqm).sub hNc)
    (fun p hp => N27_1Fin.argOf_diff (hMa _ (hqm hp)) (hNa p hp)) (x := (r, w)) (y := (r, r))
    ⟨hr, hw⟩ ⟨hr, hr⟩
  have h2 : N (r, r) = M (q r, q r) := by
    show Λ (q r, q r) + expTurn (v r) (v r) = _
    rw [hΛd _ (R.up _ (hJs hr)), hMd _ (R.up _ (hJs hr)), expTurn_eq, sub_self, dd_self,
      ← hlog _ (hJs hr)]
    simp
  have h3 : M (q r, q w) - N (r, w) = M (q r, q r) - N (r, r) := h1
  rw [h2, sub_self] at h3
  exact sub_eq_zero.1 h3

/-- **The projected secants near one time.** `b` is the diagonal of the pair lift `t` of the chart. -/
theorem arg_near (C : Tip K o G k₀ δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) (R : Arc K o G I v q s₀ s₁)
    {A : ℝ → ℝ → ℝ} (hA : liftedSecants (Icc s₀ s₁) q A) (hA0 : ∀ w ∈ Ioc s₀ s₁, A s₀ w = (q w).arg)
    {b : ℂ → ℝ} {t : ℂ → ℂ → ℝ} {m : ℤ} (ht : PairLift H (fun u => phys K o (G u)) t)
    (htd : ∀ z ∈ H, Tendsto (t z) (𝓝[≠] z) (𝓝 (b z)))
    (hab : ∀ z ∈ H, aC K ℓ₁ ℓ₂ ℓ₃ z = b z + m * fullTurn) :
    ∀ r ∈ Ioc s₀ s₁, ∀ᶠ p in 𝓝 (r, r), p.1 ∈ Ioc s₀ s₁ → p.2 ∈ Ioc s₀ s₁ → p.1 < p.2 →
      logSecants I v p.1 p.2 + expTurn (v p.1) (v p.2) = A p.1 p.2 + t (q p.1) (q p.2) + m * fullTurn := by
  obtain ⟨Λ, hΛc, hΛa, hΛd, hΛt⟩ := C.pair L
  obtain ⟨M, hMc, hMa, hMd⟩ := exists_pair isOpen_H convex_H ⟨Complex.I, by rw [mem_H]; simp⟩
    C.phys_diff C.phys_inj (C.aC_lift L).1 (C.aC_lift L).2
  intro r hr
  have hvr : ContinuousAt v r := R.log.cont.continuousAt (R.log.op.mem_nhds (R.sub (Ioc_subset_Icc_self hr)))
  obtain ⟨ε, hε, hb⟩ := Metric.continuousAt_iff.1 hvr 1 one_pos
  filter_upwards [(Metric.ball_mem_nhds (r, r) hε)] with p hp h1 h2 h12
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
  have hs := strip_turn C L R hΛc hΛa hΛd hMc hMa hMd (J := Ioc s₀ s₁ ∩ ball r ε)
    ((convex_Ioc _ _).inter (convex_ball _ _)) inter_subset_left (fun x hx y hy => by
      have e1 := hb (mem_ball.1 hx.2)
      have e2 := hb (mem_ball.1 hy.2)
      have e3 : ‖v y - v x‖ < 2 := by
        calc ‖v y - v x‖ = dist (v y) (v x) := (dist_eq_norm _ _).symm
          _ ≤ dist (v y) (v r) + dist (v x) (v r) := dist_triangle_right _ _ _
          _ < 2 := by linarith
      exact (Complex.abs_im_le_norm _).trans_lt (e3.trans (by linarith [Real.pi_gt_three])))
    ⟨h1, hp.1⟩ ⟨h2, hp.2⟩
  have hsp := secant_split C L R hΛc hΛa (fun w hw => hΛt R.log (R.sub (Ioc_subset_Icc_self hw)) hw.1 R.past
    R.tip (q w) (R.up w hw) (log_read C L R w hw)) hA hA0 h1 h2 h12
  have hne : q p.1 ≠ q p.2 := fun h => h12.ne
    (R.inj (Ioc_subset_Icc_self h1) (Ioc_subset_Icc_self h2) h)
  have htu := turn_diag hMc hMa hMd ht htd hab (R.up _ h1) (R.up _ h2) hne
  rw [hsp]; linarith

end IGBlueprint.Lib.N27_3K4
