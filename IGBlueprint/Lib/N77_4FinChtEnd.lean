import IGBlueprint.Lib.N77_4FinChtBnd

/-!
# Node 77.4, chart: `StepEnds`

* `middle`: a compact piece of the disc without `M` is reached only at a distance from both sides of the strip;
* `one_side`: hence each side goes either to the circle or to `M`;
* the slope of the mean excludes the circle at the right side, and the circle must be reached somewhere.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N77_4Cht

open SupercriticalConformalCovariance (IsConformalBijection)

/-- Every point has a translate with imaginary part in a given period. -/
theorem exists_im (w : ℂ) : ∃ k : ℤ, (w + k * period).im ∈ Icc 0 (2 * π) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  refine ⟨-⌊w.im / (2 * π)⌋, ?_⟩
  have e : (w + ((-⌊w.im / (2 * π)⌋ : ℤ) : ℂ) * period).im = w.im - ⌊w.im / (2 * π)⌋ * (2 * π) := by
    simp [period, fullTurn]; ring
  have h1 := (le_div_iff₀ hpi).1 (Int.floor_le (w.im / (2 * π)))
  have h2 := (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one (w.im / (2 * π)))
  rw [e]
  constructor <;> linarith

theorem isOpen_strip (m : ℝ) : IsOpen (openStrip m) := isOpen_Ioo.preimage continuous_re

variable {M : Set ℂ} {m : ℝ} {G : ℂ → ℂ}

theorem middle (hM : Good M) (hG : IsConformalBijection G (openStrip m) (cov M))
    (hT : Equiv' G (openStrip m)) {N : Set ℂ} (hN : IsCompact N) (hNV : N ⊆ ball (0 : ℂ) 1 \ M) :
    ∃ δ > 0, ∀ z ∈ openStrip m, exp (-G z) ∈ N → δ ≤ z.re ∧ z.re ≤ m - δ := by
  rcases N.eq_empty_or_nonempty with rfl | hNn
  · exact ⟨1, one_pos, fun z _ h => h.elim⟩
  obtain ⟨n₀, hn₀, hmin⟩ := hN.exists_isMinOn hNn continuous_norm.continuousOn
  have hc0 : 0 < ‖n₀‖ := norm_pos_iff.2 fun h => (hNV hn₀).2 (h ▸ hM.zero)
  set C : Set ℂ := {w | exp (-w) ∈ N} ∩ (Icc 0 (-Real.log ‖n₀‖) ×ℂ Icc 0 (2 * π)) with hC
  have hCc : IsCompact C := (isCompact_Icc.reProdIm isCompact_Icc).inter_left
    (hN.isClosed.preimage (by fun_prop : Continuous fun w : ℂ => exp (-w)))
  have hCV : C ⊆ cov M := fun w hw => mem_cov.2 (hNV hw.1)
  have hi := InteractingSLE.isConformalBijection_invFunOn (isOpen_strip m) hG
  have hKc : IsCompact (invFunOn G (openStrip m) '' C) := hCc.image_of_continuousOn (hi.1.continuousOn.mono hCV)
  have hKs : invFunOn G (openStrip m) '' C ⊆ openStrip m := (hi.2.mapsTo.mono_left hCV).image_subset
  have hred : ∀ z ∈ openStrip m, exp (-G z) ∈ N → ∃ z' ∈ invFunOn G (openStrip m) '' C, z'.re = z.re := by
    intro z hz hzN
    obtain ⟨k, hk⟩ := exists_im (G z)
    have hz' : z + k * period ∈ openStrip m := col_strip m z _ (add_int_re z k).symm hz
    have he := equiv_int (col_strip m) hT hz k
    refine ⟨z + k * period, ⟨G z + k * period, ⟨?_, ?_, hk⟩, ?_⟩, add_int_re z k⟩
    · show exp _ ∈ N; rw [exp_neg_int]; exact hzN
    · show (G z + k * period).re ∈ Icc 0 (-Real.log ‖n₀‖)
      rw [add_int_re]
      refine ⟨(hG.2.mapsTo hz).1.le, ?_⟩
      have h1 : ‖n₀‖ ≤ ‖exp (-G z)‖ := hmin hzN
      rw [norm_exp_neg, ← Real.log_le_iff_le_exp hc0] at h1
      linarith
    · rw [← he]; exact hG.2.injOn.leftInvOn_invFunOn hz'
  rcases C.eq_empty_or_nonempty with hCe | hCn
  · refine ⟨1, one_pos, fun z hz h => ?_⟩
    obtain ⟨z', hz', -⟩ := hred z hz h
    rw [hCe, image_empty] at hz'; exact hz'.elim
  obtain ⟨a, ha, hamin⟩ := hKc.exists_isMinOn (hCn.image _) continuous_re.continuousOn
  obtain ⟨b, hb, hbmax⟩ := hKc.exists_isMaxOn (hCn.image _) continuous_re.continuousOn
  have ha0 := (hKs ha).1
  have hb0 := (hKs hb).2
  refine ⟨min a.re (m - b.re), lt_min ha0 (by linarith), fun z hz h => ?_⟩
  obtain ⟨z', hz', hre⟩ := hred z hz h
  have h1 : a.re ≤ z'.re := hamin hz'
  have h2 : z'.re ≤ b.re := hbmax hz'
  constructor
  · exact (min_le_left _ _).trans (by linarith)
  · have := min_le_right a.re (m - b.re); linarith

/-- On a piece of the strip which avoids the middle, one of the two alternatives holds throughout. -/
theorem one_side (hG : IsConformalBijection G (openStrip m) (cov M)) {r : ℝ} {O T : Set ℂ} (hO : IsOpen O)
    (hOr : ∀ v ∈ O, ‖v‖ < r) (hT : IsPreconnected T) (hTs : T ⊆ openStrip m)
    (hav : ∀ z ∈ T, exp (-G z) ∉ closedBall (0 : ℂ) r \ O) :
    (∀ z ∈ T, r < ‖exp (-G z)‖) ∨ ∀ z ∈ T, exp (-G z) ∈ O := by
  have hc : ContinuousOn (fun z => exp (-G z)) T := ((hG.1.continuousOn.mono hTs).neg).cexp
  rcases isPreconnected_iff_subset_of_disjoint.1 (hT.image _ hc) {v | r < ‖v‖} O
    (isOpen_lt continuous_const continuous_norm) hO (by
      rintro _ ⟨z, hz, rfl⟩
      by_cases h : r < ‖exp (-G z)‖
      · exact Or.inl h
      · refine Or.inr ?_
        by_contra h'
        exact hav z hz ⟨mem_closedBall_zero_iff.2 (not_lt.1 h), h'⟩)
    (eq_empty_of_forall_notMem fun v hv => lt_asymm hv.2.1 (hOr v hv.2.2)) with h | h
  · exact Or.inl fun z hz => h ⟨z, hz, rfl⟩
  · exact Or.inr fun z hz => h ⟨z, hz, rfl⟩

theorem two_ends (hM : Good M) (hm : 0 < m) (hG : IsConformalBijection G (openStrip m) (cov M))
    (hT : Equiv' G (openStrip m)) {r : ℝ} (hr : r < 1) {O : Set ℂ} (hO : IsOpen O) (hMO : M ⊆ O) :
    ∃ δ > 0, (∀ z ∈ openStrip m, z.re < δ → r < ‖exp (-G z)‖) ∧
      ∀ z ∈ openStrip m, m - δ < z.re → exp (-G z) ∈ O := by
  obtain ⟨r₀, ⟨hr00, hr01⟩, hr₀⟩ := hM.radius
  have hpi := Real.pi_pos
  set r' := max r (max r₀ (Real.exp (-(m / 2)))) with hr'
  have hr'1 : r' < 1 := max_lt hr (max_lt hr01 (Real.exp_lt_one_iff.2 (by linarith)))
  have hr'0 : r₀ ≤ r' := (le_max_left _ _).trans (le_max_right _ _)
  have hr'm : Real.exp (-(m / 2)) ≤ r' := (le_max_right _ _).trans (le_max_right _ _)
  have hr'p : 0 < r' := hr00.trans_le hr'0
  have hO'o : IsOpen (O ∩ ball 0 r₀) := hO.inter isOpen_ball
  have hO'r : ∀ v ∈ O ∩ ball (0 : ℂ) r₀, ‖v‖ < r' := fun v hv => (mem_ball_zero_iff.1 hv.2).trans_le hr'0
  obtain ⟨δ₀, hδ₀, hmid⟩ := middle hM hG hT (N := closedBall (0 : ℂ) r' \ (O ∩ ball 0 r₀))
    ((isCompact_closedBall _ _).diff hO'o)
    fun v hv => ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hv.1).trans_lt hr'1),
      fun hvM => hv.2 ⟨hMO hvM, mem_ball_zero_iff.2 (hr₀ v hvM)⟩⟩
  set δ := min δ₀ (m / 8) with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ (by linarith)
  have hδ1 : δ ≤ δ₀ := min_le_left _ _
  have hδ2 : δ ≤ m / 8 := min_le_right _ _
  have hL := one_side hG hO'o hO'r (T := {z | 0 < z.re} ∩ {z | z.re < δ})
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt δ)).isPreconnected
    (fun z hz => ⟨hz.1, by have : z.re < δ := hz.2
                           linarith⟩)
    (fun z hz h => by
      have h1 := (hmid z ⟨hz.1, by have : z.re < δ := hz.2
                                   linarith⟩ h).1
      have : z.re < δ := hz.2
      linarith)
  have hR := one_side hG hO'o hO'r (T := {z | m - δ < z.re} ∩ {z | z.re < m})
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt m)).isPreconnected
    (fun z hz => ⟨by have : m - δ < z.re := hz.1
                     linarith, hz.2⟩)
    (fun z hz h => by
      have : m - δ < z.re := hz.1
      have h1 := (hmid z ⟨by linarith, hz.2⟩ h).2
      linarith)
  -- the right side does not go to the circle
  have hR' : ∀ z ∈ {z : ℂ | m - δ < z.re} ∩ {z | z.re < m}, exp (-G z) ∈ O ∩ ball (0 : ℂ) r₀ := by
    refine hR.resolve_left fun h => ?_
    have hS : ∀ z : ℂ, z.re ∈ Icc (δ / 2) (m - δ / 2) → z ∈ openStrip m := fun z hz =>
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have h1 := mean_slope hG.1 hT (x₁ := δ / 2) (x₂ := m - δ / 2) (by linarith) hS
    have h2 : 0 ≤ mean G (δ / 2) := mean_nonneg fun z hz =>
      (hG.2.mapsTo (hS z (by rw [hz]; constructor <;> linarith))).1.le
    have h3 : mean G (m - δ / 2) ≤ 2 * π * (m / 2) := by
      refine mean_le (Q := openStrip m) hG.1.continuousOn (fun z hz => hS z (by rw [hz]; constructor <;> linarith)) fun z hz => ?_
      have h4 := h z ⟨by show m - δ < z.re; linarith, by show z.re < m; linarith⟩
      have h5 := hr'm.trans_lt h4
      rw [norm_exp_neg, Real.exp_lt_exp] at h5
      linarith
    nlinarith
  -- the left side does not go to `M`, since the circle is reached somewhere
  have hL' : ∀ z ∈ {z : ℂ | 0 < z.re} ∩ {z | z.re < δ}, r' < ‖exp (-G z)‖ := by
    refine hL.resolve_right fun h => ?_
    set Mid : Set ℂ := Icc (δ / 2) (m - δ / 2) ×ℂ Icc 0 (2 * π) with hMid
    have hMids : Mid ⊆ openStrip m := fun z hz => ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have hMidn : Mid.Nonempty := ⟨((m / 2 : ℝ) : ℂ), by
      constructor
      · show (((m / 2 : ℝ) : ℂ)).re ∈ Icc (δ / 2) (m - δ / 2); rw [ofReal_re]; constructor <;> linarith
      · show (((m / 2 : ℝ) : ℂ)).im ∈ Icc 0 (2 * π); rw [ofReal_im]; constructor <;> linarith⟩
    obtain ⟨p, hp, hpmin⟩ := (isCompact_Icc.reProdIm isCompact_Icc : IsCompact Mid).exists_isMinOn hMidn
      (continuous_re.comp_continuousOn (hG.1.continuousOn.mono hMids))
    have hp0 : 0 < (G p).re := (hG.2.mapsTo (hMids hp)).1
    have hlog : 0 < -Real.log r₀ := by linarith [Real.log_neg hr00 hr01]
    have hsmall : ∀ z : ℂ, z ∈ openStrip m → ‖exp (-G z)‖ < r₀ → -Real.log r₀ < (G z).re := fun z _ hz => by
      rw [norm_exp_neg, ← Real.lt_log_iff_exp_lt hr00] at hz; linarith
    have hlow : ∀ z ∈ openStrip m, min (G p).re (-Real.log r₀) ≤ (G z).re := by
      intro z hz
      by_cases h1 : z.re < δ
      · exact (min_le_right _ _).trans (hsmall z hz (mem_ball_zero_iff.1 (h z ⟨hz.1, h1⟩).2)).le
      by_cases h2 : m - δ < z.re
      · exact (min_le_right _ _).trans (hsmall z hz (mem_ball_zero_iff.1 (hR' z ⟨h2, hz.2⟩).2)).le
      · refine (min_le_left _ _).trans ?_
        obtain ⟨k, hk⟩ := exists_im z
        have h3 : (G p).re ≤ (G (z + k * period)).re := hpmin (a := z + k * period) ⟨by
          show (z + k * period).re ∈ Icc (δ / 2) (m - δ / 2)
          rw [add_int_re]; push Not at h1 h2; constructor <;> linarith, hk⟩
        rwa [equiv_int (col_strip m) hT hz, add_int_re] at h3
    set t : ℝ := min (G p).re (-Real.log r₀) / 2 with ht
    have hmin0 : 0 < min (G p).re (-Real.log r₀) := lt_min hp0 hlog
    have htc : ((t : ℝ) : ℂ) ∈ cov M := by
      refine ⟨by rw [ofReal_re]; linarith, fun hc => ?_⟩
      have h1 := hr₀ _ hc
      rw [norm_exp_neg, ofReal_re, ← Real.lt_log_iff_exp_lt hr00] at h1
      have := min_le_right (G p).re (-Real.log r₀)
      linarith
    obtain ⟨z, hz, hzt⟩ := hG.2.surjOn htc
    have := hlow z hz
    rw [hzt, ofReal_re] at this
    linarith
  exact ⟨δ, hδ0, fun z hz h => (le_max_left _ _).trans_lt (hL' z ⟨hz.1, h⟩), fun z hz h => (hR' z ⟨h, hz.2⟩).1⟩

theorem stepEnds : StepEnds := by
  intro M m G hM hm hG hT
  refine ⟨fun r hr => ?_, fun O hO hMO => ?_⟩
  · obtain ⟨δ, hδ, h, -⟩ := two_ends hM hm hG hT hr isOpen_univ (subset_univ _)
    exact ⟨δ, hδ, h⟩
  · obtain ⟨δ, hδ, -, h⟩ := two_ends hM hm hG hT zero_lt_one hO hMO
    exact ⟨δ, hδ, h⟩

end IGBlueprint.Lib.N77_4Cht
