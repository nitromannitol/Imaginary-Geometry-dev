import IGBlueprint.Lib.N27_1_BankPlace
import IGBlueprint.Lib.N27_1ChartIdent
import IGBlueprint.Lib.N4_5U
import IGBlueprint.Lib.N4_6PositiveReal
import IGBlueprint.Lib.N6_4FieldMob
import IGBlueprint.Lib.ArcTurn

/-! Node 27.1, piece 11c: a pair lift of a boundary chart is zero on the real line if its diagonal
values tend to zero. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem zero_mem_lidDisk {r : ℝ} (hr : 0 < r) : (0:ℂ) ∈ lidDisk r :=
  ⟨by show (0:ℝ) ≤ (0:ℂ).im; simp, mem_ball_self hr⟩

/-- Near a boundary point the difference quotients of a boundary chart have positive real part. -/
theorem quotient_re_pos {ρ : ℝ} (hρ : 0 < ρ) {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (halfDisk ρ))
    (hi : InjOn h (lidDisk ρ)) (hm : MapsTo h (halfDisk ρ) QuantumZipper.H)
    (hc : ContinuousOn h (lidDisk ρ)) (hreal : ∀ z ∈ lidDisk ρ, z.im = 0 → (h z).im = 0) :
    ∃ ε > 0, ε ≤ ρ ∧ ∀ z ∈ lidDisk ε, ∀ w ∈ lidDisk ε, z ≠ w →
      0 < ((h w - h z) / (w - z)).re := by
  have hHH : (QuantumZipper.Hbar ∩ ball (0:ℂ) ρ) = lidDisk ρ := rfl
  have hmem : ∀ z ∈ ball (0:ℂ) ρ, z.im = 0 → z ∈ lidDisk ρ := fun z hz h0 =>
    ⟨by show 0 ≤ z.im; rw [h0], hz⟩
  obtain ⟨G, hGd, hGi, hGe⟩ := N4_5U.exists_univalent_reflection (R := ρ) (ψ := h) hd
    (hi.mono (halfDisk_subset_lidDisk ρ)) hm hc (fun z hz h0 => hreal z (hmem z hz h0) h0)
  have hGe' : EqOn G h (lidDisk ρ) := hGe
  have hz0 : ((0:ℝ):ℂ) = 0 := Complex.ofReal_zero
  have hsub : ball (0:ℂ) ρ ∩ QuantumZipper.H ⊆ halfDisk ρ := fun z hz => ⟨hz.2, hz.1⟩
  obtain ⟨d, hd0, hdG⟩ := N4_6PositiveReal.reflected_deriv_positive (F := G) (x := 0) hρ
    (by rw [hz0]; exact hGd)
    (by
      rw [hz0]
      intro z hz h0
      rw [hGe' (hmem z hz h0)]
      exact hreal z (hmem z hz h0) h0)
    (by
      rw [hz0]
      intro z hz
      rw [hGe' (halfDisk_subset_lidDisk ρ (hsub hz))]
      exact hm (hsub hz))
    (by rw [hz0]; exact hGi.mono inter_subset_left)
  rw [hz0] at hdG
  have hstr : HasStrictDerivAt G (d:ℂ) 0 := by
    rw [← hdG]
    exact (hGd.analyticAt (ball_mem_nhds 0 hρ)).hasStrictDerivAt
  have hlit := hstr.hasStrictFDerivAt.isLittleO.def (half_pos hd0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hlit
  refine ⟨min ε ρ, lt_min hε hρ, min_le_right _ _, fun z hz w hw hzw => ?_⟩
  have hzρ : z ∈ lidDisk ρ := ⟨hz.1, ball_subset_ball (min_le_right _ _) hz.2⟩
  have hwρ : w ∈ lidDisk ρ := ⟨hw.1, ball_subset_ball (min_le_right _ _) hw.2⟩
  have hp : ((w, z) : ℂ × ℂ) ∈ ball ((0:ℂ), (0:ℂ)) ε := by
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_left _ _) hw.2, ball_subset_ball (min_le_left _ _) hz.2⟩
  have h1 : ‖h w - h z - (w - z) * d‖ ≤ d / 2 * ‖w - z‖ := by
    have h1' := hball _ hp
    simpa [hGe' hzρ, hGe' hwρ] using h1'
  have hwz : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
  have h2 : (h w - h z) / (w - z) = (d:ℂ) + (h w - h z - (w - z) * d) / (w - z) := by
    field_simp
    ring
  have h3 : ‖(h w - h z - (w - z) * d) / (w - z)‖ ≤ d / 2 := by
    rw [norm_div]
    exact (div_le_iff₀ (norm_pos_iff.2 hwz)).2 h1
  have h4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h3)).1
  rw [h2, Complex.add_re, Complex.ofReal_re]
  linarith

/-- The pair lift of a boundary chart is zero between the origin and near real points if its
diagonal values tend to zero there. -/
theorem real_pair_zero {ρ : ℝ} (hρ : 0 < ρ) {h : ℂ → ℂ} {Δ : ℂ → ℂ → ℝ} {D : ℂ → ℝ}
    (hd : DifferentiableOn ℂ h (halfDisk ρ))
    (hi : InjOn h (lidDisk ρ)) (hm : MapsTo h (halfDisk ρ) QuantumZipper.H)
    (hc : ContinuousOn h (lidDisk ρ)) (hreal : ∀ z ∈ lidDisk ρ, z.im = 0 → (h z).im = 0)
    (hΔ : PairLift (lidDisk ρ) h Δ)
    (hD : ∀ z ∈ halfDisk ρ, Tendsto (Δ z) (𝓝[≠] z) (𝓝 (D z)))
    (h0 : Tendsto D (𝓝[halfDisk ρ] 0) (𝓝 0)) :
    ∀ᶠ y : ℝ in 𝓝[≠] 0, Δ 0 y = 0 := by
  obtain ⟨ε, hε, hερ, hQ⟩ := quotient_re_pos hρ hd hi hm hc hreal
  have hlid : lidDisk ε ⊆ lidDisk ρ := fun z hz => ⟨hz.1, ball_subset_ball hερ hz.2⟩
  have hη : 0 < ε / 2 := half_pos hε
  -- a height at which the diagonal value is small
  have hup : Tendsto (fun t : ℝ => (t:ℂ) * Complex.I) (𝓝[>] 0) (𝓝[halfDisk ρ] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun t : ℝ => (t:ℂ) * Complex.I := by fun_prop
      simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
    · have h1 := lidDisk_push (r := ρ) (z := 0) (zero_mem_lidDisk hρ)
      filter_upwards [h1] with t ht
      simpa using ht
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, |D (t * Complex.I)| < 1 := by
    have h2 := (h0.comp hup).eventually (isOpen_ball.mem_nhds (mem_ball_self (x := (0:ℝ)) one_pos))
    filter_upwards [h2] with t ht
    simpa using ht
  obtain ⟨t₀, ht₀D, ht₀⟩ := (h1.and (Ioo_mem_nhdsGT hη)).exists
  have hyη : ∀ᶠ y : ℝ in 𝓝[≠] 0, |y| < ε / 2 := by
    have h2 : ∀ᶠ y : ℝ in 𝓝 0, |y| < ε / 2 := by
      have := continuous_abs.continuousAt (x := (0:ℝ)) |>.eventually
        (isOpen_Iio.mem_nhds (show |(0:ℝ)| ∈ Iio (ε/2) by simpa using hη))
      exact this
    exact h2.filter_mono nhdsWithin_le_nhds
  filter_upwards [hyη, self_mem_nhdsWithin] with y hy hy0
  have hy0' : y ≠ 0 := hy0
  -- the segment of pairs
  let z : ℝ × ℝ → ℂ := fun q => q.1 * Complex.I
  let w : ℝ × ℝ → ℂ := fun q => q.1 * Complex.I + q.2 * y
  let S : Set (ℝ × ℝ) := Ico 0 (ε/2) ×ˢ Ioc 0 1
  have hz : ∀ q ∈ S, z q ∈ lidDisk ε := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    refine ⟨?_, ?_⟩
    · show 0 ≤ ((t:ℂ) * Complex.I).im
      simpa using ht.1
    · rw [mem_ball_zero_iff]
      show ‖(t:ℂ) * Complex.I‖ < ε
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have := ht.2
      linarith
  have hw : ∀ q ∈ S, w q ∈ lidDisk ε := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    refine ⟨?_, ?_⟩
    · show 0 ≤ ((t:ℂ) * Complex.I + s * y).im
      simpa using ht.1
    · rw [mem_ball_zero_iff]
      show ‖(t:ℂ) * Complex.I + s * y‖ < ε
      have h2 : ‖(t:ℂ) * Complex.I‖ = t := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ht.1]
      have h3 : ‖(s:ℂ) * y‖ ≤ |y| := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hs.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hs.2
      have h4 := norm_add_le ((t:ℂ) * Complex.I) ((s:ℂ) * y)
      have h5 := ht.2
      linarith
  have hzw : ∀ q ∈ S, z q ≠ w q := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩ h2
    have h3 : (s:ℂ) * y = 0 := by
      have h4 : (t:ℂ) * Complex.I = t * Complex.I + s * y := h2
      exact left_eq_add.1 h4
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact hs.1.ne' (Complex.ofReal_eq_zero.1 h4)
    · exact hy0' (Complex.ofReal_eq_zero.1 h4)
  have hzc : Continuous z := by fun_prop
  have hwc : Continuous w := by fun_prop
  let Q : ℝ × ℝ → ℂ := fun q => (h (w q) - h (z q)) / (w q - z q)
  have hQp : ∀ q ∈ S, 0 < (Q q).re := fun q hq => hQ _ (hz q hq) _ (hw q hq) (hzw q hq)
  have hQc : ContinuousOn Q S :=
    ((hc.comp hwc.continuousOn fun q hq => hlid (hw q hq)).sub
      (hc.comp hzc.continuousOn fun q hq => hlid (hz q hq))).div
      (hwc.sub hzc).continuousOn fun q hq => sub_ne_zero.2 (hzw q hq).symm
  let δ : ℝ × ℝ → ℝ := fun q => Δ (z q) (w q) - Complex.arg (Q q)
  have hδc : ContinuousOn δ S := by
    refine ContinuousOn.sub ?_ ?_
    · exact hΔ.1.comp (f := fun q => (z q, w q)) (hzc.prodMk hwc).continuousOn
        fun q hq => ⟨hlid (hz q hq), hlid (hw q hq), hzw q hq⟩
    · intro q hq
      exact (Complex.continuousAt_arg (Or.inl (hQp q hq))).comp_continuousWithinAt (hQc q hq)
  have hδT : ∀ q ∈ S, ∃ n : ℤ, δ q = n * fullTurn := fun q hq => by
    have h2 := (hΔ.2 _ (hlid (hz q hq)) _ (hlid (hw q hq)) (hzw q hq)).1
    exact ArcTurn.argOf_sub h2 (N6_4.argOf_arg h2.1)
  have hSc : IsPreconnected S := ((convex_Ico 0 (ε/2)).prod (convex_Ioc 0 1)).isPreconnected
  have hconst : ∀ q ∈ S, ∀ q' ∈ S, δ q = δ q' := fun q hq q' hq' =>
    hSc.constant_of_mapsTo N4_5.isDiscrete_TT hδc (fun q'' hq'' => by
      obtain ⟨n, hn⟩ := hδT q'' hq''
      rw [hn]
      exact N4_5.mem_TT n) hq hq'
  -- a pair close to the diagonal
  have ht₀S : ∀ s ∈ Ioc (0:ℝ) 1, (t₀, s) ∈ S := fun s hs => ⟨⟨ht₀.1.le, ht₀.2⟩, hs⟩
  have ht₀h : (t₀:ℂ) * Complex.I ∈ halfDisk ρ := by
    have h2 := hlid (hz _ (ht₀S 1 ⟨one_pos, le_rfl⟩))
    refine ⟨?_, h2.2⟩
    show 0 < ((t₀:ℂ) * Complex.I).im
    simpa using ht₀.1
  have h2 : Tendsto (fun s : ℝ => w (t₀, s)) (𝓝[>] 0) (𝓝[≠] ((t₀:ℂ) * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Continuous fun s : ℝ => w (t₀, s) := hwc.comp (by fun_prop)
      have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have h5 : w (t₀, 0) = (t₀:ℂ) * Complex.I := by
        show (t₀:ℂ) * Complex.I + ((0:ℝ):ℂ) * y = _
        simp
      rwa [h5] at h4
    · filter_upwards [Ioc_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with s hs
      exact (hzw _ (ht₀S s hs)).symm
  have h3 := ((hD _ ht₀h).comp h2).eventually (isOpen_ball.mem_nhds
    (show D (t₀ * Complex.I) ∈ ball (0:ℝ) 1 by simpa using ht₀D))
  obtain ⟨s, hs1, hs⟩ := (h3.and (Ioc_mem_nhdsGT (one_pos : (0:ℝ) < 1))).exists
  have hs1' : |Δ (z (t₀, s)) (w (t₀, s))| < 1 := by
    have hs2 : dist (Δ (z (t₀, s)) (w (t₀, s))) 0 < 1 := hs1
    rwa [Real.dist_eq, sub_zero] at hs2
  have hzero : δ (t₀, s) = 0 := by
    obtain ⟨n, hn⟩ := hδT _ (ht₀S s hs)
    have h4 : |Complex.arg (Q (t₀, s))| ≤ π / 2 :=
      Complex.abs_arg_le_pi_div_two_iff.2 (hQp _ (ht₀S s hs)).le
    have h5 : |δ (t₀, s)| < 1 + π / 2 :=
      (abs_sub _ _).trans_lt (add_lt_add_of_lt_of_le hs1' h4)
    rw [hn] at h5 ⊢
    have h6 : n = 0 := by
      by_contra h7
      have h8 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs h7
      rw [abs_mul] at h5
      have h9 : |fullTurn| = 2 * π := abs_of_pos (by unfold fullTurn; positivity)
      rw [h9] at h5
      have h10 := mul_le_mul_of_nonneg_right h8 (by positivity : (0:ℝ) ≤ 2 * π)
      linarith [Real.pi_gt_three]
    simp [h6]
  -- the real pair
  have hrS : ((0:ℝ), (1:ℝ)) ∈ S := ⟨⟨le_rfl, hη⟩, one_pos, le_rfl⟩
  have h4 := hconst _ hrS _ (ht₀S s hs)
  rw [hzero] at h4
  have h5 : z (0, 1) = 0 := by show ((0:ℝ):ℂ) * Complex.I = 0; simp
  have h6 : w (0, 1) = y := by show ((0:ℝ):ℂ) * Complex.I + ((1:ℝ):ℂ) * y = y; simp
  have h7 : Complex.arg (Q (0, 1)) = 0 := by
    refine Complex.arg_eq_zero_iff.2 ⟨(hQp _ hrS).le, ?_⟩
    have h8 : (h (w (0,1))).im = 0 := hreal _ (hlid (hw _ hrS)) (by rw [h6]; simp)
    have h9 : (h (z (0,1))).im = 0 := hreal _ (hlid (hz _ hrS)) (by rw [h5]; simp)
    show ((h (w (0,1)) - h (z (0,1))) / (w (0,1) - z (0,1))).im = 0
    rw [show w (0,1) - z (0,1) = (y:ℂ) by rw [h5, h6, sub_zero], Complex.div_ofReal_im,
      Complex.sub_im, h8, h9, sub_zero, zero_div]
  have h8 : Δ (z (0,1)) (w (0,1)) - Complex.arg (Q (0,1)) = 0 := h4
  rwa [h7, sub_zero, h5, h6] at h8

end IGBlueprint.Lib.N27_1
