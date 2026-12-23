import IGBlueprint.DiskWindow

/-! # 46.1, piece D: what a local disk chart at a real slit point gives

A chart `φ` of a half disk into the unit disk, real on the circle and injective, lifts along the
real axis to an increasing angle; and two such charts at different real points of an injective
curve cannot meet in one boundary point. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate

namespace IGBlueprint.Lib.N46_1

open IGBlueprint
open QuantumZipper (H)

structure DiskPiece (φ : ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  diff : DifferentiableOn ℂ φ (Metric.ball 0 r)
  inj : InjOn φ (Metric.ball 0 r)
  real : ∀ w ∈ Metric.ball (0 : ℂ) r, w.im = 0 → ‖φ w‖ = 1
  upper : ∀ w ∈ Metric.ball (0 : ℂ) r, 0 < w.im → ‖φ w‖ < 1

theorem ofReal_mem_ball {r x : ℝ} (hx : x ∈ Ioo (-r) r) : (x : ℂ) ∈ Metric.ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact hx

/-- The angle of a disk chart along the real axis is increasing. -/
theorem circle_lift {φ : ℂ → ℂ} {r : ℝ} (h : DiskPiece φ r) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioo (-r) r) ∧ StrictMonoOn g (Ioo (-r) r) ∧
      ∀ x ∈ Ioo (-r) r, Complex.exp (Complex.I * (g x : ℂ)) = φ x := by
  set J := Ioo (-r) r with hJ
  have h0J : (0 : ℝ) ∈ J := ⟨by linarith [h.pos], h.pos⟩
  have hmem : ∀ x ∈ J, (x : ℂ) ∈ Metric.ball (0 : ℂ) r := fun x hx => ofReal_mem_ball hx
  have hn : ∀ x ∈ J, ‖φ x‖ = 1 := fun x hx => h.real _ (hmem x hx) (Complex.ofReal_im x)
  have hne : ∀ x ∈ J, φ x ≠ 0 := fun x hx h0 => by
    have := hn x hx
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hdAt : ∀ x ∈ J, DifferentiableAt ℂ φ (x : ℂ) := fun x hx =>
    h.diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hmem x hx))
  have hd : ∀ x ∈ J, HasDerivAt (fun t : ℝ => φ t) (deriv φ x) x := fun x hx =>
    (hdAt x hx).hasDerivAt.comp_ofReal
  set D : ℝ → ℂ := fun t => deriv φ t / φ t with hD
  have hDc : ContinuousOn D J := by
    have h1 : ContinuousOn (deriv φ) (Metric.ball 0 r) :=
      (h.diff.deriv Metric.isOpen_ball).continuousOn
    refine ContinuousOn.div ?_ ?_ hne
    · exact h1.comp Complex.continuous_ofReal.continuousOn hmem
    · exact h.diff.continuousOn.comp Complex.continuous_ofReal.continuousOn hmem
  have him : ∀ x ∈ J, 0 ≤ (D x).im := by
    intro x hx
    have hin : HasDerivAt (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) Complex.I 0 := by
      simpa using
        (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).const_add (x : ℂ)
    have h0 : (x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = x := by simp
    have hφ : HasDerivAt (fun ε : ℝ => φ ((x : ℂ) + (ε : ℂ) * Complex.I))
        (Complex.I * deriv φ x) 0 := by
      have h2 : HasDerivAt φ (deriv φ x) ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
        rw [h0]; exact (hdAt x hx).hasDerivAt
      exact h2.scomp (0 : ℝ) hin
    have hN := hφ.norm_sq
    have h3 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        slope (fun ε : ℝ => ‖φ ((x : ℂ) + (ε : ℂ) * Complex.I)‖ ^ 2) 0 ε ≤ 0 := by
      have hb : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), (x : ℂ) + (ε : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) r := by
        refine hin.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ?_)
        rw [h0]; exact hmem x hx
      filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with ε hε hpos
      have hpos' : (0 : ℝ) < ε := hpos
      have hlt : ‖φ ((x : ℂ) + (ε : ℂ) * Complex.I)‖ < 1 :=
        h.upper _ hε (by simpa using hpos')
      have hsq : ‖φ ((x : ℂ) + (ε : ℂ) * Complex.I)‖ ^ 2 ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) hlt.le
      rw [slope_def_field, h0, hn x hx, one_pow, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos'.le
    have h4 := le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hN).mono_left
      (nhdsWithin_mono (0 : ℝ)
      (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun y hy => ne_of_gt hy))) h3
    rw [h0, Complex.inner] at h4
    have h5 : deriv φ x = D x * φ x := (div_mul_cancel₀ _ (hne x hx)).symm
    have h6 : φ x * conj (φ x) = 1 := by
      rw [Complex.mul_conj']
      rw [hn x hx]; simp
    have h7 : Complex.I * deriv φ x * conj (φ x) = Complex.I * D x := by
      rw [h5]
      linear_combination (Complex.I * D x) * h6
    rw [h7] at h4
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h4
    linarith
  have hre : ∀ x ∈ J, (D x).re = 0 := by
    intro x hx
    have hN := (hd x hx).norm_sq
    have hc : HasDerivAt (fun t : ℝ => ‖φ t‖ ^ 2) 0 x := by
      refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      rw [hn t ht, one_pow]
    have h4 := hN.unique hc
    rw [Complex.inner] at h4
    have h5 : deriv φ x = D x * φ x := (div_mul_cancel₀ _ (hne x hx)).symm
    have h6 : φ x * conj (φ x) = 1 := by
      rw [Complex.mul_conj', hn x hx]; simp
    have h7 : deriv φ x * conj (φ x) = D x := by
      rw [h5]
      linear_combination (D x) * h6
    rw [h7] at h4
    linarith
  set g : ℝ → ℝ := fun x => (φ 0).arg + ∫ t in (0 : ℝ)..x, (D t).im with hg
  have hDi : ContinuousOn (fun t => (D t).im) J :=
    Complex.continuous_im.comp_continuousOn hDc
  have hgd : ∀ x ∈ J, HasDerivAt g (D x).im x := by
    intro x hx
    have hsub : uIcc 0 x ⊆ J := ordConnected_Ioo.uIcc_subset h0J hx
    exact (intervalIntegral.integral_hasDerivAt_right (hDi.mono hsub).intervalIntegrable
      (hDi.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hDi.continuousAt (isOpen_Ioo.mem_nhds hx))).const_add _
  have hgc : ContinuousOn g J := fun x hx => (hgd x hx).continuousAt.continuousWithinAt
  have hexp : ∀ x ∈ J, Complex.exp (Complex.I * (g x : ℂ)) = φ x := by
    set F : ℝ → ℂ := fun t => φ t * Complex.exp (-(Complex.I * (g t : ℂ))) with hF
    have hFd : ∀ x ∈ J, HasDerivAt F 0 x := by
      intro x hx
      have h1 := (((hgd x hx).ofReal_comp.const_mul Complex.I).neg).cexp
      have h2 := (hd x hx).mul h1
      have h3 : deriv φ x * Complex.exp (-(Complex.I * (g x : ℂ)))
          + φ x * (Complex.exp (-(Complex.I * (g x : ℂ))) * -(Complex.I * ((D x).im : ℂ))) = 0 := by
        have h5 : deriv φ x = D x * φ x := (div_mul_cancel₀ _ (hne x hx)).symm
        have h8 : D x = ((D x).im : ℂ) * Complex.I := by
          apply Complex.ext
          · simp [hre x hx]
          · simp
        rw [h5]
        linear_combination (φ x * Complex.exp (-(Complex.I * (g x : ℂ)))) * h8
      rw [← h3]
      exact h2
    intro x hx
    have hconst : F x = F 0 :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun y hy => (hFd y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hFd y hy).deriv) hx h0J
    have hg0 : g 0 = (φ 0).arg := by simp [hg]
    have h0 : F 0 = 1 := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (φ ((0 : ℝ) : ℂ))
      rw [hn 0 h0J, Complex.ofReal_one, one_mul] at h1
      simp only [hF, hg0]
      rw [Complex.ofReal_zero] at h1 ⊢
      conv_lhs => arg 1; rw [← h1]
      rw [← Complex.exp_add, mul_comm Complex.I, add_neg_cancel, Complex.exp_zero]
    rw [h0] at hconst
    simp only [hF] at hconst
    rw [Complex.exp_neg] at hconst
    exact ((mul_inv_eq_one₀ (Complex.exp_ne_zero _)).1 hconst).symm
  have hmono : MonotoneOn g J := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hgc ?_ ?_
    · rw [interior_Ioo]
      exact fun y hy => (hgd y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro y hy
      rw [(hgd y hy).deriv]
      exact him y hy
  refine ⟨g, hgc, fun a ha b hb hab => lt_of_le_of_ne (hmono ha hb hab.le) fun heq => ?_, hexp⟩
  refine hab.ne (Complex.ofReal_injective (h.inj (hmem a ha) (hmem b hb) ?_))
  rw [← hexp a ha, ← hexp b hb, heq]

/-- By reflection the lower half goes outside the circle. -/
theorem one_lt_norm_of_lower {φ : ℂ → ℂ} {r : ℝ} (h : DiskPiece φ r) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) r) (him : w.im < 0) : 1 < ‖φ w‖ := by
  set B := Metric.ball (0 : ℂ) r with hB
  have hcm : ∀ z ∈ B, conj z ∈ B := fun z hz => by
    simpa [hB, mem_ball_zero_iff] using hz
  set ψ : ℂ → ℂ := fun z => φ z * conj (φ (conj z)) with hψ
  have hψd : DifferentiableOn ℂ ψ B := by
    intro z hz
    have h1 : DifferentiableAt ℂ φ z := h.diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have h2 : DifferentiableAt ℂ φ (conj z) :=
      h.diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hcm z hz))
    have h3 := h2.conj_conj
    rw [Complex.conj_conj] at h3
    exact (h1.mul h3).differentiableWithinAt
  have h0B : (0 : ℂ) ∈ B := Metric.mem_ball_self h.pos
  have heq : EqOn ψ (fun _ => 1) B := by
    refine (hψd.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const (convex_ball _ _).isPreconnected h0B ?_
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Complex.ofReal_ne_zero.2 (ne_of_gt ht)
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_neg_of_pos h.pos) h.pos)] with t ht
    have hn : ‖φ t‖ = 1 := h.real _ (ofReal_mem_ball ht) (Complex.ofReal_im t)
    simp only [hψ, Complex.conj_ofReal]
    rw [Complex.mul_conj', hn]
    simp
  have h1 : ‖φ w‖ * ‖φ (conj w)‖ = 1 := by
    have h2 := congrArg norm (heq hw)
    simpa [hψ, norm_mul, RCLike.norm_conj] using h2
  have h3 : ‖φ (conj w)‖ < 1 :=
    h.upper _ (hcm w hw) (by rw [Complex.conj_im]; linarith)
  nlinarith [norm_nonneg (φ w), norm_nonneg (φ (conj w))]

theorem exp_eq_near {a b c : ℂ} (ha : ‖a - c‖ < 1) (hb : ‖b - c‖ < 1)
    (h : Complex.exp a = Complex.exp b) : a = b := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : ‖a - b‖ < 2 := by
    have h2 := norm_sub_le (a - c) (b - c)
    rw [sub_sub_sub_cancel_right] at h2
    linarith
  have h3 : n = 0 := by
    by_contra h0
    have h4 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs h0
    have h5 : ‖a - b‖ = ‖(n : ℂ)‖ * (2 * π) := by
      have h6 : a - b = n * (2 * π * Complex.I) := by rw [hn]; ring
      rw [h6, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
    nlinarith [Real.pi_gt_three]
  rw [hn, h3]; simp

/-- Two real points of an injective curve with one image have different boundary points. -/
theorem sep_of_charts {q G : ℂ → ℂ} {z₀ : ℂ} (hz₀ : 0 < z₀.im) (hqi : InjOn q (H \ {z₀}))
    {x x' : ℝ} (hqx : ContinuousWithinAt q {z | 0 ≤ z.im} x)
    (hqx' : ContinuousWithinAt q {z | 0 ≤ z.im} x') (hxx : x ≠ x') (hq : q x = q x') {r r' : ℝ} {φ ψ : ℂ → ℂ}
    (hφ : DiskPiece φ r) (hψ : DiskPiece ψ r')
    (hG : ∀ w ∈ halfDisk r, G (φ w) = Complex.exp (q (w + x)))
    (hG' : ∀ w ∈ halfDisk r', G (ψ w) = Complex.exp (q (w + x')))
    (h0 : φ 0 = ψ 0) : False := by
  set d := |x - x'| with hd
  have hd0 : 0 < d := abs_pos.2 (sub_ne_zero.2 hxx)
  have hsmall : ∀ (y : ℝ), ContinuousWithinAt q {z | 0 ≤ z.im} y → ∃ δ > 0, ∀ w : ℂ, 0 ≤ w.im → ‖w‖ < δ → ‖q (w + y) - q y‖ < 1 := by
    intro y hy
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 hy 1 one_pos
    refine ⟨δ, hδ, fun w hw hwd => ?_⟩
    rw [← dist_eq_norm]
    exact h (x := w + y) (by simpa using hw) (by simpa [dist_eq_norm] using hwd)
  obtain ⟨δ₁, hδ₁, h₁⟩ := hsmall x hqx
  obtain ⟨δ₂, hδ₂, h₂⟩ := hsmall x' hqx'
  set δ := min (min (min δ₁ r) z₀.im) (d / 2) with hδ
  set δ' := min (min (min δ₂ r') z₀.im) (d / 2) with hδ'
  have hδ0 : 0 < δ := lt_min (lt_min (lt_min hδ₁ hφ.pos) hz₀) (by linarith)
  have hδ0' : 0 < δ' := lt_min (lt_min (lt_min hδ₂ hψ.pos) hz₀) (by linarith)
  have hδr : δ ≤ r := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδr' : δ' ≤ r' := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδz : δ ≤ z₀.im := (min_le_left _ _).trans (min_le_right _ _)
  have hδz' : δ' ≤ z₀.im := (min_le_left _ _).trans (min_le_right _ _)
  have han : AnalyticAt ℂ φ 0 :=
    hφ.diff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hφ.pos))
  have hopen : φ '' Metric.ball 0 δ ∈ 𝓝 (φ 0) := by
    rcases han.eventually_constant_or_nhds_le_map_nhds with hc | hc
    · exfalso
      have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), φ z = φ 0 ∧ z ∈ Metric.ball (0 : ℂ) r ∧ z ≠ 0 := by
        refine Eventually.and (nhdsWithin_le_nhds hc) (Eventually.and ?_ self_mem_nhdsWithin)
        exact nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hφ.pos)
      obtain ⟨z, hz, hzb, hz0⟩ := h1.exists
      exact hz0 (hφ.inj hzb (Metric.mem_ball_self hφ.pos) hz)
    · exact hc (image_mem_map (Metric.ball_mem_nhds _ hδ0))
  have hψc : ContinuousAt ψ 0 :=
    (hψ.diff.differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hψ.pos))).continuousAt
  have hpre : ψ ⁻¹' (φ '' Metric.ball 0 δ) ∈ 𝓝 (0 : ℂ) :=
    hψc.preimage_mem_nhds (h0 ▸ hopen)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hpre
  set t := min ε δ' / 2 with ht
  have ht0 : 0 < t := by have := lt_min hε hδ0'; positivity
  set w' : ℂ := (t : ℂ) * Complex.I with hw'
  have hnw' : ‖w'‖ = t := by
    rw [hw', norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht0]
  have htε : t < ε := by
    have := min_le_left ε δ'; linarith
  have htδ : t < δ' := by
    have := min_le_right ε δ'; linarith
  have him' : 0 < w'.im := by simpa [hw'] using ht0
  have hw'r : w' ∈ Metric.ball (0 : ℂ) r' := by
    rw [mem_ball_zero_iff, hnw']; exact htδ.trans_le hδr'
  obtain ⟨w, hw, hww⟩ := hsub (show w' ∈ Metric.ball (0 : ℂ) ε by
    rw [mem_ball_zero_iff, hnw']; exact htε)
  have hwn : ‖w‖ < δ := mem_ball_zero_iff.1 hw
  have hwr : w ∈ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball hδr hw
  have hlt : ‖φ w‖ < 1 := hww ▸ hψ.upper _ hw'r him'
  have him : 0 < w.im := by
    rcases lt_trichotomy w.im 0 with h1 | h1 | h1
    · exact absurd hlt (not_lt.2 (one_lt_norm_of_lower hφ hwr h1).le)
    · exact absurd hlt (not_lt.2 (hφ.real _ hwr h1).ge)
    · exact h1
  have hval : Complex.exp (q (w + x)) = Complex.exp (q (w' + x')) := by
    rw [← hG w ⟨him, hwr⟩, ← hG' w' ⟨him', hw'r⟩, hww]
  have hn1 : ‖q (w + x) - q x‖ < 1 :=
    h₁ w him.le (hwn.trans_le
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hn2 : ‖q (w' + x') - q x‖ < 1 := by
    rw [hq]
    exact h₂ w' him'.le (hnw' ▸ htδ.trans_le
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have heq : w + (x : ℂ) = w' + x' :=
    by
    have hne : ∀ (u : ℂ) (y : ℝ), u.im < z₀.im → u + y ≠ z₀ := fun u y hu e => by
      have h1 := congrArg Complex.im e
      simp only [Complex.add_im, Complex.ofReal_im, add_zero] at h1
      exact hu.ne h1
    exact hqi ⟨show 0 < (w + (x : ℂ)).im by simpa using him,
        hne w x (((le_abs_self _).trans (Complex.abs_im_le_norm w)).trans_lt (hwn.trans_le hδz))⟩
      ⟨show 0 < (w' + (x' : ℂ)).im by simpa using him',
        hne w' x' (((le_abs_self _).trans (Complex.abs_im_le_norm w')).trans_lt
          (hnw' ▸ htδ.trans_le hδz'))⟩ (exp_eq_near hn1 hn2 hval)
  have h1 : (x : ℂ) - x' = w' - w := by linear_combination heq
  have h2 : d ≤ ‖w'‖ + ‖w‖ := by
    have h3 := norm_sub_le w' w
    rw [← h1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
    exact h3
  have h4 : δ ≤ d / 2 := min_le_right _ _
  -- the two points are too close together
  have h5 : δ' ≤ d / 2 := min_le_right _ _
  linarith [hnw' ▸ htδ]

end IGBlueprint.Lib.N46_1
