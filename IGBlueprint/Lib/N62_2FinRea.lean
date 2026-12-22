import IGBlueprint.Lib.N30_4FinOwHAsm
import IGBlueprint.Lib.N59_2FinTest

/-!
# Node 62.2: a boundary value is read from one test at the bank

`read_const`: `F` maps the half-plane conformally into the window `A`, on which the mean `M` is harmonic. If the residual `h - M` in
the chart `F (p + ·)` has averages which tend to zero, and the corrected mean tends to `v` at the real points near `p`, then a
boundary value of the pulled field near `p` is `v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ContDiff

namespace IGBlueprint.Lib.N62_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N21_2Fin IGBlueprint.Lib.BankTest

/-- The bump of an interval around zero. -/
theorem bump_spec0 {ρ : ℝ} (hρ : 0 < ρ) : smoothReal (bumpIn (Ioo (-ρ) ρ)) ∧ HasCompactSupport (bumpIn (Ioo (-ρ) ρ)) ∧
    tsupport (bumpIn (Ioo (-ρ) ρ)) ⊆ Ioo (-ρ) ρ ∧ (∀ x, 0 ≤ bumpIn (Ioo (-ρ) ρ) x) ∧ (∫ x, bumpIn (Ioo (-ρ) ρ) x) = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨ρ / 4, ρ / 2, by linarith, by linarith⟩
  refine Classical.epsilon_spec (p := fun f : ℝ → ℝ => smoothReal f ∧ HasCompactSupport f ∧
    tsupport f ⊆ Ioo (-ρ) ρ ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1)
    ⟨b.normed volume, b.contDiff_normed (n := ⊤), b.hasCompactSupport_normed, ?_, fun x => b.nonneg_normed x, b.integral_normed⟩
  rw [b.tsupport_normed_eq]
  intro x hx
  have h1 : |x| ≤ ρ / 2 := by simpa [Real.dist_eq] using mem_closedBall.1 hx
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  constructor <;> linarith

variable {ψ : ℝ → ℝ} {ρ p r : ℝ}

/-- The plane test of a bank test, moved to `p`. -/
theorem exists_plane (h1 : smoothReal ψ) (h2 : HasCompactSupport ψ) (p : ℝ) :
    ∃ Φ : PlaneTest, ∀ z, Φ z = bankFun ψ 0 (z - p) := by
  have hb := N26_6.bumpIn_spec
  have hs : ContDiff ℝ ∞ fun z : ℂ => bankFun ψ 0 (z - p) := by
    have h3 : ContDiff ℝ ∞ fun z : ℂ => (z - p).re := Complex.reCLM.contDiff.comp (contDiff_id.sub contDiff_const)
    have h4 : ContDiff ℝ ∞ fun z : ℂ => (2 : ℝ) ^ 0 * (z - p).im :=
      contDiff_const.mul (Complex.imCLM.contDiff.comp (contDiff_id.sub contDiff_const))
    exact ((h1.comp h3).mul contDiff_const).mul (hb.1.comp h4)
  have hc : HasCompactSupport (bankFun ψ 0) := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Complex.equivRealProdCLM.symm '' (tsupport ψ ×ˢ tsupport (bumpIn (Ioo (1 / 2) 1))))
      ((h2.isCompact.prod hb.2.1.isCompact).image Complex.equivRealProdCLM.symm.continuous) fun z hz => ?_
    have h3 := tsupport_bankFun ψ 0 (subset_tsupport _ hz)
    refine ⟨(z.re, z.im), ⟨h3.1, ?_⟩, by apply Complex.ext <;> simp⟩
    have h4 := h3.2
    rw [pow_zero, one_mul] at h4; exact h4
  exact ⟨⟨fun z => bankFun ψ 0 (z - p), hs, hc.comp_homeomorph (Homeomorph.subRight (p : ℂ)), subset_univ _⟩, fun z => rfl⟩

theorem thin_bank {Φ : PlaneTest} (hΦ : ∀ z, Φ z = bankFun ψ 0 (z - p)) (n : ℕ) (z : ℂ) :
    thinTest Φ n z = bankFun ψ n (z - p) := by
  show (2 : ℝ) ^ n * Φ _ = _
  rw [hΦ]
  unfold bankFun
  have e0 : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I - p).re = x - p ∧ ((x : ℂ) + (y : ℂ) * Complex.I - p).im = y := fun x y => by
    constructor <;> simp
  have e1 : ((z.re : ℂ) + ↑((2 : ℝ) ^ n * z.im) * Complex.I - p).re = (z - p).re := by rw [(e0 _ _).1]; simp
  have e2 : ((z.re : ℂ) + ↑((2 : ℝ) ^ n * z.im) * Complex.I - p).im = (2 : ℝ) ^ n * (z - p).im := by rw [(e0 _ _).2]; simp
  rw [e1, e2, pow_zero, one_mul]; ring

theorem bank_ne {n : ℕ} {z : ℂ} (h : bankFun ψ n (z - p) ≠ 0) :
    z.re - p ∈ tsupport ψ ∧ (2 : ℝ) ^ n * z.im ∈ Ioo (1 / 2 : ℝ) 1 := by
  have h3 := tsupport_bankFun ψ n (subset_tsupport _ (show z - p ∈ Function.support (bankFun ψ n) from h))
  refine ⟨by simpa using h3.1, N26_6.bumpIn_spec.2.2.1 (by simpa using h3.2)⟩

/-- The averages of a function with a limit at the bank. -/
theorem mean_bank {u : ℂ → ℝ} {v : ℝ} (hc : HasCompactSupport ψ) (h0 : ∀ x, 0 ≤ ψ x) (h1 : (∫ x, ψ x) = 1)
    (hu : ∀ t ∈ tsupport ψ, Tendsto u (𝓝[IGBlueprint.H] ((p + t : ℝ) : ℂ)) (𝓝 v)) {φ : ℕ → ℂ → ℝ}
    (hφ : ∀ n z, φ n z = bankFun ψ n (z - p)) : Tendsto (fun n => ∫ w, (u w - v) * φ n w) atTop (𝓝 0) := by
  have hb := N26_6.bumpIn_spec
  rw [Metric.tendsto_atTop]
  intro ε hε
  set J : Set ℂ := (fun t : ℝ => ((p + t : ℝ) : ℂ)) '' tsupport ψ with hJ
  have hJc : IsCompact J := hc.isCompact.image (by fun_prop)
  have h2 : ∀ x ∈ J, ∃ O : Set ℂ, IsOpen O ∧ x ∈ O ∧ ∀ w ∈ O ∩ IGBlueprint.H, |u w - v| < ε / 2 := by
    rintro _ ⟨t, ht, rfl⟩
    have h3 := (hu t ht).eventually (ball_mem_nhds v (half_pos hε))
    obtain ⟨O, h4, h5, h6⟩ := mem_nhdsWithin.1 h3
    exact ⟨O, h4, h5, fun w hw => by
      have h7 : dist (u w) v < ε / 2 := h6 hw
      rwa [Real.dist_eq] at h7⟩
  choose! O hO1 hO2 hO3 using h2
  obtain ⟨δ, hδ, hsub⟩ := hJc.exists_thickening_subset_open (isOpen_biUnion fun x hx => hO1 x hx)
    (show J ⊆ ⋃ x ∈ J, O x from fun x hx => mem_iUnion₂.2 ⟨x, hx, hO2 x hx⟩)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (1 / 2 : ℝ) ^ n < δ := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_lt hN
  have hpos : ∀ w, 0 ≤ φ n w := fun w => by
    rw [hφ]; exact mul_nonneg (mul_nonneg (h0 _) (by positivity)) (hb.2.2.2.1 _)
  have hint : (∫ w, φ n w) = 1 := by
    simp only [hφ]
    rw [integral_sub_right_eq_self (μ := volume) (bankFun ψ n) (p : ℂ)]
    exact integral_bankFun h1 n
  have hintg : Integrable (φ n) := by
    by_contra h
    rw [integral_undef h] at hint; exact zero_ne_one hint
  have hle : ∀ w, ‖(u w - v) * φ n w‖ ≤ ε / 2 * φ n w := fun w => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hpos w)]
    by_cases hw : φ n w = 0
    · rw [hw]; simp
    refine mul_le_mul_of_nonneg_right (le_of_lt ?_) (hpos w)
    rw [hφ] at hw
    obtain ⟨m1, m2⟩ := bank_ne hw
    have hp2 : (0 : ℝ) < 2 ^ n := by positivity
    have him : 0 < w.im := by
      by_contra hcon
      have := mul_nonpos_of_nonneg_of_nonpos hp2.le (not_lt.1 hcon)
      linarith [m2.1]
    have him2 : w.im < δ := by
      refine lt_trans ?_ hn'
      rw [one_div, inv_pow, lt_inv_comm₀ him hp2, ← one_div, lt_div_iff₀ him]; exact m2.2
    have h5 : w ∈ thickening δ J := by
      refine mem_thickening_iff.2 ⟨((p + (w.re - p) : ℝ) : ℂ), ⟨w.re - p, m1, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have h6 : w - ((p + (w.re - p) : ℝ) : ℂ) = (w.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [h6, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos him]; exact him2
    obtain ⟨x, hx, h6⟩ := mem_iUnion₂.1 (hsub h5)
    exact hO3 x hx w ⟨h6, him⟩
  rw [Real.dist_eq, sub_zero]
  calc |∫ w, (u w - v) * φ n w| ≤ ∫ w, ε / 2 * φ n w := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_of_norm_le (hintg.const_mul _) (ae_of_all _ hle)
    _ = ε / 2 := by rw [integral_const_mul, hint, mul_one]
    _ < ε := by linarith

/-- **A boundary value is read from one test.** -/
theorem read_const {F : ℂ → ℂ} {g : ℂ → ℝ} {A : Window} (hAU : A ≤ hWin) (hd : DifferentiableOn ℂ F IGBlueprint.H)
    (hi : InjOn F IGBlueprint.H) (hm : MapsTo F IGBlueprint.H (points A)) (hg : ContinuousOn g IGBlueprint.H) {h M : HField}
    (hM : HarmonicDist M (points A)) {v b : ℝ} (hr : 0 < r) {I : Set ℝ} (hI : Ioo (p - r) (p + r) ⊆ I)
    (hlim : ∀ t ∈ Ioo (p - r) (p + r), Tendsto (fun w => hvalue M (F w) + g w) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 v))
    (hres : Tendsto (fun n => pullAdd (hCap r) (fun w => F (p + w)) (fun _ => 0) (h - M)
      (bankTest (hCap r) (bumpIn (Ioo (-(r / 2)) (r / 2))) n)) atTop (𝓝 0))
    (hb : boundaryValue (pullAdd hWin F g h) I b) : b = v := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := bump_spec0 (half_pos hr)
  set ψ := bumpIn (Ioo (-(r / 2)) (r / 2)) with hψ
  have hbb := N26_6.bumpIn_spec
  obtain ⟨Φ, hΦ⟩ := exists_plane s1 s2 p
  have hW : points hWin = IGBlueprint.H := rfl
  have hts : ∀ n, tsupport (thinTest Φ n) ⊆ {z | z.re - p ∈ tsupport ψ ∧ (2 : ℝ) ^ n * z.im ∈ tsupport (bumpIn (Ioo (1 / 2) 1))} := fun n => by
    refine closure_minimal (fun z hz => ?_) ?_
    · have h1 : bankFun ψ n (z - p) ≠ 0 := by rw [← thin_bank hΦ]; exact hz
      have h2 := tsupport_bankFun ψ n (subset_tsupport _ (show z - p ∈ Function.support (bankFun ψ n) from h1))
      exact ⟨by simpa using h2.1, by simpa using h2.2⟩
    · exact ((isClosed_tsupport ψ).preimage (by fun_prop : Continuous fun z : ℂ => z.re - p)).inter
        ((isClosed_tsupport _).preimage (by fun_prop : Continuous fun z : ℂ => (2 : ℝ) ^ n * z.im))
  have hup : ∀ n : ℕ, ∀ z : ℂ, (2 : ℝ) ^ n * z.im ∈ tsupport (bumpIn (Ioo (1 / 2) 1)) → 0 < z.im ∧ z.im < (1 / 2 : ℝ) ^ n := fun n z hz => by
    have h1 := hbb.2.2.1 hz
    have hp2 : (0 : ℝ) < 2 ^ n := by positivity
    have him : 0 < z.im := by
      by_contra hcon
      have := mul_nonpos_of_nonneg_of_nonpos hp2.le (not_lt.1 hcon)
      linarith [h1.1]
    refine ⟨him, ?_⟩
    rw [one_div, inv_pow, lt_inv_comm₀ him hp2, ← one_div, lt_div_iff₀ him]; exact h1.2
  have hsH : ∀ n, tsupport (thinTest Φ n) ⊆ points hWin := fun n z hz => (hup n z (hts n hz).2).1
  have hval : ∀ n z, asTest hWin (thinTest Φ n) z = bankFun ψ n (z - p) := fun n z => by
    rw [N59_2Fin.asTest_thin (hsH n), thin_bank hΦ]
  -- the boundary value along the test
  have hΦts : tsupport Φ ⊆ {z | z.re - p ∈ tsupport ψ ∧ z.im ∈ tsupport (bumpIn (Ioo (1 / 2) 1))} := by
    have h1 := hts 0
    have h2 : thinTest Φ 0 = Φ := funext fun z => by rw [thin_bank hΦ, hΦ]
    rw [h2] at h1
    simpa using h1
  have hB := (hb (tsupport Φ) Φ.hasCompactSupport.isCompact (fun z hz => (hup 0 z (by rw [pow_zero, one_mul]; exact (hΦts hz).2)).1) (by
      rintro _ ⟨z, hz, rfl⟩
      have h1 := s3 (hΦts hz).1
      exact hI ⟨by linarith [h1.1], by linarith [h1.2]⟩) (fun _ => Φ) (fun _ => subset_rfl) ⟨_, fun _ => le_rfl⟩).2
  have hmass : (∫ z, Φ z) = 1 := by
    simp only [hΦ]
    rw [integral_sub_right_eq_self (μ := volume) (bankFun ψ 0) (p : ℂ)]
    exact integral_bankFun s5 0
  rw [hmass, mul_one] at hB
  -- the same test in the small half disc
  have hsmall : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n < r / 2 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (gt_mem_nhds (half_pos hr))
  have hVp : points (hCap r) = halfDisk r := N25_5Fin.coe_hCap _
  have hpH : ∀ w ∈ halfDisk r, (p : ℂ) + w ∈ IGBlueprint.H := fun w hw => by
    show 0 < ((p : ℂ) + w).im
    have : 0 < w.im := hw.1
    simpa using this
  have hread : ∀ᶠ n : ℕ in atTop, pullAdd hWin F (fun _ => 0) (h - M) (asTest hWin (thinTest Φ n)) =
      pullAdd (hCap r) (fun w => F (p + w)) (fun _ => 0) (h - M) (bankTest (hCap r) ψ n) := by
    filter_upwards [hsmall] with n hn
    have hin : ∀ z : ℂ, z.re ∈ tsupport ψ → (2 : ℝ) ^ n * z.im ∈ tsupport (bumpIn (Ioo (1 / 2) 1)) → z ∈ halfDisk r := fun z h1 h2 => by
      have h3 := s3 h1
      obtain ⟨h4, h5⟩ := hup n z h2
      refine ⟨h4, mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im z).trans_lt ?_)⟩
      rw [abs_of_pos h4]
      have h6 : |z.re| < r / 2 := abs_lt.2 ⟨h3.1, h3.2⟩
      linarith
    have hbt : ∀ z, bankTest (hCap r) ψ n z = bankFun ψ n z := by
      have hc : HasCompactSupport (fun z : ℂ => bankFun ψ n z) := by
        have h1 := (N59_2Fin.thin_compact (Φ := Φ) (n := n)).comp_homeomorph (Homeomorph.addRight (p : ℂ))
        have h2 : (thinTest Φ n ∘ ⇑(Homeomorph.addRight (p : ℂ))) = fun z => bankFun ψ n z := funext fun z => by
          show thinTest Φ n (z + p) = _
          rw [thin_bank hΦ, add_sub_cancel_right]
        rwa [h2] at h1
      have hs : ContDiff ℝ ∞ (fun z : ℂ => bankFun ψ n z) := by
        have h2 : (thinTest Φ n ∘ fun z : ℂ => z + p) = fun z => bankFun ψ n z := funext fun z => by
          show thinTest Φ n (z + p) = _
          rw [thin_bank hΦ, add_sub_cancel_right]
        rw [← h2]; exact (N59_2Fin.thin_contDiff Φ n).comp (contDiff_id.add contDiff_const)
      exact N4_7Inv.asTest_apply_of (V := hCap r) _ hs hc fun z hz => by
        rw [hVp]; have h3 := tsupport_bankFun ψ n hz; exact hin z h3.1 h3.2
    obtain ⟨χ, hχ, -⟩ := exists_push (U := hWin) hd hi (fun w hw => hAU (hm hw)) (asTest hWin (thinTest Φ n))
    have hder : ∀ z : ℂ, deriv (fun w : ℂ => (p : ℂ) + w) z = 1 := fun z => by
      rw [deriv_const_add]; exact deriv_id z
    have hp1 : IsPush (fun w : ℂ => (p : ℂ) + w) (hCap r) (bankTest (hCap r) ψ n) (asTest hWin (thinTest Φ n)) := by
      refine ⟨fun y hy => ?_, fun z hz => ?_⟩
      · rw [hval]
        by_contra h1
        have h2 := tsupport_bankFun ψ n (subset_tsupport _ (show y - p ∈ Function.support (bankFun ψ n) from h1))
        exact hy ⟨y - p, by rw [hVp]; exact hin _ h2.1 h2.2, by simp⟩
      · rw [hval, hder, hbt]; simp
    have hdp : DifferentiableOn ℂ (fun w : ℂ => (p : ℂ) + w) (points (hCap r)) := by fun_prop
    have hmp : MapsTo (fun w : ℂ => (p : ℂ) + w) (points (hCap r)) (points hWin) := by rw [hVp]; exact hpH
    have hp2 := hp1.comp hdp hd hi hmp hχ
    have k1 := hχ.apply hd hi (fun w hw => hAU (hm hw)) (g := fun _ => 0) continuousOn_const (h - M)
    have k2 := hp2.apply (f := F ∘ fun w : ℂ => (p : ℂ) + w) (hd.comp hdp hmp)
      (fun a ha b hb hab => add_left_cancel (hi (hmp ha) (hmp hb) hab)) (fun w hw => hAU (hm (hmp hw))) (g := fun _ => 0)
      continuousOn_const (h - M)
    simp only [zero_mul, integral_zero] at k1 k2
    exact k1.trans k2.symm
  have hmean := mean_bank (u := fun w => hvalue M (F w) + g w) (v := v) (p := p) s2 s4 s5 (fun t ht => by
    have h1 := s3 ht
    exact hlim _ ⟨by linarith [h1.1], by linarith [h1.2]⟩) (φ := fun n => asTest hWin (thinTest Φ n)) hval
  have hsum : Tendsto (fun n => pullAdd hWin F g h (asTest hWin (thinTest Φ n)) - v) atTop (𝓝 0) := by
    have h1 := (hres.congr' (hread.mono fun n hn => hn.symm)).add hmean
    rw [add_zero] at h1
    refine h1.congr fun n => ?_
    have hφV : tsupport (asTest hWin (thinTest Φ n) : ℂ → ℝ) ⊆ IGBlueprint.H := (asTest hWin (thinTest Φ n)).tsupport_subset
    have hc0 : ContinuousOn (fun w => hvalue M (F w)) IGBlueprint.H :=
      (HD.cont (N30_2Fin.HD.value A.isOpen hAU hM).1).comp hd.continuousOn hm
    have hcv : ContinuousOn (fun w => hvalue M (F w) + g w) IGBlueprint.H := hc0.add hg
    rw [push_split hAU hd hi hm hg hM (asTest hWin (thinTest Φ n))]
    have i1 := N27_1Fin.integrable_harm hcv (asTest hWin (thinTest Φ n)) hφV
    have i2 := N27_1Fin.integrable_harm (A := IGBlueprint.H) (g := fun _ => v) continuousOn_const (asTest hWin (thinTest Φ n)) hφV
    have e1 : (∫ w, v * asTest hWin (thinTest Φ n) w) = v := by
      rw [integral_const_mul]
      simp only [hval]
      rw [integral_sub_right_eq_self (μ := volume) (bankFun ψ n) (p : ℂ), integral_bankFun s5 n, mul_one]
    have e2 : (∫ w, (hvalue M (F w) + g w - v) * asTest hWin (thinTest Φ n) w) =
        (∫ w, (hvalue M (F w) + g w) * asTest hWin (thinTest Φ n) w) - v := by
      have e3 := integral_sub i1 i2
      rw [e1] at e3
      rw [← e3]
      exact integral_congr_ae (ae_of_all _ fun w => by ring)
    rw [e2]; ring
  have h1 := hB.sub hsum
  have h2 : Tendsto (fun _ : ℕ => v - b) atTop (𝓝 (0 - 0)) := h1.congr fun n => by ring
  have h3 := tendsto_nhds_unique tendsto_const_nhds h2
  linarith

end IGBlueprint.Lib.N62_2Fin
