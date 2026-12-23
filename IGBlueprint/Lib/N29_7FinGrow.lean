import InteractingSLE.Spec.Analysis.SchwarzHarmonic
import IGBlueprint.Lib.N29_5FinLog

/-! A holomorphic function on the half plane whose derivative is at most `C / Im z`, and whose real
part has zero limits on a long real interval except at the origin, has a small real part. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open QuantumZipper (H)
open InnerProductSpace
open InteractingSLE.Analysis.SchwarzHarmonic (oddExtension)

/-- The maximum principle against `(z - x) ^ 2 - ρ ^ 2` on a disc centred on the real line. -/
theorem ring_bound {f : ℂ → ℂ} {x ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hd : ∀ z ∈ closedBall (x : ℂ) ρ, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ closedBall (x : ℂ) ρ, z.im ≠ 0 → ‖f z‖ ≤ C / |z.im|) {z : ℂ} (hz : z ∈ closedBall (x : ℂ) ρ) :
    ‖f z‖ * ‖(z - x) ^ 2 - ρ ^ 2‖ ≤ 2 * C * ρ := by
  have hcl : closure (ball (x : ℂ) ρ) = closedBall (x : ℂ) ρ := closure_ball _ hρ.ne'
  have hdc : DiffContOnCl ℂ (fun z => f z * ((z - x) ^ 2 - ρ ^ 2)) (ball (x : ℂ) ρ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [hcl]
    intro w hw
    exact ((hd w hw).mul (by fun_prop)).differentiableWithinAt
  have := Complex.norm_le_of_forall_mem_frontier_norm_le (C := 2 * C * ρ) isBounded_ball hdc ?_
    (by rw [hcl]; exact hz)
  · rwa [norm_mul] at this
  · intro w hw
    rw [frontier_ball _ hρ.ne'] at hw
    have hw2 : (w.re - x) ^ 2 + w.im ^ 2 = ρ ^ 2 := by
      rw [mem_sphere, dist_eq_norm] at hw
      have h1 := Complex.sq_norm (w - x)
      rw [hw, Complex.normSq_apply] at h1
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
      linarith
    have he : (w - x) ^ 2 - (ρ : ℂ) ^ 2 = 2 * (w.im : ℂ) * I * (w - x) := by
      have h2 : (w : ℂ) - x = ((w.re - x : ℝ) : ℂ) + (w.im : ℂ) * I := by
        apply Complex.ext <;> simp
      have h3 : ((ρ : ℂ)) ^ 2 = (((w.re - x : ℝ) : ℂ)) ^ 2 + (w.im : ℂ) ^ 2 := by exact_mod_cast hw2.symm
      rw [h3, h2]; linear_combination (-(w.im : ℂ) ^ 2) * Complex.I_sq
    have hn : ‖(w - x) ^ 2 - (ρ : ℂ) ^ 2‖ = 2 * |w.im| * ρ := by
      rw [he, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, ← dist_eq_norm w, mem_sphere.1 hw]
      simp
    rw [norm_mul, hn]
    by_cases h0 : w.im = 0
    · rw [h0]; simp; positivity
    · have h1 := hb w (sphere_subset_closedBall hw) h0
      have h2 : 0 < |w.im| := abs_pos.2 h0
      calc ‖f w‖ * (2 * |w.im| * ρ) ≤ C / |w.im| * (2 * |w.im| * ρ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 * C * ρ := by field_simp

/-- A function with the bound `C / |Im z|` off the origin is at most `16 C / |z|`. -/
theorem pole_bound {f : ℂ → ℂ} {R C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ z ∈ ball (0 : ℂ) R, z ≠ 0 → DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ ball (0 : ℂ) R, z.im ≠ 0 → ‖f z‖ ≤ C / |z.im|) {z : ℂ} (hz : ‖z‖ < R / 2) (h0 : z ≠ 0) :
    ‖f z‖ ≤ 16 * C / ‖z‖ := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hzR : z ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
  by_cases h : ‖z‖ / 4 ≤ |z.im|
  · have h1 : z.im ≠ 0 := fun h' => by rw [h', abs_zero] at h; linarith
    refine (hb z hzR h1).trans ?_
    rw [div_le_div_iff₀ (abs_pos.2 h1) hzp]
    nlinarith
  · push Not at h
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have him2 : z.im ^ 2 ≤ (‖z‖ / 4) ^ 2 := by rw [← sq_abs z.im]; exact pow_le_pow_left₀ (abs_nonneg _) h.le 2
    have hre2 : (3 / 4 * ‖z‖) ^ 2 ≤ |z.re| ^ 2 := by rw [sq_abs]; nlinarith
    have hre : 3 / 4 * ‖z‖ ≤ |z.re| := le_of_sq_le_sq hre2 (abs_nonneg _) |> fun h => h
    have hre' : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    set ρ : ℝ := |z.re| / 2 with hρ
    have hρ0 : 0 < ρ := by rw [hρ]; linarith
    have hsub : ∀ w ∈ closedBall (z.re : ℂ) ρ, w ∈ ball (0 : ℂ) R ∧ w ≠ 0 := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have h1 : ‖(z.re : ℂ)‖ = |z.re| := by rw [Complex.norm_real, Real.norm_eq_abs]
      constructor
      · rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' w (z.re : ℂ)
        rw [h1] at this; linarith
      · rintro rfl
        rw [zero_sub, norm_neg, h1] at hw; linarith
    have hzr : z - z.re = (z.im : ℂ) * I := by
      apply Complex.ext <;> simp
    have hzn : ‖z - z.re‖ = |z.im| := by
      rw [hzr, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h2 := ring_bound (x := z.re) hρ0 hC (fun w hw => hd w (hsub w hw).1 (hsub w hw).2)
      (fun w hw => hb w (hsub w hw).1) (z := z) (by rw [mem_closedBall, dist_eq_norm, hzn]; linarith)
    have h3 : ρ ^ 2 ≤ ‖(z - z.re) ^ 2 - (ρ : ℂ) ^ 2‖ := by
      have : (z - z.re) ^ 2 - (ρ : ℂ) ^ 2 = ((-(z.im ^ 2 + ρ ^ 2) : ℝ) : ℂ) := by
        rw [hzr]; push_cast; linear_combination (z.im : ℂ) ^ 2 * Complex.I_sq
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg z.im]
    have h4 : ‖f z‖ * ρ ^ 2 ≤ 2 * C * ρ := (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans h2
    have h5 : ‖f z‖ * ρ ≤ 2 * C := by
      have : ‖f z‖ * ρ * ρ ≤ 2 * C * ρ := by nlinarith
      exact le_of_mul_le_mul_right this hρ0
    rw [le_div_iff₀ hzp]
    have h6 : ‖z‖ ≤ 8 / 3 * ρ := by rw [hρ]; linarith
    calc ‖f z‖ * ‖z‖ ≤ ‖f z‖ * (8 / 3 * ρ) := mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
      _ ≤ 16 * C := by nlinarith

variable {D : ℂ → ℂ} {C R : ℝ}

/-- The derivative extends across the punctured interval. -/
theorem exists_across (hd : DifferentiableOn ℂ D H) (hb : ∀ z ∈ H, ‖deriv D z‖ ≤ C / z.im)
    (h0 : ∀ x : ℝ, x ≠ 0 → |x| < R → Tendsto (fun z => (D z).re) (𝓝[H] (x : ℂ)) (𝓝 0)) :
    ∃ f : ℂ → ℂ, (∀ z ∈ ball (0 : ℂ) R, z ≠ 0 → DifferentiableAt ℂ f z) ∧
      (∀ z ∈ ball (0 : ℂ) R, z.im ≠ 0 → ‖f z‖ ≤ C / |z.im|) ∧ ∀ z ∈ H, f z = deriv D z := by
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  set w := oddExtension (fun z => (D z).re) with hw
  have hharm : ∀ z ∈ H, HarmonicAt (fun z => (D z).re) z := fun z hz =>
    (hd.analyticAt (hHo.mem_nhds hz)).harmonicAt_re
  have hU : IsOpen (ball (0 : ℂ) R \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hwh : HarmonicOnNhd w (ball (0 : ℂ) R \ {0}) := by
    refine InteractingSLE.Analysis.SchwarzHarmonic.harmonicOnNhd_oddExtension hU (fun z hz => ⟨?_, ?_⟩)
      (fun z hz => hharm z hz.2) (fun x hx => ?_)
    · rw [mem_ball_zero_iff, RCLike.norm_conj]; exact mem_ball_zero_iff.1 hz.1
    · intro h
      exact hz.2 ((map_eq_zero (starRingEnd ℂ)).1 h)
    · refine (h0 x (fun h => hx.2 (by rw [h]; simp)) ?_).mono_left (nhdsWithin_mono _ inter_subset_right)
      have := mem_ball_zero_iff.1 hx.1
      rwa [Complex.norm_real, Real.norm_eq_abs] at this
  -- the complex derivative of a harmonic function
  set f : ℂ → ℂ := fun z => fderiv ℝ w z 1 - I * fderiv ℝ w z I with hf
  have key : ∀ {G : ℂ → ℂ} {z : ℂ}, DifferentiableAt ℂ G z → w =ᶠ[𝓝 z] (fun z => (G z).re) → f z = deriv G z := by
    intro G z hG he
    have h1 : HasFDerivAt (fun z => (G z).re) (Complex.reCLM.comp ((fderiv ℂ G z).restrictScalars ℝ)) z :=
      Complex.reCLM.hasFDerivAt.comp z (hG.hasFDerivAt.restrictScalars ℝ)
    simp only [hf]
    rw [he.fderiv_eq, h1.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply]
    rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, smul_eq_mul, smul_eq_mul, one_mul]
    apply Complex.ext <;> simp
  have hfH : ∀ z ∈ H, f z = deriv D z := fun z hz => key (hd.differentiableAt (hHo.mem_nhds hz)) (by
    filter_upwards [hHo.mem_nhds hz] with u hu
    exact InteractingSLE.Analysis.SchwarzHarmonic.oddExtension_of_pos hu)
  refine ⟨f, fun z hz hz0 => HarmonicAt.differentiableAt_complex_partial (hwh z ⟨hz, hz0⟩), fun z hz him => ?_, hfH⟩
  rcases lt_or_gt_of_ne him with h | h
  · have hcz : (starRingEnd ℂ) z ∈ H := by change 0 < ((starRingEnd ℂ) z).im; rw [Complex.conj_im]; linarith
    have hG : HasDerivAt (fun u => -(starRingEnd ℂ) (D ((starRingEnd ℂ) u)))
        (-(starRingEnd ℂ) (deriv D ((starRingEnd ℂ) z))) z := by
      have := (hd.differentiableAt (hHo.mem_nhds hcz)).hasDerivAt.conj_conj
      rw [Complex.conj_conj] at this
      exact this.neg
    have h1 := key hG.differentiableAt (by
      have hlow : {u : ℂ | u.im < 0} ∈ 𝓝 z := (isOpen_lt Complex.continuous_im continuous_const).mem_nhds h
      filter_upwards [hlow] with u hu
      rw [hw]
      have h2 := InteractingSLE.Analysis.SchwarzHarmonic.oddExtension_conj (fun z => (D z).re) ((starRingEnd ℂ) u)
      rw [Complex.conj_conj] at h2
      rw [h2, InteractingSLE.Analysis.SchwarzHarmonic.oddExtension_of_pos
        (show 0 < ((starRingEnd ℂ) u).im by rw [Complex.conj_im]; have : u.im < 0 := hu; linarith)]
      simp)
    rw [h1, hG.deriv, norm_neg, RCLike.norm_conj]
    refine (hb _ hcz).trans ?_
    rw [Complex.conj_im, abs_of_neg h]
  · rw [hfH z h, abs_of_pos h]; exact hb z h

/-- **Smallness from zero boundary limits.** -/
theorem small_re (hC : 0 ≤ C) (hR : 0 < R) (hd : DifferentiableOn ℂ D H)
    (hb : ∀ z ∈ H, ‖deriv D z‖ ≤ C / z.im)
    (h0 : ∀ x : ℝ, x ≠ 0 → |x| < R → Tendsto (fun z => (D z).re) (𝓝[H] (x : ℂ)) (𝓝 0))
    {z : ℂ} (hz : z ∈ H) (hzR : ‖z‖ < R / 2) : |(D z).re| ≤ 32 * C / R * ‖z‖ := by
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  obtain ⟨f, hfd, hfb, hfH⟩ := exists_across hd hb h0
  set r : ℝ := R / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hball : ∀ z ∈ ball (0 : ℂ) r, z ∈ ball (0 : ℂ) R := fun z hz => ball_subset_ball (by rw [hr]; linarith) hz
  set P : ℂ → ℂ := fun z => z * f z with hP
  have hPb : ∀ z ∈ ball (0 : ℂ) r \ {0}, ‖P z‖ ≤ 16 * C := by
    intro z hz
    have h1 := pole_bound hC hfd hfb (mem_ball_zero_iff.1 hz.1) hz.2
    have h2 : 0 < ‖z‖ := norm_pos_iff.2 hz.2
    simp only [hP, norm_mul]
    calc ‖z‖ * ‖f z‖ ≤ ‖z‖ * (16 * C / ‖z‖) := mul_le_mul_of_nonneg_left h1 h2.le
      _ = 16 * C := by field_simp
  have hPd : DifferentiableOn ℂ P (ball (0 : ℂ) r \ {0}) := fun z hz =>
    (differentiableAt_id.mul (hfd z (hball z hz.1) hz.2)).differentiableWithinAt
  set ψ := Function.update P 0 (limUnder (𝓝[≠] 0) P) with hψ
  have hψd : DifferentiableOn ℂ ψ (ball 0 r) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ hr0) hPd
      ⟨16 * C, by rintro _ ⟨z, hz, rfl⟩; exact hPb z hz⟩
  have hψe : ∀ z, z ≠ 0 → ψ z = z * f z := fun z hz => Function.update_of_ne hz _ _
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr0
  have hψb : ∀ z ∈ ball (0 : ℂ) r, ‖ψ z‖ ≤ 16 * C := by
    intro z hz
    by_cases h : z = 0
    · have hc : Tendsto (fun z => ‖ψ z‖) (𝓝[≠] 0) (𝓝 ‖ψ 0‖) :=
        ((hψd.differentiableAt (ball_mem_nhds _ hr0)).continuousAt.norm.tendsto).mono_left nhdsWithin_le_nhds
      rw [h]
      refine le_of_tendsto hc ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hr0)] with u hu hu'
      rw [hψe u hu]; exact hPb u ⟨hu', hu⟩
    · rw [hψe z h]; exact hPb z ⟨hz, h⟩
  set c := ψ 0 with hc
  set k := dslope ψ 0 with hk
  have hkd : DifferentiableOn ℂ k (ball 0 r) := (Complex.differentiableOn_dslope (ball_mem_nhds _ hr0)).2 hψd
  obtain ⟨K, hK⟩ := hkd.isExactOn_ball
  set S : Set ℂ := H ∩ ball 0 r with hS
  have hSc : Convex ℝ S := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have hSo : IsOpen S := hHo.inter isOpen_ball
  have hne : ∀ u ∈ H, u ≠ (0 : ℂ) := fun u hu h => by
    have : 0 < u.im := hu
    rw [h] at this; simp at this
  have hE : ∀ u ∈ S, HasDerivAt (fun u => D u - c * Complex.log u - K u) 0 u := by
    intro u hu
    have h1 := (hd.differentiableAt (hHo.mem_nhds hu.1)).hasDerivAt
    have h2 := (Complex.hasDerivAt_log (show u ∈ slitPlane from Or.inr (ne_of_gt hu.1))).const_mul c
    have h3 := (h1.sub h2).sub (hK u hu.2)
    have h4 : (u - 0) • k u = ψ u - c := sub_smul_dslope ψ 0 u
    rw [sub_zero, smul_eq_mul, hψe u (hne u hu.1), hfH u hu.1] at h4
    have h5 : c * u⁻¹ = deriv D u - k u := by
      rw [← div_eq_mul_inv, div_eq_iff (hne u hu.1)]; linear_combination h4
    rw [h5, sub_sub_cancel, sub_self] at h3
    exact h3
  obtain ⟨a, ha⟩ : ∃ a, ∀ u ∈ S, D u - c * Complex.log u - K u = a := by
    by_cases hSn : S.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hSn
      refine ⟨_, fun u hu => hSo.is_const_of_deriv_eq_zero hSc.isPreconnected
        (fun u hu => (hE u hu).differentiableAt.differentiableWithinAt) (fun u hu => (hE u hu).deriv) hu hu₀⟩
    · exact ⟨0, fun u hu => absurd ⟨u, hu⟩ hSn⟩
  have hKc : ∀ u ∈ ball (0 : ℂ) r, ContinuousAt K u := fun u hu => (hK u hu).continuousAt
  have hxH : ∀ x : ℝ, (𝓝[H] (x : ℂ)).NeBot := fun x => mem_closure_iff_nhdsWithin_neBot.1 (by
    have h1 : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
    rw [h1]; simp)
  have hxb : ∀ x : ℝ, |x| < r → (x : ℂ) ∈ ball (0 : ℂ) r := fun x hx => by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hev : ∀ x : ℝ, |x| < r → ∀ᶠ u in 𝓝[H] (x : ℂ), u ∈ S := fun x hx =>
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (hxb x hx)))
  have hlim : ∀ (x : ℝ) (ℓ : ℂ), x ≠ 0 → |x| < r → Tendsto Complex.log (𝓝[H] (x : ℂ)) (𝓝 ℓ) →
      (c * ℓ).re + (K x).re + a.re = 0 := by
    intro x ℓ hx0 hx hℓ
    have := hxH x
    have h1 : Tendsto (fun u => (c * Complex.log u + K u + a).re) (𝓝[H] (x : ℂ)) (𝓝 (c * ℓ + K x + a).re) :=
      (Complex.continuous_re.tendsto _).comp (((hℓ.const_mul c).add
        ((hKc x (hxb x hx)).tendsto.mono_left nhdsWithin_le_nhds)).add tendsto_const_nhds)
    have h2 : Tendsto (fun u => (D u).re) (𝓝[H] (x : ℂ)) (𝓝 (c * ℓ + K x + a).re) := by
      refine h1.congr' ?_
      filter_upwards [hev x hx] with u hu
      rw [← ha u hu]; congr 1; ring
    have h3 := tendsto_nhds_unique h2 (h0 x hx0 (hx.trans (by rw [hr]; linarith)))
    simpa [Complex.add_re] using h3
  have hpos : ∀ x : ℝ, 0 < x → x < r → c.re * Real.log x + (K x).re + a.re = 0 := by
    intro x hx hxr
    have h1 : Tendsto Complex.log (𝓝[H] (x : ℂ)) (𝓝 (Real.log x : ℂ)) := by
      rw [Complex.ofReal_log hx.le]
      exact (continuousAt_clog (Complex.ofReal_mem_slitPlane.2 hx)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 := hlim x _ hx.ne' (by rwa [abs_of_pos hx]) h1
    simpa [Complex.mul_re] using h2
  have hneg : ∀ x : ℝ, 0 < x → x < r → c.re * Real.log x - c.im * π + (K ((-x : ℝ) : ℂ)).re + a.re = 0 := by
    intro x hx hxr
    have h1 : Tendsto Complex.log (𝓝[H] ((-x : ℝ) : ℂ)) (𝓝 (Real.log x + π * I)) := by
      have h2 := Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := ((-x : ℝ) : ℂ))
        (by simpa using hx) (by simp)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hx] at h2
      exact h2.mono_left (nhdsWithin_mono _ fun u hu => le_of_lt (show 0 < u.im from hu))
    have h2 := hlim (-x) _ (by linarith) (by rwa [abs_neg, abs_of_pos hx]) h1
    simpa [Complex.mul_re] using h2
  have hTpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < r :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hr0) fun x hx => hx
  have hKp : Tendsto (fun x : ℝ => (K (x : ℂ)).re) (𝓝[>] 0) (𝓝 (K 0).re) := by
    refine (Complex.continuous_re.tendsto _).comp ((hKc 0 h0r).tendsto.comp ?_)
    exact (by simpa using (Complex.continuous_ofReal.tendsto 0) : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0)).mono_left
      nhdsWithin_le_nhds
  have hKm : Tendsto (fun x : ℝ => (K ((-x : ℝ) : ℂ)).re) (𝓝[>] 0) (𝓝 (K 0).re) := by
    refine (Complex.continuous_re.tendsto _).comp ((hKc 0 h0r).tendsto.comp ?_)
    have h1 : Continuous fun x : ℝ => ((-x : ℝ) : ℂ) := by fun_prop
    have h2 := h1.tendsto 0
    simp only [neg_zero, Complex.ofReal_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hcim : c.im = 0 := by
    have h1 : Tendsto (fun x : ℝ => (K ((-x : ℝ) : ℂ)).re - (K (x : ℂ)).re) (𝓝[>] 0) (𝓝 (c.im * π)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hTpos] with x hx
      linarith [hpos x hx.1 hx.2, hneg x hx.1 hx.2]
    have h2 := tendsto_nhds_unique h1 (hKm.sub hKp)
    rw [sub_self] at h2
    exact (mul_eq_zero.1 h2).resolve_right Real.pi_pos.ne'
  have hcre : c.re = 0 := by
    have hlog : Tendsto Real.log (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
    have h1 : Tendsto (fun x : ℝ => (-((K (x : ℂ)).re + a.re)) / Real.log x) (𝓝[>] 0) (𝓝 0) :=
      (hKp.add_const a.re).neg.div_atBot hlog
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
    filter_upwards [hTpos, hlog.eventually (eventually_lt_atBot 0)] with x hx hl
    rw [eq_div_iff hl.ne]; linarith [hpos x hx.1 hx.2]
  have hc0 : ψ 0 = 0 := Complex.ext hcre hcim
  -- the Schwarz lemma
  have hfs : ∀ u ∈ S, ‖deriv D u‖ ≤ 32 * C / R := by
    intro u hu
    have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hψd (R₂ := 16 * C) (fun w hw => by
      rw [hc0, mem_closedBall_zero_iff]; exact hψb w hw) hu.2
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 (hne u hu.1)
    rw [hc0, dist_zero_right, dist_zero_right, hψe u (hne u hu.1), hfH u hu.1, norm_mul] at h1
    have h2 : ‖deriv D u‖ ≤ 16 * C / r := by
      have : ‖u‖ * ‖deriv D u‖ ≤ ‖u‖ * (16 * C / r) := by linarith
      exact le_of_mul_le_mul_left this hu0
    refine h2.trans (le_of_eq ?_)
    rw [hr]; field_simp; ring
  have hzS : z ∈ S := ⟨hz, mem_ball_zero_iff.2 hzR⟩
  have hx1 : ∀ x : ℝ, 0 < x → x < r → |(D z).re| ≤ 32 * C / R * ‖z - x‖ := by
    intro x hx hxr
    have := hxH x
    have hxr' : |x| < r := by rwa [abs_of_pos hx]
    have h1 : Tendsto (fun u => |(D z).re - (D u).re|) (𝓝[H] (x : ℂ)) (𝓝 |(D z).re - 0|) :=
      (tendsto_const_nhds.sub (h0 x hx.ne' (hxr'.trans (by rw [hr]; linarith)))).abs
    have h2 : Tendsto (fun u : ℂ => 32 * C / R * ‖z - u‖) (𝓝[H] (x : ℂ)) (𝓝 (32 * C / R * ‖z - x‖)) := by
      have : Continuous fun u : ℂ => 32 * C / R * ‖z - u‖ := by fun_prop
      exact (this.tendsto _).mono_left nhdsWithin_le_nhds
    rw [sub_zero] at h1
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [hev x hxr'] with u hu
    have h3 := hSc.norm_image_sub_le_of_norm_deriv_le (fun w hw => hd.differentiableAt (hHo.mem_nhds hw.1)) hfs hu hzS
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h3
  have h4 : Tendsto (fun x : ℝ => 32 * C / R * ‖z - x‖) (𝓝[>] 0) (𝓝 (32 * C / R * ‖z‖)) := by
    have h5 : Continuous fun x : ℝ => 32 * C / R * ‖z - x‖ := by fun_prop
    have h6 := h5.tendsto 0
    simp only [Complex.ofReal_zero, sub_zero] at h6
    exact h6.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h4 (hTpos.mono fun x hx => hx1 x hx.1 hx.2)

end IGBlueprint.Lib.N29_7Fin
