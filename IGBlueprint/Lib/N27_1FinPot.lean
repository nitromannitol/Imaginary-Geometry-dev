import IGBlueprint.Lib.N25_5Fin
import IGBlueprint.Lib.N22_1FinMean

/-!
# Node 27.1: a Green potential vanishes on an exposed bank

`green_bank`: let `v` be harmonic in the half disk of a bank chart `f` of the open set `A`, and let
its pairings with the tests of the half disk be the Green covariances in `A` of their pushes with a
fixed test `S`. Then `v` tends to zero at every point of the diameter.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Function
open scoped ENNReal ComplexConjugate
open IGBlueprint LQGMetric IGBlueprint.Lib.N26_2 QuantumZipper
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open InteractingSLE.GFF (bumpFun bumpMass bumpMass_pos integral_mul_bumpFun_of_harmonic
  tsupport_bumpFun_subset contDiff_bumpFun bumpFun_nonneg bumpFun_le hasCompactSupport_bumpFun)

namespace IGBlueprint.Lib.N27_1Fin

open N25_5BankRectangle N25_5BankPairing N25_5BankCovariance N25_5BankTests N25_5Fin N26_6

theorem oddAcross_lim {r : ℝ} {v : ℂ → ℝ} (h : oddAcross r v) :
    ∀ x ∈ Ioo (-r) r, Tendsto v (𝓝[H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨u, h1, h2, h3⟩ := h
  intro x hx
  have hxb : (x : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx
  have h0 : u x = 0 := by
    have := h3 x hxb
    rw [show star (x : ℂ) = (x : ℂ) from Complex.conj_ofReal x] at this
    linarith
  have hc : Tendsto u (𝓝[H] (x : ℂ)) (𝓝 0) := by
    have := (h1 _ hxb).1.continuousAt.tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxb)] with z hz hz'
  exact h2 ⟨hz, hz'⟩

theorem green_bank {U A : Window} (hU : ZBAdmissible U) (hAU : A ≤ U) (S : Test U) {r : ℝ}
    {f : ℂ → ℂ} (hf : bankChart (points A) r f) {v : ℂ → ℝ} (hv : Harmonic (halfDisk r) v)
    (hS : ∀ (ψ : Test (hCap r)) (φ : Test U),
      (φ : ℂ → ℝ) = (confPushTest (bankBijection hf) ψ : Test (bankImage hf)) →
      ∫ w, v w * ψ w = greenCov (points A) S φ) :
    ∀ x ∈ Ioo (-r) r, Tendsto v (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hr : 0 < r := hf.1
  set C := greenCov (points A) S S with hC
  have hC0 : 0 ≤ C := N26_1Fin.greenCov_nonneg hU hAU S
  -- the pairing bound
  have key : ∀ (ψ : Test (hCap r)) (φ' : Test (bankImage hf)), φ' = confPushTest (bankBijection hf) ψ →
      (∫ w, v w * ψ w) ^ 2 ≤ C * greenCov (points A) φ' φ' := by
    rintro ψ φ' rfl
    set φ' := confPushTest (bankBijection hf) ψ with hφ'
    let φ : Test U := ⟨φ', φ'.contDiff, φ'.hasCompactSupport, φ'.tsupport_subset.trans
      ((image_subset_iff.2 hf.2.2.2.1).trans hAU)⟩
    have e : (φ : ℂ → ℝ) = φ' := rfl
    rw [hS ψ φ e, ← e]
    have h1 := N22_1Fin.cs_green hU hAU S φ
    have h2 := N26_1Fin.greenCov_nonneg hU hAU φ
    calc greenCov (points A) S φ ^ 2 = |greenCov (points A) S φ| ^ 2 := (sq_abs _).symm
      _ ≤ (√C * √(greenCov (points A) φ φ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hC0, Real.sq_sqrt h2]
  -- boundedness on the smaller half disks
  have hbd : ∀ u, 0 < u → u < r → ∃ B, ∀ w ∈ halfDisk u, |v w| ≤ B := by
    intro u hu0 hu
    set κ : ℝ := min (1 / 4) ((r - u) / (16 * u)) with hκ
    have hκ0 : 0 < κ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have hκ1 : κ ≤ 1 / 4 := min_le_left _ _
    have hκ2 : κ * u ≤ (r - u) / 16 := by
      calc κ * u ≤ (r - u) / (16 * u) * u := mul_le_mul_of_nonneg_right (min_le_right _ _) hu0.le
        _ = _ := by field_simp
    have hbm := bumpMass_pos
    set e₁ : ℝ := expNegInvGlue 1 with he₁
    have he₁0 : 0 < e₁ := expNegInvGlue.pos_of_pos one_pos
    set B2 : ℝ := C * (384 * Real.pi * e₁ ^ 2 / (κ ^ 3 * bumpMass ^ 2)) with hB2
    refine ⟨√B2, fun w hw => Real.abs_le_sqrt ?_⟩
    have hy : 0 < w.im := hw.1
    have hyu : w.im ≤ u := ((le_abs_self _).trans (Complex.abs_im_le_norm w)).trans
      (mem_ball_zero_iff.1 hw.2).le
    set δ : ℝ := κ * w.im with hδ
    have hδ0 : 0 < δ := mul_pos hκ0 hy
    have hδ1 : δ ≤ w.im / 4 := by rw [hδ]; nlinarith
    have hδ2 : δ ≤ (r - u) / 16 := (mul_le_mul_of_nonneg_left hyu hκ0.le).trans hκ2
    have hm : 0 < δ ^ 2 * bumpMass := by positivity
    have hR := bump_rect (s := (u + r) / 2) hw hδ0 (by linarith)
    have hsR := closedBall_sub_rect (w := w) hδ0 (by linarith)
    have hsub : closedBall w δ ⊆ halfDisk r := fun z hz =>
      ⟨(hsR (closedBall_subset_closedBall (by linarith) hz)).2.1, ball_subset_ball (by linarith)
        (hR (hsR (closedBall_subset_closedBall (by linarith) hz)))⟩
    have hτs : tsupport (fun z => (δ ^ 2 * bumpMass)⁻¹ * bumpFun w δ z) ⊆ closedBall w δ := by
      refine (closure_mono fun z hz => ?_).trans (tsupport_bumpFun_subset hδ0)
      exact right_ne_zero_of_mul hz
    let τ : Test (hCap r) := ⟨fun z => (δ ^ 2 * bumpMass)⁻¹ * bumpFun w δ z,
      contDiff_const.mul (contDiff_bumpFun w δ),
      (isCompact_closedBall w δ).of_isClosed_subset (isClosed_tsupport _) hτs,
      by rw [coe_hCap]; exact hτs.trans hsub⟩
    have hτv : ∀ z, τ z = (δ ^ 2 * bumpMass)⁻¹ * bumpFun w δ z := fun _ => rfl
    have h7 := integral_mul_bumpFun_of_harmonic (isOpen_hd r) hv hδ0 hsub
    have h8 : ∫ z, v z * τ z = v w := by
      calc ∫ z, v z * τ z = (δ ^ 2 * bumpMass)⁻¹ * ∫ z, v z * bumpFun w δ z := by
            rw [← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun z => by
              show v z * ((δ ^ 2 * bumpMass)⁻¹ * bumpFun w δ z) = _ * (_ * _)
              ring)
        _ = _ := by rw [h7]; field_simp
    have hτR : tsupport (τ : ℂ → ℝ) ⊆ bankRect (w.re - 3 * δ) (w.re + 3 * δ) (w.im + 2 * δ) :=
      hτs.trans ((closedBall_subset_closedBall (by linarith)).trans hsR)
    have h9 := (bankPush_cov_le hf (le_refl A) τ (by linarith : w.re - 3 * δ ≤ w.re + 3 * δ)
      (by linarith) (by linarith : (u + r) / 2 < r) hR hτR).2
    have h10 : ∫ z, τ z ^ 2 ≤ ((δ ^ 2 * bumpMass)⁻¹ * e₁) ^ 2 *
        ((w.re + 3 * δ - (w.re - 3 * δ)) * (w.im + 2 * δ)) := by
      refine integral_sq_le τ.continuous τ.hasCompactSupport (K := closedBall w δ) (by linarith) (by linarith)
        ((closedBall_subset_closedBall (by linarith)).trans hsR) (fun z _ => ?_) fun z hz => ?_
      · rw [hτv, abs_of_nonneg (mul_nonneg (inv_nonneg.2 hm.le) (bumpFun_nonneg w δ z))]
        exact mul_le_mul_of_nonneg_left (bumpFun_le w δ z) (inv_nonneg.2 hm.le)
      · exact image_eq_zero_of_notMem_tsupport fun h => hz (hτs h)
    rw [← h8]
    refine (key τ _ rfl).trans ?_
    rw [hB2]
    refine mul_le_mul_of_nonneg_left (h9.trans ?_) hC0
    have h4 : (w.im + 2 * δ) ^ 3 ≤ (2 * w.im) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    calc 2 * Real.pi * (w.im + 2 * δ) ^ 2 * ∫ z, τ z ^ 2
        ≤ 2 * Real.pi * (w.im + 2 * δ) ^ 2 * (((δ ^ 2 * bumpMass)⁻¹ * e₁) ^ 2 *
          ((w.re + 3 * δ - (w.re - 3 * δ)) * (w.im + 2 * δ))) :=
          mul_le_mul_of_nonneg_left h10 (by positivity)
      _ = (w.im + 2 * δ) ^ 3 * (12 * Real.pi * e₁ ^ 2 * δ * ((δ ^ 2 * bumpMass)⁻¹) ^ 2) := by ring
      _ ≤ (2 * w.im) ^ 3 * (12 * Real.pi * e₁ ^ 2 * δ * ((δ ^ 2 * bumpMass)⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 96 * Real.pi * e₁ ^ 2 / (κ ^ 3 * bumpMass ^ 2) := by
          rw [hδ]
          field_simp
          ring
      _ ≤ _ := by gcongr; norm_num
  -- local integrability
  have hint : LocallyIntegrableOn (oddExt v) (ball (0 : ℂ) r) := by
    refine locallyIntegrableOn_of_halfDisks (u := fun n : ℕ => r - r / ((n : ℝ) + 2)) ?_ fun n => ?_
    · have h1 : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_div_atTop r
      simpa using (tendsto_const_nhds (x := r)).sub h1
    · have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : 0 < r / ((n : ℝ) + 2) := by positivity
      have h2 : r / ((n : ℝ) + 2) < r := div_lt_self hr (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
      obtain ⟨B, hB⟩ := hbd _ (sub_pos.2 h2) (by linarith)
      have hm : MeasurableSet (halfDisk (r - r / ((n : ℝ) + 2))) := (isOpen_hd _).measurableSet
      have hfin : IsFiniteMeasure (volume.restrict (halfDisk (r - r / ((n : ℝ) + 2)))) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono (inter_subset_right : halfDisk _ ⊆ ball _ _)).trans_lt measure_ball_lt_top⟩
      have hcv : ContinuousOn v (halfDisk (r - r / ((n : ℝ) + 2))) := fun w hw =>
        (hv w ⟨hw.1, ball_subset_ball (by linarith) hw.2⟩).1.continuousAt.continuousWithinAt
      exact Integrable.of_bound (hcv.aestronglyMeasurable hm) B ((ae_restrict_iff' hm).2
        (Eventually.of_forall fun w hw => by rw [Real.norm_eq_abs]; exact hB w hw))
  -- transverse readings
  refine oddAcross_lim (oddAcross_of_countable hr hv hint fun j => ?_)
  obtain ⟨h1, -, h3⟩ := oddPart_mem (r := r) (φ := distGen ⟨ball 0 r, isOpen_ball⟩ j)
    ⟨(distGen ⟨ball 0 r, isOpen_ball⟩ j).contDiff, (distGen ⟨ball 0 r, isOpen_ball⟩ j).hasCompactSupport,
      (distGen ⟨ball 0 r, isOpen_ball⟩ j).tsupport_subset⟩
  obtain ⟨h4, ρ, h5, h6, h7⟩ := trace_support h1 h3 hr
  set ψ := dI (oddPart (distGen ⟨ball 0 r, isOpen_ball⟩ j)) with hψ
  set c : ℝ := (2 * Real.pi) * (∫ x in -ρ..ρ, ψ x ^ 2) * ∫ y in (0 : ℝ)..1, bb y ^ 2 with hc
  have hpow : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hev : ∀ᶠ n : ℕ in atTop, ρ + ((2 : ℝ) ^ n)⁻¹ < (ρ + r) / 2 := by
    filter_upwards [hpow.eventually (gt_mem_nhds (show 0 < (r - ρ) / 2 by linarith))] with n hn
    linarith
  have hsq : Tendsto (fun n => (against v (bankTest (hCap r) ψ n)) ^ 2) atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ => C * (c * ((2 : ℝ) ^ n)⁻¹)) atTop (𝓝 0) := by
      simpa using (hpow.const_mul c).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun n => sq_nonneg _) ?_ hup
    filter_upwards [hev] with n hn
    exact (key (bankTest (hCap r) ψ n) _ rfl).trans (mul_le_mul_of_nonneg_left
      (bankTest_cov_decay hf (le_refl A) h5.le h4 h7 hn (by linarith)).2 hC0)
  have hs := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hs
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (hs.congr fun n => ?_)
  exact Real.sqrt_sq_eq_abs _

end IGBlueprint.Lib.N27_1Fin
