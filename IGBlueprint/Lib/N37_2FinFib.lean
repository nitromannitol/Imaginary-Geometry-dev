import IGBlueprint.Lib.N37_2FinNice
import IGBlueprint.Lib.N30_4FinOwHBank

/-!
# Node 37.2: a centred Green field in a chart at a bank

`fibre_nice`: a centred field with the Green covariance of a window `A`, read in a chart of a half disk at a bank of `A`,
vanishes at the bank in the sense of `Nice`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib N22_1Fin LQGMetric N25_5BankPairing N25_5BankRectangle N25_5BankCovariance N26_2
open InteractingSLE.GFF (bumpFun bumpMass bumpMass_pos bumpFun_nonneg bumpFun_le tsupport_bumpFun_subset coe_bumpTest)

variable {U A : Window} {r : ℝ} {f : ℂ → ℂ}

/-- **The second moment of one reading.** -/
theorem fibre_var (hA : ZBAdmissible A) (hAU : A ≤ U) (hf : bankChart (points A) r f)
    (μ : Measure (Fld U)) [IsProbabilityMeasure μ]
    (hμ : ∀ φ : Test U, ∫ k, cis (k φ) ∂μ = charGaussian 0 (greenCov (points A) φ φ))
    (ψ : Test (hCap r)) {a b e s : ℝ} (hab : a ≤ b) (he : 0 ≤ e) (hs : s < r) (hR : bankRect a b e ⊆ ball 0 s)
    (hψ : tsupport ψ ⊆ bankRect a b e) :
    ∫⁻ k, ENNReal.ofReal ((pullAdd (hCap r) f (fun _ => 0) k ψ) ^ 2) ∂μ ≤
      ENNReal.ofReal ((2 * π) * e ^ 2 * ∫ z, (ψ z) ^ 2) := by
  have hV : points (hCap r) = halfDisk r := N25_5Fin.coe_hCap r
  have hd : DifferentiableOn ℂ f (points (hCap r)) := by rw [hV]; exact hf.2.1
  have hi : InjOn f (points (hCap r)) := by rw [hV]; exact hf.2.2.1
  have hm : MapsTo f (points (hCap r)) (points U) := by
    rw [hV]; exact fun w hw => hAU (hf.2.2.2.1 hw)
  obtain ⟨Q, hQ, -, hQp⟩ := N21_2Fin.pullAdd_formula_with_testValues hd hi hm
  have hQ' : (Q ψ : ℂ → ℝ) = SupercriticalConformalCovariance.confPushTest (bankBijection hf) ψ := by
    funext y
    rw [hQ]
    show _ = (f '' halfDisk r).indicator (fun y => ‖deriv (Function.invFunOn f ((hCap r : Window) : Set ℂ)) y‖ ^ 2 *
      ψ (Function.invFunOn f ((hCap r : Window) : Set ℂ) y)) y
    rw [hV, N25_5Fin.coe_hCap]
  have hG : GreenGiven μ ⊥ (fun k : Fld U => k) (fun _ => 0) (points ∘ fun _ => A) := by
    refine ⟨aemeasurable_const, fun B _ => N26_1Fin.known_const _ B, fun φ => ?_⟩
    exact (N26_1Fin.condExp_bot_ae _).trans (ae_of_all _ fun _ => hμ φ)
  have h0 : 0 ≤ ∫ z, (ψ z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h1 := (bankPush_cov_le hf le_rfl ψ hab he hs hR hψ).2
  have h2 := N25_5Fin.lintegral_sq_le (P := μ) bot_le hG (Q ψ) (S := univ) MeasurableSet.univ
    (C := (2 * π) * e ^ 2 * ∫ z, (ψ z) ^ 2) (by positivity) (ae_of_all _ fun _ _ t => by
      show greenCov (points A) (t • Q ψ : Test U) (t • Q ψ : Test U) ≤ _
      rw [N30_5FinMk.gc_t hA]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
      rw [hQ']
      exact h1)
  rw [Measure.restrict_univ, measure_univ, mul_one] at h2
  refine le_trans (le_of_eq (lintegral_congr fun k => ?_)) h2
  rw [hQp (fun _ => 0) continuousOn_const k]
  simp

/-- The bound for the averages on the scale `n`. -/
def vbd (n : ℕ) : ℝ := 2 * π * (6 * (8 * n + 18) ^ 3 * expNegInvGlue 1 ^ 2) / bumpMass ^ 2

/-- **The averages in a band have bounded second moments.** -/
theorem fibre_bav (hr : 0 < r) (hA : ZBAdmissible A) (hAU : A ≤ U) (hf : bankChart (points A) r f)
    (μ : Measure (Fld U)) [IsProbabilityMeasure μ]
    (hμ : ∀ φ : Test U, ∫ k, cis (k φ) ∂μ = charGaussian 0 (greenCov (points A) φ φ)) (n i : ℕ) {w : ℂ}
    (hw : w ∈ band r n i) :
    ∫⁻ k, ENNReal.ofReal (bav hr n i (pullAdd (hCap r) f (fun _ => 0) k) w ^ 2) ∂μ ≤ ENNReal.ofReal (vbd n) := by
  obtain ⟨h1, h2, h3⟩ := band_num hr hw
  have hδ := brad_pos hr n i
  set δ := brad r n i with hδe
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hwim : 0 < w.im := by nlinarith
  have hbm := bumpMass_pos
  set ψ : Test (hCap r) := InteractingSLE.GFF.bumpTest w hδ ((closedBall_subset_cthickening hw δ).trans (thick_band hr n i))
  have hψ : (ψ : ℂ → ℝ) = bumpFun w δ := coe_bumpTest _ _ _
  have hsb : closedBall w δ ⊆ bankRect (w.re - 3 * δ) (w.re + 3 * δ) (w.im + 2 * δ) :=
    (closedBall_subset_closedBall (by linarith)).trans (N25_5Fin.closedBall_sub_rect hδ (by nlinarith))
  have hts : tsupport ψ ⊆ closedBall w δ := by rw [hψ]; exact tsupport_bumpFun_subset hδ
  have h4 := fibre_var hA hAU hf μ hμ ψ (a := w.re - 3 * δ) (b := w.re + 3 * δ) (e := w.im + 2 * δ)
    (s := ‖w‖ + 7 * δ) (by linarith) (by linarith) (by linarith)
    (N25_5Fin.bump_rect (u := ‖w‖ + δ) ⟨hwim, mem_ball_zero_iff.2 (by linarith)⟩ hδ (by linarith)) (hts.trans hsb)
  have h5 : ∫ z, (ψ z) ^ 2 ≤ expNegInvGlue 1 ^ 2 * ((w.re + 3 * δ - (w.re - 3 * δ)) * (w.im + 2 * δ)) :=
    N25_5Fin.integral_sq_le ψ.continuous ψ.hasCompactSupport (by linarith) (by linarith) hsb
      (fun v _ => by rw [hψ, abs_of_nonneg (bumpFun_nonneg _ _ _)]; exact bumpFun_le _ _ _)
      fun v hv => image_eq_zero_of_notMem_tsupport fun h => hv (hts h)
  have he : ∀ k : Fld U, ENNReal.ofReal (bav hr n i (pullAdd (hCap r) f (fun _ => 0) k) w ^ 2) =
      ENNReal.ofReal (((δ ^ 2 * bumpMass) ^ 2)⁻¹) * ENNReal.ofReal ((pullAdd (hCap r) f (fun _ => 0) k ψ) ^ 2) := fun k => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold bav bumpField
    rw [dite_eq_left hw, div_pow, div_eq_inv_mul]
  rw [lintegral_congr he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h4 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : w.im + 2 * δ ≤ (8 * n + 18) * δ := by nlinarith
  have h7 : (w.im + 2 * δ) ^ 3 ≤ ((8 * n + 18) * δ) ^ 3 := pow_le_pow_left₀ (by linarith) h6 3
  calc ((δ ^ 2 * bumpMass) ^ 2)⁻¹ * (2 * π * (w.im + 2 * δ) ^ 2 * ∫ z, (ψ z) ^ 2)
      ≤ ((δ ^ 2 * bumpMass) ^ 2)⁻¹ * (2 * π * (w.im + 2 * δ) ^ 2 *
          (expNegInvGlue 1 ^ 2 * ((w.re + 3 * δ - (w.re - 3 * δ)) * (w.im + 2 * δ)))) := by gcongr
    _ = ((δ ^ 2 * bumpMass) ^ 2)⁻¹ * (2 * π * 6 * expNegInvGlue 1 ^ 2 * δ) * (w.im + 2 * δ) ^ 3 := by ring
    _ ≤ ((δ ^ 2 * bumpMass) ^ 2)⁻¹ * (2 * π * 6 * expNegInvGlue 1 ^ 2 * δ) * ((8 * n + 18) * δ) ^ 3 := by gcongr
    _ = vbd n := by unfold vbd; field_simp

theorem sum_band (hr : 0 < r) (n : ℕ) : ∑' i, volume (band r n i) < ⊤ := by
  have h1 : ∀ i, volume (band r n i) ≤ ENNReal.ofReal (4 * r ^ 2) * ENNReal.ofReal ((1/2 : ℝ) ^ i) := fun i => by
    have h2 : band r n i ⊆ bankRect (-(2 * r)) (2 * r) (r * (1/2) ^ i) := fun w hw => by
      obtain ⟨a1, a2, a3⟩ := band_num hr hw
      have hδ := brad_pos hr n i
      have h3 := abs_le.1 ((Complex.abs_re_le_norm w).trans (by linarith : ‖w‖ ≤ r))
      exact ⟨⟨show _ < w.re by linarith [h3.1], show w.re ≤ _ by linarith [h3.2]⟩,
        show 0 < w.im by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                         nlinarith, hw.2.1⟩
    refine (measure_mono h2).trans (le_of_eq ?_)
    rw [N25_5Fin.volume_bankRect, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine (ENNReal.tsum_le_tsum h1).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) summable_geometric_two]
  exact ENNReal.ofReal_lt_top

/-- **The residual in one fibre.** -/
theorem fibre_nice (hA : ZBAdmissible A) (hAU : A ≤ U) (hf : bankChart (points A) r f)
    (μ : Measure (Fld U)) [IsProbabilityMeasure μ]
    (hμ : ∀ φ : Test U, ∫ k, cis (k φ) ∂μ = charGaussian 0 (greenCov (points A) φ φ)) :
    ∀ᵐ k ∂μ, Nice r (pullAdd (hCap r) f (fun _ => 0) k) := by
  have hr : 0 < r := hf.1
  have hV : points (hCap r) = halfDisk r := N25_5Fin.coe_hCap r
  have hd : DifferentiableOn ℂ f (points (hCap r)) := by rw [hV]; exact hf.2.1
  have hi : InjOn f (points (hCap r)) := by rw [hV]; exact hf.2.2.1
  have hm : MapsTo f (points (hCap r)) (points U) := by
    rw [hV]; exact fun w hw => hAU (hf.2.2.2.1 hw)
  have hpm : Measurable fun k : Fld U => pullAdd (hCap r) f (fun _ => 0) k :=
    (N21_2Fin.measurable_pullAdd_chartFamily (U := U) (fun _ : Unit => f) (fun _ _ => 0) (fun _ => hd) (fun _ => hi)
      (fun _ => hm) (fun _ _ => measurable_const) (fun _ => continuousOn_const) fun _ _ => measurable_const).comp
      (measurable_id.prodMk (measurable_const (a := ())))
  have h1 : ∀ᵐ k ∂μ, ∀ j, Tendsto (fun n => pullAdd (hCap r) f (fun _ => 0) k (bankTest (hCap r) (den r j) n)) atTop (𝓝 0) :=
    ae_all_iff.2 fun j => by
      obtain ⟨h2, ρ, h3, h4, h5⟩ := den_ok hr j
      exact N30_4Fin.fibre_zero hA hAU hf h2 h3.le h4 h5 μ hμ
  have h2 : ∀ᵐ k ∂μ, ∀ n, sqi hr n (pullAdd (hCap r) f (fun _ => 0) k) < ⊤ := ae_all_iff.2 fun n => by
    refine ae_lt_top ((measurable_sqi hr n).comp hpm) (ne_of_lt ?_)
    have hjm : ∀ i, Measurable fun p : Fld U × ℂ => ENNReal.ofReal (bav hr n i (pullAdd (hCap r) f (fun _ => 0) p.1) p.2 ^ 2) :=
      fun i => ((measurable_bav hr n i hpm).pow_const 2).ennreal_ofReal
    unfold sqi
    rw [lintegral_tsum fun i => (Measurable.lintegral_prod_right' (hjm i)).aemeasurable]
    have h3 : ∀ i, ∫⁻ k, (∫⁻ w in band r n i, ENNReal.ofReal (bav hr n i (pullAdd (hCap r) f (fun _ => 0) k) w ^ 2)) ∂μ ≤
        ENNReal.ofReal (vbd n) * volume (band r n i) := fun i => by
      have : IsFiniteMeasure (volume.restrict (band r n i)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_band r n i).measure_lt_top⟩
      rw [lintegral_lintegral_swap (hjm i).aemeasurable, ← setLIntegral_const]
      exact setLIntegral_mono measurable_const fun w hw => fibre_bav hr hA hAU hf μ hμ n i hw
    refine (ENNReal.tsum_le_tsum h3).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (sum_band hr n)
  filter_upwards [h1, h2] with k h3 h4 using ⟨hr, h3, h4⟩

end IGBlueprint.Lib.N37_2Fin
