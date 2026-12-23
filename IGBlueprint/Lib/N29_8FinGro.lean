import IGBlueprint.Lib.N26_2Z

/-!
# Node 29.8: logarithmic growth of a conditional mean near a closed set

The copies of `N26_2.ae_scale_bound''`, `half_scale` and `E2b` for a random closed set which may reach the
real line. `chart_log`: read through a bank chart, the conditional mean has the logarithmic bound.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N29_8Fin

open IGBlueprint IGBlueprint.Lib.N26_2
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos)
open QuantumZipper (zeroGFFTestCov)

/-- **The scale bound on growing regions.** The copy of `N26_2.ae_scale_bound''`
for a random closed set which may reach the boundary. -/
theorem scale_closed {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {U : Window} {P : Measure Ω} {h M : Ω → Fld U} {K : Ω → Set ℂ} {m : ℂ → ℝ}
    (hm : Harmonic (points U) m) (hP : GFF P h m) (hC : ConditionalField G P h M)
    (hK : ∀ᵐ x ∂P, IsClosed (K x) ∧ HarmonicDist (M x) (points U \ K x))
    {Q : ℕ → Set ℂ} (hQc : ∀ n, IsCompact (Q n)) {A : ℝ≥0∞} (hA : A ≠ ⊤) {a : ℝ}
    (hQA : ∀ n : ℕ, volume (Q n) ≤ A * ENNReal.ofReal (Real.exp (a * n))) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀)
    (hQU : ∀ n : ℕ, cthickening (δ₀ * (1 / 2) ^ n) (Q n) ⊆ points U) {Bm V₀ V₁ : ℝ}
    (hBm : ∀ n : ℕ, ∀ y ∈ Q n, |m y| ≤ Bm)
    (hvar : ∀ n : ℕ, ∀ y ∈ Q n, ∀ (hδ : 0 < δ₀ * (1 / 2) ^ n)
      (hB : closedBall y (δ₀ * (1 / 2) ^ n) ⊆ points U),
      zeroGFFTestCov U (bumpTest y hδ hB) (bumpTest y hδ hB) /
        ((δ₀ * (1 / 2) ^ n) ^ 2 * bumpMass) ^ 2 ≤ V₀ + V₁ * n) :
    ∀ᵐ x ∂P, ∃ α β : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ z,
      closedBall z (2 * (δ₀ * (1 / 2) ^ n)) ⊆ points U \ K x →
      closedBall z (δ₀ * (1 / 2) ^ n) ⊆ Q n → |hvalue (M x) z| ≤ α + β * n := by
  have := hP.1
  have hδ : ∀ n : ℕ, 0 < δ₀ * (1 / 2 : ℝ) ^ n := fun n => by positivity
  have hMa : AEMeasurable M P := hC.2.1.1
  set F : ℕ → Ω × ℂ → ℝ := fun n p =>
    bumpField (Q n) (hδ n) (hQU n) (hMa.mk M p.1) p.2 with hF
  have hFm : ∀ n, Measurable (F n) := fun n =>
    measurable_bumpField (hQc n) (hδ n) (hQU n) hMa.measurable_mk
  have hmom : ∀ n : ℕ, ∀ y ∈ Q n,
      ∫⁻ ω, ENNReal.ofReal (Real.exp |F n (ω, y)|) ∂P ≤
        ENNReal.ofReal (Real.exp (V₁ / 2 * n + (Real.log 2 + Bm + V₀ / 2))) := by
    intro n y hy
    have hB : closedBall y (δ₀ * (1 / 2) ^ n) ⊆ points U :=
      (closedBall_subset_cthickening hy _).trans (hQU n)
    have e : (fun ω => ENNReal.ofReal (Real.exp |F n (ω, y)|)) =ᵐ[P]
        fun ω => ENNReal.ofReal (Real.exp |M ω (bumpTest y (hδ n) hB) /
          ((δ₀ * (1 / 2) ^ n) ^ 2 * bumpMass)|) := by
      filter_upwards [hMa.ae_eq_mk] with ω hω
      simp only [hF, bumpField, dite_eq_left hy, hω]
    rw [lintegral_congr_ae e]
    refine (lintegral_exp_bump_le G hm hP hC (hδ n) hB).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show V₁ / 2 * n + (Real.log 2 + Bm + V₀ / 2) = Real.log 2 + (Bm + (V₀ + V₁ * n) / 2) by
      ring, Real.exp_add (Real.log 2), Real.exp_log (by norm_num)]
    have h1 : |m y| ≤ Bm := hBm n y hy
    have h2 := hvar n y hy (hδ n) hB
    have h3 := Real.exp_le_exp.2 (show |m y| + zeroGFFTestCov U (bumpTest y (hδ n) hB)
      (bumpTest y (hδ n) hB) / ((δ₀ * (1 / 2) ^ n) ^ 2 * bumpMass) ^ 2 / 2 ≤
        Bm + (V₀ + V₁ * n) / 2 by linarith)
    linarith
  have hBC := ae_eventually_lintegral_lt' hFm hA hQA hmom
  filter_upwards [hBC, hK, hMa.ae_eq_mk] with x hx hKx hMx
  obtain ⟨hKc, g, hg, hrep⟩ := hKx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  have hV : IsOpen (points U \ K x) := U.isOpen.sdiff hKc
  refine ⟨(Real.log 2 + Bm + V₀ / 2) + Real.log (expNegInvGlue 1) - 2 * Real.log δ₀ -
    Real.log bumpMass, V₁ / 2 + a + 1 - 2 * Real.log (1 / 2), N,
    fun n hn z hball hBQ => ?_⟩
  have hBV : closedBall z (δ₀ * (1 / 2) ^ n) ⊆ points U \ K x :=
    (closedBall_subset_closedBall (by linarith [hδ n])).trans hball
  have hFg : ∀ y ∈ closedBall z (δ₀ * (1 / 2) ^ n), F n (x, y) = g y := by
    intro y hy
    simp only [hF]
    rw [← hMx]
    refine bumpField_eq (hδ n) (hQU n) hV hg hrep (hBQ hy) fun w hw => hball ?_
    rw [mem_closedBall] at hy hw ⊢
    linarith [dist_triangle w y z]
  have hb := abs_le_of_lintegral hV hg (hδ n) hBV hBQ (F := fun y => F n (x, y)) hFg
    (hN n hn).le
  have hlog : Real.log ((δ₀ * (1 / 2) ^ n) ^ 2 * bumpMass) =
      2 * Real.log δ₀ + 2 * n * Real.log (1 / 2) + Real.log bumpMass := by
    rw [Real.log_mul (by positivity) bumpMass_pos.ne', Real.log_pow,
      Real.log_mul hδ₀.ne' (by positivity), Real.log_pow]
    push_cast; ring
  rw [hvalue_eq hV sdiff_subset hg hrep (hball (mem_closedBall_self (by linarith [hδ n])))]
  linarith


theorem isClosed_disk_union {K : Set ℂ} (hK : IsClosed K) :
    IsClosed (invCayley ⁻¹' (K ∩ H) ∪ circle) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  have hcc : IsClosed circle := Metric.isClosed_sphere
  rw [closure_union, hcc.closure_eq] at hw
  rcases hw with hw | hw
  swap
  · exact Or.inr hw
  have hsub : invCayley ⁻¹' (K ∩ H) ⊆ closedBall 0 1 := fun v hv => by
    have hv1 : v ≠ 1 := by
      rintro rfl
      have h0 : (0 : ℝ) < (invCayley 1).im := hv.2
      rw [invCayley, sub_self, div_zero, Complex.zero_im] at h0
      exact lt_irrefl _ h0
    obtain ⟨hc, hzI⟩ := cay_invCayley hv1
    have := (norm_cay_lt_iff hzI).2 hv.2
    rw [hc] at this
    exact mem_closedBall_zero_iff.2 this.le
  have hwB : w ∈ closedBall (0 : ℂ) 1 := closure_minimal hsub isClosed_closedBall hw
  rcases (mem_closedBall_zero_iff.1 hwB).lt_or_eq with hlt | heq
  · left
    have hw1' : w ≠ 1 := by
      rintro rfl
      rw [norm_one] at hlt
      exact lt_irrefl _ hlt
    have hw1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw1')
    have hca : ContinuousAt invCayley w := by
      unfold invCayley
      exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
        (continuousAt_const.sub continuousAt_id) hw1
    have h1 := hca.continuousWithinAt.mem_closure_image hw
    refine ⟨?_, ?_⟩
    · refine hK.closure_subset_iff.2 ?_ h1
      rintro _ ⟨v, hv, rfl⟩
      exact hv.1
    · refine (norm_cay_lt_iff (cay_invCayley hw1').2).1 ?_
      rw [(cay_invCayley hw1').1]
      exact hlt
  · right
    show w ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    exact heq

/-- The scale bound in `H`. -/
theorem half_closed {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {h M : Ω → Fld hWin} {K : Ω → Set ℂ} {m : ℂ → ℝ} (hU : Greenian hWin)
    (hm : Harmonic (points hWin) m) (hP : GFF P h m) (hC : ConditionalField G P h M)
    (hK : ∀ᵐ x ∂P, IsClosed (K x) ∧ HarmonicDist (M x) (points hWin \ K x))
    {Bm : ℝ} (hBm : ∀ z ∈ points hWin, |m z| ≤ Bm) :
    ∀ᵐ x ∂P, ∃ α β : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ z,
      closedBall z (2 * (1 * (1 / 2) ^ n)) ⊆ points hWin \ K x →
      closedBall z (1 * (1 / 2) ^ n) ⊆
        closedBall 0 (2 ^ n) \ thickening (2 * (1 * (1 / 2 : ℝ) ^ n)) (points hWin)ᶜ →
      |hvalue (M x) z| ≤ α + β * n := by
  have hM0 : 0 < bumpMass := bumpMass_pos
  have he0 : 0 ≤ expNegInvGlue 1 := expNegInvGlue.nonneg _
  have hk : 0 ≤ 8 * Real.pi * expNegInvGlue 1 / bumpMass :=
    div_nonneg (mul_nonneg (by positivity) he0) hM0.le
  have hQU : ∀ n : ℕ, cthickening (1 * (1 / 2 : ℝ) ^ n)
      (closedBall 0 (2 ^ n) \ thickening (2 * (1 * (1 / 2 : ℝ) ^ n)) (points hWin)ᶜ) ⊆
        points hWin := fun n => cthickening_diff_thickening _ _ (by positivity)
  refine scale_closed G hm hP hC hK (fun n => (isCompact_closedBall _ _).diff isOpen_thickening)
    (A := (NNReal.pi : ℝ≥0∞)) ENNReal.coe_ne_top (a := 2 * Real.log 2) (fun n => ?_) one_pos hQU
    (fun n y hy => hBm y (hQU n (self_subset_cthickening _ hy)))
    (V₀ := 8 * Real.pi * expNegInvGlue 1 / bumpMass * 8)
    (V₁ := 8 * Real.pi * expNegInvGlue 1 / bumpMass * (2 * Real.log 2)) ?_
  · refine (measure_mono sdiff_subset).trans (le_of_eq ?_)
    rw [Complex.volume_closedBall, mul_comm, ← ENNReal.ofReal_pow (by positivity), exp_two_log]
  intro n y hy hδn hB
  have hyU : 0 < y.im := hQU n (self_subset_cthickening _ hy)
  have hδim : 1 * (1 / 2 : ℝ) ^ n < y.im := by
    have hmem : y - ((1 * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) * Complex.I ∈ points hWin := hB (by
      rw [mem_closedBall, dist_eq_norm,
        show y - ((1 * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) * Complex.I - y =
          -(((1 * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) * Complex.I) by ring,
        norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hδn])
    have h2 : (0 : ℝ) < (y - ((1 * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) * Complex.I).im := hmem
    rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im] at h2
    linarith
  have hv : ‖((-(4 * y.im) : ℝ) : ℂ) * Complex.I‖ ≤ 4 * y.im := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by linarith)]
  have hout : ∀ w ∈ closedBall (y + ((-(4 * y.im) : ℝ) : ℂ) * Complex.I) y.im,
      w ∉ points hWin := by
    intro w hw hwU
    have h1 : 0 < w.im := hwU
    have h2 := Complex.abs_im_le_norm (w - (y + ((-(4 * y.im) : ℝ) : ℂ) * Complex.I))
    rw [mem_closedBall, dist_eq_norm] at hw
    have e : (w - (y + ((-(4 * y.im) : ℝ) : ℂ) * Complex.I)).im = w.im - y.im + 4 * y.im := by
      rw [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have h3 := (le_abs_self _).trans h2
    rw [e] at h3
    linarith
  have hfar := var_far hWin hU hδn hδim.le hB hv hout
  have hyn : y.im ≤ 2 ^ n := (Complex.im_le_norm y).trans (by
    have := hy.1
    rwa [mem_closedBall, dist_zero_right] at this)
  have hlog : Real.log (y.im / (1 * (1 / 2 : ℝ) ^ n)) ≤ 2 * Real.log 2 * n := by
    have hp : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    have e : ((2 : ℝ) ^ n) ^ 2 * (1 * (1 / 2 : ℝ) ^ n) = 2 ^ n := by
      linear_combination (2 : ℝ) ^ n * hp
    have hq : y.im / (1 * (1 / 2 : ℝ) ^ n) ≤ ((2 : ℝ) ^ n) ^ 2 := by
      rw [div_le_iff₀ hδn, e]
      exact hyn
    calc Real.log (y.im / (1 * (1 / 2 : ℝ) ^ n)) ≤ Real.log (((2 : ℝ) ^ n) ^ 2) :=
          Real.log_le_log (div_pos (by linarith) hδn) hq
      _ = 2 * Real.log 2 * n := by rw [Real.log_pow, Real.log_pow]; ring
  refine hfar.trans ?_
  calc 8 * Real.pi * expNegInvGlue 1 * (8 + Real.log (y.im / (1 * (1 / 2) ^ n))) / bumpMass
      = 8 * Real.pi * expNegInvGlue 1 / bumpMass * (8 + Real.log (y.im / (1 * (1 / 2) ^ n))) := by
        ring
    _ ≤ 8 * Real.pi * expNegInvGlue 1 / bumpMass * (8 + 2 * Real.log 2 * n) :=
        mul_le_mul_of_nonneg_left (by linarith) hk
    _ = _ := by ring

/-- **(E2b)**: for `U = hWin` with bounded mean, the log bound in the disk coordinate. -/
theorem disk_log {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {U : Window}
    {P : Measure Ω} {h M : Ω → Fld U} {K : Ω → Set ℂ} {m : ℂ → ℝ} (hU : Greenian U)
    (hm : Harmonic (points U) m) (hP : GFF P h m) (hC : ConditionalField G P h M)
    (hK : ∀ᵐ x ∂P, IsClosed (K x) ∧ HarmonicDist (M x) (points U \ K x)) :
    ∀ᵐ x ∂P, U = hWin → (∃ Bm, ∀ z ∈ H, |m z| ≤ Bm) →
      logBound (hvalue (M x) ∘ invCayley) D (invCayley ⁻¹' (K x ∩ H) ∪ circle) := by
  by_cases hb : U = hWin ∧ ∃ Bm, ∀ z ∈ H, |m z| ≤ Bm
  swap
  · exact Eventually.of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ hb
  obtain ⟨hW, Bm, hBm⟩ := hb
  subst hW
  filter_upwards [half_closed G hU hm hP hC hK (Bm := Bm) hBm, hK] with x hx hKx _ _
  obtain ⟨α, β, N, hN⟩ := hx
  refine logBound_of_scale (isClosed_disk_union hKx.1) (δ₀ := 1)
    (α := α + 5 * β) (β := β) (N := N) one_pos fun n hn w hwD hcl => ?_
  have hp1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have hp : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hd : 0 < 2 * (1 * (1 / 2 : ℝ) ^ n) := by positivity
  have hd2 : 2 * (1 * (1 / 2 : ℝ) ^ n) ≤ 2 := by linarith
  have hw : ‖w‖ < 1 := mem_ball_zero_iff.1 hwD
  have h1w : 2 * (1 * (1 / 2 : ℝ) ^ n) ≤ ‖1 - w‖ := by
    have h1 := hcl 1 (Or.inr (by show (1 : ℂ) ∈ Metric.sphere 0 1; simp))
    rw [dist_eq_norm, norm_sub_rev] at h1
    exact h1.le
  have hDball : closedBall w (2 * (1 * (1 / 2 : ℝ) ^ n) / 2) ⊆ D :=
    closedBall_subset_of_frontier isOpen_ball hwD fun u hu => by
      have := hcl u (Or.inr (by rwa [frontier_ball (0 : ℂ) one_ne_zero] at hu))
      linarith
  have hm5 : 1 * (1 / 2 : ℝ) ^ (n + 5) = (1 / 2) ^ n / 32 := by
    rw [pow_add]; ring
  have hbig : closedBall (invCayley w) (2 * (1 * (1 / 2 : ℝ) ^ n) / 8) ⊆ points hWin \ K x := by
    intro z' hz'
    rw [mem_closedBall, dist_eq_norm] at hz'
    obtain ⟨hc, hinv, hz'I, -⟩ := disk_to_half hw hd hd2 h1w hz'
    have hcD : cay z' ∈ D := hDball (by rw [mem_closedBall, dist_eq_norm]; exact hc)
    refine ⟨(norm_cay_lt_iff hz'I).1 (mem_ball_zero_iff.1 hcD), fun hz'K => ?_⟩
    have hmem : cay z' ∈ invCayley ⁻¹' (K x ∩ H) := by
      show invCayley (cay z') ∈ K x ∩ H
      rw [hinv]
      exact ⟨hz'K, (norm_cay_lt_iff hz'I).1 (mem_ball_zero_iff.1 hcD)⟩
    have := hcl _ (Or.inl hmem)
    rw [dist_eq_norm, norm_sub_rev] at this
    linarith
  have hzn := (disk_to_half hw hd hd2 h1w (z' := invCayley w) (by simp; positivity)).2.2.2
  have h3 : closedBall (invCayley w) (3 * (1 * (1 / 2 : ℝ) ^ (n + 5))) ⊆ points hWin \ K x :=
    (closedBall_subset_closedBall (by rw [hm5]; linarith)).trans hbig
  have hb := hN (n + 5) (by omega) (invCayley w)
    ((closedBall_subset_closedBall (by rw [hm5]; linarith)).trans h3)
    (fun y hy => ⟨?_, fun hyt => ?_⟩)
  · show |hvalue (M x) (invCayley w)| ≤ α + 5 * β + β * n
    push_cast at hb
    linarith
  · rw [mem_closedBall, dist_zero_right]
    rw [mem_closedBall, dist_eq_norm] at hy
    have h4 : ‖y‖ ≤ ‖invCayley w‖ + ‖y - invCayley w‖ := by
      have := norm_add_le (invCayley w) (y - invCayley w)
      rwa [add_sub_cancel] at this
    have h5 : 2 / (2 * (1 * (1 / 2 : ℝ) ^ n)) = 2 ^ n := by
      field_simp
      linear_combination (-1 : ℝ) * hp
    have h6 : (2 : ℝ) ^ (n + 5) = 32 * 2 ^ n := by rw [pow_add]; ring
    rw [h5] at hzn
    rw [hm5] at hy
    rw [h6]
    linarith
  · obtain ⟨u, hu, hyu⟩ := mem_thickening_iff.1 hyt
    refine hu (h3 ?_).1
    rw [mem_closedBall] at hy ⊢
    linarith [dist_triangle u y (invCayley w), dist_comm u y]


theorem bankChart_cay {K : Set ℂ} {r : ℝ} {g : ℂ → ℂ} (hg : bankChart (H \ K) r g) :
    bankChart (D \ (invCayley ⁻¹' (K ∩ H))) r (cay ∘ g) := by
  obtain ⟨hr, hd, hi, hm, ha⟩ := hg
  have hI : ∀ z ∈ H, z + Complex.I ≠ 0 := fun z hz h => by
    have h1 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at h1
    have h2 : 0 < z.im := hz
    linarith
  have hinv : ∀ z ∈ H, invCayley (cay z) = z := fun z hz => by
    have h1 := hI z hz
    have h2 : 1 - cay z = 2 * Complex.I / (z + Complex.I) := by
      unfold cay; field_simp; ring
    have h3 : 1 + cay z = 2 * z / (z + Complex.I) := by
      unfold cay; field_simp; ring
    unfold invCayley
    rw [h2, h3]
    field_simp
  have hD : ∀ z ∈ H, cay z ∈ D := fun z hz => mem_ball_zero_iff.2 ((norm_cay_lt_iff (hI z hz)).2 hz)
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · refine DifferentiableOn.comp (t := H) ?_ hd fun z hz => (hm hz).1
    unfold cay
    exact (differentiableOn_id.sub_const _).div (differentiableOn_id.add_const _) hI
  · intro z hz w hw h
    refine hi hz hw ?_
    rw [← hinv _ (hm hz).1, ← hinv _ (hm hw).1]
    exact congrArg invCayley h
  · intro z hz
    refine ⟨hD _ (hm hz).1, fun h => ?_⟩
    have h1 : invCayley (cay (g z)) ∈ K ∩ H := h
    rw [hinv _ (hm hz).1] at h1
    exact (hm hz).2 h1.1
  · intro x hx L hL hLc
    have h1 : IsCompact (invCayley '' L) := by
      refine hLc.image_of_continuousOn ?_
      unfold invCayley
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw h => ?_
      have h2 : w = 1 := by linear_combination -h
      have h3 := (hL hw).1
      rw [h2] at h3
      simp [D] at h3
    have h2 : invCayley '' L ⊆ H \ K := by
      rintro _ ⟨w, hw, rfl⟩
      have hw1 : w ≠ 1 := by
        rintro rfl
        have h3 := (hL hw).1
        simp [D] at h3
      have h3 : invCayley w ∈ H := by
        refine (norm_cay_lt_iff (cay_invCayley hw1).2).1 ?_
        rw [(cay_invCayley hw1).1]
        exact mem_ball_zero_iff.1 (hL hw).1
      exact ⟨h3, fun h4 => (hL hw).2 ⟨h4, h3⟩⟩
    filter_upwards [ha x hx _ h2 h1, self_mem_nhdsWithin] with w hw hwr hmem
    refine hw ⟨_, hmem, ?_⟩
    exact hinv _ (hm hwr).1

/-- **The growth of the conditional mean along every bank chart.** -/
theorem chart_log {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {h M : Ω → Fld hWin} {K : Ω → Set ℂ} {m : ℂ → ℝ} (hU : Greenian hWin)
    (hm : Harmonic (points hWin) m) (hP : GFF P h m) (hC : ConditionalField G P h M)
    (hK : ∀ᵐ x ∂P, IsClosed (K x) ∧ HarmonicDist (M x) (points hWin \ K x))
    (hb : ∃ Bm, ∀ z ∈ H, |m z| ≤ Bm) :
    ∀ᵐ x ∂P, ∀ g r, bankChart (H \ K x) r g → chartBound (hvalue (M x) ∘ g) r := by
  filter_upwards [disk_log G hU hm hP hC hK] with x hx g r hg
  have h1 := (diskClause (hx rfl hb)).2 _ _ (bankChart_cay hg)
  intro u hu
  obtain ⟨C, hC, h2⟩ := h1 u hu
  refine ⟨C, hC, fun z hz => ?_⟩
  have h3 := h2 z hz
  have hzr : z ∈ halfDisk r := ⟨hz.1, ball_subset_ball hu.2.le hz.2⟩
  have hH := (hg.2.2.2.1 hzr).1
  have h4 : invCayley (cay (g z)) = g z := by
    have h5 : g z + Complex.I ≠ 0 := fun h => by
      have h1 := congrArg Complex.im h
      simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at h1
      have h2 : 0 < (g z).im := hH
      linarith
    have h2 : 1 - cay (g z) = 2 * Complex.I / (g z + Complex.I) := by
      unfold cay; field_simp; ring
    have h3 : 1 + cay (g z) = 2 * g z / (g z + Complex.I) := by
      unfold cay; field_simp; ring
    unfold invCayley
    rw [h2, h3]
    field_simp
  have h6 : (hvalue (M x) ∘ invCayley) ((cay ∘ g) z) = (hvalue (M x) ∘ g) z :=
    congrArg (hvalue (M x)) h4
  rw [← h6]
  exact h3

end IGBlueprint.Lib.N29_8Fin
