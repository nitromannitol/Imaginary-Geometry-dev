import IGBlueprint.Lib.N26_2Y

/-!
# Node 26.2, the half-plane log bound in the disk coordinate (E2b)

In `H` the bumps of radius `δₘ = 2⁻ᵐ` centred in `Qₘ = B̄(0, 2ᵐ) \ thickening (2 δₘ) Hᶜ` have
normalized variance `O(1 + m)` (`var_far`, shifting down by `4 Im y`). The regions have area
`π 4ᵐ`, and Borel–Cantelli still applies with the level raised by `log 4` per scale. The change
to the disk coordinate is the bounded derivative argument through the Cayley map
`cay z = (z - i)/(z + i)`: a disk point at clearance `d` gives a half-plane point at clearance
`d / 8` and of modulus at most `2 / d + 1`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N26_2

open IGBlueprint
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos)
open QuantumZipper (zeroGFFTestCov)

/-- Restated with the body of `IGBlueprint.invCayley` (`S26Reflection.lean`). -/
def invCayley (w : ℂ) := Complex.I * (1+w) / (1-w)

/-- The Cayley map. -/
def cay (z : ℂ) := (z - Complex.I) / (z + Complex.I)

/-! ### Borel–Cantelli for regions of exponentially growing area -/

theorem ae_eventually_lintegral_lt' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {F : ℕ → Ω × ℂ → ℝ} (hF : ∀ n, Measurable (F n)) {S : ℕ → Set ℂ} {A : ℝ≥0∞}
    (hA : A ≠ ⊤) {a : ℝ} (hS : ∀ n : ℕ, volume (S n) ≤ A * ENNReal.ofReal (Real.exp (a * n)))
    {c b : ℝ}
    (hmom : ∀ n : ℕ, ∀ y ∈ S n, ∫⁻ ω, ENNReal.ofReal (Real.exp |F n (ω, y)|) ∂P ≤
      ENNReal.ofReal (Real.exp (c * n + b))) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∫⁻ y in S n, ENNReal.ofReal (Real.exp |F n (ω, y)|) <
      ENNReal.ofReal (Real.exp ((c + a + 1) * n + b)) := by
  set I : ℕ → Ω → ℝ≥0∞ := fun n ω => ∫⁻ y in S n, ENNReal.ofReal (Real.exp |F n (ω, y)|)
    with hI
  have hm : ∀ n, Measurable fun p : Ω × ℂ => ENNReal.ofReal (Real.exp |F n p|) := fun n =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hF n).abs)
  have hIm : ∀ n, Measurable (I n) := fun n => (hm n).lintegral_prod_right'
  have hEI : ∀ n : ℕ, ∫⁻ ω, I n ω ∂P ≤ A * ENNReal.ofReal (Real.exp ((c + a) * n + b)) := by
    intro n
    rw [hI, lintegral_lintegral_swap (hm n).aemeasurable]
    calc ∫⁻ y in S n, ∫⁻ ω, ENNReal.ofReal (Real.exp |F n (ω, y)|) ∂P
        ≤ ∫⁻ _ in S n, ENNReal.ofReal (Real.exp (c * n + b)) :=
          setLIntegral_mono measurable_const fun y hy => hmom n y hy
      _ = ENNReal.ofReal (Real.exp (c * n + b)) * volume (S n) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.exp (c * n + b)) * (A * ENNReal.ofReal (Real.exp (a * n))) := by
          gcongr; exact hS n
      _ = A * ENNReal.ofReal (Real.exp ((c + a) * n + b)) := by
          rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            show c * n + b + a * n = (c + a) * n + b by ring]
  set r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1)) with hr
  have hr1 : r < 1 := ENNReal.ofReal_lt_one.2 (by
    simpa using Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num))
  have hPF : ∀ n : ℕ,
      P {ω | ENNReal.ofReal (Real.exp ((c + a + 1) * n + b)) ≤ I n ω} ≤ A * r ^ n := by
    intro n
    refine (meas_ge_le_lintegral_div (hIm n).aemeasurable
      (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).trans ?_
    refine ENNReal.div_le_of_le_mul ((hEI n).trans (le_of_eq ?_))
    rw [hr, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  have hsum : ∑' n : ℕ,
      P {ω | ENNReal.ofReal (Real.exp ((c + a + 1) * n + b)) ≤ I n ω} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ, A * r ^ n) ?_ (ENNReal.tsum_le_tsum hPF)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top hA (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hr1).ne')
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn
  simpa [not_le] using hn

/-- **The scale bound on growing regions.** As `ae_scale_bound'`, with area `≤ A e^{a n}`. -/
theorem ae_scale_bound'' {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {U : Window} {P : Measure Ω} {h M : Ω → Fld U} {K : Ω → Set ℂ} {m : ℂ → ℝ}
    (hm : Harmonic (points U) m) (hP : GFF P h m) (hC : ConditionalField G P h M)
    (hK : ∀ᵐ x ∂P, IsCompact (K x) ∧ K x ⊆ points U ∧ HarmonicDist (M x) (points U \ K x))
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
  haveI := hP.1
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
      simp only [hF, bumpField, dif_pos hy, hω]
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
  obtain ⟨hKc, -, g, hg, hrep⟩ := hKx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  have hV : IsOpen (points U \ K x) := U.isOpen.sdiff hKc.isClosed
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
  rw [hvalue_eq hV diff_subset hg hrep (hball (mem_closedBall_self (by linarith [hδ n])))]
  linarith

/-! ### The Cayley map -/

theorem norm_cay_lt_iff {z : ℂ} (hz : z + Complex.I ≠ 0) : ‖cay z‖ < 1 ↔ 0 < z.im := by
  rw [cay, norm_div, div_lt_one (norm_pos_iff.2 hz), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im]
  constructor <;> intro h <;> nlinarith

theorem cay_invCayley {w : ℂ} (hw : w ≠ 1) :
    cay (invCayley w) = w ∧ invCayley w + Complex.I ≠ 0 := by
  have hu : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  have hzu : invCayley w * (1 - w) = Complex.I * (1 + w) := div_mul_cancel₀ _ hu
  have hzI : invCayley w + Complex.I ≠ 0 := by
    intro h
    have e : invCayley w = -Complex.I := by linear_combination h
    rw [e] at hzu
    exact Complex.I_ne_zero (by linear_combination -hzu / 2)
  refine ⟨?_, hzI⟩
  rw [cay, div_eq_iff hzI]
  linear_combination hzu

/-- The bounded derivative argument: a disk point at clearance `d` from `1` and the circle gives
a half-plane point with a ball of radius `d / 8` mapped into the ball of radius `d / 2`. -/
theorem disk_to_half {w : ℂ} (hw : ‖w‖ < 1) {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 2)
    (h1w : d ≤ ‖1 - w‖) {z' : ℂ} (hz' : ‖z' - invCayley w‖ ≤ d / 8) :
    ‖cay z' - w‖ ≤ d / 2 ∧ invCayley (cay z') = z' ∧ z' + Complex.I ≠ 0 ∧
      ‖invCayley w‖ + 1 ≤ 2 / d + 2 := by
  set z := invCayley w with hz
  have hu0 : (1 : ℂ) - w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hu2 : ‖1 - w‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) w
    rw [norm_one] at this
    linarith
  have hzu : z * (1 - w) = Complex.I * (1 + w) := by
    rw [hz, invCayley]
    exact div_mul_cancel₀ _ hu0
  have hzI : z + Complex.I = 2 * Complex.I / (1 - w) := by
    rw [eq_div_iff hu0, add_mul, hzu]
    ring
  have hnzI : ‖z + Complex.I‖ = 2 / ‖1 - w‖ := by
    rw [hzI, norm_div, norm_mul, Complex.norm_I, mul_one]
    norm_num
  have hzI1 : 1 ≤ ‖z + Complex.I‖ := by
    rw [hnzI, le_div_iff₀ (by linarith)]
    linarith
  have hz'I : ‖z + Complex.I‖ / 2 ≤ ‖z' + Complex.I‖ := by
    have h1 : ‖z + Complex.I‖ ≤ ‖z' + Complex.I‖ + ‖z' - z‖ := by
      have := norm_sub_le (z' + Complex.I) (z' - z)
      rwa [show z' + Complex.I - (z' - z) = z + Complex.I by ring] at this
    linarith
  have hz'0 : z' + Complex.I ≠ 0 := norm_pos_iff.1 (by linarith)
  have hnum : cay z' - w = (1 - w) * (z' - z) / (z' + Complex.I) := by
    rw [eq_div_iff hz'0, sub_mul, cay, div_mul_cancel₀ _ hz'0]
    linear_combination hzu
  have hcz : cay z' * (z' + Complex.I) = z' - Complex.I := div_mul_cancel₀ _ hz'0
  have h1c : 1 - cay z' ≠ 0 := by
    intro h
    have e : cay z' = 1 := by linear_combination -h
    rw [e, one_mul] at hcz
    exact Complex.I_ne_zero (by linear_combination hcz / 2)
  refine ⟨?_, ?_, hz'0, ?_⟩
  · rw [hnum, norm_div, norm_mul, div_le_iff₀ (norm_pos_iff.2 hz'0)]
    have h1 : ‖1 - w‖ * ‖z' - z‖ ≤ 2 * (d / 8) :=
      mul_le_mul hu2 hz' (norm_nonneg _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hz'I hd.le
    have h3 := mul_le_mul_of_nonneg_left hzI1 hd.le
    nlinarith
  · rw [invCayley, div_eq_iff h1c]
    linear_combination hcz
  · have h1 : ‖z‖ ≤ ‖z + Complex.I‖ + 1 := by
      have := norm_sub_le (z + Complex.I) Complex.I
      rw [add_sub_cancel_right, Complex.norm_I] at this
      exact this
    have h2 : 2 / ‖1 - w‖ ≤ 2 / d := div_le_div_of_nonneg_left (by norm_num) hd h1w
    rw [hnzI] at h1
    linarith

theorem isClosed_preimage_union {K : Set ℂ} (hK : IsClosed K) (hKH : K ⊆ H) :
    IsClosed (invCayley ⁻¹' K ∪ circle) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  have hcc : IsClosed circle := Metric.isClosed_sphere
  rw [closure_union, hcc.closure_eq] at hw
  rcases hw with hw | hw
  swap
  · exact Or.inr hw
  have hsub : invCayley ⁻¹' K ⊆ closedBall 0 1 := fun v hv => by
    have hv1 : v ≠ 1 := by
      rintro rfl
      have h0 : (0 : ℝ) < (invCayley 1).im := hKH hv
      rw [invCayley, sub_self, div_zero, Complex.zero_im] at h0
      exact lt_irrefl _ h0
    obtain ⟨hc, hzI⟩ := cay_invCayley hv1
    have := (norm_cay_lt_iff hzI).2 (hKH hv)
    rw [hc] at this
    exact mem_closedBall_zero_iff.2 this.le
  have hwB : w ∈ closedBall (0 : ℂ) 1 := closure_minimal hsub isClosed_closedBall hw
  rcases (mem_closedBall_zero_iff.1 hwB).lt_or_eq with hlt | heq
  · left
    have hw1 : (1 : ℂ) - w ≠ 0 := by
      intro h
      have e : w = 1 := by linear_combination -h
      rw [e, norm_one] at hlt
      exact lt_irrefl _ hlt
    have hca : ContinuousAt invCayley w := by
      unfold invCayley
      exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
        (continuousAt_const.sub continuousAt_id) hw1
    have := hca.continuousWithinAt.mem_closure_image hw
    exact hK.closure_subset_iff.2 (image_preimage_subset _ _) this
  · right
    show w ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    exact heq

/-! ### (E2b) -/

theorem exp_two_log (n : ℕ) : Real.exp (2 * Real.log 2 * n) = ((2 : ℝ) ^ n) ^ 2 := by
  rw [show 2 * Real.log 2 * n = ((n * 2 : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log two_pos, pow_mul]

/-- The scale bound in `H`. -/
theorem half_scale {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {h M : Ω → Fld hWin} {K : Ω → Set ℂ} {m : ℂ → ℝ} (hU : Greenian hWin)
    (hm : Harmonic (points hWin) m) (hP : GFF P h m) (hC : ConditionalField G P h M)
    (hK : ∀ᵐ x ∂P, IsCompact (K x) ∧ K x ⊆ points hWin ∧
      HarmonicDist (M x) (points hWin \ K x))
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
  refine ae_scale_bound'' G hm hP hC hK (fun n => (isCompact_closedBall _ _).diff isOpen_thickening)
    (A := (NNReal.pi : ℝ≥0∞)) ENNReal.coe_ne_top (a := 2 * Real.log 2) (fun n => ?_) one_pos hQU
    (fun n y hy => hBm y (hQU n (self_subset_cthickening _ hy)))
    (V₀ := 8 * Real.pi * expNegInvGlue 1 / bumpMass * 8)
    (V₁ := 8 * Real.pi * expNegInvGlue 1 / bumpMass * (2 * Real.log 2)) ?_
  · refine (measure_mono diff_subset).trans (le_of_eq ?_)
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
theorem E2b {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {U : Window}
    {P : Measure Ω} {h M : Ω → Fld U} {K : Ω → Set ℂ} {m : ℂ → ℝ} (hU : Greenian U)
    (hm : Harmonic (points U) m) (hP : GFF P h m) (hC : ConditionalField G P h M)
    (hK : ∀ᵐ x ∂P, IsCompact (K x) ∧ K x ⊆ points U ∧ HarmonicDist (M x) (points U \ K x)) :
    ∀ᵐ x ∂P, U = hWin → (∃ Bm, ∀ z ∈ H, |m z| ≤ Bm) →
      logBound (hvalue (M x) ∘ invCayley) D (invCayley ⁻¹' K x ∪ circle) := by
  by_cases hb : U = hWin ∧ ∃ Bm, ∀ z ∈ H, |m z| ≤ Bm
  swap
  · exact Eventually.of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ hb
  obtain ⟨hW, Bm, hBm⟩ := hb
  subst hW
  filter_upwards [half_scale G hU hm hP hC hK (Bm := Bm) hBm, hK] with x hx hKx _ _
  obtain ⟨α, β, N, hN⟩ := hx
  have hKH : K x ⊆ H := hKx.2.1
  refine logBound_of_scale (isClosed_preimage_union hKx.1.isClosed hKH) (δ₀ := 1)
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
    have hmem : cay z' ∈ invCayley ⁻¹' K x := by
      show invCayley (cay z') ∈ K x
      rw [hinv]
      exact hz'K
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

end IGBlueprint.Lib.N26_2
