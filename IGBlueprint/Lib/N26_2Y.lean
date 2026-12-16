import IGBlueprint.Lib.N26_2X

/-!
# Node 26.2, the whole-domain log bound for a bounded window (E2a)

For a bump of radius `δ ≤ R` whose `R`-bump shifted by `v`, `‖v‖ ≤ 4R`, leaves the window, the
variational formula with the scale and shift estimates gives a normalized variance at most
`8 π e (8 + log (R / δ)) / bumpMass`, uniformly in the centre. With the regions
`Qₙ = B̄(0, R₀) \ thickening (2 δₙ) Uᶜ`, the Borel–Cantelli scale bound then holds up to the
frontier, and (S) gives the log bound relative to `K ∪ ∂U`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N26_2

open IGBlueprint
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos)
open LQGMetric.GM (radProf radProf_eq_zero)
open QuantumZipper (zeroGFFTestCov zeroSpace dirichletEnergyOn)

/-- **Uniform variance bound** by shifting the bump out of the window. -/
theorem var_far (U : Window) (hU : Greenian U) {y v : ℂ} {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R)
    (hB : closedBall y δ ⊆ points U) (hv : ‖v‖ ≤ 4 * R)
    (hout : ∀ w ∈ closedBall (y + v) R, w ∉ points U) :
    zeroGFFTestCov U (bumpTest y hδ hB) (bumpTest y hδ hB) / (δ ^ 2 * bumpMass) ^ 2 ≤
      8 * Real.pi * expNegInvGlue 1 * (8 + Real.log (R / δ)) / bumpMass := by
  have hadm := hU.2
  have hM0 : 0 < bumpMass := bumpMass_pos
  have he0 : 0 ≤ expNegInvGlue 1 := expNegInvGlue.nonneg _
  have hR : 0 < R := hδ.trans_le hδR
  have hL : 0 ≤ Real.log (R / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hm : 0 < (δ ^ 2 * bumpMass) ^ 2 := by positivity
  rw [div_le_iff₀ hm]
  refine cov_le_of_forall hadm _ (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg
    (by positivity) he0) (by linarith)) hM0.le) hm.le) fun f hf hE => ?_
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  have hfs : HasCompactSupport f := hf.2.1
  have hDE : ∫ z, ‖fderiv ℝ f z‖ ^ 2 = 2 * Real.pi * dirichletEnergyOn U f := by
    rw [QuantumZipper.K3.energy_eq_of_tsupport_subset hf.2.2, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  have hby : ∫ x, f x * bumpTest y hδ hB x = δ ^ 2 * ∫ w, f (y + δ • w) * radProf 1 w := by
    exact integral_mul_bumpFun f y hδ
  have hzero : ∫ w, f (y + R • w + v) * radProf 1 w = 0 := by
    have e : (fun w => f (y + R • w + v) * radProf 1 w) = fun _ => (0 : ℝ) := by
      funext w
      by_cases hw : 1 ≤ ‖w‖
      · rw [radProf_eq_zero zero_le_one hw, mul_zero]
      · have hp : y + R • w + v ∈ closedBall (y + v) R := by
          rw [mem_closedBall, dist_eq_norm,
            show y + R • w + v - (y + v) = R • w by abel, norm_smul, Real.norm_eq_abs,
            abs_of_pos hR]
          nlinarith [norm_nonneg w]
        have hnt : y + R • w + v ∉ tsupport f := fun ht => hout _ hp (hf.2.2 ht)
        rw [image_eq_zero_of_notMem_tsupport hnt, zero_mul]
    rw [e, integral_zero]
  have hb := shift_est hf1 hfs y v hR
  rw [hzero] at hb
  have hc := scale_est hf1 hfs y hδ hδR
  rw [hby]
  set D := ∫ z, ‖fderiv ℝ f z‖ ^ 2 with hD
  set E := dirichletEnergyOn U f with hEd
  set A := ∫ w, f (y + δ • w) * radProf 1 w with hA
  set B := ∫ w, f (y + R • w) * radProf 1 w with hBd
  have hD0 : 0 ≤ D := by rw [hDE]; exact mul_nonneg (by positivity) hE.le
  have hMeD : 0 ≤ bumpMass * expNegInvGlue 1 * D := mul_nonneg (mul_nonneg hM0.le he0) hD0
  have hv2 : ‖v‖ ^ 2 * (R ^ 2)⁻¹ ≤ 16 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have hb2 : B ^ 2 ≤ 16 * (bumpMass * expNegInvGlue 1 * D) := by
    have e : (0 - B) ^ 2 = B ^ 2 := by ring
    rw [e] at hb
    refine hb.trans ?_
    calc 4 * (bumpMass / 2) * (‖v‖ ^ 2 * expNegInvGlue 1 * (R ^ 2)⁻¹ * D / 2)
        = bumpMass * expNegInvGlue 1 * D * (‖v‖ ^ 2 * (R ^ 2)⁻¹) := by ring
      _ ≤ bumpMass * expNegInvGlue 1 * D * 16 := mul_le_mul_of_nonneg_left hv2 hMeD
      _ = _ := by ring
  have hc' : (B - A) ^ 2 ≤ 2 * Real.log (R / δ) * (bumpMass * expNegInvGlue 1 * D) := by
    refine hc.trans_eq ?_; ring
  have hAB : A ^ 2 ≤ 2 * B ^ 2 + 2 * (B - A) ^ 2 := by nlinarith [sq_nonneg (B + (B - A))]
  have h1 : A ^ 2 ≤ 4 * (bumpMass * expNegInvGlue 1 * D) * (8 + Real.log (R / δ)) := by
    nlinarith
  have hgoal : 8 * Real.pi * expNegInvGlue 1 * (8 + Real.log (R / δ)) / bumpMass *
      (δ ^ 2 * bumpMass) ^ 2 * E =
      δ ^ 4 * (4 * (bumpMass * expNegInvGlue 1 * D) * (8 + Real.log (R / δ))) := by
    rw [hDE, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hM0.ne']
    ring
  rw [hgoal]
  calc (δ ^ 2 * A) ^ 2 = δ ^ 4 * A ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **The scale bound on moving regions.** As `ae_scale_bound`, with compact regions `Qₙ` of
bounded area in place of a fixed neighbourhood of a compact. -/
theorem ae_scale_bound' {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {U : Window} {P : Measure Ω} {h M : Ω → Fld U} {K : Ω → Set ℂ} {m : ℂ → ℝ}
    (hm : Harmonic (points U) m) (hP : GFF P h m) (hC : ConditionalField G P h M)
    (hK : ∀ᵐ x ∂P, IsCompact (K x) ∧ K x ⊆ points U ∧ HarmonicDist (M x) (points U \ K x))
    {Q : ℕ → Set ℂ} (hQc : ∀ n, IsCompact (Q n)) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hQA : ∀ n, volume (Q n) ≤ A) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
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
  have hBC := ae_eventually_lintegral_lt hFm hA hQA hmom
  filter_upwards [hBC, hK, hMa.ae_eq_mk] with x hx hKx hMx
  obtain ⟨hKc, -, g, hg, hrep⟩ := hKx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  have hV : IsOpen (points U \ K x) := U.isOpen.sdiff hKc.isClosed
  refine ⟨(Real.log 2 + Bm + V₀ / 2) + Real.log (expNegInvGlue 1) - 2 * Real.log δ₀ -
    Real.log bumpMass, V₁ / 2 + 1 - 2 * Real.log (1 / 2), N, fun n hn z hball hBQ => ?_⟩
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

/-- A closed ball centred in an open set and clear of its frontier lies in the set. -/
theorem closedBall_subset_of_frontier {V : Set ℂ} (hV : IsOpen V) {z : ℂ} (hz : z ∈ V) {r : ℝ}
    (h : ∀ w ∈ frontier V, r < dist z w) : closedBall z r ⊆ V := by
  intro y hy
  have hr : 0 ≤ r := dist_nonneg.trans hy
  refine (convex_closedBall z r).isPreconnected.subset_left_of_subset_union hV
    isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.2 subset_closure)
    (fun w hw => ?_) ⟨z, mem_closedBall_self hr, hz⟩ hy
  by_cases hwV : w ∈ V
  · exact Or.inl hwV
  · refine Or.inr fun hwc => ?_
    have hwF : w ∈ frontier V := ⟨hwc, by rw [hV.interior_eq]; exact hwV⟩
    have h1 := h w hwF
    rw [mem_closedBall, dist_comm] at hw
    linarith

theorem cthickening_diff_thickening (S T : Set ℂ) {r : ℝ} (hr : 0 < r) :
    cthickening r (S \ thickening (2 * r) Tᶜ) ⊆ T := by
  intro z' hz'
  by_contra hzU
  have h1 : ENNReal.ofReal (2 * r) ≤ infEDist z' (S \ thickening (2 * r) Tᶜ) := by
    refine le_infEDist.2 fun z hz => ?_
    have hz2 : ¬ infEDist z Tᶜ < ENNReal.ofReal (2 * r) :=
      fun h => hz.2 (mem_thickening_iff_infEDist_lt.2 h)
    rw [not_lt] at hz2
    exact hz2.trans ((infEDist_le_edist_of_mem hzU).trans_eq (edist_comm _ _))
  have h2 := h1.trans (mem_cthickening_iff.1 hz')
  rw [ENNReal.ofReal_le_ofReal_iff hr.le] at h2
  linarith

/-- **(E2a)**: for a bounded window with bounded mean, the log bound up to the frontier. -/
theorem E2a {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {U : Window}
    {P : Measure Ω} {h M : Ω → Fld U} {K : Ω → Set ℂ} {m : ℂ → ℝ} (hU : Greenian U)
    (hm : Harmonic (points U) m) (hP : GFF P h m) (hC : ConditionalField G P h M)
    (hK : ∀ᵐ x ∂P, IsCompact (K x) ∧ K x ⊆ points U ∧ HarmonicDist (M x) (points U \ K x)) :
    ∀ᵐ x ∂P, Bornology.IsBounded (points U) → (∃ Bm, ∀ z ∈ points U, |m z| ≤ Bm) →
      logBound (hvalue (M x)) (points U) (K x ∪ frontier (points U)) := by
  by_cases hb : Bornology.IsBounded (points U) ∧ ∃ Bm, ∀ z ∈ points U, |m z| ≤ Bm
  swap
  · exact Eventually.of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ hb
  obtain ⟨hbd, Bm, hBm⟩ := hb
  obtain ⟨R, hR⟩ := hbd.subset_closedBall 0
  set R₀ := max R 1 with hR₀
  have hR₀1 : 1 ≤ R₀ := le_max_right _ _
  have hR₀0 : 0 < R₀ := lt_of_lt_of_le one_pos hR₀1
  have hUR : ∀ y ∈ points U, ‖y‖ ≤ R₀ := fun y hy => by
    have := hR hy
    rw [mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hδ : ∀ n : ℕ, 0 < R₀ * (1 / 2 : ℝ) ^ n := fun n => by positivity
  set Q : ℕ → Set ℂ := fun n =>
    closedBall 0 R₀ \ thickening (2 * (R₀ * (1 / 2) ^ n)) (points U)ᶜ with hQ
  have hQU : ∀ n : ℕ, cthickening (R₀ * (1 / 2) ^ n) (Q n) ⊆ points U := fun n =>
    cthickening_diff_thickening _ _ (hδ n)
  have hvar : ∀ n : ℕ, ∀ y ∈ Q n, ∀ (hδ : 0 < R₀ * (1 / 2) ^ n)
      (hB : closedBall y (R₀ * (1 / 2) ^ n) ⊆ points U),
      zeroGFFTestCov U (bumpTest y hδ hB) (bumpTest y hδ hB) /
        ((R₀ * (1 / 2) ^ n) ^ 2 * bumpMass) ^ 2 ≤
        8 * Real.pi * expNegInvGlue 1 * 8 / bumpMass +
          8 * Real.pi * expNegInvGlue 1 * Real.log 2 / bumpMass * n := by
    intro n y hy hδn hB
    have hyU : y ∈ points U := hQU n (self_subset_cthickening _ hy)
    have hle : R₀ * (1 / 2) ^ n ≤ R₀ :=
      mul_le_of_le_one_right hR₀0.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hv : ‖((4 * R₀ : ℝ) : ℂ)‖ ≤ 4 * R₀ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hout : ∀ w ∈ closedBall (y + ((4 * R₀ : ℝ) : ℂ)) R₀, w ∉ points U := by
      intro w hw hwU
      have h1 := hUR w hwU
      have h2 := hUR y hyU
      rw [mem_closedBall, dist_eq_norm] at hw
      have h3 : ‖((4 * R₀ : ℝ) : ℂ)‖ ≤ ‖w - (y + ((4 * R₀ : ℝ) : ℂ))‖ + ‖w‖ + ‖y‖ := by
        have e : ((4 * R₀ : ℝ) : ℂ) = -(w - (y + ((4 * R₀ : ℝ) : ℂ))) + w - y := by ring
        calc ‖((4 * R₀ : ℝ) : ℂ)‖ = ‖-(w - (y + ((4 * R₀ : ℝ) : ℂ))) + w - y‖ := by rw [← e]
          _ ≤ ‖-(w - (y + ((4 * R₀ : ℝ) : ℂ))) + w‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ ‖w - (y + ((4 * R₀ : ℝ) : ℂ))‖ + ‖w‖ + ‖y‖ := by
            have := norm_add_le (-(w - (y + ((4 * R₀ : ℝ) : ℂ)))) w
            rw [norm_neg] at this
            linarith
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h3
      linarith
    have hfar := var_far U hU hδn hle hB hv hout
    have hq : R₀ / (R₀ * (1 / 2) ^ n) = 2 ^ n := by
      rw [div_eq_iff hδn.ne']
      have hp : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
      linear_combination (-R₀) * hp
    rw [hq, Real.log_pow] at hfar
    refine hfar.trans_eq ?_
    ring
  filter_upwards [ae_scale_bound' G hm hP hC hK
    (fun n => (isCompact_closedBall _ _).diff isOpen_thickening)
    (measure_closedBall_lt_top (μ := volume) (x := (0 : ℂ)) (r := R₀)).ne
    (fun n => measure_mono diff_subset) hR₀0 hQU
    (fun n y hy => hBm y (hQU n (self_subset_cthickening _ hy))) hvar, hK]
    with x hx hKx _ _
  obtain ⟨α, β, N, hN⟩ := hx
  refine logBound_of_scale (hKx.1.isClosed.union isClosed_frontier) (δ₀ := 3 / 2 * R₀)
    (α := α) (β := β) (N := N) (by positivity) fun n hn z hz hcl => ?_
  have hcl' : ∀ w ∈ K x ∪ frontier (points U), 3 * (R₀ * (1 / 2) ^ n) < dist z w := by
    intro w hw
    have := hcl w hw
    have e : 2 * (3 / 2 * R₀ * (1 / 2) ^ n) = 3 * (R₀ * (1 / 2) ^ n) := by ring
    linarith
  have hδn := hδ n
  have hfront : closedBall z (3 * (R₀ * (1 / 2) ^ n)) ⊆ points U :=
    closedBall_subset_of_frontier U.isOpen hz fun w hw => hcl' w (Or.inr hw)
  refine hN n hn z (fun y hy => ⟨hfront (closedBall_subset_closedBall (by linarith) hy),
    fun hyK => ?_⟩) (fun y hy => ⟨?_, fun hyt => ?_⟩)
  · have := hcl' y (Or.inl hyK)
    rw [mem_closedBall, dist_comm] at hy
    linarith
  · have hyU : y ∈ points U := hfront (closedBall_subset_closedBall (by linarith) hy)
    rw [mem_closedBall, dist_zero_right]
    exact hUR y hyU
  · obtain ⟨u, hu, hyu⟩ := mem_thickening_iff.1 hyt
    refine hu (hfront ?_)
    rw [mem_closedBall] at hy ⊢
    linarith [dist_triangle u y z, dist_comm u y]

end IGBlueprint.Lib.N26_2
