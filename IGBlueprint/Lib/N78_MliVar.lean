import IGBlueprint.Lib.N78_MliPot
import IGBlueprint.Lib.N42_1FinGauss
import IGBlueprint.Lib.N78_KmiInt

/-!
# Node 78.1, limit step: two bounds for variances

* `var_bump`: the variance of a round bump at `p` changes by at most `c log (1 + (4 Im p + 2) / r)` when a set at distance `r` from `p`
  is removed, for every radius of the bump and with no assumption on the open set.
* `cov_lim`: open sets which agree off small neighbourhoods of one point of the sphere have nearly the same variances.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Function
open QuantumZipper (isOpen_H)
open Metric (closedBall mem_closedBall_self)
open IGBlueprint.Lib.N42_1Fin (gc cov_nonneg cov_mono cov_sq)
open IGBlueprint.Lib.N29_7.Growth (bump tsupport_bump bump_apply bump_nonneg bump_zero_of exists_base_le integral_bump)

namespace IGBlueprint.Lib.N78_Mli

open IGBlueprint

variable {A A' : Set ℂ}

/-- The round bump of radius `ε` at `p`, as a test. -/
def bt (ε : ℝ) (p : ℂ) (hε : 0 < ε) (h : closedBall p ε ⊆ H) : HTest :=
  ⟨bump ε p, (bump ε p).contDiff, (bump ε p).hasCompactSupport, (tsupport_bump hε p).trans h⟩

theorem var_bump : ∃ c : ℝ, 0 < c ∧ ∀ {A A' : Set ℂ}, IsOpen A → A ⊆ H → IsOpen A' → A' ⊆ A → ∀ {p : ℂ} {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
    ∀ (h : closedBall p ε ⊆ H) {r : ℝ}, 0 < r → (∀ x ∈ A \ A', r ≤ ‖x - p‖) →
      gc A (bt ε p hε h) (bt ε p hε h) ≤ gc A' (bt ε p hε h) (bt ε p hε h) + c * Real.log (1 + (2 * p.im + 1) / (r / 2)) := by
  obtain ⟨M, hM, hb⟩ := exists_base_le
  refine ⟨4 * Real.pi * M, by positivity, fun {A A'} hA hAH hA' hAA {p ε} hε hε1 h {r} hr hd => ?_⟩
  have hp : 0 < p.im := h (mem_closedBall_self hε.le)
  set c := 4 * Real.pi * M with hc
  have hc0 : 0 < c := by positivity
  set m := c * Real.log (1 + (2 * p.im + 1) / (r / 2)) with hm
  have hm0 : 0 ≤ m := mul_nonneg hc0.le (Real.log_nonneg (by have : 0 ≤ (2 * p.im + 1) / (r / 2) := by positivity
                                                             linarith))
  have hs := pot_smooth hε hp.le
  have h1 := compare hA hAH hA' hAA (bt ε p hε h) (fun z => bump_nonneg hε p z) (u := fun x => c * pot p ε x) (q := fun _ => m)
    (fun z hz => contDiffAt_const.mul (hs z hz)) (fun z hz => mul_nonneg hc0.le (pot_nonneg hε hε1 hp.le z hz))
    ((continuousOn_const.mul (pot_cont hε hp.le)).congr fun z hz => nl_smul c (hs z hz)) (fun z hz => ?_)
    (fun z _ => contDiffAt_const) (fun z _ => hm0) (fun z _ => ?_) fun x hx => ?_
  · have h2 : ∫ z, bt ε p hε h z * m = m := by
      rw [integral_mul_const]
      show (∫ z, bump ε p z) * m = m
      rw [integral_bump hε, one_mul]
    rwa [h2] at h1
  · rw [nl_smul c (hs z hz), pot_nl hε hp.le hz]
    show bump ε p z ≤ _
    by_cases hz1 : ε ≤ ‖z - p‖
    · rw [bump_zero_of hε hz1]
      have := nn_pos (p := p) (x := z) hε; positivity
    · push Not at hz1
      have h3 : nn p ε z ≤ 2 * ε ^ 2 := by rw [nn_norm]; nlinarith [norm_nonneg (z - p)]
      have h4 : (ε ^ 2)⁻¹ * M ≤ c * (ε ^ 2 / (Real.pi * (2 * ε ^ 2) ^ 2)) := by
        rw [hc]; refine le_of_eq ?_
        have := Real.pi_pos
        field_simp; norm_num
      rw [bump_apply hε]
      refine (mul_le_mul_of_nonneg_left (hb _) (by positivity)).trans (h4.trans ?_)
      have := nn_pos (p := p) (x := z) hε
      gcongr
  · have : Laplacian.laplacian (fun _ : ℂ => m) z = 0 := congrFun InnerProductSpace.laplacian_const z
    rw [nl, this, mul_zero]
  · filter_upwards [Metric.ball_mem_nhds x (half_pos hr), isOpen_H.mem_nhds (hAH hx.1)] with y hy hyH
    refine mul_le_mul_of_nonneg_left (pot_le hp.le hyH (half_pos hr) ?_) hc0.le
    have h5 := hd x hx
    have h6 : ‖x - y‖ < r / 2 := by rw [← dist_eq_norm, dist_comm]; exact hy
    have h7 := norm_sub_le_norm_sub_add_norm_sub x y p
    linarith

/-- A bounded potential for a nonnegative test. -/
theorem exists_sup (b : HTest) : ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧ (∀ z ∈ H, b z ≤ c * nl (pot Complex.I 1) z) ∧ ∀ z ∈ H, c * pot Complex.I 1 z ≤ M := by
  have hI : (0 : ℝ) ≤ Complex.I.im := by simp
  obtain ⟨B, hB⟩ := b.continuous.bounded_above_of_compact_support b.hasCompactSupport
  obtain ⟨R, hR⟩ := b.hasCompactSupport.isCompact.isBounded.subset_closedBall Complex.I
  have hB' : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set c := (B + 1) * (Real.pi * (R ^ 2 + 1) ^ 2) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c, c * Real.log 18, hc0, mul_nonneg hc0.le (Real.log_nonneg (by norm_num)), fun z hz => ?_, fun z hz => ?_⟩
  · rw [pot_nl one_pos hI hz]
    have hn := nn_pos (p := Complex.I) (x := z) one_pos
    by_cases hz1 : z ∈ tsupport b
    · have h1 : ‖z - Complex.I‖ ≤ R := by rw [← dist_eq_norm]; exact hR hz1
      have h2 : nn Complex.I 1 z ≤ R ^ 2 + 1 := by rw [nn_norm]; nlinarith [norm_nonneg (z - Complex.I)]
      have h3 : B + 1 ≤ c * (1 ^ 2 / (Real.pi * nn Complex.I 1 z ^ 2)) := by
        rw [one_pow, mul_one_div, le_div_iff₀ (by positivity), hc]
        gcongr
      linarith [(le_abs_self _).trans (hB z)]
    · rw [image_eq_zero_of_notMem_tsupport hz1]; positivity
  · refine mul_le_mul_of_nonneg_left ?_ hc0.le
    have h1 := rn_le hI hz
    have h2 : rn Complex.I z ≤ 18 * nn Complex.I 1 z := by
      refine h1.trans ?_
      rw [nn_norm]
      simp only [Complex.I_im]
      nlinarith [sq_nonneg (‖z - Complex.I‖ - 3), sq_nonneg ‖z - Complex.I‖]
    have h3 := Real.log_le_log (rn_pos hI hz) h2
    have hn := nn_pos (p := Complex.I) (x := z) one_pos
    rw [Real.log_mul (by norm_num) hn.ne'] at h3
    have h4 : 0 ≤ Real.log 18 := Real.log_nonneg (by norm_num)
    rw [pot]; linarith

/-- A superharmonic function with a small integral which is large near a point. -/
def Peak (p : Sph) (b : HTest) : Prop :=
  ∀ η > 0, ∀ M : ℝ, ∃ q : ℂ → ℝ, (∀ z ∈ H, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q z) ∧ (∀ z ∈ H, 0 ≤ q z) ∧ (∀ z ∈ H, 0 ≤ nl q z) ∧
    (∫ z, b z * q z ≤ η) ∧ ∃ O ∈ 𝓝 p, ∀ y ∈ H, pt y ∈ O → M ≤ q y

theorem peak_infty (b : HTest) (hb : ∀ z, 0 ≤ b z) : Peak (OnePoint.infty : Sph) b := by
  intro η hη M
  set J := ∫ z, b z * Real.log (rn 0 z) with hJ
  have h0 : (0 : ℝ) ≤ (0 : ℂ).im := le_rfl
  have hl : ∀ z ∈ H, 0 ≤ Real.log (rn 0 z) := fun z hz => Real.log_nonneg (by nlinarith [rn_ge h0 hz, sq_nonneg ‖z - 0‖])
  have hJ0 : 0 ≤ J := integral_nonneg fun z => by
    by_cases hz : z ∈ tsupport b
    · exact mul_nonneg (hb z) (hl z (b.tsupport_subset hz))
    · simp [image_eq_zero_of_notMem_tsupport hz]
  set a := η / (J + 1) with ha
  have ha0 : 0 < a := by positivity
  have hs : ∀ z ∈ H, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => Real.log (rn 0 x)) z := fun z hz =>
    (rn_smooth 0).contDiffAt.log (rn_pos h0 hz).ne'
  refine ⟨fun x => a * Real.log (rn 0 x), fun z hz => contDiffAt_const.mul (hs z hz), fun z hz => mul_nonneg ha0.le (hl z hz),
    fun z hz => ?_, ?_, ?_⟩
  · rw [nl_smul a (hs z hz), nl, (rn_harm h0 hz).2.eq_of_nhds]; simp
  · have e : ∫ z, b z * (a * Real.log (rn 0 z)) = a * J := by
      rw [hJ, ← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [e, ha, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  · set R := Real.exp (|M| / a) with hR
    refine ⟨(pt '' closedBall 0 R)ᶜ, ?_, fun y hy hyO => ?_⟩
    · refine (OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩).mem_nhds ?_
      rintro ⟨y, -, h⟩
      exact OnePoint.coe_ne_infty y h
    · have h1 : R < ‖y‖ := by
        by_contra h; push Not at h
        exact hyO ⟨y, mem_closedBall_zero_iff.2 h, rfl⟩
      have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
      have h2 : R ≤ rn 0 y := by have := rn_ge h0 hy; rw [sub_zero] at this; nlinarith
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rw [Real.log_exp, div_le_iff₀ ha0, mul_comm] at h3
      exact (le_abs_self M).trans h3

theorem peak_pt {p : ℂ} (hp : 0 ≤ p.im) (b : HTest) (hb : ∀ z, 0 ≤ b z) : Peak (pt p) b := by
  intro η hη M
  have hbz : (b : ℂ → ℝ) ∈ QuantumZipper.zeroSpace H := ⟨b.contDiff, b.hasCompactSupport, b.tsupport_subset⟩
  have i1 : Integrable fun z => b z * (Real.log (rn p z) / 2) := zs_int hbz fun z hz =>
    (((rn_smooth p).continuous.continuousAt.log (rn_pos hp hz).ne').div_const 2).continuousWithinAt
  have i2 : Integrable fun z => b z * Real.log ‖z - p‖ := by
    have h := LQGMetric.CircleAvg.integrable_log_mul_test (⟨b, b.contDiff, b.hasCompactSupport, fun _ _ => trivial⟩ : PlaneTest) p
    refine h.neg.congr (Eventually.of_forall fun z => ?_)
    show -(-Real.log ‖p - z‖ * b z) = _
    rw [norm_sub_rev]; ring
  set J := ∫ z, (b z * (Real.log (rn p z) / 2) - b z * Real.log ‖z - p‖) with hJ
  have hle : ∀ ε > 0, ε ≤ 1 → ∫ z, b z * pot p ε z ≤ J := fun ε hε hε1 => by
    refine integral_mono_ae (zs_int hbz fun z hz => (pot_smooth hε hp z hz).continuousAt.continuousWithinAt) (i1.sub i2) ?_
    have h0 : ∀ᵐ z : ℂ, z ≠ p := by simp [ae_iff]
    filter_upwards [h0] with z hz
    have hd : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    have h1 : ‖z - p‖ ^ 2 ≤ nn p ε z := by rw [nn_norm]; nlinarith [sq_nonneg ε]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2; push_cast at h2
    show b z * pot p ε z ≤ b z * (Real.log (rn p z) / 2) - b z * Real.log ‖z - p‖
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by rw [pot]; linarith) (hb z)
  set a := η / (|J| + 1) with ha
  have ha0 : 0 < a := by positivity
  set s := Real.exp (-(|M| / a) - 1) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hs1 : s ≤ 1 := by rw [hs]; exact Real.exp_le_one_iff.2 (by have : 0 ≤ |M| / a := by positivity
                                                                  linarith)
  have hsm := pot_smooth (p := p) hs0 hp
  refine ⟨fun x => a * pot p s x, fun z hz => contDiffAt_const.mul (hsm z hz), fun z hz => mul_nonneg ha0.le (pot_nonneg hs0 hs1 hp z hz),
    fun z hz => ?_, ?_, pt '' Metric.ball p s, ?_, fun y hy hyO => ?_⟩
  · rw [nl_smul a (hsm z hz), pot_nl hs0 hp hz]; have := nn_pos (p := p) (x := z) hs0; positivity
  · have e : ∫ z, b z * (a * pot p s z) = a * ∫ z, b z * pot p s z := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [e]
    refine (mul_le_mul_of_nonneg_left ((hle s hs0 hs1).trans (le_abs_self J)) ha0.le).trans ?_
    rw [ha, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg J]
  · exact (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds ⟨p, Metric.mem_ball_self hs0, rfl⟩
  · obtain ⟨y', hy', e⟩ := hyO
    obtain rfl : y' = y := OnePoint.coe_injective e
    have h1 : ‖y' - p‖ ≤ s := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hy').le
    have h2 := pot_ge hs0 hp hy h1
    have h3 : Real.log (s ^ 2 + s ^ 2) ≤ -(2 * (|M| / a)) := by
      rw [← two_mul, Real.log_mul (by norm_num) (by positivity), Real.log_pow, hs, Real.log_exp]
      have := Real.log_two_lt_d9
      push_cast; linarith
    have h4 : |M| / a ≤ pot p s y' := by linarith
    rw [div_le_iff₀ ha0, mul_comm] at h4
    exact (le_abs_self M).trans h4

theorem exists_peak (p : Sph) (hp : ∀ z : ℂ, p = pt z → 0 ≤ z.im) (b : HTest) (hb : ∀ z, 0 ≤ b z) : Peak p b := by
  induction p using OnePoint.rec with
  | infty => exact peak_infty b hb
  | coe z => exact peak_pt (hp z rfl) b hb

theorem cov_lim_pos {D : ℕ → Set ℂ} {U : Set ℂ} (hD : ∀ n, IsOpen (D n)) (hDH : ∀ n, D n ⊆ H) (hU : IsOpen U) (hUD : ∀ n, U ⊆ D n)
    {p : Sph} (hp : ∀ z : ℂ, p = pt z → 0 ≤ z.im) (hs : ∀ O ∈ 𝓝 p, ∀ᶠ n in atTop, ∀ x ∈ D n \ U, pt x ∈ O) (b : HTest) (hb : ∀ z, 0 ≤ b z) :
    Tendsto (fun n => gc (D n) b b) atTop (𝓝 (gc U b b)) := by
  obtain ⟨c, M, hc, -, h1, h2⟩ := exists_sup b
  have hI : (0 : ℝ) ≤ Complex.I.im := by simp
  have hsm := pot_smooth (p := Complex.I) one_pos hI
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  obtain ⟨q, q1, q2, q3, q4, O, hO, q5⟩ := exists_peak p hp b hb (η / 2) (half_pos hη) M
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs _ (interior_mem_nhds.2 hO))
  refine ⟨N, fun n hn => ?_⟩
  have h3 := compare (hD n) (hDH n) hU (hUD n) b hb (u := fun x => c * pot Complex.I 1 x) (q := q)
    (fun z hz => contDiffAt_const.mul (hsm z hz)) (fun z hz => mul_nonneg hc.le (pot_nonneg one_pos le_rfl hI z hz))
    ((continuousOn_const.mul (pot_cont one_pos hI)).congr fun z hz => nl_smul c (hsm z hz))
    (fun z hz => by rw [nl_smul c (hsm z hz)]; exact h1 z hz) q1 q2 q3 fun x hx => ?_
  · have h4 : gc U b b ≤ gc (D n) b b := cov_mono hU (hD n) (hUD n) (hDH n) b
    have h5 : gc (D n) b b ≤ gc U b b + ∫ z, b z * q z := h3
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h4)]
    linarith
  · have h6 : ∀ᶠ y in 𝓝 x, pt y ∈ interior O :=
      OnePoint.continuous_coe.continuousAt.eventually (isOpen_interior.mem_nhds (hN n hn x hx))
    filter_upwards [h6, isOpen_H.mem_nhds (hDH n hx.1)] with y hy hyH
    exact (h2 y hyH).trans (q5 y hyH (interior_subset hy))

/-- **Variances in open sets which agree off small neighbourhoods of a point.** -/
theorem cov_lim {D : ℕ → Set ℂ} {U : Set ℂ} (hD : ∀ n, IsOpen (D n)) (hDH : ∀ n, D n ⊆ H) (hU : IsOpen U) (hUD : ∀ n, U ⊆ D n)
    {p : Sph} (hs : ∀ O ∈ 𝓝 p, ∀ᶠ n in atTop, ∀ x ∈ D n \ U, pt x ∈ O) (φ : HTest) :
    Tendsto (fun n => gc (D n) φ φ) atTop (𝓝 (gc U φ φ)) := by
  by_cases hp : ∀ z : ℂ, p = pt z → 0 ≤ z.im
  swap
  · push Not at hp
    obtain ⟨z, rfl, hz⟩ := hp
    have hO : pt '' {z : ℂ | z.im < 0} ∈ 𝓝 (pt z) :=
      (OnePoint.isOpenMap_coe _ (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds ⟨z, hz, rfl⟩
    refine tendsto_const_nhds.congr' ((hs _ hO).mono fun n hn => ?_)
    have e : D n = U := subset_antisymm (fun x hx => by
      by_contra hxU
      obtain ⟨y, hy, e⟩ := hn x ⟨hx, hxU⟩
      obtain rfl : y = x := OnePoint.coe_injective e
      have h1 : 0 < y.im := hDH n hx
      exact lt_asymm h1 hy) (hUD n)
    show _ = gc (D n) φ φ
    rw [e]
  have hUH : U ⊆ H := (hUD 0).trans (hDH 0)
  obtain ⟨χ, hχ, hχ1, hχc, hχU, hχ2⟩ := InteractingSLE.GFF.exists_cutoff_of_isCompact φ.hasCompactSupport.isCompact isOpen_H φ.tsupport_subset
  let ζ : HTest := ⟨χ, hχ, hχc, hχU⟩
  obtain ⟨B, hB⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let b₂ : HTest := B • ζ
  let b₁ : HTest := φ + b₂
  have h2 : ∀ z, 0 ≤ b₂ z := fun z => mul_nonneg hB0 (hχ1 z).1
  have h1 : ∀ z, 0 ≤ b₁ z := fun z => by
    show 0 ≤ φ z + B * χ z
    by_cases hz : z ∈ tsupport φ
    · have : χ z = 1 := by
        by_contra h
        exact hχ2 (subset_tsupport _ (show z ∈ support fun z => 1 - χ z from fun h' => h (by linarith))) hz
      rw [this, mul_one]
      linarith [(abs_le.1 (hB z)).1]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_add]; exact h2 z
  have par : ∀ V : Set ℂ, IsOpen V → V ⊆ H → gc V φ φ + gc V (b₁ + b₂) (b₁ + b₂) = 2 * gc V b₁ b₁ + 2 * gc V b₂ b₂ := fun V hV hVH => by
    have e : φ = b₁ - b₂ := (add_sub_cancel_right φ b₂).symm
    have e' : gc V φ φ = gc V (b₁ - b₂) (b₁ - b₂) := by rw [← e]
    rw [e', cov_sq hV hVH, cov_sq hV hVH, cov_sq hV hVH, cov_sq hV hVH, map_sub (N2_2Integrand.covL hV hVH) b₁ b₂, map_add (N2_2Integrand.covL hV hVH) b₁ b₂]
    have := parallelogram_law_with_norm ℝ (N2_2Integrand.covL hV hVH b₁) (N2_2Integrand.covL hV hVH b₂)
    linarith
  have t1 := cov_lim_pos hD hDH hU hUD hp hs b₁ h1
  have t2 := cov_lim_pos hD hDH hU hUD hp hs b₂ h2
  have t3 : Tendsto (fun n => gc U φ φ + (2 * (gc (D n) b₁ b₁ - gc U b₁ b₁) + 2 * (gc (D n) b₂ b₂ - gc U b₂ b₂))) atTop (𝓝 (gc U φ φ)) := by
    have := (((t1.sub_const (gc U b₁ b₁)).const_mul 2).add ((t2.sub_const (gc U b₂ b₂)).const_mul 2)).const_add (gc U φ φ)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t3 (fun n => cov_mono hU (hD n) (hUD n) (hDH n) φ) fun n => ?_
  have p1 := par _ (hD n) (hDH n)
  have p2 := par _ hU hUH
  have p3 : gc U (b₁ + b₂) (b₁ + b₂) ≤ gc (D n) (b₁ + b₂) (b₁ + b₂) := cov_mono hU (hD n) (hUD n) (hDH n) _
  show gc (D n) φ φ ≤ _
  linarith

end IGBlueprint.Lib.N78_Mli
