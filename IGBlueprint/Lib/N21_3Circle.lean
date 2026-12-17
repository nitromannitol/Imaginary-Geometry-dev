import IGBlueprint.Lib.N21_3CenterIncr
import InteractingSLE.Spec.Sec2.JacobiExistsPath

set_option autoImplicit false
noncomputable section

open Complex Set Metric MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Real ENNReal NNReal

/-! # Node 21.3: a continuous circle version of the centre

IG.tex 9185-9186: "Iteration on rationals gives a continuous circle version". The increments of
the centre modulo `r` have the characters of Brownian increments at the frequencies `ωℤ`,
`ω = 2π/r` (`integral_exp_increment`). With the frequencies `ω` and `2ω`,

  `E[(1 − cos ω(N_t − N_s))²] = 3/2 − 2e^{−a} + e^{−4a}/2 ≤ 8a²`,  `a = ω²(t − s)/2`,

and Jordan's inequality bounds the circle distance by `1 − cos`. So `t ↦ N_{t ∧ T} mod r` satisfies
Kolmogorov's condition with exponents `(4, 2)`, and the Kolmogorov–Chentsov theorem gives a
continuous modification with values in `AddCircle r`, a.e. measurable for the record filtration
at each time (`exists_continuous_circle_center`). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

/-! ### Elementary inequalities -/

theorem exp_neg_le_quad {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 - y + y ^ 2 := by
  have h1 : 0 < 1 + y := by linarith
  have h2 : Real.exp (-y) * (1 + y) ≤ 1 := by
    calc Real.exp (-y) * (1 + y) ≤ Real.exp (-y) * Real.exp y := by
          gcongr; linarith [Real.add_one_le_exp y]
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : 1 ≤ (1 - y + y ^ 2) * (1 + y) := by nlinarith [pow_nonneg hy 3]
  exact le_of_mul_le_mul_right (h2.trans h3) h1

theorem moment_bound {a : ℝ} (ha : 0 ≤ a) :
    3 / 2 - 2 * Real.exp (-a) + Real.exp (-(4 * a)) / 2 ≤ 8 * a ^ 2 := by
  have h1 : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  have h2 := exp_neg_le_quad (show 0 ≤ 4 * a by linarith)
  nlinarith

theorem sq_le_one_sub_cos {θ : ℝ} (h : |θ| ≤ π) : θ ^ 2 ≤ π ^ 2 / 2 * (1 - Real.cos θ) := by
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    have h3 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; ring_nf
    rw [h3]
    linarith
  have hx0 : 0 ≤ |θ| / 2 := by positivity
  have hx1 : |θ| / 2 ≤ π / 2 := by linarith
  have hj := Real.mul_le_sin hx0 hx1
  have hs : Real.sin (|θ| / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
    rcases abs_cases θ with ⟨he, -⟩ | ⟨he, -⟩
    · rw [he]
    · rw [he, neg_div, Real.sin_neg, neg_sq]
  have hj0 : 0 ≤ 2 / π * (|θ| / 2) := by positivity
  have hsq : (2 / π * (|θ| / 2)) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    rw [← hs]; exact pow_le_pow_left₀ hj0 hj 2
  have hπ : 0 < π := Real.pi_pos
  have e : (2 / π * (|θ| / 2)) ^ 2 = θ ^ 2 / π ^ 2 := by
    rw [mul_pow, div_pow, div_pow, sq_abs]; field_simp
  rw [e, div_le_iff₀ (by positivity)] at hsq
  rw [hc]
  nlinarith

/-- **Circle distance and cosine.** -/
theorem norm_circle_sq_le {r : ℝ} (hr : 0 < r) (z : ℝ) :
    (2 * π / r * ‖(z : AddCircle r)‖) ^ 2 ≤ π ^ 2 / 2 * (1 - Real.cos (2 * π / r * z)) := by
  set k : ℤ := round (r⁻¹ * z)
  set y : ℝ := z - k * r with hy
  have hn : ‖(z : AddCircle r)‖ = |y| := AddCircle.norm_eq r
  have hcos : Real.cos (2 * π / r * z) = Real.cos (2 * π / r * y) := by
    have : 2 * π / r * z = 2 * π / r * y + (k : ℤ) * (2 * π) := by
      rw [hy]; field_simp; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have hhalf : |y| ≤ r / 2 := by
    rw [← hn]
    have := AddCircle.norm_le_half_period (p := r) (x := (z : AddCircle r)) hr.ne'
    rwa [abs_of_pos hr] at this
  have hθ : |2 * π / r * y| ≤ π := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π / r)]
    calc 2 * π / r * |y| ≤ 2 * π / r * (r / 2) := by gcongr
      _ = π := by field_simp
  rw [hn, hcos]
  have := sq_le_one_sub_cos hθ
  rwa [abs_mul, abs_of_pos (by positivity : 0 < 2 * π / r), mul_pow, sq_abs, ← mul_pow] at *

theorem re_exp_I_mul (y : ℝ) : (Complex.exp (I * (y : ℂ))).re = Real.cos y := by
  rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re y

theorem coe_add_int_mul_period (r a : ℝ) (n : ℤ) :
    ((a + n * r : ℝ) : AddCircle r) = (a : AddCircle r) := by
  rw [AddCircle.coe_add]
  have : ((n * r : ℝ) : AddCircle r) = 0 :=
    (AddCircle.coe_eq_zero_iff r).2 ⟨n, by simp [zsmul_eq_mul]⟩
  rw [this, add_zero]

/-- The phase determines the point of the circle. -/
theorem coe_arg_exp {r : ℝ} (hr : 0 < r) (z : ℝ) :
    ((Complex.arg (Complex.exp (I * ((2 * π / r * z : ℝ) : ℂ))) / (2 * π / r) : ℝ) :
      AddCircle r) = (z : AddCircle r) := by
  rw [mul_comm I, Complex.arg_exp_mul_I]
  have h := toIocMod_sub_self_eq_mul Real.two_pi_pos (-π) (2 * π / r * z)
  have e : toIocMod Real.two_pi_pos (-π) (2 * π / r * z) / (2 * π / r) =
      z + (-toIocDiv Real.two_pi_pos (-π) (2 * π / r * z) : ℤ) * r := by
    have h' : toIocMod Real.two_pi_pos (-π) (2 * π / r * z) = 2 * π / r * z +
        -(toIocDiv Real.two_pi_pos (-π) (2 * π / r * z) : ℝ) * (2 * π) := by linarith
    rw [h']
    field_simp
    push_cast
    ring
  rw [e, coe_add_int_mul_period]

theorem resonant_int_omega {r : ℝ} (hr : 0 < r) (k : ℤ) :
    ∃ m : ℤ, r * (k * (2 * π / r)) = 2 * π * m := ⟨k, by field_simp⟩

section Kol

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
  (ψ : LQGMetric.TestOn puncPlane) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∫ z, ψ z = 1) {δ T : ℝ}
  (hδ0 : 0 ≤ δ) (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-T))
  (hsupp : ∀ x, δ < ‖x‖ → ψ x = 0) (hrad : ∀ (c : Circle) (y : ℂ), ψ (c * y) = ψ y)
  (hr : 0 < p.r)

include hJ hψ0 hψ1 hδ0 hδ hsupp hrad hr in
/-- **The second moment of `1 − cos`** along an increment. -/
theorem integral_one_sub_cos_sq {s t : ℝ} (hst : s ≤ t) (htT : t ≤ T) :
    Integrable (fun x : PlanePair p =>
      (1 - Real.cos (2 * π / p.r * (centerValue x.1 p t - centerValue x.1 p s))) ^ 2) J ∧
    ∫ x, (1 - Real.cos (2 * π / p.r * (centerValue x.1 p t - centerValue x.1 p s))) ^ 2 ∂J ≤
      8 * ((2 * π / p.r) ^ 2 * (t - s) / 2) ^ 2 := by
  haveI : IsProbabilityMeasure J := hJ.1
  set ω₀ := 2 * π / p.r with hω
  have hξ1 : ∃ m : ℤ, p.r * ω₀ = 2 * π * m := by
    obtain ⟨m, hm⟩ := resonant_int_omega hr 1; exact ⟨m, by simpa using hm⟩
  have hξ2 : ∃ m : ℤ, p.r * (2 * ω₀) = 2 * π * m := by
    obtain ⟨m, hm⟩ := resonant_int_omega hr 2; exact ⟨m, by simpa using hm⟩
  set D : ℝ → PlanePair p → ℂ := fun ξ x =>
    Complex.exp (I * ((ξ * (centerValue x.1 p t - centerValue x.1 p s) : ℝ) : ℂ)) with hD
  have hDi : ∀ ξ, (∃ m : ℤ, p.r * ξ = 2 * π * m) → Integrable (D ξ) J := fun ξ hξ =>
    Integrable.of_bound (aestronglyMeasurable_exp_increment hJ ψ hψ1 hδ hsupp hrad hξ hst htT) 1
      (Eventually.of_forall fun x => (norm_exp_I_mul _).le)
  have hfun : (fun x : PlanePair p =>
      (1 - Real.cos (ω₀ * (centerValue x.1 p t - centerValue x.1 p s))) ^ 2) =
      fun x => 3 / 2 - 2 * (D ω₀ x).re + (D (2 * ω₀) x).re / 2 := by
    funext x
    simp only [hD, re_exp_I_mul]
    rw [show 2 * ω₀ * (centerValue x.1 p t - centerValue x.1 p s) =
      2 * (ω₀ * (centerValue x.1 p t - centerValue x.1 p s)) by ring, Real.cos_two_mul]
    ring
  have hi1 : Integrable (fun x => (D ω₀ x).re) J := (hDi ω₀ hξ1).re
  have hi2 : Integrable (fun x => (D (2 * ω₀) x).re) J := (hDi (2 * ω₀) hξ2).re
  have hC : Integrable (fun x => 2 * (D ω₀ x).re) J := hi1.const_mul 2
  have hA : Integrable (fun x : PlanePair p => (3 / 2 : ℝ) - 2 * (D ω₀ x).re) J :=
    (integrable_const _).sub hC
  have hB : Integrable (fun x => (D (2 * ω₀) x).re / 2) J := hi2.div_const 2
  refine ⟨hfun ▸ hA.add hB, ?_⟩
  have hr1 : ∫ x, (D ω₀ x).re ∂J = Real.exp (-(ω₀ ^ 2 * (t - s)) / 2) := by
    have h := integral_re (hDi ω₀ hξ1)
    rw [integral_exp_increment hJ ψ hψ0 hψ1 hδ0 hδ hsupp hrad hξ1 hst htT] at h
    exact h.trans (Complex.ofReal_re _)
  have hr2 : ∫ x, (D (2 * ω₀) x).re ∂J = Real.exp (-((2 * ω₀) ^ 2 * (t - s)) / 2) := by
    have h := integral_re (hDi (2 * ω₀) hξ2)
    rw [integral_exp_increment hJ ψ hψ0 hψ1 hδ0 hδ hsupp hrad hξ2 hst htT] at h
    exact h.trans (Complex.ofReal_re _)
  rw [hfun, integral_add hA hB, integral_sub (integrable_const _) hC, integral_const_mul,
    integral_const, integral_div, hr1, hr2]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have ha : 0 ≤ ω₀ ^ 2 * (t - s) / 2 := by
    have : 0 ≤ t - s := by linarith
    positivity
  have hb := moment_bound ha
  have e1 : -(ω₀ ^ 2 * (t - s)) / 2 = -(ω₀ ^ 2 * (t - s) / 2) := by ring
  have e2 : -((2 * ω₀) ^ 2 * (t - s)) / 2 = -(4 * (ω₀ ^ 2 * (t - s) / 2)) := by ring
  rw [e1, e2]
  linarith

include hJ hψ0 hψ1 hδ0 hδ hsupp hrad hr in
/-- **Kolmogorov's condition** for the centre modulo `r`, ordered times. -/
theorem lintegral_edist_center_le {u v : ℝ} (huv : u ≤ v) (hvT : v ≤ T) :
    ∫⁻ x, edist ((centerValue x.1 p u : ℝ) : AddCircle p.r)
        ((centerValue x.1 p v : ℝ) : AddCircle p.r) ^ (4 : ℝ) ∂J ≤
      ((50 : ℝ≥0) : ℝ≥0∞) * edist u v ^ (2 : ℝ) := by
  haveI : IsProbabilityMeasure J := hJ.1
  have hω0 : 0 < 2 * π / p.r := by positivity
  obtain ⟨hint, hle⟩ := integral_one_sub_cos_sq hJ ψ hψ0 hψ1 hδ0 hδ hsupp hrad hr huv hvT
  set F : PlanePair p → ℝ := fun x => (π ^ 2 / 2) ^ 2 / (2 * π / p.r) ^ 4 *
    (1 - Real.cos (2 * π / p.r * (centerValue x.1 p v - centerValue x.1 p u))) ^ 2 with hF
  have hFi : Integrable F J := hint.const_mul _
  have hpt : ∀ x : PlanePair p, edist ((centerValue x.1 p u : ℝ) : AddCircle p.r)
      ((centerValue x.1 p v : ℝ) : AddCircle p.r) ^ (4 : ℝ) ≤ ENNReal.ofReal (F x) := by
    intro x
    have hd : edist ((centerValue x.1 p u : ℝ) : AddCircle p.r)
        ((centerValue x.1 p v : ℝ) : AddCircle p.r) =
        ENNReal.ofReal ‖((centerValue x.1 p v - centerValue x.1 p u : ℝ) : AddCircle p.r)‖ := by
      rw [edist_dist, dist_comm, dist_eq_norm, AddCircle.coe_sub]
    rw [hd, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := norm_circle_sq_le hr (centerValue x.1 p v - centerValue x.1 p u)
    have h2 := pow_le_pow_left₀ (sq_nonneg _) h 2
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [hF]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc ‖((centerValue x.1 p v - centerValue x.1 p u : ℝ) : AddCircle p.r)‖ ^ 4 *
          (2 * π / p.r) ^ 4
        = ((2 * π / p.r *
            ‖((centerValue x.1 p v - centerValue x.1 p u : ℝ) : AddCircle p.r)‖) ^ 2) ^ 2 := by
          ring
      _ ≤ _ := h2
      _ = _ := by ring
  have hIF : ∫ x, F x ∂J ≤ 50 * (v - u) ^ 2 := by
    simp only [hF]
    rw [integral_const_mul]
    have hC : 0 ≤ (π ^ 2 / 2) ^ 2 / (2 * π / p.r) ^ 4 := by positivity
    calc (π ^ 2 / 2) ^ 2 / (2 * π / p.r) ^ 4 * ∫ x, (1 - Real.cos (2 * π / p.r *
          (centerValue x.1 p v - centerValue x.1 p u))) ^ 2 ∂J
        ≤ (π ^ 2 / 2) ^ 2 / (2 * π / p.r) ^ 4 * (8 * ((2 * π / p.r) ^ 2 * (v - u) / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hle hC
      _ = π ^ 4 / 2 * (v - u) ^ 2 := by field_simp; ring
      _ ≤ 50 * (v - u) ^ 2 := by
          gcongr
          have h1 : π ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
          have h2 : (π ^ 2) ^ 2 ≤ (3.15 ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
          rw [← pow_mul] at h2
          norm_num at h2
          linarith
  calc ∫⁻ x, edist ((centerValue x.1 p u : ℝ) : AddCircle p.r)
        ((centerValue x.1 p v : ℝ) : AddCircle p.r) ^ (4 : ℝ) ∂J
      ≤ ∫⁻ x, ENNReal.ofReal (F x) ∂J := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ x, F x ∂J) :=
        (ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ fun x => by positivity)).symm
    _ ≤ ENNReal.ofReal (50 * (v - u) ^ 2) := ENNReal.ofReal_le_ofReal hIF
    _ = _ := by
        rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs,
          ENNReal.ofReal_mul (by norm_num), show (u - v) ^ 2 = (v - u) ^ 2 by ring]
        simp

include hJ hψ0 hψ1 hδ0 hδ hsupp hrad hr in
/-- **The centre modulo `r`, stopped at `T`, is a Kolmogorov process** (up to modification). -/
theorem isAEKolmogorovProcess_center :
    IsAEKolmogorovProcess (fun (x : ℝ) (ω : PlanePair p) =>
      ((centerValue ω.1 p (min x T) : ℝ) : AddCircle p.r)) J 4 2 50 := by
  haveI : IsProbabilityMeasure J := hJ.1
  set X : ℝ → PlanePair p → AddCircle p.r := fun x ω => (centerValue ω.1 p (min x T) : ℝ)
  have hω : ∃ m : ℤ, p.r * (2 * π / p.r) = 2 * π * m := by
    obtain ⟨m, hm⟩ := resonant_int_omega hr 1; exact ⟨m, by simpa using hm⟩
  have hg : Measurable fun w : ℂ => ((Complex.arg w / (2 * π / p.r) : ℝ) : AddCircle p.r) :=
    AddCircle.measurable_mk'.comp (Complex.measurable_arg.div_const _)
  have hae : ∀ x, AEMeasurable (X x) J := by
    intro x
    have hph := (aestronglyMeasurable_expCenter hJ ψ hψ1 hδ hsupp hrad hω (min_le_right x T)).mono
      ((recFilt J p.ρ).le _)
    refine (hg.comp_aemeasurable hph.aemeasurable).congr (Eventually.of_forall fun ω => ?_)
    exact coe_arg_exp hr _
  refine ⟨fun x => (hae x).mk, ⟨fun s t => ?_, fun s t => ?_, by norm_num, by norm_num⟩,
    fun x => (hae x).ae_eq_mk⟩
  · exact measurable_pair_of_measurable (fun x => (hae x).measurable_mk) s t
  · rw [lintegral_congr_ae (by
      filter_upwards [(hae s).ae_eq_mk, (hae t).ae_eq_mk] with ω h1 h2
      rw [← h1, ← h2])]
    have hmono : edist (min s T) (min t T) ^ (2 : ℝ) ≤ edist s t ^ (2 : ℝ) := by
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have := abs_min_sub_min_le_max s T t T
      simpa using this
    refine le_trans ?_ (by gcongr : ((50 : ℝ≥0) : ℝ≥0∞) * edist (min s T) (min t T) ^ (2 : ℝ) ≤ _)
    rcases le_total (min s T) (min t T) with h | h
    · exact lintegral_edist_center_le hJ ψ hψ0 hψ1 hδ0 hδ hsupp hrad hr h (min_le_right t T)
    · simp_rw [edist_comm (X s _)]
      rw [edist_comm (min s T)]
      exact lintegral_edist_center_le hJ ψ hψ0 hψ1 hδ0 hδ hsupp hrad hr h (min_le_right s T)

include hJ hψ0 hψ1 hδ0 hδ hsupp hrad hr in
/-- **A continuous circle version of the centre** (IG.tex 9185-9186). -/
theorem exists_continuous_circle_center :
    ∃ Y : ℝ → PlanePair p → AddCircle p.r, (∀ x, Measurable (Y x)) ∧
      (∀ x ≤ T, Y x =ᵐ[J] fun ω => ((centerValue ω.1 p x : ℝ) : AddCircle p.r)) ∧
      (∀ x ≤ T, AEStronglyMeasurable[recFilt J p.ρ x] (Y x) J) ∧
      ∀ ω, Continuous fun x => Y x ω := by
  haveI : IsProbabilityMeasure J := hJ.1
  have : Fact (0 < p.r) := ⟨hr⟩
  obtain ⟨Y, hYm, hYeq, hYH⟩ := exists_modification_holder_iSup
    (C := fun n : ℕ ↦ Set.Ioo (-((n : ℝ) + 1)) (n + 1)) (p := fun _ => 4) (q := fun _ => 2)
    (M := fun _ => 50) (d := 1) InteractingSLE.Sec2.JacobiExists.isCoverWithBoundedCoveringNumber_Ioo_real
    (fun _ => isAEKolmogorovProcess_center hJ ψ hψ0 hψ1 hδ0 hδ hsupp hrad hr)
    (fun n => by finiteness) one_pos (fun _ => by norm_num)
  have heq : ∀ x ≤ T, Y x =ᵐ[J] fun ω => ((centerValue ω.1 p x : ℝ) : AddCircle p.r) :=
    fun x hx => by
      filter_upwards [hYeq x] with ω hω
      rw [hω, min_eq_left hx]
  have hω : ∃ m : ℤ, p.r * (2 * π / p.r) = 2 * π * m := by
    obtain ⟨m, hm⟩ := resonant_int_omega hr 1; exact ⟨m, by simpa using hm⟩
  have hg : Measurable fun w : ℂ => ((Complex.arg w / (2 * π / p.r) : ℝ) : AddCircle p.r) :=
    AddCircle.measurable_mk'.comp (Complex.measurable_arg.div_const _)
  refine ⟨Y, hYm, heq, fun x hx => ?_, fun ω => continuous_iff_continuousAt.2 fun t => ?_⟩
  · have hph := aestronglyMeasurable_expCenter hJ ψ hψ1 hδ hsupp hrad hω hx
    refine ((hg.comp hph.stronglyMeasurable_mk.measurable).stronglyMeasurable
      ).aestronglyMeasurable.congr ?_
    filter_upwards [heq x hx, hph.ae_eq_mk] with ω h h'
    rw [h, Function.comp_apply, ← h']
    exact coe_arg_exp hr _
  · have hβ : ((1 / 8 : ℝ≥0) : ℝ) < ⨆ _n : ℕ, ((2 : ℝ) - 1) / 4 := by
      rw [ciSup_const]; norm_num
    obtain ⟨U, hU, C, hC⟩ := hYH ω t (1 / 8) (by norm_num) hβ
    exact (hC.continuousOn (by norm_num)).continuousAt hU

end Kol

end IGBlueprint.Lib.N21_3
