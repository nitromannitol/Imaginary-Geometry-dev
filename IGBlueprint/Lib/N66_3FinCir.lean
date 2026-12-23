import IGBlueprint.Lib.N51_1FinHar
import IGBlueprint.Lib.N66_3FinArc

/-!
# Node 66.3: the values of the radial mean at an arc of the circle without marks

`circ_lim`: at the point `cis θ` of the circle, on one side of the driver and with all marks in `(θ, θ + 2π)`, the mean of a circular word with
total `K - 6` is `C + χ θ ± λ - λ (K - 6) / 2`. `disk_lim`: for the constant of a word this is `χ θ - 3 π χ / 2 ± λ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_3Fin

open IGBlueprint IGBlueprint.Lib

theorem cis_sub_one {x : ℝ} : 1 - cis x = ((2 * Real.sin (x / 2) : ℝ) : ℂ) * cis (x / 2 - π / 2) := by
  have h1 : cis (x / 2 - π / 2) = -Complex.I * cis (x / 2) := by
    rw [sub_eq_add_neg, N21_2.cis_add, mul_comm]
    congr 1
    unfold cis
    rw [show ((-(π / 2) : ℝ) : ℂ) * Complex.I = -(π / 2 * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have h2 : cis x = cis (x / 2) * cis (x / 2) := by rw [← N21_2.cis_add]; congr 1; ring
  have h3 : cis (x / 2) = ((Real.cos (x / 2) : ℝ) : ℂ) + ((Real.sin (x / 2) : ℝ) : ℂ) * Complex.I := by
    unfold cis; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h4 : (((Real.sin (x / 2)) ^ 2 + (Real.cos (x / 2)) ^ 2 : ℝ) : ℂ) = 1 := by rw [Real.sin_sq_add_cos_sq]; norm_num
  push_cast at h4
  rw [h1, h2, h3]; push_cast
  linear_combination -(1 : ℂ) * h4 + Complex.sin (x / 2) ^ 2 * Complex.I_sq

/-- The argument of `1 - cis x`. -/
theorem arg_one_cis {x : ℝ} (hx : x ∈ Ioo 0 (2 * π)) : (1 - cis x).arg = x / 2 - π / 2 := by
  have hp := Real.pi_pos
  have h1 : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  rw [cis_sub_one, Complex.arg_real_mul _ (by positivity)]
  unfold cis
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith [hx.1, hx.2]

theorem arg_one_cis' {x : ℝ} (hx : x ∈ Ioo (-(2 * π)) 0) : (1 - cis x).arg = x / 2 + π / 2 := by
  have h1 : cis x = cis (x + 2 * π) := by
    have := N21_2.cis_int 1
    rw [show 2 * π * ((1 : ℤ) : ℝ) = 2 * π by push_cast; ring] at this
    rw [N21_2.cis_add, this, mul_one]
  rw [h1, arg_one_cis ⟨by linarith [hx.1], by linarith [hx.2]⟩]; ring

/-- `1 - z` stays off the cut near a point of the circle other than `1`. -/
theorem slit_one {x : ℝ} (hx : x ∈ Ioo 0 (2 * π) ∨ x ∈ Ioo (-(2 * π)) 0) : 1 - cis x ∈ Complex.slitPlane := by
  have h1 : Real.cos x ≠ 1 := fun h => by
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff x).1 h
    have hp : (0 : ℝ) < 2 * π := by linarith [Real.pi_pos]
    rcases hx with hx | hx
    · rw [← hn] at hx
      have a1 : (0 : ℝ) < n := by by_contra! h; nlinarith [hx.1]
      have a2 : (n : ℝ) < 1 := by by_contra! h; nlinarith [hx.2]
      have b1 : (0 : ℤ) < n := by exact_mod_cast a1
      have b2 : n < (1 : ℤ) := by exact_mod_cast a2
      omega
    · rw [← hn] at hx
      have a1 : (n : ℝ) < 0 := by by_contra! h; nlinarith [hx.2]
      have a2 : (-1 : ℝ) < n := by by_contra! h; nlinarith [hx.1]
      have b1 : n < (0 : ℤ) := by exact_mod_cast a1
      have b2 : (-1 : ℤ) < n := by exact_mod_cast a2
      omega
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  have h2 : (cis x).re = Real.cos x := by unfold cis; exact Complex.exp_ofReal_mul_I_re x
  rw [Complex.sub_re, Complex.one_re, h2]
  linarith [lt_of_le_of_ne (Real.cos_le_one x) h1]

theorem arg_cont {v θ : ℝ} (hx : θ - v ∈ Ioo 0 (2 * π) ∨ θ - v ∈ Ioo (-(2 * π)) 0) :
    ContinuousAt (fun z : ℂ => (1 - z * cis (-v)).arg) (cis θ) := by
  have e : cis θ * cis (-v) = cis (θ - v) := by rw [← N21_2.cis_add, sub_eq_add_neg]
  have h1 : ContinuousAt (fun z : ℂ => 1 - z * cis (-v)) (cis θ) := by fun_prop
  exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (by rw [e]; exact slit_one hx)) h1

theorem chi_eq {K : ℝ} (hK : 0 < K) : chi K = -(K - 4) / (2 * Real.sqrt K) := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  show 2 / Real.sqrt K - Real.sqrt K / 2 = _
  field_simp; rw [Real.sq_sqrt hK.le]; norm_num

/-- `2 π χ = - (K - 4) λ`. -/
theorem chi_lam {K : ℝ} (hK : 0 < K) : 2 * π * chi K = -((K - 4) * lam K) := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  rw [chi_eq hK]; show _ = -((K - 4) * (π / Real.sqrt K)); field_simp

/-- **The mean of a circular word at an arc without marks.** -/
theorem circ_lim {K C θ : ℝ} (hK : 0 < K) {d : CircleWord} (ht : d.total = K - 6) (s : Side)
    (hw : s.sign * (θ - d.w) ∈ Ioo 0 (2 * π)) (hv : ∀ i, d.v i ∈ Ioo θ (θ + 2 * π)) :
    Tendsto (d.harmonic K C) (𝓝 (cis θ)) (𝓝 (C + chi K * θ + s.sign * lam K - lam K * (K - 6) / 2)) := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  have a1 : θ - d.w ∈ Ioo 0 (2 * π) ∨ θ - d.w ∈ Ioo (-(2 * π)) 0 := by
    cases s
    · right; have h : (-1 : ℝ) * (θ - d.w) ∈ Ioo 0 (2 * π) := hw
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · left; have h : (1 : ℝ) * (θ - d.w) ∈ Ioo 0 (2 * π) := hw
      rwa [one_mul] at h
  have a2 : ∀ i, θ - d.v i ∈ Ioo (-(2 * π)) 0 := fun i => ⟨by linarith [(hv i).2], by linarith [(hv i).1]⟩
  have e : ∀ v, cis θ * cis (-v) = cis (θ - v) := fun v => by rw [← N21_2.cis_add, sub_eq_add_neg]
  have c1 : ContinuousAt (d.harmonic K C) (cis θ) := by
    unfold CircleWord.harmonic
    refine (continuousAt_const.sub (continuousAt_const.mul (arg_cont a1))).sub ?_
    exact tendsto_finsetSum _ fun i _ => (continuousAt_const.mul (arg_cont (Or.inr (a2 i))))
  have c2 : d.harmonic K C (cis θ) = C + chi K * θ + s.sign * lam K - lam K * (K - 6) / 2 := by
    unfold CircleWord.harmonic
    have h1 : (1 - cis θ * cis (-d.w)).arg = (θ - d.w) / 2 - s.sign * (π / 2) := by
      rw [e]
      cases s
      · have h : (-1 : ℝ) * (θ - d.w) ∈ Ioo 0 (2 * π) := hw
        rw [arg_one_cis' ⟨by linarith [h.2], by linarith [h.1]⟩]; show _ = _ - (-1) * _; ring
      · have h : (1 : ℝ) * (θ - d.w) ∈ Ioo 0 (2 * π) := hw
        rw [one_mul] at h
        rw [arg_one_cis h]; show _ = _ - 1 * _; ring
    have h2 : ∑ i, d.ρ i / Real.sqrt K * (1 - cis θ * cis (-d.v i)).arg =
        ((θ + π) * d.total - ∑ i, d.ρ i * d.v i) / (2 * Real.sqrt K) := by
      unfold CircleWord.total
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e, arg_one_cis' (a2 i)]; field_simp; ring
    rw [h1, h2, ht, chi_eq hK]
    show _ = C + _ * θ + s.sign * (π / Real.sqrt K) - π / Real.sqrt K * (K - 6) / 2
    field_simp; ring
  rw [← c2]; exact c1

/-- **The mean of a word seen from an interior point, at an arc without marks.** -/
theorem disk_lim {K θ : ℝ} (hK : 0 < K) {w : Word} (hw' : w.ordered) {u : ℂ} (hu : u ∈ H) {d : CircleWord} (ht : d.total = K - 6) (s : Side)
    (hw : s.sign * (θ - d.w) ∈ Ioo 0 (2 * π)) (hv : ∀ i, d.v i ∈ Ioo θ (θ + 2 * π)) :
    Tendsto (d.harmonic K (w.diskConstant K u)) (𝓝 (cis θ)) (𝓝 (chi K * (θ - 3 * π / 2) + s.sign * lam K)) := by
  have h := circ_lim (C := w.diskConstant K u) hK ht s hw hv
  have e : w.diskConstant K u + chi K * θ + s.sign * lam K - lam K * (K - 6) / 2 = chi K * (θ - 3 * π / 2) + s.sign * lam K := by
    rw [N51_1Fin.const_val hK hw' hu]
    have h1 := chi_lam hK
    have h2 : π * (K - 5) / Real.sqrt K = (K - 5) * lam K := by show _ = (K - 5) * (π / Real.sqrt K); ring
    rw [h2]; linear_combination (1 / 2 : ℝ) * h1
  rwa [e] at h

end IGBlueprint.Lib.N66_3Fin
