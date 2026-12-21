import IGBlueprint.Lib.N29_1OpeningBase
import IGBlueprint.Lib.RadGen
import IGBlueprint.Lib.N21_1
import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.N21_1DiskLog
import Mathlib.Analysis.Complex.Schwarz

/-! # Node 24.1: General opening geometry, word legality, and radial exit time

For an arbitrary valid `o : Opening`:
- `o.f` is a conformal bijection `hWin → dWin` with explicit inverse `o.inv` (via `N29_1OpeningBase`);
- `o.f`, `o.inv`, `o.pivot`, `o.lift`, `o.dlift` have explicit analytic specs on `ball 0 (3 * o.R)`;
- `o.inv (cis (o.a.w + θ)) = o.z.re + o.z.im * cot ((o.pivot - θ) / 2)` for `θ ≠ o.pivot`,
  which proves `o.word.legal`, `o.word.ordered`, and `o.word.ready`;
- `8 * o.R < o.z.im` keeps `o.f (Hbar ∩ closedBall 0 o.R)` outside `ball 0 (1 / 2)`,
  giving `o.time r ≤ Real.log 2` and `‖o.inv (r.tip (o.time r))‖ = o.R` by Schwarz's lemma.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_1

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N28_3
open LQGMetric SupercriticalConformalCovariance

/-! ### Basic domain and Möbius chart facts (acyclic over `DiskWindow`) -/

theorem mem_of_points_hCap {r : ℝ} {u : ℂ} (hu : u ∈ points (hCap r)) : 0 < u.im ∧ ‖u‖ < r := by
  have h : u ∈ halfDisk r := interior_subset hu
  exact ⟨h.1, by simpa using h.2⟩

theorem points_punctured : points punctured = D \ {0} :=
  (isOpen_ball.sdiff isClosed_singleton).interior_eq

/-- Representative reciprocal opening sharing `(o.a.w, o.z, o.R, o.x)` with `o`. -/
def baseOpening (o : Opening) : Opening :=
  PlaneTurn.before o.a.w 0 0 o.z o.R o.x

theorem poleImage_eq_base (o : Opening) : o.poleImage = (baseOpening o).poleImage := rfl
theorem f_eq_base (o : Opening) : o.f = (baseOpening o).f := rfl
theorem inv_eq_base (o : Opening) : o.inv = (baseOpening o).inv := rfl
theorem pivot_eq_base (o : Opening) : o.pivot = (baseOpening o).pivot := rfl
theorem lift_eq_base (o : Opening) : o.lift = (baseOpening o).lift := rfl
theorem dlift_eq_base (o : Opening) : o.dlift = (baseOpening o).dlift := rfl

theorem opening_full_disk (o : Opening) (hz : 0 < o.z.im) :
    IsConformalBijection o.f (points hWin) (points dWin) :=
  N29_1.opening_full_disk o.a.w 0 0 o.z o.R o.x hz

theorem hasDerivAt_f (o : Opening) {u : ℂ} (hu : u - star o.z ≠ 0) :
    HasDerivAt o.f
      (Complex.exp (o.a.w * Complex.I) * star o.z / o.z * (o.z - star o.z) / (u - star o.z) ^ 2) u := by
  set P := Complex.exp (o.a.w * Complex.I) * star o.z / o.z
  have h := (((hasDerivAt_id u).sub_const o.z).const_mul P).div
    ((hasDerivAt_id u).sub_const (star o.z)) hu
  have e : o.f = fun v => P * (id v - o.z) / (id v - star o.z) := rfl
  rw [e]
  refine h.congr_deriv ?_
  simp only [id]
  ring

private theorem not_int_half_local (m : ℤ) (h : (m : ℝ) = 1 / 2 ∨ (m : ℝ) = -1 / 2) : False := by
  rcases h with h | h
  · have h2 : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; rw [h]; norm_num
    have := Int.cast_injective (α := ℝ) h2
    omega
  · have h2 : ((2 * m : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; rw [h]; norm_num
    have := Int.cast_injective (α := ℝ) h2
    omega

theorem logAt_unique {A : Set ℂ} (hA : IsPreconnected A) {f : ℂ → ℂ} {z v : ℂ} (hz : z ∈ A)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g A ∧ g z = v ∧ ∀ x ∈ A, Complex.exp (g x) = f x) :
    EqOn (logAt A f z v) g A := by
  have hs : DifferentiableOn ℂ (logAt A f z v) A ∧ logAt A f z v z = v ∧
      ∀ x ∈ A, Complex.exp (logAt A f z v x) = f x :=
    Classical.epsilon_spec (p := fun g => DifferentiableOn ℂ g A ∧ g z = v ∧
      ∀ x ∈ A, Complex.exp (g x) = f x) ⟨g, hg⟩
  set g' := logAt A f z v
  have hd : ∀ x ∈ A, ∃ n : ℤ, g' x - g x = n * (2 * π * Complex.I) := fun x hx =>
    Complex.exp_eq_one_iff.1 (by
      rw [Complex.exp_sub, hs.2.2 x hx, ← hg.2.2 x hx, div_self (Complex.exp_ne_zero _)])
  set u : ℂ → ℝ := fun x => (g' x - g x).im / (2 * π)
  have hpi : (2 * π) ≠ 0 := by positivity
  have hre : ∀ x ∈ A, (g' x - g x).re = 0 := by
    intro x hx
    obtain ⟨n, hn⟩ := hd x hx
    rw [hn]; simp
  have hint : ∀ x ∈ A, ∃ n : ℤ, u x = n := by
    intro x hx
    obtain ⟨n, hn⟩ := hd x hx
    have him : (g' x - g x).im = n * (2 * π) := by rw [hn]; simp
    exact ⟨n, by show (g' x - g x).im / (2 * π) = n; rw [him]; field_simp⟩
  have hc : ContinuousOn u A :=
    ((Complex.continuous_im.comp_continuousOn (hs.1.continuousOn.sub hg.1.continuousOn)).div_const _)
  have hu0 : u z = 0 := by simp only [u, hs.2.1, hg.2.1, sub_self, Complex.zero_im, zero_div]
  have hconst : ∀ x ∈ A, u x = 0 := by
    intro x hx
    obtain ⟨n, hn⟩ := hint x hx
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hn] at hlt
      have h1 : n < 0 := by exact_mod_cast hlt
      have h2 : n ≤ -1 := by omega
      have h3 : (n : ℝ) ≤ -1 := by exact_mod_cast h2
      have hmem : (-1 / 2 : ℝ) ∈ Icc (u x) (u z) := by
        rw [hu0, hn]; exact ⟨by linarith, by norm_num⟩
      obtain ⟨y, hy, hyv⟩ := hA.intermediate_value hx hz hc hmem
      obtain ⟨m, hm⟩ := hint y hy
      exact not_int_half_local m (Or.inr (hm ▸ hyv))
    · rw [hn] at hgt
      have h1 : 0 < n := by exact_mod_cast hgt
      have h3 : (1 : ℝ) ≤ n := by exact_mod_cast h1
      have hmem : (1 / 2 : ℝ) ∈ Icc (u z) (u x) := by
        rw [hu0, hn]; exact ⟨by norm_num, by linarith⟩
      obtain ⟨y, hy, hyv⟩ := hA.intermediate_value hz hx hc hmem
      obtain ⟨m, hm⟩ := hint y hy
      exact not_int_half_local m (Or.inl (hm ▸ hyv))
  intro x hx
  have him : (g' x - g x).im = 0 := by
    have h := hconst x hx
    simp only [u, div_eq_zero_iff, hpi, or_false] at h
    exact h
  have h0 : g' x - g x = 0 := Complex.ext (by rw [hre x hx]; rfl) (by rw [him]; rfl)
  exact sub_eq_zero.1 h0

theorem opening_chart (o : Opening) (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) :
    DifferentiableOn ℂ o.f (points (hCap (2 * o.R))) ∧
    InjOn o.f (points (hCap (2 * o.R))) ∧
    MapsTo o.f (points (hCap (2 * o.R))) (points punctured) := by
  have hzim : 0 < o.z.im := by linarith
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hzim; exact lt_irrefl _ hzim
  have hzs0 : star o.z ≠ 0 := star_ne_zero.2 hz0
  have hP : Complex.exp (o.a.w * Complex.I) * star o.z / o.z ≠ 0 :=
    div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hzs0) hz0
  have hzz : o.z - star o.z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have e : ∀ u, o.f u =
      Complex.exp (o.a.w * Complex.I) * star o.z / o.z * ((u - o.z) / (u - star o.z)) := fun u => by
    show Complex.exp (o.a.w * Complex.I) * star o.z / o.z * (u - o.z) / (u - star o.z) = _
    ring
  have hPn : ‖Complex.exp (o.a.w * Complex.I) * star o.z / o.z‖ = 1 := by
    rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_star, one_mul,
      div_self (norm_ne_zero_iff.2 hz0)]
  refine ⟨fun u hu => ?_, fun u1 hu1 u2 hu2 h => ?_, fun u hu => ?_⟩
  · exact (hasDerivAt_f o
      (PlaneTurn.sub_star_ne o.z hzim (mem_of_points_hCap hu).1)).differentiableAt.differentiableWithinAt
  · have h1 := PlaneTurn.sub_star_ne o.z hzim (mem_of_points_hCap hu1).1
    have h2 := PlaneTurn.sub_star_ne o.z hzim (mem_of_points_hCap hu2).1
    rw [e, e, mul_right_inj' hP, div_eq_div_iff h1 h2] at h
    have h3 : (u1 - u2) * (o.z - star o.z) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hzz)
  · obtain ⟨hui, hun⟩ := mem_of_points_hCap hu
    have h1 := PlaneTurn.sub_star_ne o.z hzim hui
    have huz : u - o.z ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      have : u.im ≤ ‖u‖ := Complex.im_le_norm u
      linarith
    have hlt : ‖u - o.z‖ < ‖u - star o.z‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      nlinarith
    rw [points_punctured]
    refine ⟨?_, ?_⟩
    · unfold D
      rw [Metric.mem_ball, dist_zero_right, e, norm_mul, hPn, one_mul, norm_div,
        div_lt_one (norm_pos_iff.2 h1)]
      exact hlt
    · rw [e, mem_singleton_iff]
      exact mul_ne_zero hP (div_ne_zero huz h1)

theorem opening_pivot_spec (o : Opening) (hz : 0 < o.z.im) :
    o.pivot ∈ Ioo 0 fullTurn ∧ cis (o.a.w + o.pivot) = o.poleImage := by
  have hz0 : o.z ≠ 0 := fun h => by simp [h] at hz
  have hnorm : ‖o.poleImage‖ = 1 := by
    change ‖cis o.a.w * star o.z / o.z‖ = 1
    rw [norm_div, norm_mul, show ‖cis o.a.w‖ = 1 from Complex.norm_exp_ofReal_mul_I _, norm_star,
      one_mul, div_self (norm_ne_zero_iff.2 hz0)]
  have hcis : cis (Complex.arg o.poleImage) = o.poleImage := by
    have h := Complex.norm_mul_exp_arg_mul_I o.poleImage
    rwa [hnorm, Complex.ofReal_one, one_mul] at h
  have hne : o.poleImage ≠ cis o.a.w := by
    intro h
    change cis o.a.w * star o.z / o.z = cis o.a.w at h
    have h' := mul_left_cancel₀ (Complex.exp_ne_zero ((o.a.w : ℂ) * Complex.I)) ((div_eq_iff hz0).1 h)
    have h'' := congrArg Complex.im h'
    simp at h''
    linarith
  have hne' : cis (Complex.arg o.poleImage - o.a.w) ≠ 1 := by
    intro h
    have hh := congrArg (fun u : ℂ => cis o.a.w * u) h
    rw [← N21_2.cis_add, show o.a.w + (Complex.arg o.poleImage - o.a.w) = Complex.arg o.poleImage by ring,
      hcis, mul_one] at hh
    exact hne hh
  obtain ⟨k, hk⟩ := N21_1.exists_window hne'
  refine Classical.epsilon_spec (p := fun y => y ∈ Ioo 0 fullTurn ∧ cis (o.a.w + y) = o.poleImage) ?_
  refine ⟨Complex.arg o.poleImage - o.a.w - 2 * π * k, hk, ?_⟩
  rw [show o.a.w + (Complex.arg o.poleImage - o.a.w - 2 * π * k) = Complex.arg o.poleImage - 2 * π * k by ring,
    N21_1.cis_sub_int, hcis]

theorem opening_log_specs (o : Opening) (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) :
    let U := Metric.ball (0 : ℂ) (3 * o.R)
    (DifferentiableOn ℂ o.lift U ∧ o.lift 0 = (o.a.w : ℂ) * Complex.I ∧
      ∀ u ∈ U, Complex.exp (o.lift u) = o.f u) ∧
    (DifferentiableOn ℂ o.dlift U ∧
      o.dlift 0 = (Real.log ‖deriv o.f 0‖ : ℂ) + ((o.a.w : ℂ) + (π : ℂ) / 2) * Complex.I ∧
      ∀ u ∈ U, Complex.exp (o.dlift u) = deriv o.f u) := by
  intro U
  have hzim : 0 < o.z.im := by linarith
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hzim; exact lt_irrefl _ hzim
  have hzs0 : star o.z ≠ 0 := star_ne_zero.2 hz0
  have hsmall : ∀ u ∈ U, ∀ a : ℂ, ‖a‖ = ‖o.z‖ → ‖u / a‖ < 1 := by
    intro u hu a ha
    have hu' : ‖u‖ < 3 * o.R := by simpa [U] using hu
    have ha0 : 0 < ‖a‖ := by rw [ha]; linarith [Complex.im_le_norm o.z]
    rw [norm_div, div_lt_one ha0, ha]
    linarith [Complex.im_le_norm o.z]
  have hslit : ∀ a : ℂ, ‖a‖ < 1 → 1 - a ∈ Complex.slitPlane := fun a ha =>
    Complex.mem_slitPlane_iff.2 (Or.inl (by
      rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm a]))
  have hne : ∀ a : ℂ, ‖a‖ < 1 → 1 - a ≠ 0 := fun a ha => Complex.slitPlane_ne_zero (hslit a ha)
  have hz1 : ∀ u ∈ U, ‖u / o.z‖ < 1 := fun u hu => hsmall u hu o.z rfl
  have hz2 : ∀ u ∈ U, ‖u / star o.z‖ < 1 := fun u hu => hsmall u hu (star o.z) (norm_star o.z)
  have hden : ∀ u ∈ U, u - star o.z ≠ 0 := by
    intro u hu h
    apply hne _ (hz2 u hu)
    rw [show u = star o.z by linear_combination h, div_self hzs0, sub_self]
  set t : ℝ := 2 * o.z.im / Complex.normSq o.z
  have hns : 0 < Complex.normSq o.z := Complex.normSq_pos.2 hz0
  have ht : 0 < t := by positivity
  have hsub : o.z - star o.z = 2 * o.z.im * Complex.I := by
    apply Complex.ext <;> simp; ring
  have hmul : o.z * star o.z = (Complex.normSq o.z : ℂ) := Complex.mul_conj o.z
  have hf0 : Complex.exp (o.a.w * Complex.I) * star o.z / o.z * (o.z - star o.z) / (0 - star o.z) ^ 2 =
      (t : ℂ) * (Complex.exp (o.a.w * Complex.I) * Complex.I) := by
    have htc : (t : ℂ) = 2 * o.z.im / (o.z * star o.z) := by
      rw [hmul]; show ((2 * o.z.im / Complex.normSq o.z : ℝ) : ℂ) = _; push_cast; ring
    rw [htc, hsub]
    field_simp
    ring
  have hd0 : deriv o.f 0 = (t : ℂ) * (Complex.exp (o.a.w * Complex.I) * Complex.I) := by
    rw [(hasDerivAt_f o (by rw [zero_sub]; exact neg_ne_zero.2 hzs0)).deriv, hf0]
  have hnorm : ‖deriv o.f 0‖ = t := by
    rw [hd0, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht]
    ring
  have hA : ∀ u ∈ U, DifferentiableAt ℂ (fun v : ℂ => Complex.log (1 - v / o.z)) u := fun u hu =>
    ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const o.z)).clog (hslit _ (hz1 u hu))
  have hB : ∀ u ∈ U, DifferentiableAt ℂ (fun v : ℂ => Complex.log (1 - v / star o.z)) u := fun u hu =>
    ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const (star o.z))).clog
      (hslit _ (hz2 u hu))
  have hexL : ∃ l : ℂ → ℂ, DifferentiableOn ℂ l U ∧ l 0 = (o.a.w : ℂ) * Complex.I ∧
      ∀ u ∈ U, Complex.exp (l u) = o.f u := by
    refine ⟨fun u => (o.a.w : ℂ) * Complex.I + Complex.log (1 - u / o.z) - Complex.log (1 - u / star o.z),
      fun u hu => (((differentiableAt_const _).add (hA u hu)).sub (hB u hu)).differentiableWithinAt,
      by simp, fun u hu => ?_⟩
    show _ = Complex.exp (o.a.w * Complex.I) * star o.z / o.z * (u - o.z) / (u - star o.z)
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log (hne _ (hz1 u hu)),
      Complex.exp_log (hne _ (hz2 u hu))]
    have h1 := hden u hu
    have key : (1 - u / o.z) / (1 - u / star o.z) = star o.z / o.z * (u - o.z) / (u - star o.z) := by
      rw [div_eq_div_iff (hne _ (hz2 u hu)) h1]
      field_simp
      ring
    rw [mul_div_assoc, key]
    ring
  have hexD : ∃ l : ℂ → ℂ, DifferentiableOn ℂ l U ∧
      l 0 = (Real.log ‖deriv o.f 0‖ : ℂ) + ((o.a.w : ℂ) + (π : ℂ) / 2) * Complex.I ∧
      ∀ u ∈ U, Complex.exp (l u) = deriv o.f u := by
    refine ⟨fun u => ((Real.log ‖deriv o.f 0‖ : ℝ) : ℂ) +
        ((o.a.w : ℂ) + (π : ℂ) / 2) * Complex.I - 2 * Complex.log (1 - u / star o.z),
      fun u hu => ((differentiableAt_const _).sub ((hB u hu).const_mul 2)).differentiableWithinAt,
      by simp, fun u hu => ?_⟩
    rw [(hasDerivAt_f o (hden u hu)).deriv, Complex.exp_sub, Complex.exp_add,
      show (2 : ℂ) * Complex.log (1 - u / star o.z) = ((2 : ℕ) : ℂ) * Complex.log (1 - u / star o.z) by
        norm_num,
      Complex.exp_nat_mul, Complex.exp_log (hne _ (hz2 u hu)), hnorm, ← Complex.ofReal_exp,
      Real.exp_log ht, add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    have h1 := hden u hu
    have h2 := hne _ (hz2 u hu)
    rw [← hf0, div_div, ← mul_pow,
      show (0 - star o.z) * (1 - u / star o.z) = u - star o.z by field_simp; ring]
  exact ⟨Classical.epsilon_spec (p := fun l : ℂ → ℂ => DifferentiableOn ℂ l U ∧
      l 0 = (o.a.w : ℂ) * Complex.I ∧ ∀ u ∈ U, Complex.exp (l u) = o.f u) hexL,
    Classical.epsilon_spec (p := fun l : ℂ → ℂ => DifferentiableOn ℂ l U ∧
      l 0 = (Real.log ‖deriv o.f 0‖ : ℂ) + ((o.a.w : ℂ) + (π : ℂ) / 2) * Complex.I ∧
      ∀ u ∈ U, Complex.exp (l u) = deriv o.f u) hexD⟩

theorem opening_real_ratio_positive (o : Opening) (hzim : 0 < o.z.im) (u : ℝ) :
    ∃ a > (0 : ℝ), deriv o.f (u : ℂ) / o.f (u : ℂ) = (a : ℂ) * Complex.I := by
  have hz0 : o.z ≠ 0 := fun h => by simp [h] at hzim
  have hzn : (u : ℂ) - o.z ≠ 0 := by
    intro h; have he := congrArg Complex.im h; simp at he; linarith
  have hczn : (u : ℂ) - star o.z ≠ 0 := by
    intro h; have he := congrArg Complex.im h; simp at he; linarith
  have hP : Complex.exp (o.a.w * Complex.I) * star o.z / o.z ≠ 0 :=
    div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) hz0
  have hf : o.f (u : ℂ) = Complex.exp (o.a.w * Complex.I) * star o.z / o.z * ((u : ℂ) - o.z) / ((u : ℂ) - star o.z) := rfl
  have hd := (hasDerivAt_f o hczn).deriv
  let a := 2 * o.z.im / Complex.normSq ((u : ℂ) - o.z)
  have ha : 0 < a := div_pos (by positivity) (Complex.normSq_pos.2 hzn)
  refine ⟨a, ha, ?_⟩
  have hconj : (u : ℂ) - star o.z = star ((u : ℂ) - o.z) := by simp
  have hdiff : o.z - star o.z = 2 * o.z.im * Complex.I := by apply Complex.ext <;> simp; ring
  rw [hf, hd, div_div_eq_mul_div, hdiff]
  have he : ((u : ℂ) - o.z) * ((u : ℂ) - star o.z) = (Complex.normSq ((u : ℂ) - o.z) : ℂ) := by
    rw [hconj]; exact Complex.mul_conj _
  dsimp [a]
  push_cast
  rw [← he]
  field_simp [hP, hzn, hczn, hz0]
  ring_nf
  change (o.z.im : ℂ) * (u : ℂ) * ((u : ℂ) - star o.z)⁻¹ - (o.z.im : ℂ) * star o.z * ((u : ℂ) - star o.z)⁻¹ = (o.z.im : ℂ)
  rw [← sub_mul, ← mul_sub, mul_assoc, mul_inv_cancel₀ hczn, mul_one]

theorem opening_real_arguments (o : Opening) (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) :
    ∀ u ∈ Ioo (-(3 * o.R)) (3 * o.R), (o.lift (u : ℂ)).re = 0 ∧
      o.f (u : ℂ) = cis (o.lift (u : ℂ)).im ∧
      (o.dlift (u : ℂ)).im = (o.lift (u : ℂ)).im + π / 2 := by
  let U := Metric.ball (0 : ℂ) (3 * o.R)
  let I := Ioo (-(3 * o.R)) (3 * o.R)
  obtain ⟨hLg, hDg⟩ := opening_log_specs o hR hz
  have huU (u : ℝ) (hu : u ∈ I) : (u : ℂ) ∈ U := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hu
  have hzim : 0 < o.z.im := by linarith
  have hz0 : o.z ≠ 0 := fun h => by simp [h] at hzim
  have hzn (u : ℝ) : (u : ℂ) - o.z ≠ 0 := by
    intro h; have he := congrArg Complex.im h; simp at he; linarith
  have hnorm (u : ℝ) : ‖o.f (u : ℂ)‖ = 1 := by
    show ‖Complex.exp (o.a.w * Complex.I) * star o.z / o.z * ((u : ℂ) - o.z) / ((u : ℂ) - star o.z)‖ = 1
    rw [norm_div, norm_mul, norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_star, one_mul,
      div_self (norm_ne_zero_iff.2 hz0), one_mul]
    have he : (u : ℂ) - star o.z = star ((u : ℂ) - o.z) := by simp
    rw [he, norm_star, div_self (norm_ne_zero_iff.2 (hzn u))]
  have hreal (u : ℝ) (hu : u ∈ I) : (o.lift (u : ℂ)).re = 0 := by
    have he := congrArg norm (hLg.2.2 _ (huU u hu))
    rw [Complex.norm_exp, hnorm] at he
    exact (Real.exp_eq_one_iff _).1 he
  have hcis (u : ℝ) (hu : u ∈ I) : o.f (u : ℂ) = cis (o.lift (u : ℂ)).im := by
    rw [← hLg.2.2 _ (huU u hu)]
    unfold cis
    congr 1
    apply Complex.ext
    · simp [hreal u hu]
    · simp
  let A : ℝ → ℝ := fun u => ((o.dlift (u : ℂ)).im - (o.lift (u : ℂ)).im - π / 2) / (2 * π)
  have hpi : (2 * π) ≠ 0 := by positivity
  have hA : ContinuousOn A I :=
    (((Complex.continuous_im.comp_continuousOn (hDg.1.continuousOn.comp
      Complex.continuous_ofReal.continuousOn huU)).sub (Complex.continuous_im.comp_continuousOn
      (hLg.1.continuousOn.comp Complex.continuous_ofReal.continuousOn huU))).sub continuousOn_const).div_const _
  have hAint (u : ℝ) (hu : u ∈ I) : ∃ j : ℤ, A u = j := by
    obtain ⟨a, ha, he⟩ := opening_real_ratio_positive o hzim u
    have hExp : Complex.exp (o.dlift (u : ℂ) - o.lift (u : ℂ) - (((Real.log a : ℝ) : ℂ) + (((π / 2 : ℝ) : ℂ) * Complex.I))) = 1 := by
      rw [Complex.exp_sub, Complex.exp_sub, hDg.2.2 _ (huU u hu), hLg.2.2 _ (huU u hu), he,
        Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ha, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.exp_pi_div_two_mul_I,
        div_self (mul_ne_zero (Complex.ofReal_ne_zero.2 ha.ne') Complex.I_ne_zero)]
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 hExp
    have him := congrArg Complex.im hj
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re] at him
    refine ⟨j, ?_⟩
    dsimp only [A]
    have h1 : (o.dlift (u : ℂ)).im - (o.lift (u : ℂ)).im - π / 2 = (j : ℝ) * (2 * π) := by linarith
    rw [h1, mul_div_cancel_right₀ _ hpi]
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  have hA0 : A 0 = 0 := by
    dsimp only [A]
    rw [Complex.ofReal_zero, hDg.2.1, hLg.2.1]
    simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hAzero (u : ℝ) (hu : u ∈ I) : A u = 0 := by
    obtain ⟨n, hn⟩ := hAint u hu
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hn] at hlt
      have h1 : n < 0 := by exact_mod_cast hlt
      have h3 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      obtain ⟨y, hy, hyv⟩ := isPreconnected_Ioo.intermediate_value hu h0I hA
        (show (-1 / 2 : ℝ) ∈ Icc (A u) (A 0) by rw [hA0, hn]; exact ⟨by linarith, by norm_num⟩)
      obtain ⟨m, hm⟩ := hAint y hy
      exact not_int_half_local m (Or.inr (hm ▸ hyv))
    · rw [hn] at hgt
      have h1 : 0 < n := by exact_mod_cast hgt
      have h3 : (1 : ℝ) ≤ n := by exact_mod_cast h1
      obtain ⟨y, hy, hyv⟩ := isPreconnected_Ioo.intermediate_value h0I hu hA
        (show (1 / 2 : ℝ) ∈ Icc (A 0) (A u) by rw [hA0, hn]; exact ⟨by norm_num, by linarith⟩)
      obtain ⟨m, hm⟩ := hAint y hy
      exact not_int_half_local m (Or.inl (hm ▸ hyv))
  intro u hu
  refine ⟨hreal u hu, hcis u hu, ?_⟩
  have h0 := hAzero u hu
  dsimp only [A] at h0
  rw [div_eq_zero_iff] at h0
  have hsub : (o.dlift (u : ℂ)).im - (o.lift (u : ℂ)).im - π / 2 = 0 := h0.resolve_right hpi
  linarith

theorem opening_real_gap (o : Opening) (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) :
    let θ := fun u : ℝ => (o.lift (u : ℂ)).im - o.a.w
    StrictMonoOn θ (Ioo (-(3 * o.R)) (3 * o.R)) ∧ θ 0 = 0 ∧
      ∀ u ∈ Ioo (-(3 * o.R)) (3 * o.R), θ u ∈ Ioo (o.pivot - fullTurn) o.pivot := by
  intro θ
  let I := Ioo (-(3 * o.R)) (3 * o.R)
  let U := Metric.ball (0 : ℂ) (3 * o.R)
  have hI0 : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  have huU (u : ℝ) (hu : u ∈ I) : (u : ℂ) ∈ U := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hu
  obtain ⟨hL, -⟩ := opening_log_specs o hR hz
  have hθc : ContinuousOn θ I :=
    (Complex.continuous_im.comp_continuousOn (hL.1.continuousOn.comp Complex.continuous_ofReal.continuousOn huU)).sub
      continuousOn_const
  have hθ0 : θ 0 = 0 := by dsimp [θ]; rw [hL.2.1]; simp
  have hθd (u : ℝ) (hu : u ∈ I) : 0 < deriv θ u := by
    have hu' := Metric.isOpen_ball.mem_nhds (huU u hu)
    have hd := (hL.1.differentiableAt hu').hasDerivAt
    have he := hd.cexp.congr_of_eventuallyEq (eventuallyEq_of_mem hu' fun a ha => (hL.2.2 a ha).symm)
    have hEq := he.deriv
    rw [hL.2.2 _ (huU u hu)] at hEq
    obtain ⟨a, ha, har⟩ := opening_real_ratio_positive o (by linarith) u
    have hfne : o.f (u : ℂ) ≠ 0 := by rw [← hL.2.2 _ (huU u hu)]; exact Complex.exp_ne_zero _
    change deriv o.f (u : ℂ) = o.f (u : ℂ) * deriv o.lift (u : ℂ) at hEq
    rw [hEq, mul_comm (o.f (u : ℂ)), mul_div_cancel_right₀ _ hfne] at har
    have hReal := hd.comp_ofReal
    have hθ : HasDerivAt θ (deriv o.lift (u : ℂ)).im u :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hReal).sub_const o.a.w
    rw [hθ.deriv, har]
    simpa using ha
  have hmono : StrictMonoOn θ I := strictMonoOn_of_deriv_pos (convex_Ioo _ _) hθc
    (fun u hu => hθd u (interior_subset hu))
  obtain ⟨hp, hp'⟩ := opening_pivot_spec o (by linarith)
  have hskip (u : ℝ) (hu : u ∈ I) : θ u ≠ o.pivot ∧ θ u ≠ o.pivot - fullTurn := by
    have hcis := (opening_real_arguments o hR hz u hu).2.1
    have hne := (opening_inv_f_real o (by linarith) u).1
    have hangle : o.f (u : ℂ) = cis (o.a.w + θ u) := by rw [hcis]; congr 1; dsimp [θ]; ring
    refine ⟨fun h => hne (by rw [hangle, h, hp']), fun h => hne (by
      rw [hangle, h, show o.a.w + (o.pivot - fullTurn) = o.a.w + o.pivot - 2 * π * ((1 : ℤ) : ℝ) by
        unfold fullTurn; push_cast; ring, N21_1.cis_sub_int, hp'])⟩
  have hpre := isPreconnected_Ioo.image θ hθc
  have h0im : (0 : ℝ) ∈ θ '' I := ⟨0, hI0, hθ0⟩
  refine ⟨hmono, hθ0, fun u hu => ⟨?_, ?_⟩⟩
  · by_contra! hn
    obtain ⟨v, hv, hv'⟩ := hpre.Icc_subset (mem_image_of_mem θ hu) h0im ⟨hn, sub_nonpos.2 hp.2.le⟩
    exact (hskip v hv).2 hv'
  · by_contra! hn
    obtain ⟨v, hv, hv'⟩ := hpre.Icc_subset h0im (mem_image_of_mem θ hu) ⟨hp.1.le, hn⟩
    exact (hskip v hv).1 hv'

theorem continuousOn_correction (o : Opening) (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) (q b : ℝ) :
    ContinuousOn (o.correction q b) (Metric.ball (0 : ℂ) (3 * o.R)) := by
  obtain ⟨⟨hl, -, -⟩, ⟨hd, -, -⟩⟩ := opening_log_specs o hR hz
  exact (((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hl.continuousOn)).add
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hl.continuousOn))).sub
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hd.continuousOn)))

/-! ### Exact real-axis formula for `o.inv ∘ cis` and legality of `o.word` -/

theorem cis_pivot_eq (o : Opening) (hz : 0 < o.z.im) :
    cis o.pivot = star o.z / o.z := by
  have hspec := (opening_pivot_spec o hz).2
  change cis (o.a.w + o.pivot) = cis o.a.w * star o.z / o.z at hspec
  rw [N21_2.cis_add, mul_div_assoc] at hspec
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hspec

theorem inv_cis_eq_cot (o : Opening) (hz : 0 < o.z.im) {θ : ℝ}
    (hθ : θ ∈ Icc 0 fullTurn) (hne : θ ≠ o.pivot) :
    o.inv (cis (o.a.w + θ)) = ((o.z.re + o.z.im * Real.cot ((o.pivot - θ) / 2) : ℝ) : ℂ) := by
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; exact lt_irrefl _ hz
  have hpiv := opening_pivot_spec o hz
  have hcp := cis_pivot_eq o hz
  have hsin_ne : Real.sin ((o.pivot - θ) / 2) ≠ 0 := by
    intro hs
    rcases Real.sin_eq_zero_iff.1 hs with ⟨k, hk⟩
    have hdiff : o.pivot - θ = 2 * k * π := by linarith
    have hp1 := hpiv.1.1
    have hp2 := hpiv.1.2
    unfold fullTurn at hp2 hθ
    have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, hθ.1, hp2]
    have hk_gt : (-1 : ℝ) < k := by nlinarith [Real.pi_pos, hθ.2, hp1]
    have hk0 : k = 0 := by
      have h1 : k < 1 := by exact_mod_cast hk_lt
      have h2 : -1 < k := by exact_mod_cast hk_gt
      omega
    subst hk0
    simp at hdiff
    exact hne (by linarith)
  have hden_ne : cis (o.a.w + θ) - o.poleImage ≠ 0 := by
    intro h
    have h1 : cis (o.a.w + θ) = cis (o.a.w + o.pivot) := (sub_eq_zero.1 h).trans hpiv.2.symm
    rw [N21_2.cis_add, N21_2.cis_add] at h1
    have h2 : cis θ = cis o.pivot := mul_left_cancel₀ (Complex.exp_ne_zero _) h1
    have hsub : cis (o.pivot - θ) = 1 := by
      rw [sub_eq_add_neg, N21_2.cis_add, ← h2]
      unfold cis
      rw [← Complex.exp_add]
      simp
    have hcos1 : Real.cos (o.pivot - θ) = 1 := by
      have := congrArg Complex.re hsub
      simpa only [cis, Complex.exp_ofReal_mul_I_re, Complex.one_re] using this
    have hsq : Real.sin ((o.pivot - θ) / 2) ^ 2 = (1 - Real.cos (o.pivot - θ)) / 2 := by
      have hc := Real.cos_two_mul ((o.pivot - θ) / 2)
      have hs := Real.sin_sq_add_cos_sq ((o.pivot - θ) / 2)
      rw [show 2 * ((o.pivot - θ) / 2) = o.pivot - θ by ring] at hc
      linarith
    rw [hcos1, sub_self, zero_div] at hsq
    exact hsin_ne (sq_eq_zero_iff.1 hsq)
  have hstar_eq : o.poleImage * o.z = cis o.a.w * star o.z := by
    unfold Opening.poleImage
    exact div_mul_cancel₀ _ hz0
  have hmul_z : cis o.pivot * o.z = star o.z := by
    rw [hcp]
    exact div_mul_cancel₀ _ hz0
  unfold Opening.inv
  rw [div_eq_iff hden_ne, hstar_eq, ← hpiv.2, N21_2.cis_add, N21_2.cis_add]
  have hgoal : cis θ * star o.z - star o.z =
      ((o.z.re + o.z.im * Real.cot ((o.pivot - θ) / 2) : ℝ) : ℂ) * (cis θ - cis o.pivot) := by
    have hz_decomp : o.z = (o.z.re : ℂ) + (o.z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hzs_decomp : star o.z = (o.z.re : ℂ) - (o.z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hcot_id : (Real.cot ((o.pivot - θ) / 2) : ℂ) * (cis θ - cis o.pivot) =
        -Complex.I * (cis θ + cis o.pivot) := by
      set u := (o.pivot - θ) / 2
      set m := (o.pivot + θ) / 2
      have hθ_eq : θ = m + (-u) := by dsimp [u, m]; ring
      have hp_eq : o.pivot = m + u := by dsimp [u, m]; ring
      have hcis_neg : cis (-u) = (Real.cos u : ℂ) - (Real.sin u : ℂ) * Complex.I := by
        unfold cis
        rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      have hcis_pos : cis u = (Real.cos u : ℂ) + (Real.sin u : ℂ) * Complex.I := by
        unfold cis
        rw [Complex.exp_ofReal_mul_I]
      have hsub : cis θ - cis o.pivot = cis m * (-2 * Complex.I * (Real.sin u : ℂ)) := by
        rw [hθ_eq, hp_eq, N21_2.cis_add, N21_2.cis_add, ← mul_sub, hcis_neg, hcis_pos]
        ring
      have hadd : cis θ + cis o.pivot = cis m * (2 * (Real.cos u : ℂ)) := by
        rw [hθ_eq, hp_eq, N21_2.cis_add, N21_2.cis_add, ← mul_add, hcis_neg, hcis_pos]
        ring
      rw [hsub, hadd, Real.cot_eq_cos_div_sin, Complex.ofReal_div]
      have hs' : (Real.sin u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsin_ne
      field_simp [hs']
    rw [Complex.ofReal_add, Complex.ofReal_mul, add_mul, mul_assoc, hcot_id]
    have h1 : (o.z.re : ℂ) * cis o.pivot + (o.z.im : ℂ) * Complex.I * cis o.pivot = star o.z := by
      calc (o.z.re : ℂ) * cis o.pivot + (o.z.im : ℂ) * Complex.I * cis o.pivot
          = cis o.pivot * ((o.z.re : ℂ) + (o.z.im : ℂ) * Complex.I) := by ring
        _ = cis o.pivot * o.z := by rw [← hz_decomp]
        _ = star o.z := hmul_z
    have h2 : (o.z.re : ℂ) * cis θ - (o.z.im : ℂ) * Complex.I * cis θ = cis θ * star o.z := by
      calc (o.z.re : ℂ) * cis θ - (o.z.im : ℂ) * Complex.I * cis θ
          = cis θ * ((o.z.re : ℂ) - (o.z.im : ℂ) * Complex.I) := by ring
        _ = cis θ * star o.z := by rw [← hzs_decomp]
    linear_combination -h2 + h1
  calc
    cis o.a.w * cis θ * star o.z - cis o.a.w * star o.z
        = cis o.a.w * (cis θ * star o.z - star o.z) := by ring
    _ = cis o.a.w * (((o.z.re + o.z.im * Real.cot ((o.pivot - θ) / 2) : ℝ) : ℂ) *
          (cis θ - cis o.pivot)) := by rw [hgoal]
    _ = _ := by ring

theorem location_eq_cot (o : Opening) (hz : 0 < o.z.im) (i : o.a.Idx)
    (hi : o.a.gap i ∈ Icc 0 fullTurn) (hne : o.a.gap i ≠ o.pivot) :
    o.location i = o.z.re + o.z.im * Real.cot ((o.pivot - o.a.gap i) / 2) := by
  have hcis : cis (o.a.v i) = cis (o.a.w + o.a.gap i) := by
    unfold CircleWord.gap CircleWord.offset
    have e : o.a.w + (o.a.v i + 2 * π * (o.a.turns i : ℝ) - o.a.w) =
        o.a.v i + 2 * π * (o.a.turns i : ℝ) := by ring
    rw [e, N21_2.cis_add, N21_2.cis_int, mul_one]
  unfold Opening.location
  rw [hcis, inv_cis_eq_cot o hz hi hne, Complex.ofReal_re]

theorem location_zero_val (o : Opening) (hz : 0 < o.z.im) :
    o.z.re + o.z.im * Real.cot (o.pivot / 2) = 0 := by
  have hpiv := opening_pivot_spec o hz
  have h := inv_cis_eq_cot o hz ⟨le_rfl, by unfold fullTurn; positivity⟩ hpiv.1.1.ne
  rw [add_zero, sub_zero] at h
  have hf0 : o.f 0 = cis o.a.w := by
    have hz0 : o.z ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hz; exact lt_irrefl _ hz
    unfold Opening.f Opening.poleImage
    field_simp [hz0, star_ne_zero.2 hz0]
    ring
  have h0 := (opening_inv_f_real o hz 0).2
  rw [Complex.ofReal_zero, hf0] at h0
  rw [h0] at h
  exact Complex.ofReal_eq_zero.1 h.symm

private theorem hasDerivAt_cot_local {x : ℝ} (hs : Real.sin x ≠ 0) :
    HasDerivAt Real.cot (-(Real.sin x ^ 2)⁻¹) x := by
  have h := (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs
  have heq : Real.cot = fun t => Real.cos t / Real.sin t := funext Real.cot_eq_cos_div_sin
  rw [heq]
  refine h.congr_deriv ?_
  have h1 := Real.sin_sq_add_cos_sq x
  field_simp [hs]
  linarith

theorem cot_neg_local (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

theorem cot_sub_pi_local (x : ℝ) : Real.cot (x - π) = Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_sub_pi, Real.sin_sub_pi, neg_div_neg_eq]

theorem strictMonoOn_cot_neg (o : Opening) (hz : 0 < o.z.im) :
    StrictMonoOn (fun θ => o.z.re + o.z.im * Real.cot ((o.pivot - θ) / 2)) (Ico 0 o.pivot) ∧
    StrictMonoOn (fun θ => o.z.re + o.z.im * Real.cot ((o.pivot - θ) / 2)) (Ioc o.pivot fullTurn) := by
  have hpiv := (opening_pivot_spec o hz).1
  unfold fullTurn at hpiv ⊢
  have hcot_anti : StrictAntiOn Real.cot (Ioo 0 π) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 π) ?_ ?_
    · exact continuousOn_of_forall_continuousAt fun x hx =>
        (hasDerivAt_cot_local (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne').continuousAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hasDerivAt_cot_local (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne').deriv]
      have hs : 0 < Real.sin x ^ 2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
      linarith [inv_pos.2 hs]
  have hcot_anti_neg : StrictAntiOn Real.cot (Ioo (-π) 0) := by
    intro x hx y hy hxy
    have h := hcot_anti ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_lt_neg hxy)
    rw [cot_neg_local, cot_neg_local] at h
    linarith
  constructor
  · intro a ha b hb hab
    have h := hcot_anti ⟨by linarith [hb.2], by linarith [hb.1, hpiv.2]⟩
      ⟨by linarith [ha.2], by linarith [ha.1, hpiv.2]⟩ (by linarith : (o.pivot - b) / 2 < (o.pivot - a) / 2)
    nlinarith
  · intro a ha b hb hab
    have h := hcot_anti_neg ⟨by linarith [hb.2, hpiv.1], by linarith [hb.1]⟩
      ⟨by linarith [ha.2, hpiv.1], by linarith [ha.1]⟩ (by linarith : (o.pivot - b) / 2 < (o.pivot - a) / 2)
    nlinarith

theorem gap_ne_pivot_of_valid {o : Opening} (hv : o.valid) (i : o.a.Idx) :
    o.a.gap i ≠ o.pivot := by
  intro he
  have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  have hpiv := (opening_pivot_spec o hz).2
  apply hv.2.2.2.1 i
  rw [← hpiv, ← he]
  unfold CircleWord.gap CircleWord.offset
  have e : o.a.w + (o.a.v i + 2 * π * (o.a.turns i : ℝ) - o.a.w) =
      o.a.v i + 2 * π * (o.a.turns i : ℝ) := by ring
  rw [e, N21_2.cis_add, N21_2.cis_int, mul_one]

theorem sum_get_eq_list_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (∑ i : Fin l.length, f l[i]) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons]
    change (∑ i : Fin (t.length + 1), f (a :: t)[i]) = f a + (t.map f).sum
    rw [Fin.sum_univ_succ]
    simpa using ih

/-- Every valid opening produces a legal (hence ordered and ready) chordal word. -/
theorem opening_word_legal {o : Opening} (hv : o.valid) : o.word.legal := by
  have hleg := hv.1
  have hord := hleg.1
  have hR := hv.2.1
  have hz : 0 < o.z.im := by linarith [hv.2.2.1]
  have hpiv := (opening_pivot_spec o hz).1
  obtain ⟨hmonoR, hmonoL⟩ := strictMonoOn_cot_neg o hz
  have hzero := location_zero_val o hz
  have hzero2 : o.z.re + o.z.im * Real.cot ((o.pivot - fullTurn) / 2) = 0 := by
    have e : (o.pivot - fullTurn) / 2 = o.pivot / 2 - π := by unfold fullTurn; ring
    rw [e, cot_sub_pi_local]
    exact hzero
  set φ : ℝ → ℝ := fun θ => o.z.re + o.z.im * Real.cot ((o.pivot - θ) / 2)
  have hloc (i : o.a.Idx) : o.location i = φ (o.a.gap i) :=
    location_eq_cot o hz i (hord.2 i) (gap_ne_pivot_of_valid hv i)
  have hlocR {i : o.a.Idx} (hi : o.a.gap i < o.pivot) : 0 ≤ o.location i := by
    rw [hloc i]
    rcases eq_or_lt_of_le (hord.2 i).1 with h0 | hpos
    · rw [← h0]; simp [φ, hzero]
    · have := hmonoR ⟨le_rfl, hpiv.1⟩ ⟨(hord.2 i).1, hi⟩ hpos
      simp only [φ, sub_zero, hzero] at this
      exact this.le
  have hlocL {i : o.a.Idx} (hi : o.pivot < o.a.gap i) : o.location i ≤ 0 := by
    rw [hloc i]
    rcases eq_or_lt_of_le (hord.2 i).2 with h2 | hlt
    · rw [h2]; exact hzero2.le
    · have := hmonoL ⟨hi, (hord.2 i).2⟩ ⟨hpiv.2, le_rfl⟩ hlt
      exact (this.trans_eq hzero2).le
  let idxR : List o.a.Idx := (List.ofFn fun i : o.a.Idx => i).filter fun i => o.a.gap i < o.pivot
  let idxL : List o.a.Idx := (List.ofFn fun i : o.a.Idx => i).reverse.filter fun i => o.pivot < o.a.gap i
  have hidxR_sorted : idxR.Pairwise (· < ·) := by
    apply List.Pairwise.filter
    rw [List.pairwise_iff_get]
    intro a b hab
    simp [hab]
  have hidxL_sorted : idxL.Pairwise (· > ·) := by
    apply List.Pairwise.filter
    rw [List.pairwise_reverse, List.pairwise_iff_get]
    intro a b hab
    simp [hab]
  have hidxR_lt : ∀ i ∈ idxR, o.a.gap i < o.pivot := fun i hi => by
    simpa using (List.mem_filter.1 hi).2
  have hidxL_gt : ∀ i ∈ idxL, o.pivot < o.a.gap i := fun i hi => by
    simpa using (List.mem_filter.1 hi).2
  have hwordL_eq : o.word.left = idxL.map fun i => (o.location i, o.a.ρ i) := rfl
  have hwordR_eq : o.word.right = idxR.map fun i => (o.location i, o.a.ρ i) := rfl
  have hword_ordered : o.word.ordered := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hlenL : o.word.left.length = idxL.length := by rw [hwordL_eq, List.length_map]
        let a' : Fin idxL.length := ⟨a.1, hlenL ▸ a.2⟩
        let b' : Fin idxL.length := ⟨b.1, hlenL ▸ b.2⟩
        have hba : idxL.get b' < idxL.get a' := List.pairwise_iff_get.1 hidxL_sorted a' b' hlt
        have hga := hidxL_gt _ (List.get_mem idxL a')
        have hgb := hidxL_gt _ (List.get_mem idxL b')
        have hg_le : o.a.gap (idxL.get b') ≤ o.a.gap (idxL.get a') := hord.1 hba.le
        have hga_eq : o.word.xL a = o.location (idxL.get a') := by
          unfold Word.xL; simp [hwordL_eq, a']
        have hgb_eq : o.word.xL b = o.location (idxL.get b') := by
          unfold Word.xL; simp [hwordL_eq, b']
        rw [hga_eq, hgb_eq, hloc, hloc]
        rcases eq_or_lt_of_le hg_le with heq | hglt
        · rw [heq]
        · exact (hmonoL ⟨hgb, (hord.2 _).2⟩ ⟨hga, (hord.2 _).2⟩ hglt).le
    · intro a
      have hlenL : o.word.left.length = idxL.length := by rw [hwordL_eq, List.length_map]
      let a' : Fin idxL.length := ⟨a.1, hlenL ▸ a.2⟩
      have hga_eq : o.word.xL a = o.location (idxL.get a') := by
        unfold Word.xL; simp [hwordL_eq, a']
      rw [hga_eq]
      exact hlocL (hidxL_gt _ (List.get_mem idxL a'))
    · intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hlenR : o.word.right.length = idxR.length := by rw [hwordR_eq, List.length_map]
        let a' : Fin idxR.length := ⟨a.1, hlenR ▸ a.2⟩
        let b' : Fin idxR.length := ⟨b.1, hlenR ▸ b.2⟩
        have hab' : idxR.get a' < idxR.get b' := List.pairwise_iff_get.1 hidxR_sorted a' b' hlt
        have hga := hidxR_lt _ (List.get_mem idxR a')
        have hgb := hidxR_lt _ (List.get_mem idxR b')
        have hg_le : o.a.gap (idxR.get a') ≤ o.a.gap (idxR.get b') := hord.1 hab'.le
        have hga_eq : o.word.xR a = o.location (idxR.get a') := by
          unfold Word.xR; simp [hwordR_eq, a']
        have hgb_eq : o.word.xR b = o.location (idxR.get b') := by
          unfold Word.xR; simp [hwordR_eq, b']
        rw [hga_eq, hgb_eq, hloc, hloc]
        rcases eq_or_lt_of_le hg_le with heq | hglt
        · rw [heq]
        · exact (hmonoR ⟨(hord.2 _).1, hga⟩ ⟨(hord.2 _).1, hgb⟩ hglt).le
    · intro a
      have hlenR : o.word.right.length = idxR.length := by rw [hwordR_eq, List.length_map]
      let a' : Fin idxR.length := ⟨a.1, hlenR ▸ a.2⟩
      have hga_eq : o.word.xR a = o.location (idxR.get a') := by
        unfold Word.xR; simp [hwordR_eq, a']
      rw [hga_eq]
      exact hlocR (hidxR_lt _ (List.get_mem idxR a'))
  refine ⟨hword_ordered, fun s r hr => ?_⟩
  cases s with
  | right =>
    have hnodupR : idxR.Nodup := hidxR_sorted.imp ne_of_lt
    have hsumR : o.word.cum .right r =
        ∑ i : o.a.Idx, if o.a.gap i < o.pivot ∧ o.location i ≤ r then o.a.ρ i else 0 := by
      have hcum : o.word.cum .right r =
          ∑ i : Fin o.word.right.length, if |o.word.right[i].1| ≤ r then o.word.right[i].2 else 0 := by
        simp [Word.cum, Word.atSide, Side.select]
        exact Finset.sum_congr rfl fun i _ => if_congr Iff.rfl rfl rfl
      rw [hcum, sum_get_eq_list_sum o.word.right (fun p => if |p.1| ≤ r then p.2 else 0), hwordR_eq, List.map_map]
      have hmap_eq : idxR.map ((fun p : ℝ × ℝ => if |p.1| ≤ r then p.2 else 0) ∘
          fun i => (o.location i, o.a.ρ i)) =
          idxR.map (fun i => if o.location i ≤ r then o.a.ρ i else 0) := by
        refine List.map_congr_left fun i hi => ?_
        simp only [Function.comp_apply, abs_of_nonneg (hlocR (hidxR_lt i hi))]
      rw [hmap_eq, ← List.sum_toFinset _ hnodupR, ← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun i _ => rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, idxR,
        List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
      tauto
    rw [hsumR]
    by_cases hne : ∃ i : o.a.Idx, o.a.gap i < o.pivot ∧ o.location i ≤ r
    · let S : Finset o.a.Idx := Finset.univ.filter fun i => o.a.gap i < o.pivot ∧ o.location i ≤ r
      have hSne : S.Nonempty := by
        obtain ⟨i, hi⟩ := hne
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      let x := S.sup' hSne o.a.gap
      obtain ⟨j, hjS, hjx⟩ := Finset.exists_mem_eq_sup' hSne o.a.gap
      have hj := (Finset.mem_filter.1 hjS).2
      have hx_eq : x = o.a.gap j := hjx
      have hx_mem : x ∈ Icc (0 : ℝ) fullTurn := by
        rw [hx_eq]; exact hord.2 j
      have hiff : ∀ i : o.a.Idx, (o.a.gap i < o.pivot ∧ o.location i ≤ r) ↔ o.a.gap i ≤ x := by
        intro i
        constructor
        · intro hi
          exact Finset.le_sup' o.a.gap (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        · intro hix
          have hix' : o.a.gap i ≤ o.a.gap j := hx_eq ▸ hix
          have hip : o.a.gap i < o.pivot := lt_of_le_of_lt hix' hj.1
          refine ⟨hip, ?_⟩
          rw [hloc i]
          have hlj : φ (o.a.gap j) ≤ r := hloc j ▸ hj.2
          rcases eq_or_lt_of_le hix' with heq | hlt
          · rw [heq]; exact hlj
          · exact (hmonoR ⟨(hord.2 i).1, hip⟩ ⟨(hord.2 j).1, hj.1⟩ hlt).le.trans hlj
      simp_rw [hiff]
      exact (hleg.2 x hx_mem).1
    · push_neg at hne
      have hzero_sum : (∑ i : o.a.Idx, if o.a.gap i < o.pivot ∧ o.location i ≤ r then o.a.ρ i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun h => (not_lt_of_ge h.2 (hne i h.1)).elim
      rw [hzero_sum]
      norm_num
  | left =>
    have hnodupL : idxL.Nodup := hidxL_sorted.imp ne_of_gt
    have hsumL : o.word.cum .left r =
        ∑ i : o.a.Idx, if o.pivot < o.a.gap i ∧ -r ≤ o.location i then o.a.ρ i else 0 := by
      have hcum : o.word.cum .left r =
          ∑ i : Fin o.word.left.length, if |o.word.left[i].1| ≤ r then o.word.left[i].2 else 0 := by
        simp [Word.cum, Word.atSide, Side.select]
        exact Finset.sum_congr rfl fun i _ => if_congr Iff.rfl rfl rfl
      rw [hcum, sum_get_eq_list_sum o.word.left (fun p => if |p.1| ≤ r then p.2 else 0), hwordL_eq, List.map_map]
      have hmap_eq : idxL.map ((fun p : ℝ × ℝ => if |p.1| ≤ r then p.2 else 0) ∘
          fun i => (o.location i, o.a.ρ i)) =
          idxL.map (fun i => if -r ≤ o.location i then o.a.ρ i else 0) := by
        refine List.map_congr_left fun i hi => ?_
        have hnp : o.location i ≤ 0 := hlocL (hidxL_gt i hi)
        have habs : |o.location i| ≤ r ↔ -r ≤ o.location i := by
          rw [abs_of_nonpos hnp]; constructor <;> intro h <;> linarith
        simp only [Function.comp_apply, habs]
      rw [hmap_eq, ← List.sum_toFinset _ hnodupL, ← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun i _ => rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, idxL,
        List.mem_filter, List.mem_reverse, List.mem_ofFn, decide_eq_true_eq]
      tauto
    rw [hsumL]
    by_cases hne : ∃ i : o.a.Idx, o.pivot < o.a.gap i ∧ -r ≤ o.location i
    · let S : Finset o.a.Idx := Finset.univ.filter fun i => o.pivot < o.a.gap i ∧ -r ≤ o.location i
      have hSne : S.Nonempty := by
        obtain ⟨i, hi⟩ := hne
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      let x := S.inf' hSne o.a.gap
      obtain ⟨j, hjS, hjx⟩ := Finset.exists_mem_eq_inf' hSne o.a.gap
      have hj := (Finset.mem_filter.1 hjS).2
      have hx_eq : x = o.a.gap j := hjx
      have hx_mem : x ∈ Icc (0 : ℝ) fullTurn := by
        rw [hx_eq]; exact hord.2 j
      have hiff : ∀ i : o.a.Idx, (o.pivot < o.a.gap i ∧ -r ≤ o.location i) ↔ x ≤ o.a.gap i := by
        intro i
        constructor
        · intro hi
          exact Finset.inf'_le o.a.gap (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        · intro hxi
          have hxi' : o.a.gap j ≤ o.a.gap i := hx_eq ▸ hxi
          have hip : o.pivot < o.a.gap i := lt_of_lt_of_le hj.1 hxi'
          refine ⟨hip, ?_⟩
          rw [hloc i]
          have hlj : -r ≤ φ (o.a.gap j) := hloc j ▸ hj.2
          rcases eq_or_lt_of_le hxi' with heq | hlt
          · rw [← heq]; exact hlj
          · exact hlj.trans (hmonoL ⟨hj.1, (hord.2 j).2⟩ ⟨hip, (hord.2 i).2⟩ hlt).le
      simp_rw [hiff]
      exact (hleg.2 x hx_mem).2
    · push_neg at hne
      have hzero_sum : (∑ i : o.a.Idx, if o.pivot < o.a.gap i ∧ -r ≤ o.location i then o.a.ρ i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun h => (not_lt_of_ge h.2 (hne i h.1)).elim
      rw [hzero_sum]
      norm_num

/-! ### Schwarz bound on the radial exit time `o.time r` -/

theorem norm_f_ge_half_of_mem_closedBall {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    {w : ℂ} (hwim : 0 ≤ w.im) (hwnorm : ‖w‖ ≤ o.R) :
    (1 / 2 : ℝ) ≤ ‖o.f w‖ := by
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; linarith
  have hP : ‖o.poleImage‖ = 1 := by
    unfold Opening.poleImage
    rw [norm_div, norm_mul, show ‖cis o.a.w‖ = 1 from Complex.norm_exp_ofReal_mul_I _, norm_star,
      one_mul, div_self (norm_ne_zero_iff.2 hz0)]
  have hden : 0 < ‖w - star o.z‖ := norm_pos_iff.2 fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hwim_le : w.im ≤ o.R := (Complex.im_le_norm w).trans hwnorm
  have hsq : (1 / 2 : ℝ) ^ 2 * ‖w - star o.z‖ ^ 2 ≤ ‖w - o.z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    nlinarith
  have hnorm_le : (1 / 2 : ℝ) * ‖w - star o.z‖ ≤ ‖w - o.z‖ := by
    nlinarith [norm_nonneg (w - o.z), norm_nonneg (w - star o.z)]
  unfold Opening.f
  rw [norm_div, norm_mul, hP, one_mul, le_div_iff₀ hden]
  exact hnorm_le

theorem opening_time_le_log_two {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    {r : Radial} (hval : r.valid) (hlife : r.life = ⊤) (hWcont : Continuous r.W) :
    o.time r ≤ (Real.log 2).toNNReal ∧
      ∃ t : ℝ≥0, t ≤ (Real.log 2 + 1).toNNReal ∧ o.R ≤ ‖o.inv (r.tip t)‖ := by
  have hball_sub : ∀ t : ℝ≥0, (∀ s ≤ t, ‖o.inv (r.tip s)‖ ≤ o.R) →
      Metric.ball (0 : ℂ) (1 / 2) ⊆ r.dom t := by
    intro t ht
    have hgen := hval.2 t (by simp [hlife])
    have hdom_eq : r.dom t = connectedComponentIn (D \ r.trace t) 0 := hgen.2.2.2.2.2
    rw [hdom_eq]
    have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
    refine (convex_ball (0 : ℂ) (1 / 2)).isPreconnected.subset_connectedComponentIn h0mem ?_
    intro z hzB
    refine ⟨Metric.ball_subset_ball (by norm_num) hzB, ?_⟩
    rintro ⟨s, hs, rfl⟩
    have hnorm_tip : ‖r.tip s‖ < 1 / 2 := by
      simpa [Metric.mem_ball, dist_zero_right] using hzB
    have htip_D : r.tip s ∈ points dWin := by
      change r.tip s ∈ interior (Metric.ball (0 : ℂ) 1)
      rw [isOpen_ball.interior_eq]
      exact Metric.ball_subset_ball (by norm_num) hzB
    have hbij := opening_full_disk o (by linarith)
    obtain ⟨w, hwH, hfw⟩ := hbij.2.surjOn htip_D
    have hinv_w : o.inv (r.tip s) = w := by
      rw [← hfw]
      exact (opening_inv_f_inside o (by linarith) hwH).2
    have hwn : ‖w‖ ≤ o.R := hinv_w ▸ ht s hs.2
    have hge := norm_f_ge_half_of_mem_closedBall hR hz (show 0 < w.im from hwH).le hwn
    rw [hfw] at hge
    linarith
  have hle_log2 : ∀ t : ℝ≥0, (∀ s ≤ t, ‖o.inv (r.tip s)‖ ≤ o.R) → (t : ℝ) ≤ Real.log 2 := by
    intro t ht
    have hW : ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 (t : ℝ)) :=
      (hWcont.comp continuous_real_toNNReal).continuousOn
    have hsub := hball_sub t ht
    have hgd : DifferentiableOn ℂ (r.g t) (Metric.ball (0 : ℂ) (1 / 2)) := fun z hzB =>
      (N21_1Pair.radialMap_deriv_inverse hW (hsub hzB)).differentiableAt.differentiableWithinAt
    have hg0 : r.g t 0 = 0 := RadGen.radialMap_zero hW
    have hmaps : MapsTo (r.g t) (Metric.ball (0 : ℂ) (1 / 2)) (Metric.closedBall (r.g t 0) 1) := by
      intro z hzB
      rw [hg0]
      exact Metric.ball_subset_closedBall (radialMap_mem (hsub hzB))
    have hsch := Complex.norm_deriv_le_div_of_mapsTo_ball hgd hmaps (by norm_num)
    change ‖deriv (radialMap r.W t) 0‖ ≤ 1 / (1 / 2) at hsch
    rw [RadGen.deriv_radialMap_zero hW, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)] at hsch
    have h2 : Real.exp t ≤ 2 := by linarith
    exact (Real.le_log_iff_exp_le (by norm_num)).2 h2
  have hex : ∃ t : ℝ≥0, t ≤ (Real.log 2 + 1).toNNReal ∧ o.R ≤ ‖o.inv (r.tip t)‖ := by
    by_contra! hall
    have hT := hle_log2 (Real.log 2 + 1).toNNReal fun s hs => (hall s hs).le
    have hpos : 0 ≤ Real.log 2 + 1 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    rw [Real.coe_toNNReal _ hpos] at hT
    linarith
  refine ⟨?_, hex⟩
  by_contra hgt
  push_neg at hgt
  have hlt : Real.log 2 < (o.time r : ℝ) := by
    have hpos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have h1 := NNReal.coe_lt_coe.2 hgt
    rwa [Real.coe_toNNReal _ hpos] at h1
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ≥0, Real.log 2 < (t : ℝ) ∧ t < o.time r := by
    have hm_nn : 0 ≤ (Real.log 2 + (o.time r : ℝ)) / 2 := by
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), (o.time r).2]
    refine ⟨((Real.log 2 + (o.time r : ℝ)) / 2).toNNReal, ?_, ?_⟩
    · rw [Real.coe_toNNReal _ hm_nn]; linarith
    · exact NNReal.coe_lt_coe.1 (by rw [Real.coe_toNNReal _ hm_nn]; linarith)
  have hle : ∀ s ≤ t, ‖o.inv (r.tip s)‖ ≤ o.R := by
    intro s hs
    by_contra! hbig
    have hle_inf : o.time r ≤ s :=
      csInf_le (OrderBot.bddBelow {u : ℝ≥0 | o.R ≤ ‖o.inv (r.tip u)‖}) hbig.le
    exact not_lt_of_ge hle_inf (lt_of_le_of_lt hs ht2)
  exact not_lt_of_ge (hle_log2 t hle) ht1

theorem opening_exit_norm {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    {r : Radial} (hval : r.valid) (hlife : r.life = ⊤) (hWcont : Continuous r.W)
    (hW0 : r.W 0 = o.a.w) :
    ‖o.inv (r.tip (o.time r))‖ = o.R ∧ ∀ t < o.time r, ‖o.inv (r.tip t)‖ < o.R := by
  have hz_pos : 0 < o.z.im := by linarith
  have htip_cont : Continuous r.tip := by
    refine continuousOn_univ.1 ?_
    have hset : {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} = univ := by ext t; simp [hlife]
    rw [← hset]
    exact hval.1
  have htip0 : r.tip 0 = cis o.a.w := by
    have hW : ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 ((0 : ℝ≥0) : ℝ)) :=
      (hWcont.comp continuous_real_toNNReal).continuousOn
    have hgen := hval.2 0 (by simp [hlife])
    have hinv0 : ∀ z ∈ D, r.inv 0 z = z := fun z hzD => by
      have hspec := RadGen.invOn_radial hW
      have hsol : DiskSol r.W 0 z (fun _ => z) := by
        refine ⟨rfl, fun _ _ => hzD, fun u hu => ?_⟩
        have hu0 : u = 0 := le_antisymm hu.2 hu.1
        subst hu0
        simp only [NNReal.coe_zero, Icc_self]
        rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]
        exact tendsto_bot
      have hg0 : r.g 0 z = z := by
        have hdom : z ∈ r.dom 0 := ⟨fun _ => z, hsol⟩
        have hspec' : DiskSol r.W 0 z (Classical.epsilon (DiskSol r.W 0 z)) :=
          Classical.epsilon_spec hdom
        exact hspec'.1
      have h1 : radialInv r.W 0 (radialMap r.W 0 z) = z := hspec.2 ⟨fun _ => z, hsol⟩
      change radialMap r.W 0 z = z at hg0
      change radialInv r.W 0 z = z
      rwa [hg0] at h1
    have hlim : Tendsto (r.inv 0) (𝓝[D] (cis (r.W 0))) (𝓝 (cis (r.W 0))) := by
      refine tendsto_id.mono_left nhdsWithin_le_nhds |>.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hzD
      exact (hinv0 z hzD).symm
    have hcis_cl : cis (r.W 0) ∈ closure D := by
      rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right]
      exact (Complex.norm_exp_ofReal_mul_I _).le
    have hcont0 : ContinuousWithinAt (r.inv 0) (closure D) (cis (r.W 0)) :=
      hgen.1 _ hcis_cl
    have hcl : Tendsto (r.inv 0) (𝓝[D] (cis (r.W 0))) (𝓝 (r.inv 0 (cis (r.W 0)))) :=
      hcont0.tendsto.mono_left (nhdsWithin_mono _ subset_closure)
    have hne : (𝓝[D] (cis (r.W 0))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcis_cl
    have heq := tendsto_nhds_unique hcl hlim
    change radialInv r.W 0 (cis (r.W 0)) = cis o.a.w
    rw [← hW0]
    exact heq
  have hinv0 : o.inv (r.tip 0) = 0 := by
    rw [htip0]
    have hf0 : o.f 0 = cis o.a.w := by
      have hz0 : o.z ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
      unfold Opening.f Opening.poleImage
      field_simp [hz0, star_ne_zero.2 hz0]
      ring
    rw [← hf0]
    simpa using (opening_inv_f_real o hz_pos 0).2
  obtain ⟨_, t₀, -, ht₀⟩ := opening_time_le_log_two hR hz hval hlife hWcont
  have hneS : {t : ℝ≥0 | o.R ≤ ‖o.inv (r.tip t)‖}.Nonempty := ⟨t₀, ht₀⟩
  have hlt : ∀ t < o.time r, ‖o.inv (r.tip t)‖ < o.R := by
    intro t ht
    by_contra! hge
    have hle_inf : o.time r ≤ t :=
      csInf_le (OrderBot.bddBelow {u : ℝ≥0 | o.R ≤ ‖o.inv (r.tip u)‖}) hge
    exact not_lt_of_ge hle_inf ht
  have hz0 : o.z ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
  have hPnorm : ‖o.poleImage‖ = 1 := by
    unfold Opening.poleImage
    rw [norm_div, norm_mul, show ‖cis o.a.w‖ = 1 from Complex.norm_exp_ofReal_mul_I _, norm_star,
      one_mul, div_self (norm_ne_zero_iff.2 hz0)]
  set δ : ℝ := 2 * o.z.im / (o.R + ‖o.z‖)
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  have hdist_ge : ∀ v : ℂ, v ≠ o.poleImage → ‖o.inv v‖ ≤ o.R → δ ≤ ‖v - o.poleImage‖ := by
    intro v hv hle
    have hsub : o.inv v - star o.z = o.poleImage * (star o.z - o.z) / (v - o.poleImage) := by
      unfold Opening.inv
      rw [div_sub' (sub_ne_zero.2 hv)]
      congr 1
      ring
    have hdiff_norm : ‖star o.z - o.z‖ = 2 * o.z.im := by
      have he : star o.z - o.z = ((-2 * o.z.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp <;> ring
      rw [he, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_neg (by linarith)]
      ring
    have hnm := congrArg norm hsub
    rw [norm_div, norm_mul, hPnorm, one_mul, hdiff_norm] at hnm
    have htri : ‖o.inv v - star o.z‖ ≤ o.R + ‖o.z‖ := by
      calc ‖o.inv v - star o.z‖ ≤ ‖o.inv v‖ + ‖star o.z‖ := norm_sub_le _ _
        _ = ‖o.inv v‖ + ‖o.z‖ := by rw [norm_star]
        _ ≤ o.R + ‖o.z‖ := by linarith
    have hvpos : 0 < ‖v - o.poleImage‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
    have h2 : 2 * o.z.im / ‖v - o.poleImage‖ ≤ o.R + ‖o.z‖ := hnm ▸ htri
    rw [div_le_iff₀ hvpos] at h2
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < o.R + ‖o.z‖)).2 (by linarith)
  have h0_ne_pole : r.tip 0 ≠ o.poleImage := by
    rw [htip0]
    have hf0 : o.f 0 = cis o.a.w := by
      unfold Opening.f Opening.poleImage
      field_simp [hz0, star_ne_zero.2 hz0]
      ring
    rw [← hf0]
    exact (opening_inv_f_real o hz_pos 0).1
  have h0_ge_δ : δ ≤ ‖r.tip 0 - o.poleImage‖ :=
    hdist_ge _ h0_ne_pole (by rw [hinv0, norm_zero]; exact hR.le)
  have hstay_away : ∀ t ≤ o.time r, δ ≤ ‖r.tip t - o.poleImage‖ := by
    intro t ht
    by_contra! hsmall
    let g : ℝ → ℝ := fun s => ‖r.tip s.toNNReal - o.poleImage‖
    have hg_cont : Continuous g :=
      ((htip_cont.comp continuous_real_toNNReal).sub continuous_const).norm
    have hg0 : δ ≤ g 0 := by simpa [g] using h0_ge_δ
    have hgt : g (t : ℝ) < δ := by simpa [g] using hsmall
    have hgt_nn : 0 ≤ g (t : ℝ) := norm_nonneg _
    have hmid_mem : (g (t : ℝ) + δ) / 2 ∈ Icc (g (t : ℝ)) (g 0) := ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' (t.2 : (0 : ℝ) ≤ t) hg_cont.continuousOn hmid_mem
    have hs_lt_t : s < (t : ℝ) := by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt'
      · exfalso
        have h1 : g (t : ℝ) = (g (t : ℝ) + δ) / 2 := hgs
        have h2 : g (t : ℝ) < δ := hgt
        linarith
      · exact hlt'
    have hs_nn_lt : s.toNNReal < o.time r :=
      (NNReal.coe_lt_coe.1 (by rw [Real.coe_toNNReal _ hs.1]; exact hs_lt_t)).trans_le ht
    have hgs_pos : 0 < g s := by linarith
    have hs_ne : r.tip s.toNNReal ≠ o.poleImage :=
      sub_ne_zero.1 (norm_pos_iff.1 hgs_pos)
    have hge := hdist_ge _ hs_ne (hlt s.toNNReal hs_nn_lt).le
    have hgs_lt : g s < δ := by linarith
    exact not_lt_of_ge hge hgs_lt
  have hT_ne_pole : r.tip (o.time r) ≠ o.poleImage := by
    intro h
    have h1 := hstay_away (o.time r) le_rfl
    rw [h, sub_self, norm_zero] at h1
    linarith
  have hcont_at : ContinuousAt (fun t : ℝ≥0 => ‖o.inv (r.tip t)‖) (o.time r) := by
    have hinv_cont : ContinuousAt o.inv (r.tip (o.time r)) := by
      unfold Opening.inv
      exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hT_ne_pole)
    exact (hinv_cont.comp htip_cont.continuousAt).norm
  have hge_R : o.R ≤ ‖o.inv (r.tip (o.time r))‖ := by
    have hmem_cl : o.time r ∈ closure {t : ℝ≥0 | o.R ≤ ‖o.inv (r.tip t)‖} :=
      csInf_mem_closure hneS (OrderBot.bddBelow _)
    by_contra! hlt_R
    have hev : {t : ℝ≥0 | ‖o.inv (r.tip t)‖ < o.R} ∈ 𝓝 (o.time r) :=
      hcont_at.eventually (isOpen_Iio.mem_nhds hlt_R)
    obtain ⟨t, ht1, ht2⟩ := mem_closure_iff_nhds.1 hmem_cl _ hev
    exact not_lt_of_ge (show o.R ≤ ‖o.inv (r.tip t)‖ from ht2) (show ‖o.inv (r.tip t)‖ < o.R from ht1)
  have hT_pos : 0 < o.time r := by
    by_contra h0
    have h0' : o.time r = 0 := le_antisymm (not_lt.1 h0) bot_le
    rw [h0', hinv0, norm_zero] at hge_R
    linarith
  have hle_R : ‖o.inv (r.tip (o.time r))‖ ≤ o.R := by
    have hlim : Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2)) * (o.time r : ℝ)).toNNReal)
        atTop (𝓝 (o.time r)) := by
      have hreal : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * (o.time r : ℝ))
          atTop (𝓝 (o.time r : ℝ)) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
          simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
        simpa only [one_mul] using h1.mul_const (o.time r : ℝ)
      have hcomp := (continuous_real_toNNReal.continuousAt (x := (o.time r : ℝ))).tendsto.comp hreal
      simpa only [Function.comp_def, Real.toNNReal_coe] using hcomp
    have hle_seq : ∀ n : ℕ, ‖o.inv (r.tip ((1 - 1 / ((n : ℝ) + 2)) * (o.time r : ℝ)).toNNReal)‖ ≤ o.R := by
      intro n
      have hfac_nn : 0 ≤ (1 - 1 / ((n : ℝ) + 2)) * (o.time r : ℝ) := by
        have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        exact mul_nonneg (by linarith) (o.time r).2
      have hlt_T : ((1 - 1 / ((n : ℝ) + 2)) * (o.time r : ℝ)).toNNReal < o.time r := by
        apply NNReal.coe_lt_coe.1
        rw [Real.coe_toNNReal _ hfac_nn]
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        have hT' : (0 : ℝ) < o.time r := NNReal.coe_pos.2 hT_pos
        nlinarith
      exact (hlt _ hlt_T).le
    exact le_of_tendsto (hcont_at.tendsto.comp hlim) (Eventually.of_forall hle_seq)
  exact ⟨le_antisymm hle_R hge_R, hlt⟩

end IGBlueprint.Lib.N24_1
