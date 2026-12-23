import IGBlueprint.Lib.N11_1FinThe

/-! # Node 11.1: arguments of the derivative of a rail map -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos koebeDistExp koebeDistExp_pos)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono seg_log)
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N11_1FinRail

/-- `x` is an argument of `z`. -/
def IsArg (x : ℝ) (z : ℂ) : Prop := z ≠ 0 ∧ z = (‖z‖ : ℂ) * Complex.exp (x * Complex.I)

theorem isArg_arg {z : ℂ} (hz : z ≠ 0) : IsArg z.arg z :=
  ⟨hz, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem IsArg.mul {x y : ℝ} {z w : ℂ} (h : IsArg x z) (h' : IsArg y w) : IsArg (x + y) (z * w) := by
  refine ⟨mul_ne_zero h.1 h'.1, ?_⟩
  conv_lhs => rw [h.2, h'.2]
  rw [norm_mul]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

theorem IsArg.int {x y : ℝ} {z : ℂ} (h : IsArg x z) (h' : IsArg y z) :
    ∃ n : ℤ, x - y = n * (2 * Real.pi) := by
  have h1 : (‖z‖ : ℂ) * Complex.exp (x * Complex.I) = ‖z‖ * Complex.exp (y * Complex.I) :=
    h.2.symm.trans h'.2
  have h2 : (‖z‖ : ℂ) ≠ 0 := by simpa using h.1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ h2 h1)
  refine ⟨n, ?_⟩
  have h3 := congrArg Complex.im hn
  simp at h3
  linarith

theorem isArg_exp (l : ℂ) : IsArg l.im (Complex.exp l) := by
  refine ⟨Complex.exp_ne_zero l, ?_⟩
  rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  exact (Complex.re_add_im l).symm

/-- A continuous function with values in the multiples of `2π` on a preconnected set. -/
theorem int_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {u : X → ℝ}
    (hu : ContinuousOn u S) (hn : ∀ x ∈ S, ∃ n : ℤ, u x = n * (2 * Real.pi)) {x y : X} (hx : x ∈ S)
    (hy : y ∈ S) : u x = u y := by
  have hpi := Real.pi_pos
  have key : ∀ x ∈ S, ∀ y ∈ S, ¬ u x < u y := fun x hx y hy hlt => by
    obtain ⟨n, hn1⟩ := hn x hx
    obtain ⟨m, hm⟩ := hn y hy
    rw [hn1, hm] at hlt
    have h1 : (n : ℝ) < m := lt_of_mul_lt_mul_right hlt (by positivity)
    have h2 : n + 1 ≤ m := by exact_mod_cast h1
    have h3 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h2
    obtain ⟨z, hz, he⟩ := (hS.image u hu).Icc_subset (mem_image_of_mem u hx) (mem_image_of_mem u hy)
      (show ((n : ℝ) + 1 / 2) * (2 * Real.pi) ∈ Icc (u x) (u y) by
        rw [hn1, hm]
        constructor <;> refine mul_le_mul_of_nonneg_right ?_ (by positivity) <;> linarith)
    obtain ⟨p, hp⟩ := hn z hz
    rw [he] at hp
    have h4 : (n : ℝ) + 1 / 2 = p := mul_right_cancel₀ (by positivity) hp
    have h5 : (2 * n + 1 : ℤ) = 2 * p := by
      have : (2 * n + 1 : ℝ) = 2 * p := by linarith
      exact_mod_cast this
    omega
  exact le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))

/-- A lift of the argument of the derivative along a segment. -/
theorem lift_seg {f : ℂ → ℂ} {U : Set ℂ} {c v : ℂ} {r : ℝ} (hU : IsOpen U)
    (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U) (hr : 0 < r)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ball (c + t * v) r ⊆ U) {a : ℂ → ℝ}
    (ha : ContinuousOn (fun t : ℝ => a (c + t * v)) (Icc 0 1))
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsArg (a (c + t * v)) (deriv f (c + t * v))) :
    |a (c + v) - a c| ≤ koebeDistExp * ‖v‖ / r := by
  obtain ⟨g, hgc, hg0, hg⟩ := seg_log hU hd hinj hr hB
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, a (c + t * v) - a c - (g t).im = n * (2 * Real.pi) :=
    fun t ht => by
    have h2 := (hA 0 (by simp)).mul (isArg_exp (g t))
    have h3 : c + ((0 : ℝ) : ℂ) * v = c := by simp
    rw [h3, ← (hg t ht).1] at h2
    obtain ⟨n, hn⟩ := (hA t ht).int h2
    exact ⟨n, by linarith⟩
  have h2 := int_const (u := fun t : ℝ => a (c + t * v) - a c - (g t).im) isPreconnected_Icc
    ((ha.sub continuousOn_const).sub (Complex.continuous_im.comp hgc).continuousOn) h1
    (x := 1) (y := 0) (by simp) (by simp)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero, sub_self, hg0,
    Complex.zero_im] at h2
  have h3 : a (c + v) - a c = (g 1).im := by linarith
  rw [h3]
  have h4 := (hg 1 (by simp)).2
  rw [mul_one] at h4
  exact (Complex.abs_im_le_norm _).trans h4

variable {P P' : ℂ → ℂ}

/-- The constant of distortion along a rectangle. -/
def KR : ℝ := koebeDistExp * 50

theorem KR_pos : 0 < KR := by have := koebeDistExp_pos; unfold KR; positivity

theorem ball_wide {z : ℂ} (hx : |z.re| ≤ 18 / 5) (hy : |z.im| ≤ 1 / 2) :
    ball z (2 / 5) ⊆ box J (-1) 1 := fun v hv => by
  rw [mem_ball, dist_eq_norm] at hv
  have e1 := (Complex.abs_re_le_norm (v - z)).trans_lt hv
  have e2 := (Complex.abs_im_le_norm (v - z)).trans_lt hv
  rw [Complex.sub_re, abs_lt] at e1
  rw [Complex.sub_im, abs_lt] at e2
  rw [abs_le] at hx hy
  exact ⟨⟨by linarith [e1.1, hx.1], by linarith [e1.2, hx.2]⟩, by linarith [e2.1, hy.1],
    by linarith [e2.2, hy.2]⟩

theorem seg_pt (c v : ℂ) (t : ℝ) : (c + t * v).re = c.re + t * v.re ∧
    (c + t * v).im = c.im + t * v.im := by simp

/-- A segment in the lower half of the rectangle. -/
theorem seg_low {c z : ℂ} (hc : |c.re| ≤ 18 / 5) (hc' : |c.im| ≤ 1 / 2) (hx : |z.re| ≤ 18 / 5)
    (hy : |z.im| ≤ 1 / 2) : ∀ t ∈ Icc (0 : ℝ) 1, ball (c + t * (z - c)) (2 / 5) ⊆ box J (-1) 1 :=
  fun t ht => by
  obtain ⟨h1, h2⟩ := seg_pt c (z - c) t
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  rw [abs_le] at hc hc' hx hy
  refine ball_wide ?_ ?_
  · rw [h1, abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  · rw [h2, abs_le]
    constructor <;> nlinarith [ht.1, ht.2]

theorem norm_seg {c z : ℂ} (hc : |c.re| ≤ 18 / 5) (hc' : |c.im| ≤ 1 / 2) (hx : |z.re| ≤ 18 / 5)
    (hy : |z.im| ≤ 1 / 2) : koebeDistExp * ‖z - c‖ / (2 / 5) ≤ KR / 2 := by
  have h1 : ‖z - c‖ ≤ 9 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im]
    have e1 := abs_sub z.re c.re
    have e2 := abs_sub z.im c.im
    linarith
  have h2 := koebeDistExp_pos
  rw [KR, div_le_iff₀ (by norm_num)]
  nlinarith

theorem Rail.deriv_up {z : ℂ} (hz : 0 < z.im) : deriv (rf P) z = deriv P z := by
  have : rf P =ᶠ[𝓝 z] P := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with v hv
    exact rf_up (le_of_lt hv)
  exact this.deriv_eq

/-- Distortion in the lower half. -/
theorem Rail.low_log (h : Rail P) {c z : ℂ} (hc : |c.re| ≤ 18 / 5) (hc' : |c.im| ≤ 1 / 2)
    (hx : |z.re| ≤ 18 / 5) (hy : |z.im| ≤ 1 / 2) :
    ∃ l : ℂ, deriv (rf P) z = deriv (rf P) c * Complex.exp l ∧ ‖l‖ ≤ KR / 2 := by
  obtain ⟨g, -, -, hg⟩ := seg_log (c := c) (v := z - c) (isOpen_box isOpen_J (-1) 1) h.rdiff h.rinj
    (by norm_num : (0 : ℝ) < 2 / 5) (seg_low hc hc' hx hy)
  obtain ⟨h1, h2⟩ := hg 1 (by simp)
  rw [mul_one] at h2
  exact ⟨g 1, by simpa using h1, h2.trans (norm_seg hc hc' hx hy)⟩

theorem q_re : |q.re| ≤ 18 / 5 := by
  rw [q, Complex.ofReal_re, abs_of_pos] <;> norm_num

theorem q_im : |q.im| ≤ 1 / 2 := by simp [q]

theorem deriv_turn (P : ℂ → ℂ) (z : ℂ) : deriv (fun w => P (turn w)) z = -deriv P (turn z) :=
  deriv_comp_const_sub P Complex.I z

/-- **Distortion in the whole rectangle.** -/
theorem Rail.deriv_log (h : Rail P) {z : ℂ} (hz : z ∈ box J 0 1) (hx : |z.re| ≤ 18 / 5) :
    ∃ l : ℂ, deriv P z = cf P * Complex.exp l ∧ ‖l‖ ≤ KR := by
  have hK := KR_pos
  rcases le_or_gt z.im (1 / 2) with hy | hy
  · obtain ⟨l, h1, h2⟩ := h.low_log q_re q_im hx (by rwa [abs_of_pos hz.2.1])
    rw [Rail.deriv_up hz.2.1] at h1
    exact ⟨l, h1, h2.trans (by linarith)⟩
  · -- through the middle line and the turned rectangle
    set m : ℂ := ⟨z.re, 1 / 2⟩ with hm
    obtain ⟨l, h1, h2⟩ := h.low_log (z := m) q_re q_im hx (by simp [hm])
    rw [Rail.deriv_up (by simp [hm])] at h1
    have e1 : |(turn m).re| ≤ 18 / 5 := by rw [turn_re, abs_neg]; exact hx
    have e2 : (turn m).im = 1 / 2 := by rw [turn_im]; simp only [hm]; norm_num
    have e3 : |(turn z).re| ≤ 18 / 5 := by rw [turn_re, abs_neg]; exact hx
    have e4 : (turn z).im = 1 - z.im := turn_im z
    obtain ⟨l', h3, h4⟩ := h.flip.low_log (c := turn m) (z := turn z) e1
      (by rw [e2, abs_of_pos (by norm_num)]) e3
      (by rw [e4, abs_of_pos (by linarith [hz.2.2])]; linarith)
    rw [Rail.deriv_up (by rw [e4]; linarith [hz.2.2]), Rail.deriv_up (by rw [e2]; norm_num),
      deriv_turn, deriv_turn, turn_turn, turn_turn, neg_mul, neg_inj, h1] at h3
    refine ⟨l + l', ?_, ?_⟩
    · rw [h3, Complex.exp_add]
      show cf P * _ * _ = _
      ring
    · exact (norm_add_le _ _).trans (by linarith)

end IGBlueprint.Lib.N11_1FinRail
