import MoT.S06O1Def

/-!
# Lemmas for O1: Koebe's estimates on the disks `B(x + iπ/2, π/2)` and `B(z, δ(z))` of the strip

No map to the unit disk is needed: `|log |F'||` moves by a bounded amount along each unit step of the
middle line, and from the middle line to `z` by a multiple of `1 + |log δ(z)|`.
-/

set_option autoImplicit false
noncomputable section

open Set Metric IGBlueprint QuantumZipper.CA.Koebe
open scoped Real

namespace MoT.S06O1

theorem isOpen_strip : IsOpen stripArea :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

theorem depth_pos {z : ℂ} (hz : z ∈ stripArea) : 0 < depth z :=
  lt_min one_pos (lt_min hz.1 (sub_pos.2 hz.2))

theorem depth_le_one (z : ℂ) : depth z ≤ 1 := min_le_left _ _

theorem depth_le_im (z : ℂ) : depth z ≤ z.im := (min_le_right _ _).trans (min_le_left _ _)

theorem depth_le_sub (z : ℂ) : depth z ≤ π - z.im := (min_le_right _ _).trans (min_le_right _ _)

theorem one_le_size (z : ℂ) : 1 ≤ size z := by unfold size; linarith [abs_nonneg z.re]

/-- A disk of radius at most `y ∧ (π − y)` stays in the strip. -/
theorem ball_subset_strip {c : ℂ} {r : ℝ} (h1 : r ≤ c.im) (h2 : r ≤ π - c.im) :
    ball c r ⊆ stripArea := by
  intro u hu
  rw [mem_ball, dist_eq_norm] at hu
  have h := (Complex.abs_im_le_norm (u - c)).trans_lt hu
  rw [Complex.sub_im, abs_lt] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The point `x + iπ/2` of the middle line. -/
def mid (x : ℝ) : ℂ := ⟨x, π / 2⟩

theorem ball_mid_subset (x : ℝ) : ball (mid x) (π / 2) ⊆ stripArea :=
  ball_subset_strip (by simp [mid]) (by simp only [mid]; linarith)

theorem mid_mem (x : ℝ) : mid x ∈ stripArea :=
  ball_mid_subset x (mem_ball_self (by positivity))

/-- One application of the distortion theorem, in logarithmic form. -/
theorem abs_log_deriv_sub_le {F : ℂ → ℂ} {c w : ℂ} {r s : ℝ} (hd : DifferentiableOn ℂ F (ball c r))
    (hinj : InjOn F (ball c r)) (hs : 0 < s) (hr : 0 < r) (hw : dist w c ≤ r * (1 - s)) :
    |Real.log ‖deriv F w‖ - Real.log ‖deriv F c‖| ≤ koebeDistExp * -Real.log s := by
  have hwB : w ∈ ball c r := by rw [mem_ball]; nlinarith
  have h1 : s ≤ 1 - dist w c / r := by
    have : dist w c / r ≤ 1 - s := (div_le_iff₀ hr).2 (by linarith)
    linarith
  have hq : 0 < 1 - dist w c / r := hs.trans_le h1
  have hpc : 0 < ‖deriv F c‖ :=
    norm_pos_iff.2 (deriv_ne_zero_of_injOn isOpen_ball hd hinj (mem_ball_self hr))
  have hpw : 0 < ‖deriv F w‖ := norm_pos_iff.2 (deriv_ne_zero_of_injOn isOpen_ball hd hinj hwB)
  have hup := Real.log_le_log hpw (norm_deriv_le_distortion hd hinj hwB)
  have hlo := Real.log_le_log (mul_pos hpc (Real.rpow_pos_of_pos hq _))
    (distortion_le_norm_deriv hd hinj hwB)
  rw [Real.log_mul hpc.ne' (Real.rpow_pos_of_pos hq _).ne', Real.log_rpow hq] at hup hlo
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_log hs h1) koebeDistExp_pos.le
  rw [abs_le]
  constructor <;> linarith

/-- A function which moves by at most `K` on unit steps grows at most linearly. -/
theorem abs_sub_le_of_steps {g : ℝ → ℝ} {K : ℝ}
    (h : ∀ x y, |x - y| ≤ 1 → |g x - g y| ≤ K) (x : ℝ) : |g x - g 0| ≤ K * (1 + |x|) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (h 0 0 (by simp))
  have key : ∀ n : ℕ, ∀ x : ℝ, |x| ≤ n → |g x - g 0| ≤ K * n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have : x = 0 := abs_nonpos_iff.1 (by simpa using hx)
      simp [this]
    | succ n ih =>
      intro x hx
      push_cast at hx ⊢
      have hn : (0 : ℝ) < n + 1 := by positivity
      have e1 : |x * (n / (n + 1))| ≤ n := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n / (n + 1)), ← mul_div_assoc,
          div_le_iff₀ hn]
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have e2 : |x - x * (n / (n + 1))| ≤ 1 := by
        have : x - x * (n / (n + 1)) = x / (n + 1) := by field_simp; ring
        rw [this, abs_div, abs_of_pos hn, div_le_one hn]
        exact hx
      have := abs_sub_le (g x) (g (x * (n / (n + 1)))) (g 0)
      linarith [ih _ e1, h _ _ e2]
  refine (key ⌈|x|⌉₊ x (Nat.le_ceil _)).trans (mul_le_mul_of_nonneg_left ?_ hK)
  linarith [Nat.ceil_lt_add_one (abs_nonneg x)]

variable {F : ℂ → ℂ}

/-- `|log |F'(z)|| ≤ K (M + |log δ|)`. -/
theorem exists_log_deriv (hd : DifferentiableOn ℂ F stripArea) (hinj : InjOn F stripArea) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ stripArea,
      |Real.log ‖deriv F z‖| ≤ K * (size z + |Real.log (depth z)|) := by
  have hC := koebeDistExp_pos
  have hπ := Real.pi_gt_three
  have hπ4 := Real.pi_le_four
  have l4 : 0 ≤ -Real.log (1 / 4) := by
    rw [neg_nonneg]; exact Real.log_nonpos (by norm_num) (by norm_num)
  have l2 : 0 ≤ -Real.log (1 / 2) := by
    rw [neg_nonneg]; exact Real.log_nonpos (by norm_num) (by norm_num)
  have hstep : ∀ x y : ℝ, |x - y| ≤ 1 →
      |Real.log ‖deriv F (mid x)‖ - Real.log ‖deriv F (mid y)‖| ≤
        koebeDistExp * -Real.log (1 / 4) := by
    intro x y hxy
    refine abs_log_deriv_sub_le (hd.mono (ball_mid_subset y)) (hinj.mono (ball_mid_subset y))
      (by norm_num) (by positivity) ?_
    have : mid x - mid y = ((x - y : ℝ) : ℂ) := by apply Complex.ext <;> simp [mid]
    rw [dist_eq_norm, this, Complex.norm_real, Real.norm_eq_abs]
    linarith
  set A := |Real.log ‖deriv F (mid 0)‖| with hA
  have hA0 : 0 ≤ A := abs_nonneg _
  refine ⟨A + koebeDistExp * -Real.log (1 / 4) + koebeDistExp * -Real.log (1 / 2) + koebeDistExp,
    by positivity, fun z hz => ?_⟩
  have h1 := abs_sub_le_of_steps hstep z.re
  have hδ := depth_pos hz
  have h2 := abs_log_deriv_sub_le (w := z) (s := 1 / 2 * depth z)
    (hd.mono (ball_mid_subset z.re)) (hinj.mono (ball_mid_subset z.re)) (by positivity)
    (by positivity) (by
      have : z - mid z.re = ((z.im - π / 2 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [mid]
      rw [dist_eq_norm, this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      have a1 := depth_le_im z
      have a2 := depth_le_sub z
      have a3 : π * depth z ≤ 4 * depth z := by gcongr
      constructor <;> nlinarith)
  rw [Real.log_mul (by norm_num) hδ.ne'] at h2
  have hl : |Real.log (depth z)| = -Real.log (depth z) :=
    abs_of_nonpos (Real.log_nonpos hδ.le (depth_le_one z))
  have hM := one_le_size z
  have h3 := abs_abs_sub_abs_le_abs_sub (Real.log ‖deriv F z‖) (Real.log ‖deriv F (mid 0)‖)
  have h4 := abs_sub_le (Real.log ‖deriv F z‖) (Real.log ‖deriv F (mid z.re)‖)
    (Real.log ‖deriv F (mid 0)‖)
  have h5 := le_abs_self (|Real.log ‖deriv F z‖| - |Real.log ‖deriv F (mid 0)‖|)
  have hL := abs_nonneg (Real.log (depth z))
  change _ ≤ _ * size z at h1
  rw [← hA] at h3 h5
  set L := |Real.log (depth z)|
  set P := koebeDistExp * -Real.log (1 / 4)
  set R := koebeDistExp * -Real.log (1 / 2) with hR
  have hP : 0 ≤ P := mul_nonneg hC.le l4
  have hR0 : 0 ≤ R := mul_nonneg hC.le l2
  have h2' : koebeDistExp * -(Real.log (1 / 2) + Real.log (depth z)) = R + koebeDistExp * L := by
    rw [hR, hl]; ring
  rw [h2'] at h2
  have b : |Real.log ‖deriv F z‖| ≤ A + P * size z + R + koebeDistExp * L := by linarith
  have c1 := mul_nonneg (add_nonneg (add_nonneg hA0 hP) hR0) hL
  have c2 := mul_le_mul_of_nonneg_left hM hA0
  have c3 := mul_le_mul_of_nonneg_left hM hR0
  have c4 := mul_nonneg hC.le (zero_le_one.trans hM)
  nlinarith

/-- `|F(z)| ≤ |F(iπ/2)| + e^{(K+1)(M + |log δ|)}`: integrate `F'` along a segment. -/
theorem norm_le_of_log_deriv (hd : DifferentiableOn ℂ F stripArea) (hinj : InjOn F stripArea)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z ∈ stripArea, |Real.log ‖deriv F z‖| ≤ K * (size z + |Real.log (depth z)|))
    {z : ℂ} (hz : z ∈ stripArea) :
    ‖F z‖ ≤ ‖F (mid 0)‖ + Real.exp ((K + 1) * (size z + |Real.log (depth z)|)) := by
  have hδ := depth_pos hz
  have hδ1 := depth_le_one z
  have hπ := Real.pi_gt_three
  have hπ4 := Real.pi_le_four
  set T : Set ℂ := Icc (-|z.re|) |z.re| ×ℂ Icc (depth z) (π - depth z) with hT
  have hTS : T ⊆ stripArea := fun w hw => by
    rw [hT, Complex.mem_reProdIm] at hw
    exact ⟨hδ.trans_le hw.2.1, by linarith [hw.2.2]⟩
  have hconv : Convex ℝ T := ((convex_Icc _ _).linear_preimage Complex.reLm).inter
    ((convex_Icc _ _).linear_preimage Complex.imLm)
  have hzT : z ∈ T := by
    rw [hT, Complex.mem_reProdIm]
    exact ⟨⟨neg_abs_le _, le_abs_self _⟩, depth_le_im z, by linarith [depth_le_sub z]⟩
  have h0T : mid 0 ∈ T := by
    rw [hT, Complex.mem_reProdIm]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [mid] <;> first | (linarith [abs_nonneg z.re])
  have hbd : ∀ w ∈ T, ‖deriv F w‖ ≤ Real.exp (K * (size z + |Real.log (depth z)|)) := by
    intro w hw
    have hwS := hTS hw
    have hpw : 0 < ‖deriv F w‖ :=
      norm_pos_iff.2 (deriv_ne_zero_of_injOn isOpen_strip hd hinj hwS)
    rw [← Real.log_le_iff_le_exp hpw]
    refine (le_abs_self _).trans ((hK w hwS).trans (mul_le_mul_of_nonneg_left ?_ hK0))
    rw [hT, Complex.mem_reProdIm] at hw
    have a1 : size w ≤ size z := by
      unfold size; linarith [abs_le.2 hw.1]
    have a2 : depth z ≤ depth w := le_min hδ1 (le_min hw.2.1 (by linarith [hw.2.2]))
    have a3 := Real.log_le_log hδ a2
    rw [abs_of_nonpos (Real.log_nonpos hδ.le hδ1),
      abs_of_nonpos (Real.log_nonpos (depth_pos hwS).le (depth_le_one w))]
    linarith
  have h := hconv.norm_image_sub_le_of_norm_deriv_le
    (fun w hw => hd.differentiableAt (isOpen_strip.mem_nhds (hTS hw))) hbd h0T hzT
  have hlen : ‖z - mid 0‖ ≤ Real.exp (size z + |Real.log (depth z)|) := by
    have a1 := Complex.norm_le_abs_re_add_abs_im (z - mid 0)
    have a2 : |(z - mid 0).im| ≤ 2 := by
      rw [abs_le]; simp only [Complex.sub_im, mid]
      constructor <;> linarith [hz.1, hz.2]
    have a3 : (z - mid 0).re = z.re := by simp [mid]
    rw [a3] at a1
    have a4 := Real.add_one_le_exp (size z + |Real.log (depth z)|)
    have a5 := abs_nonneg (Real.log (depth z))
    have a6 : size z = 1 + |z.re| := rfl
    linarith
  have h6 : ‖F z‖ ≤ ‖F (mid 0)‖ + ‖F z - F (mid 0)‖ := by
    have := norm_add_le (F (mid 0)) (F z - F (mid 0)); simpa using this
  have h7 : Real.exp (K * (size z + |Real.log (depth z)|)) * ‖z - mid 0‖ ≤
      Real.exp ((K + 1) * (size z + |Real.log (depth z)|)) := by
    rw [add_mul, one_mul, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hlen (Real.exp_pos _).le
  linarith

/-- Koebe's quarter theorem in the strip: a point which is not the image of a point of `B(z, δ(z) t)`,
`t ≤ 1`, has distance at least `e^{−K'M} δ^{K'} t` from `F(z)`. -/
theorem le_norm_sub_of_notMem (hd : DifferentiableOn ℂ F stripArea) (hinj : InjOn F stripArea)
    {K K' : ℝ} (hK : ∀ z ∈ stripArea,
      |Real.log ‖deriv F z‖| ≤ K * (size z + |Real.log (depth z)|))
    (hK' : K + 1 - Real.log koebeCovConst ≤ K') {z p : ℂ} {t : ℝ} (hz : z ∈ stripArea)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hp : p ∉ F '' ball z (depth z * t)) :
    Real.exp (-(K' * size z)) * depth z ^ K' * t ≤ ‖F z - p‖ := by
  have hδ := depth_pos hz
  have hδ1 := depth_le_one z
  have hle : depth z * t ≤ depth z := mul_le_of_le_one_right hδ.le ht1
  have hB : ball z (depth z * t) ⊆ stripArea :=
    ball_subset_strip (hle.trans (depth_le_im z)) (hle.trans (depth_le_sub z))
  have h1 : koebeCovConst * (depth z * t) * ‖deriv F z‖ ≤ ‖F z - p‖ := by
    by_contra hlt
    refine hp (ball_subset_image_koebe (hd.mono hB) (hinj.mono hB) ?_)
    rw [mem_ball, dist_comm, dist_eq_norm]
    exact not_le.1 hlt
  refine le_trans ?_ h1
  have hκ := koebeCovConst_pos
  have hpz : 0 < ‖deriv F z‖ := norm_pos_iff.2 (deriv_ne_zero_of_injOn isOpen_strip hd hinj hz)
  have h2 : Real.exp (-(K' * size z)) * depth z ^ K' ≤ koebeCovConst * depth z * ‖deriv F z‖ := by
    rw [Real.rpow_def_of_pos hδ, ← Real.exp_add, ← Real.le_log_iff_exp_le (by positivity),
      Real.log_mul (by positivity) hpz.ne', Real.log_mul hκ.ne' hδ.ne']
    have a1 := (abs_le.1 (hK z hz)).1
    have hl : Real.log (depth z) ≤ 0 := Real.log_nonpos hδ.le hδ1
    rw [abs_of_nonpos hl] at a1
    have hM := one_le_size z
    have hκ1 : Real.log koebeCovConst ≤ 0 :=
      Real.log_nonpos hκ.le (by norm_num [koebeCovConst])
    have b1 := mul_le_mul_of_nonneg_right hK' (zero_le_one.trans hM)
    have b2 := mul_le_mul_of_nonneg_right hK' (neg_nonneg.2 hl)
    have b3 := mul_le_mul_of_nonneg_left hM (neg_nonneg.2 hκ1)
    have b4 := mul_nonneg (neg_nonneg.2 hκ1) (neg_nonneg.2 hl)
    nlinarith
  calc _ ≤ koebeCovConst * depth z * ‖deriv F z‖ * t := mul_le_mul_of_nonneg_right h2 ht
    _ = _ := by ring

end MoT.S06O1
