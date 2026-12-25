import MoT.S03A6AB

/-!
# 3.A6a, part F: the boxes at the edge

The boxes at height comparable to `r = δ 2^{-j}` over an interval of the edge, `O(1/r)` of them, cover the neighbourhood of a point of the edge.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A6A

open MoT.Anc MoT.S03A1B MoT.S03F1 MoT.S03A5

variable {U : Window} {γ p : ℝ} {g : ℂ → ℂ → ℝ}

theorem sy_bdd {A : Set ℂ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ z ∈ A, ∀ w ∈ A, |g z w| ≤ M) {z w : ℂ} (hz : z ∈ A) (hw : w ∈ A) : |sy U g z w| ≤ M := by
  classical
  unfold sy
  split_ifs
  · have a1 := abs_le.1 (h z hz w hw)
    have a2 := abs_le.1 (h w hw z hz)
    exact abs_le.2 ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
  · simpa using hM

theorem bdd2 {A K : Set ℂ} (hg : Cont2 g A) (hK : IsCompact K) (hKA : K ⊆ A) : ∃ M, 0 ≤ M ∧ ∀ z ∈ K, ∀ w ∈ K, |g z w| ≤ M := by
  obtain ⟨M, hM⟩ := (hK.prod hK).exists_bound_of_continuousOn (hg.mono (prod_mono hKA hKA))
  exact ⟨max M 0, le_max_right _ _, fun z hz w hw => (hM (z, w) ⟨hz, hw⟩).trans (le_max_left _ _)⟩

/-- If the distances to the reflected points are between `a` and `A`, the ball is a box. -/
theorem box_of {z₀ : ℂ} {ρ a A M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hsub : Metric.closedBall z₀ (2 * Real.exp (-ρ)) ⊆ points U)
    (hg : ∀ z ∈ Metric.closedBall z₀ (2 * Real.exp (-ρ)), ∀ w ∈ Metric.closedBall z₀ (2 * Real.exp (-ρ)), |g z w| ≤ M)
    (hd : ∀ z ∈ Metric.closedBall z₀ (2 * Real.exp (-ρ)), ∀ w ∈ Metric.closedBall z₀ (2 * Real.exp (-ρ)),
      a * Real.exp (-ρ) ≤ ‖z - star w‖ ∧ ‖z - star w‖ ≤ A * Real.exp (-ρ)) : Box U g z₀ ρ (|Real.log a| + |Real.log A| + M) := by
  refine ⟨hsub, fun z hz w hw => ?_⟩
  obtain ⟨d1, d2⟩ := hd z hz w hw
  have hr := Real.exp_pos (-ρ)
  have h1 : 0 < a * Real.exp (-ρ) := by positivity
  have hA : 0 < A := by
    by_contra h
    nlinarith [not_lt.1 h]
  have l1 := Real.log_le_log h1 d1
  have l2 := Real.log_le_log (h1.trans_le d1) d2
  rw [Real.log_mul ha.ne' hr.ne', Real.log_exp] at l1
  rw [Real.log_mul hA.ne' hr.ne', Real.log_exp] at l2
  have s1 := abs_le.1 (sy_bdd (U := U) hM hg hz hw)
  exact abs_le.2 ⟨by linarith [s1.1, le_abs_self (Real.log A), abs_nonneg (Real.log a)], by linarith [s1.2, neg_abs_le (Real.log a), abs_nonneg (Real.log A)]⟩

/-- `f(p) - 1 = -(k p - 2)(p - 1/2) > 0`. -/
theorem fexp_gt {k : ℝ} (hk : k = γ ^ 2) (hk0 : 0 < k) (h1 : 1 / 2 < p) (h2 : p < 2 / k) : 1 < fexp γ p := by
  have h3 : k * p < 2 := by rw [lt_div_iff₀ hk0] at h2; linarith
  have : fexp γ p - 1 = (2 - k * p) * (p - 1 / 2) := by unfold fexp; rw [← hk]; ring
  have : 0 < (2 - k * p) * (p - 1 / 2) := mul_pos (by linarith) (by linarith)
  linarith

/-- **The boxes at a point of the edge.** -/
theorem edge_boxes {J : Set ℝ} (hJ : FlatEdge U J) (hg' : Cont2 g (points U ∪ onLine J)) {x : ℝ} (hx : x ∈ J) :
    ∃ δ > 0, ∃ (M : ℝ) (c : ℕ → ℤ → ℂ), (∀ j, ∀ m ∈ ix j, Box U g (c j m) (-Real.log (bx δ j)) M) ∧
      Metric.ball (x : ℂ) δ ∩ points U ⊆ ⋃ j, ⋃ m ∈ ix j, Metric.ball (c j m) (bx δ j) := by
  obtain ⟨r₁, hr₁, hU⟩ := hJ.2 x hx
  obtain ⟨r₂, hr₂, hJ2⟩ := Metric.isOpen_iff.1 hJ.1 x hx
  set δ := min r₁ r₂ / 20 with hδ
  have hδ0 : 0 < δ := by positivity
  have d1 : 20 * δ ≤ r₁ := by rw [hδ]; linarith [min_le_left r₁ r₂]
  have d2 : 20 * δ ≤ r₂ := by rw [hδ]; linarith [min_le_right r₁ r₂]
  have inU : ∀ z : ℂ, ‖z - x‖ ≤ 10 * δ → 0 < z.im → z ∈ points U := fun z hz hi => by
    have : z ∈ points U ∩ Metric.ball (x : ℂ) r₁ := by
      rw [hU]; exact ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith, hi⟩
    exact this.1
  -- the rest of the kernel is bounded up to the edge
  obtain ⟨M, hM, hb⟩ := bdd2 hg' ((isCompact_closedBall (x : ℂ) (10 * δ)).inter_right (isClosed_le continuous_const Complex.continuous_im : IsClosed {z : ℂ | 0 ≤ z.im}))
    fun z hz => by
      have hz1 : ‖z - x‖ ≤ 10 * δ := by simpa [dist_eq_norm] using hz.1
      rcases (show 0 ≤ z.im from hz.2).eq_or_lt with h | h
      · right
        refine ⟨z.re, hJ2 ?_, Complex.ext rfl (by simpa using h)⟩
        have := Complex.abs_re_le_norm (z - x)
        rw [Complex.sub_re, Complex.ofReal_re] at this
        rw [Metric.mem_ball, Real.dist_eq]; linarith
      · exact Or.inl (inU z hz1 h)
  -- the boxes
  set r : ℕ → ℝ := bx δ with hr
  have r0 : ∀ j, 0 < r j := fun j => by rw [hr]; unfold bx; positivity
  have r1 : ∀ j, (2 : ℝ) ^ j * r j = δ := fun j => by rw [hr]; simp only [bx, one_div, inv_pow]; field_simp
  have rle : ∀ j, r j ≤ δ := fun j => mul_le_of_le_one_right hδ0.le (pow_le_one₀ (by norm_num) (by norm_num))
  have e : ∀ j, Real.exp (-(-Real.log (r j))) = r j := fun j => by rw [neg_neg, Real.exp_log (r0 j)]
  set c : ℕ → ℤ → ℂ := fun j m => ⟨x + m * r j, 5 / 2 * r j⟩ with hc
  have hB : ∀ j, ∀ m ∈ ix j, Box U g (c j m) (-Real.log (r j)) (|Real.log 1| + |Real.log 13| + M) := by
    intro j m hm
    have hrj := r0 j
    have hm' : |(m : ℝ)| ≤ 2 ^ j + 1 := by
      have := Finset.mem_Icc.1 hm
      rw [abs_le]; exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    have loc : ∀ z ∈ Metric.closedBall (c j m) (2 * r j), r j / 2 ≤ z.im ∧ z.im ≤ 9 / 2 * r j ∧ |z.re - (x + m * r j)| ≤ 2 * r j ∧
        ‖z - x‖ ≤ 10 * δ := fun z hz => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have a1 := abs_le.1 ((Complex.abs_im_le_norm _).trans hz)
      have a2 := (Complex.abs_re_le_norm _).trans hz
      rw [Complex.sub_im] at a1
      rw [Complex.sub_re] at a2
      change -(2 * r j) ≤ z.im - 5 / 2 * r j ∧ z.im - 5 / 2 * r j ≤ 2 * r j at a1
      change |z.re - (x + m * r j)| ≤ 2 * r j at a2
      refine ⟨by linarith [a1.1], by linarith [a1.2], a2, ?_⟩
      have b1 : |z.re - x| ≤ 4 * δ := by
        have b2 : |(m : ℝ) * r j| ≤ (2 ^ j + 1) * r j := by
          rw [abs_mul, abs_of_pos hrj]; exact mul_le_mul_of_nonneg_right hm' hrj.le
        have b3 := abs_add_le (z.re - (x + m * r j)) (m * r j)
        rw [show z.re - (x + m * r j) + m * r j = z.re - x by ring] at b3
        nlinarith [r1 j, rle j]
      have b4 := Complex.norm_le_abs_re_add_abs_im (z - x)
      rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, abs_of_pos (show 0 < z.im by linarith [a1.1])] at b4
      linarith [a1.2, rle j]
    refine box_of one_pos hM ?_ ?_ ?_ <;> rw [e]
    · exact fun z hz => inU z (loc z hz).2.2.2 (by linarith [(loc z hz).1])
    · intro z hz w hw
      have k : ∀ z ∈ Metric.closedBall (c j m) (2 * r j), z ∈ Metric.closedBall (x : ℂ) (10 * δ) ∩ {z : ℂ | 0 ≤ z.im} := fun z hz =>
        ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact (loc z hz).2.2.2, by show 0 ≤ z.im; linarith [(loc z hz).1]⟩
      exact hb z (k z hz) w (k w hw)
    · intro z hz w hw
      obtain ⟨a1, a2, a3, -⟩ := loc z hz
      obtain ⟨b1, b2, b3, -⟩ := loc w hw
      have e3 : (z - star w).im = z.im + w.im := by simp
      have e4 : (z - star w).re = z.re - w.re := by simp
      constructor
      · have := (le_abs_self _).trans (Complex.abs_im_le_norm (z - star w))
        rw [e3] at this; linarith
      · have := Complex.norm_le_abs_re_add_abs_im (z - star w)
        rw [e3, e4, abs_of_pos (show 0 < z.im + w.im by linarith)] at this
        have k1 := abs_le.1 a3
        have k2 := abs_le.1 b3
        have k3 : |z.re - w.re| ≤ 4 * r j := abs_le.2 ⟨by linarith, by linarith⟩
        linarith
  -- the cover
  have cover : Metric.ball (x : ℂ) δ ∩ points U ⊆ ⋃ j, ⋃ m ∈ ix j, Metric.ball (c j m) (r j) := by
    rintro z ⟨hz, hzU⟩
    have hzim : 0 < z.im := by
      have : z ∈ points U ∩ Metric.ball (x : ℂ) r₁ := ⟨hzU, Metric.ball_subset_ball (by linarith) hz⟩
      rw [hU] at this; exact this.2
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have z1 := (Complex.abs_re_le_norm _).trans hz.le
    have z2 := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hz.le)
    rw [Complex.sub_re, Complex.ofReal_re] at z1
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at z2
    obtain ⟨j, j1, j2⟩ := exists_nat_pow_near_of_lt_one (x := z.im / (10 / 3 * δ)) (y := (1 / 2 : ℝ)) (by positivity)
      ((div_le_one (by positivity)).2 (by linarith)) (by norm_num) (by norm_num)
    rw [lt_div_iff₀ (by positivity), pow_succ] at j1
    rw [div_le_iff₀ (by positivity)] at j2
    have hrj := r0 j
    have hrd : r j = δ * (1 / 2) ^ j := rfl
    have j1' : 5 / 3 * r j < z.im := by rw [hrd]; linarith
    have j2' : z.im ≤ 10 / 3 * r j := by rw [hrd]; linarith
    set m := round ((z.re - x) / r j) with hm
    have m1 : |z.re - x - m * r j| ≤ r j / 2 := by
      have := abs_sub_round ((z.re - x) / r j)
      have e1 : z.re - x - m * r j = ((z.re - x) / r j - m) * r j := by field_simp
      rw [e1, abs_mul, abs_of_pos hrj]
      nlinarith
    have m2 : |(m : ℝ)| < 2 ^ j + 2 := by
      have a1 : |(m : ℝ) * r j| ≤ δ + r j / 2 := by
        have := abs_sub (z.re - x) (z.re - x - m * r j)
        rw [show z.re - x - (z.re - x - m * r j) = m * r j by ring] at this
        linarith
      rw [abs_mul, abs_of_pos hrj, ← r1 j] at a1
      have a2 : |(m : ℝ)| * r j < (2 ^ j + 2) * r j := by linarith
      exact lt_of_mul_lt_mul_right a2 hrj.le
    refine mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨m, ?_, ?_⟩⟩
    · have m3 := abs_lt.1 m2
      have n1 : -((2 : ℤ) ^ j + 2) < m := by exact_mod_cast m3.1
      have n2 : m < (2 : ℤ) ^ j + 2 := by exact_mod_cast m3.2
      exact Finset.mem_Icc.2 ⟨by linarith, by linarith⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have e1 : ‖z - c j m‖ ^ 2 = (z.re - (x + m * r j)) ^ 2 + (z.im - 5 / 2 * r j) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change (z.re - (x + m * r j)) * (z.re - (x + m * r j)) + (z.im - 5 / 2 * r j) * (z.im - 5 / 2 * r j) = _
        ring
      have e2 : (z.re - (x + m * r j)) ^ 2 ≤ (r j / 2) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 m1).1]) (by linarith [(abs_le.1 m1).2])
      have e3 : (z.im - 5 / 2 * r j) ^ 2 ≤ (5 / 6 * r j) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      exact lt_of_pow_lt_pow_left₀ 2 hrj.le (by rw [e1]; nlinarith [mul_pos hrj hrj])
  exact ⟨δ, hδ0, _, c, hB, cover⟩

end MoT.S03A6A
