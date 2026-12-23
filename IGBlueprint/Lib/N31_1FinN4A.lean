import IGBlueprint.Lib.N31_1FinT2

/-!
# Node 31.1, piece N4a: Borel-Cantelli over the dyadic points

`hubOfCore`: by the core estimate and the invariance of the joining events, almost surely every late dyadic point is joined
to a point of the level before it in a small disc. For `x` in the level `l + 1` the picture is scaled by `s ^ l` with
`s ^ 2 = 1 / 2`. In this scale the points of the level `l` are `s ^ l`-dense, so the core estimate with the power 5 gives
the chance `K * s ^ (5 l)` that `x` fails. There are at most `(4 N + 1) ^ 2 * 4 ^ l` points `x`, and `4 * s ^ 4 = 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin

/-- The dyadic point with the numerators `p`. -/
def dy (l : ℕ) (p : ℤ × ℤ) : ℂ := ((p.1 : ℂ) + p.2 * Complex.I) / 2 ^ l

theorem dy_mem (l : ℕ) (p : ℤ × ℤ) : dy l p ∈ mesh l := ⟨p.1, p.2, rfl⟩

theorem Joined.mono {x y : ℝ → ℂ} {S S' : Set ℂ} (h : Joined x y S) (hS : S ⊆ S') : Joined x y S' := by
  obtain ⟨s, t, h1, h2, h3⟩ := h
  exact ⟨s, t, h1, fun r hr => hS (h2 r hr), fun r hr => hS (h3 r hr)⟩

theorem dy_parts (l : ℕ) (p : ℤ × ℤ) : (dy l p).re = p.1 / 2 ^ l ∧ (dy l p).im = p.2 / 2 ^ l := by
  have h : dy l p = ((((p.1 : ℝ) / 2 ^ l : ℝ)) : ℂ) + (((p.2 : ℝ) / 2 ^ l : ℝ) : ℂ) * Complex.I := by
    unfold dy; push_cast; ring
  rw [h]
  generalize (p.1 : ℝ) / 2 ^ l = u
  generalize (p.2 : ℝ) / 2 ^ l = v
  constructor <;> simp

/-- The points of the level `l` are `2 ^ (-l)`-dense. -/
theorem dy_dense (l : ℕ) (z : ℂ) : ∃ p, ‖dy l p - z‖ ≤ (1 / 2) ^ l := by
  have h2 : (0 : ℝ) < 2 ^ l := by positivity
  have key : ∀ t : ℝ, |(round (t * 2 ^ l) : ℝ) / 2 ^ l - t| ≤ 1 / 2 * (1 / 2) ^ l := fun t => by
    have h3 := abs_sub_round (t * 2 ^ l)
    rw [abs_sub_comm] at h3
    have h4 : (round (t * 2 ^ l) : ℝ) / 2 ^ l - t = ((round (t * 2 ^ l) : ℝ) - t * 2 ^ l) / 2 ^ l := by
      field_simp
    rw [h4, abs_div, abs_of_pos h2, one_div_pow, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right h3 h2.le
  refine ⟨(round (z.re * 2 ^ l), round (z.im * 2 ^ l)), (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  obtain ⟨h3, h4⟩ := dy_parts l (round (z.re * 2 ^ l), round (z.im * 2 ^ l))
  rw [Complex.sub_re, Complex.sub_im, h3, h4]
  have h5 := key z.re
  have h6 := key z.im
  linarith

/-- The numerators of the points of the level `l + 1` in the disc of radius `N`. -/
def box (N l : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-((N : ℤ) * 2 ^ (l + 1))) (N * 2 ^ (l + 1)) ×ˢ Finset.Icc (-((N : ℤ) * 2 ^ (l + 1))) (N * 2 ^ (l + 1))

theorem card_box (N l : ℕ) : ((box N l).card : ℝ) ≤ (4 * N + 1) ^ 2 * 4 ^ l := by
  have h1 : (Finset.Icc (-((N : ℤ) * 2 ^ (l + 1))) (N * 2 ^ (l + 1))).card = 2 * (N * 2 ^ (l + 1)) + 1 := by
    rw [Int.card_Icc]
    have : (N : ℤ) * 2 ^ (l + 1) + 1 - -((N : ℤ) * 2 ^ (l + 1)) = ((2 * (N * 2 ^ (l + 1)) + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, Int.toNat_natCast]
  have h2 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ one_le_two
  have h3 : ((2 * (N * 2 ^ (l + 1)) + 1 : ℕ) : ℝ) ≤ (4 * N + 1) * 2 ^ l := by
    push_cast; rw [pow_succ]; linarith
  have h4 : (4 : ℝ) ^ l = 2 ^ l * 2 ^ l := by rw [← mul_pow]; norm_num
  unfold box
  rw [Finset.card_product, h1, Nat.cast_mul, h4]
  have h5 := mul_le_mul h3 h3 (Nat.cast_nonneg _) (by positivity : (0 : ℝ) ≤ (4 * N + 1) * 2 ^ l)
  linarith

theorem mem_box {N l : ℕ} {x : ℂ} (hx : x ∈ mesh (l + 1)) (hN : ‖x‖ ≤ N) : ∃ p ∈ box N l, x = dy (l + 1) p := by
  obtain ⟨a, b, rfl⟩ := hx
  have h2 : (0 : ℝ) < 2 ^ (l + 1) := by positivity
  obtain ⟨h3, h4⟩ := dy_parts (l + 1) (a, b)
  have key : ∀ c : ℤ, |(c : ℝ) / 2 ^ (l + 1)| ≤ N →
      c ∈ Finset.Icc (-((N : ℤ) * 2 ^ (l + 1))) (N * 2 ^ (l + 1)) := fun c hc => by
    rw [abs_div, abs_of_pos h2, div_le_iff₀ h2, abs_le] at hc
    rw [Finset.mem_Icc]
    constructor
    · have := hc.1; exact_mod_cast this
    · have := hc.2; exact_mod_cast this
  refine ⟨(a, b), Finset.mem_product.2 ⟨key a ?_, key b ?_⟩, rfl⟩
  · rw [← h3]; exact (Complex.abs_re_le_norm _).trans hN
  · rw [← h4]; exact (Complex.abs_im_le_norm _).trans hN

/-- **Piece N4a: Borel-Cantelli over the dyadic points.** -/
theorem hubOfCore : HubOfCore := by
  intro hcore hjl k hk F hF θ
  obtain ⟨C, hC, hCA⟩ := hcore hk hF θ
  obtain ⟨K, hK⟩ := hCA 5
  -- the scale
  set s : ℝ := Real.sqrt (1 / 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hss : s * s = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : s < 3 / 4 := by nlinarith
  have hs2 : s ≤ 1 := by linarith
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℤ × ℤ)
  -- one dyadic point
  let B : ℕ → ℂ → Set PlaneField := fun l x =>
    {h | ∀ n, ¬ Joined (ln F θ x h) (ln F θ (dy l (g n)) h) (closedBall x (s ^ l * C))}
  have hB : ∀ l x, plaw (sd k) (B l x) ≤ ENNReal.ofReal (|K| * (s ^ l) ^ 5) := fun l x => by
    have hr : 0 < s ^ l := pow_pos hs0 l
    have hrC : ((s ^ l : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have h1 := (hjl hk hF θ).2 x (Real.log (s ^ l)) C fun n => (dy l (g n) - x) / ((s ^ l : ℝ) : ℂ)
    rw [Real.exp_log hr] at h1
    have h2 : B l x = {h | ∀ n, ¬ Joined (ln F θ x h)
        (ln F θ (x + ((s ^ l : ℝ) : ℂ) * ((dy l (g n) - x) / ((s ^ l : ℝ) : ℂ))) h) (closedBall x (s ^ l * C))} := by
      have h3 : ∀ n, x + ((s ^ l : ℝ) : ℂ) * ((dy l (g n) - x) / ((s ^ l : ℝ) : ℂ)) = dy l (g n) := fun n => by
        rw [mul_div_cancel₀ _ hrC]; ring
      simp only [h3]; rfl
    rw [h2, h1]
    refine (hK (s ^ l) hr (pow_le_one₀ hs0.le hs2) _ fun p _ => ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)))
    obtain ⟨q, hq⟩ := dy_dense l (x + ((s ^ l : ℝ) : ℂ) * p)
    obtain ⟨n, rfl⟩ := hg q
    refine ⟨n, ?_⟩
    have h4 : (dy l (g n) - x) / ((s ^ l : ℝ) : ℂ) - p = (dy l (g n) - (x + ((s ^ l : ℝ) : ℂ) * p)) / ((s ^ l : ℝ) : ℂ) := by
      field_simp; ring
    rw [h4, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_iff₀ hr, ← mul_pow, hss]
    exact hq
  -- all points of a level
  let W : ℕ → ℕ → Set PlaneField := fun N l => ⋃ p ∈ box N l, B l (dy (l + 1) p)
  have hW : ∀ N l, plaw (sd k) (W N l) ≤ ENNReal.ofReal ((4 * N + 1) ^ 2 * |K| * s ^ l) := fun N l => by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun p _ => hB l _).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (card_box N l) (by positivity)).trans (le_of_eq ?_))
    have h1 : (4 : ℝ) ^ l * (s ^ l) ^ 4 = 1 := by
      rw [← pow_mul, mul_comm l 4, pow_mul, ← mul_pow, show (4 : ℝ) * s ^ 4 = 4 * (s * s) * (s * s) by ring, hss]
      norm_num
    linear_combination ((4 * N + 1) ^ 2 * |K| * s ^ l) * h1
  have hBC : ∀ N : ℕ, ∀ᵐ h ∂plaw (sd k), ∀ᶠ l in atTop, h ∉ W N l := fun N => by
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (hW N)))
    exact ((summable_geometric_of_lt_one hs0.le (by linarith)).mul_left _).tsum_ofReal_ne_top
  -- the discs shrink
  have hball : ∀ᶠ l : ℕ in atTop, s ^ l * C ≤ (3 / 4 : ℝ) ^ l := by
    have h1 : Tendsto (fun l : ℕ => (s / (3 / 4)) ^ l * C) atTop (𝓝 (0 * C)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by rw [div_lt_one (by norm_num)]; exact hs1)).mul_const C
    rw [zero_mul] at h1
    filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with l hl
    have h2 : (0 : ℝ) < (3 / 4) ^ l := by positivity
    rw [div_pow, div_mul_eq_mul_div, div_lt_one h2] at hl
    exact hl.le
  filter_upwards [ae_all_iff.2 hBC] with h hh
  refine ⟨3 / 4, by norm_num, by norm_num, fun N => ?_⟩
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.1 ((hh N).and hball)
  refine ⟨l₀, fun l hl x hx hxN => ?_⟩
  obtain ⟨h1, h2⟩ := hl₀ l hl
  obtain ⟨p, hp, rfl⟩ := mem_box hx hxN
  have h3 : h ∉ B l (dy (l + 1) p) := fun h4 => h1 (mem_iUnion₂.2 ⟨p, hp, h4⟩)
  obtain ⟨n, hn⟩ : ∃ n, Joined (ln F θ (dy (l + 1) p) h) (ln F θ (dy l (g n)) h)
      (closedBall (dy (l + 1) p) (s ^ l * C)) := by
    by_contra h4
    exact h3 fun n hn => h4 ⟨n, hn⟩
  exact ⟨_, dy_mem l (g n), hn.mono (closedBall_subset_closedBall h2)⟩

end IGBlueprint.Lib.N31_1Fin
