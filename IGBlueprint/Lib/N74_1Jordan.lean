import IGBlueprint.Lib.N74_1Sph
import IGBlueprint.Lib.N74_1Cross
import InteractingSLE.Spec.Sec7.InteractionLens

/-!
# Node 74.1: the crosscut contradiction

The topological part of the uniform gap (IG.tex, proof of the derivative at the seed: "Close by the
short subarc between its ends, possibly a point. The two crosscut components are on opposite sides
of this small Jordan curve since the arc has empty interior. Thus the one away from the normalizing
point shrinks uniformly.").

`crosscut_contra`: for an exterior map `F` of a plane arc `K`, a concentric crosscut
`cc o r θ = o (1 - r e^{iθ})` around the seed access `o` whose image is short, and short subarcs of
`K` between close points, every point reached by the side of the crosscut containing the seed has
modulus `< 1`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N74_1Jordan

open IGBlueprint IGBlueprint.Lib.CurveBorel

/-! ### Connectivity of the outer side -/

theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- A punctured disc is connected. -/
theorem isPreconnected_punctured {ρ : ℝ} (hρ : 0 < ρ) :
    IsPreconnected (ball (0 : ℂ) ρ \ {0}) := by
  have hconn : IsConnected ((sphere (0 : ℂ) 1) ×ˢ (Ioo 0 ρ)) :=
    (isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0
      zero_le_one).prod (isConnected_Ioo hρ)
  have hset : ball (0 : ℂ) ρ \ {0} =
      (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) '' ((sphere (0 : ℂ) 1) ×ˢ (Ioo 0 ρ)) := by
    ext x
    simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff, mem_image, mem_prod,
      mem_sphere_zero_iff_norm, mem_Ioo, Prod.exists]
    constructor
    · rintro ⟨hx, hx0⟩
      have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      refine ⟨x / (‖x‖ : ℂ), ‖x‖, ⟨?_, hpos, hx⟩, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_self hpos.ne']
      · have : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        field_simp
    · rintro ⟨v, s, ⟨hv, hs0, hs⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
        exact hs
      · intro h
        rcases mul_eq_zero.1 h with h | h
        · exact hs0.ne' (by exact_mod_cast h)
        · rw [h, norm_zero] at hv
          exact zero_ne_one hv
  rw [hset]
  exact (hconn.image _ (by fun_prop : Continuous fun p : ℂ × ℝ => (p.2 : ℂ) * p.1).continuousOn).isPreconnected

theorem ball_subset_outer {o : ℂ} (ho : ‖o‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    ball (0 : ℂ) (1 - r) \ {0} ⊆ (D \ closedBall o r) \ {0} := by
  rintro w ⟨hw, hw0⟩
  have hw1 := mem_ball_zero_iff.1 hw
  refine ⟨⟨?_, fun hc => ?_⟩, hw0⟩
  · show w ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff]
    linarith
  · rw [mem_closedBall, dist_eq_norm] at hc
    have := norm_sub_norm_le o w
    rw [ho, norm_sub_rev] at this
    linarith

/-- The part of the disc outside the closed ball `closedBall o r` (`‖o‖ = 1`, `r < 1/2`), with
`0` removed, is connected. -/
theorem isPreconnected_outer {o : ℂ} (ho : ‖o‖ = 1) {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) :
    IsPreconnected ((D \ closedBall o r) \ {0}) := by
  set S := (D \ closedBall o r) \ {0} with hS
  set W := D ∩ ball (-o) 1 with hWdef
  have hW : W ⊆ S := by
    rintro w ⟨hw, hw'⟩
    have h1 : ‖w + o‖ < 1 := by
      rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hw'
      exact hw'
    refine ⟨⟨hw, fun hc => ?_⟩, fun h0 => ?_⟩
    · rw [mem_closedBall, dist_eq_norm] at hc
      have : ‖(w + o) - (w - o)‖ ≤ ‖w + o‖ + ‖w - o‖ := norm_sub_le _ _
      rw [show (w + o) - (w - o) = 2 * o by ring, norm_mul, ho] at this
      norm_num at this
      linarith
    · rw [mem_singleton_iff.1 h0, zero_add, ho] at h1
      exact lt_irrefl _ h1
  have hWc : IsPreconnected W := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  set x₀ : ℂ := -o / 2 with hx₀def
  have hx₀n : ‖x₀‖ = 1 / 2 := by rw [hx₀def, norm_div, norm_neg, ho]; norm_num
  have hx₀ : x₀ ∈ W := by
    refine ⟨?_, ?_⟩
    · show x₀ ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, hx₀n]
      norm_num
    · rw [mem_ball, dist_eq_norm, sub_neg_eq_add, show x₀ + o = o / 2 by rw [hx₀def]; ring,
        norm_div, ho]
      norm_num
  refine isPreconnected_of_forall x₀ fun y hy => ?_
  obtain ⟨⟨hyD, hyB⟩, hy0⟩ := hy
  have hyD' : ‖y‖ < 1 := mem_ball_zero_iff.1 hyD
  have hyo : r < ‖y - o‖ := by
    rw [mem_closedBall, dist_eq_norm, not_le] at hyB
    exact hyB
  by_cases hy1 : ‖y‖ < 1 - r
  · set P := ball (0 : ℂ) (1 - r) \ {0}
    have hP : P ⊆ S := ball_subset_outer ho hr0.le
    have hx₀P : x₀ ∈ P := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, hx₀n]
        linarith
      · intro h
        rw [mem_singleton_iff.1 h, norm_zero] at hx₀n
        norm_num at hx₀n
    refine ⟨P ∪ W, union_subset hP hW, Or.inr hx₀, Or.inl ⟨mem_ball_zero_iff.2 hy1, hy0⟩, ?_⟩
    exact (isPreconnected_punctured (by linarith)).union x₀ hx₀P hx₀ hWc
  · push Not at hy1
    set seg := (fun s : ℝ => y + (s : ℂ) * (-o - y)) '' Ico 0 1 with hsegdef
    have hseg : seg ⊆ S := by
      rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show y + (s : ℂ) * (-o - y) ∈ ball (0 : ℂ) 1
        rw [mem_ball_zero_iff, show y + (s : ℂ) * (-o - y) = ((1 - s : ℝ) : ℂ) * y +
          (s : ℂ) * (-o) by push_cast; ring]
        calc ‖((1 - s : ℝ) : ℂ) * y + (s : ℂ) * (-o)‖
            ≤ ‖((1 - s : ℝ) : ℂ) * y‖ + ‖(s : ℂ) * (-o)‖ := norm_add_le _ _
          _ = (1 - s) * ‖y‖ + s := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_neg, ho,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0, mul_one]
          _ < 1 := by nlinarith
      · show y + (s : ℂ) * (-o - y) ∉ closedBall o r
        rw [mem_closedBall, dist_eq_norm, not_le]
        set a := y.re
        set b := y.im
        set p := o.re
        set q := o.im
        have hp : p ^ 2 + q ^ 2 = 1 := by rw [← norm_sq_eq, ho]; norm_num
        have hy2 : a ^ 2 + b ^ 2 < 1 := by
          rw [← norm_sq_eq]
          nlinarith [norm_nonneg y]
        have hyo2 : r ^ 2 < (a - p) ^ 2 + (b - q) ^ 2 := by
          have h := norm_sq_eq (y - o)
          rw [Complex.sub_re, Complex.sub_im] at h
          rw [← h]
          nlinarith [norm_nonneg (y - o)]
        set A := (a - p) ^ 2 + (b - q) ^ 2
        set Bv := a * p + b * q - 1
        have hAB : A + 2 * Bv = a ^ 2 + b ^ 2 - 1 := by
          simp only [A, Bv]
          linear_combination hp
        have hA4 : A ≤ 4 := by nlinarith [sq_nonneg (a + p), sq_nonneg (b + q)]
        have hE : ‖y + (s : ℂ) * (-o - y) - o‖ ^ 2 =
            (1 - s) ^ 2 * A - 4 * s * (1 - s) * Bv + 4 * s ^ 2 := by
          rw [norm_sq_eq]
          simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.neg_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
            Complex.neg_im, zero_mul, sub_zero, add_zero]
          simp only [A, Bv]
          linear_combination (4 * s) * hp
        have h1 : 0 ≤ s * (1 - s) * (-2 * Bv - A) :=
          mul_nonneg (mul_nonneg hs0 (by linarith)) (by linarith)
        have h2 : 0 ≤ s ^ 2 * (4 - A) := mul_nonneg (sq_nonneg s) (by linarith)
        have key : r ^ 2 < ‖y + (s : ℂ) * (-o - y) - o‖ ^ 2 := by
          rw [hE]
          nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) key
      · intro h0
        have h0' : y + (s : ℂ) * (-o - y) = 0 := h0
        have e1 : ((1 - s : ℝ) : ℂ) * y = (s : ℂ) * o := by
          push_cast
          linear_combination h0'
        have n1 : (1 - s) * ‖y‖ = s := by
          have := congrArg norm e1
          rwa [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0, ho, mul_one] at this
        have e2 : ((1 - s : ℝ) : ℂ) * (y - o) = ((1 - 2 * s : ℝ) : ℂ) * (-o) := by
          have e1c := e1
          push_cast at e1c ⊢
          linear_combination e1c
        have hs2 : s < 1 / 2 := by nlinarith
        have n2 : (1 - s) * ‖y - o‖ = 1 - 2 * s := by
          have := congrArg norm e2
          rwa [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_neg, ho,
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith),
            mul_one] at this
        have h3 : (1 - s) * (‖y - o‖ + ‖y‖ - 1) = 0 := by linear_combination n2 + n1
        rcases mul_eq_zero.1 h3 with h | h
        · linarith
        · linarith
    have hsegc : IsPreconnected seg :=
      isPreconnected_Ico.image _ (Continuous.continuousOn (by fun_prop))
    set m := y + ((3 / 4 : ℝ) : ℂ) * (-o - y) with hm
    have hmseg : m ∈ seg := ⟨3 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hmW : m ∈ W := by
      refine ⟨(hseg hmseg).1.1, ?_⟩
      rw [mem_ball, dist_eq_norm, sub_neg_eq_add, show m + o = ((1 / 4 : ℝ) : ℂ) * (y + o) by
        rw [hm]; push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      have := norm_add_le y o
      rw [ho] at this
      linarith
    refine ⟨seg ∪ W, union_subset hseg hW, Or.inr hx₀,
      Or.inl ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp⟩, hsegc.union m hmseg hmW hWc⟩

/-! ### The crosscut -/

/-- The concentric crosscut around `o`: `cc o r θ = o (1 - r e^{iθ})`. -/
def cc (o : ℂ) (r θ : ℝ) : ℂ := o * (1 - r * cis θ)

/-- Its end angle. -/
def gam (r : ℝ) : ℝ := Real.arccos (r / 2)

theorem cis_eq (θ : ℝ) : cis θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [cis, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem continuous_cc (o : ℂ) (r : ℝ) : Continuous (cc o r) := by
  unfold cc cis
  fun_prop

theorem norm_cc_sq {o : ℂ} (ho : ‖o‖ = 1) (r θ : ℝ) :
    ‖cc o r θ‖ ^ 2 = 1 - 2 * r * Real.cos θ + r ^ 2 := by
  rw [cc, norm_mul, ho, one_mul, norm_sq_eq, cis_eq]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, Complex.sub_im,
    Complex.one_im]
  linear_combination (r ^ 2) * Real.sin_sq_add_cos_sq θ

theorem norm_cc_sub {o : ℂ} (ho : ‖o‖ = 1) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖cc o r θ - o‖ = r := by
  rw [cc, show o * (1 - r * cis θ) - o = -(o * ((r : ℂ) * cis θ)) by ring, norm_neg, norm_mul, ho,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, N74_1.norm_cis]
  ring

theorem cc_ne_zero {o : ℂ} (ho : ‖o‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (θ : ℝ) :
    cc o r θ ≠ 0 := by
  intro h
  have := norm_cc_sub ho hr0 θ
  rw [h, zero_sub, norm_neg, ho] at this
  linarith

section Gam

variable {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
include hr0 hr1

theorem gam_pos : 0 < gam r := Real.arccos_pos.2 (by linarith)

omit hr1 in
theorem gam_lt : gam r < π / 2 := Real.arccos_lt_pi_div_two.2 (by linarith)

theorem cos_gam : Real.cos (gam r) = r / 2 := Real.cos_arccos (by linarith) (by linarith)

theorem cos_ge {θ : ℝ} (hθ : θ ∈ Icc (-gam r) (gam r)) : r / 2 ≤ Real.cos θ := by
  rw [← Real.cos_abs, ← cos_gam hr0 hr1]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [gam_lt hr0, Real.pi_pos])
    (abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩)

theorem cos_gt {θ : ℝ} (hθ : θ ∈ Ioo (-gam r) (gam r)) : r / 2 < Real.cos θ := by
  rw [← Real.cos_abs, ← cos_gam hr0 hr1]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [gam_lt hr0, Real.pi_pos])
    (abs_lt.2 ⟨by linarith [hθ.1], hθ.2⟩)

theorem mem_Icc_of {θ : ℝ} (hθπ : |θ| ≤ π) (h : r / 2 ≤ Real.cos θ) :
    θ ∈ Icc (-gam r) (gam r) := by
  have : |θ| ≤ gam r := by
    by_contra hlt
    push Not at hlt
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (gam_pos hr0 hr1).le hθπ hlt
    rw [Real.cos_abs, cos_gam hr0 hr1] at this
    linarith
  exact ⟨by linarith [neg_abs_le θ], le_trans (le_abs_self θ) this⟩

theorem mem_Ioo_of {θ : ℝ} (hθπ : |θ| ≤ π) (h : r / 2 < Real.cos θ) :
    θ ∈ Ioo (-gam r) (gam r) := by
  have : |θ| < gam r := by
    by_contra hlt
    push Not at hlt
    have := Real.cos_le_cos_of_nonneg_of_le_pi (gam_pos hr0 hr1).le hθπ hlt
    rw [Real.cos_abs, cos_gam hr0 hr1] at this
    linarith
  exact ⟨by linarith [neg_abs_le θ], lt_of_le_of_lt (le_abs_self θ) this⟩

variable {o : ℂ} (ho : ‖o‖ = 1)
include ho

theorem norm_cc_le {θ : ℝ} (hθ : θ ∈ Icc (-gam r) (gam r)) : ‖cc o r θ‖ ≤ 1 := by
  have h := norm_cc_sq ho r θ
  have := cos_ge hr0 hr1 hθ
  nlinarith [norm_nonneg (cc o r θ)]

theorem cc_mem_D {θ : ℝ} (hθ : θ ∈ Ioo (-gam r) (gam r)) : cc o r θ ∈ D := by
  show _ ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff]
  have h := norm_cc_sq ho r θ
  have := cos_gt hr0 hr1 hθ
  nlinarith [norm_nonneg (cc o r θ)]

theorem norm_cc_end : ‖cc o r (-gam r)‖ = 1 ∧ ‖cc o r (gam r)‖ = 1 := by
  have h1 := norm_cc_sq ho r (-gam r)
  have h2 := norm_cc_sq ho r (gam r)
  rw [Real.cos_neg, cos_gam hr0 hr1] at h1
  rw [cos_gam hr0 hr1] at h2
  constructor
  · nlinarith [norm_nonneg (cc o r (-gam r))]
  · nlinarith [norm_nonneg (cc o r (gam r))]

theorem exists_cc {z : ℂ} (hz : ‖z - o‖ = r) (hz1 : ‖z‖ ≤ 1) :
    ∃ θ ∈ Icc (-gam r) (gam r), z = cc o r θ ∧ (‖z‖ < 1 → θ ∈ Ioo (-gam r) (gam r)) := by
  have ho0 : o ≠ 0 := fun h => by rw [h, norm_zero] at ho; exact zero_ne_one ho
  have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  set w := (o - z) / (o * r) with hw
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_div, norm_mul, ho, one_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      norm_sub_rev, hz, div_self hr0.ne']
  have hcis : cis (Complex.arg w) = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [hwn, Complex.ofReal_one, one_mul] at this
    exact this
  have hzcc : z = cc o r (Complex.arg w) := by
    rw [cc, hcis, hw]
    field_simp
    ring
  have hsq := norm_cc_sq ho r (Complex.arg w)
  rw [← hzcc] at hsq
  refine ⟨_, mem_Icc_of hr0 hr1 (Complex.abs_arg_le_pi w) ?_, hzcc, fun hlt => ?_⟩
  · nlinarith [norm_nonneg z]
  · exact mem_Ioo_of hr0 hr1 (Complex.abs_arg_le_pi w) (by nlinarith [norm_nonneg z])

omit hr1 in
theorem cc_injOn : InjOn (cc o r) (Icc (-gam r) (gam r)) := by
  intro θ hθ θ' hθ' h
  have ho0 : o ≠ 0 := fun h => by rw [h, norm_zero] at ho; exact zero_ne_one ho
  have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have h1 : cis θ = cis θ' := by
    have h2 : o * (r * cis θ) = o * (r * cis θ') := by
      have : o * (1 - r * cis θ) = o * (1 - r * cis θ') := h
      linear_combination -this
    exact mul_left_cancel₀ hr0' (mul_left_cancel₀ ho0 h2)
  have hπ : ∀ t ∈ Icc (-gam r) (gam r), t ∈ Ioc (-π) π := fun t ht =>
    ⟨by linarith [ht.1, gam_lt hr0, Real.pi_pos], by linarith [ht.2, gam_lt hr0, Real.pi_pos]⟩
  have e : ∀ t : ℝ, cis t = Complex.cos t + Complex.sin t * Complex.I := fun t => by
    rw [cis, Complex.exp_mul_I]
  have h3 := congrArg Complex.arg h1
  rwa [e, e, Complex.arg_cos_add_sin_mul_I (hπ θ hθ), Complex.arg_cos_add_sin_mul_I (hπ θ' hθ')]
    at h3

end Gam

/-! ### A loop is a Jordan curve -/

theorem jordan_of_loop {u : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1)) (hi : InjOn u (Ico 0 1))
    (h01 : u 0 = u 1) : LQGMetric.JordanMap.IsJordanCurve (u '' Icc 0 1) := by
  set u₁ : ℝ → ℂ := fun t => u (t / 2)
  set u₂ : ℝ → ℂ := fun t => u (1 - t / 2)
  have hm1 : MapsTo (fun t : ℝ => t / 2) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hm2 : MapsTo (fun t : ℝ => 1 - t / 2) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hc1 : ContinuousOn u₁ (Icc 0 1) := hu.comp (by fun_prop) hm1
  have hc2 : ContinuousOn u₂ (Icc 0 1) := hu.comp (by fun_prop) hm2
  have hi1 : InjOn u₁ (Icc 0 1) := by
    intro a ha b hb h
    have := hi ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩ h
    linarith
  have hi2 : InjOn u₂ (Icc 0 1) := by
    intro a ha b hb h
    have h' : u (1 - a / 2) = u (1 - b / 2) := h
    rcases ha.1.lt_or_eq with ha0 | ha0 <;> rcases hb.1.lt_or_eq with hb0 | hb0
    · have := hi ⟨by linarith [ha.2], by linarith⟩ ⟨by linarith [hb.2], by linarith⟩ h'
      linarith
    · rw [← hb0, zero_div, sub_zero, ← h01] at h'
      have := hi ⟨by linarith [ha.2], by linarith⟩ ⟨le_rfl, zero_lt_one⟩ h'
      linarith [ha.2]
    · rw [← ha0, zero_div, sub_zero, ← h01] at h'
      have := hi ⟨le_rfl, zero_lt_one⟩ ⟨by linarith [hb.2], by linarith⟩ h'
      linarith [hb.2]
    · rw [← ha0, ← hb0]
  have hint : u₁ '' Icc 0 1 ∩ u₂ '' Icc 0 1 ⊆ {u₁ 0, u₁ 1} := by
    rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    have hab' : u (1 - b / 2) = u (a / 2) := hab
    rcases hb.1.lt_or_eq with hb0 | hb0
    · have := hi ⟨by linarith [hb.2], by linarith⟩ ⟨by linarith [ha.1], by linarith [ha.2]⟩ hab'
      have ha1 : a = 1 := by linarith [ha.2, hb.2]
      right
      rw [ha1]
      exact mem_singleton _
    · left
      show u (a / 2) = u (0 / 2)
      rw [← hab', ← hb0, zero_div, sub_zero, h01]
  have hJ := InteractingSLE.Sec7.isJordanCurve_image_union hc1 hc2 hi1 hi2
    (by show u (0 / 2) = u (1 - 0 / 2); rw [zero_div, sub_zero, h01])
    (by show u (1 / 2) = u (1 - 1 / 2); norm_num) hint
  have himg : u₁ '' Icc 0 1 ∪ u₂ '' Icc 0 1 = u '' Icc 0 1 := by
    apply Subset.antisymm
    · rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact mem_image_of_mem u (hm1 ht)
      · exact mem_image_of_mem u (hm2 ht)
    · rintro _ ⟨s, hs, rfl⟩
      by_cases h : s ≤ 1 / 2
      · exact Or.inl ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, by simp only [u₁]; ring_nf⟩
      · push Not at h
        refine Or.inr ⟨2 - 2 * s, ⟨by linarith [hs.2], by linarith⟩, ?_⟩
        simp only [u₂]
        ring_nf
  rwa [himg] at hJ

/-! ### Euclidean distance from spherical distance -/

theorem sdist_nonneg (x y : Sph) : 0 ≤ sdist x y :=
  le_trans (by linarith [sarg_nonneg x y]) (two_sarg_le_sdist x y)

theorem euclid {R₀ δ : ℝ} (hR₀ : 0 ≤ R₀) {q x : ℂ} (hx : ‖x‖ ≤ R₀)
    (hd : sdist (pt q) (pt x) ≤ δ) (hδ : (1 + R₀) * δ ≤ 1 / 2) :
    ‖q - x‖ ≤ 2 * (1 + R₀) ^ 2 * δ := by
  have h1 := N74_1Prefix.norm_sub_le_sdist q x
  have hδ0 : 0 ≤ δ := (sdist_nonneg _ _).trans hd
  have h2 : ‖q - x‖ ≤ (1 + ‖q‖) * (1 + R₀) * δ := by
    refine h1.trans ?_
    have := norm_nonneg q
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hd
      (sdist_nonneg _ _) (by positivity)
  have h3 : ‖q‖ ≤ ‖x‖ + ‖q - x‖ := by
    have := norm_sub_norm_le q x
    linarith
  have h5 : (1 + ‖q‖) * ((1 + R₀) * δ) ≤ (1 + ‖q‖) * (1 / 2) :=
    mul_le_mul_of_nonneg_left hδ (by positivity)
  have h4 : ‖q‖ ≤ 2 * R₀ + 1 := by nlinarith
  calc ‖q - x‖ ≤ (1 + ‖q‖) * (1 + R₀) * δ := h2
    _ ≤ (2 * (1 + R₀)) * (1 + R₀) * δ := by gcongr; linarith
    _ = 2 * (1 + R₀) ^ 2 * δ := by ring

/-! ### The contradiction -/

/-- **The crosscut contradiction**: the side of the seed only reaches points of modulus `< 1`. -/
theorem crosscut_contra {K : Set ℂ} {F : SphereMap} (hF : reciprocalDisk K 0 F)
    (h0 : (0 : ℂ) ∈ K) (hU : unboundedComp K = (pt '' K)ᶜ) (hint : interior K = ∅) {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀) (hKR : K ⊆ closedBall 0 R₀) {o : ℂ} (ho : ‖o‖ = 1) (hseed : F (pt o) = pt 0)
    {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) {ζ z : ℂ} (hζ1 : ‖ζ‖ ≤ 1) (hζo : ‖ζ - o‖ < r)
    (hζz : F (pt ζ) = pt z) {δ₁ δ₂ δ : ℝ} (hδ₁ : δ₁ ≤ δ) (hδ₂ : δ₂ ≤ δ)
    (hδ : (1 + R₀) * δ ≤ 1 / 2) (hδ' : 4 * (1 + R₀) ^ 2 * δ < 1)
    (hC : ∀ θ ∈ Icc (-gam r) (gam r), ∀ θ' ∈ Icc (-gam r) (gam r),
      sdist (F (pt (cc o r θ))) (F (pt (cc o r θ'))) ≤ δ₁)
    (hArc : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → sdist (pt x) (pt y) ≤ δ₁ → ∃ v : ℝ → ℂ,
      ContinuousOn v (Icc 0 1) ∧ InjOn v (Icc 0 1) ∧ v 0 = x ∧ v 1 = y ∧ v '' Icc 0 1 ⊆ K ∧
      ∀ t ∈ Icc (0 : ℝ) 1, sdist (pt (v t)) (pt x) ≤ δ₂) : ‖z‖ < 1 := by
  classical
  have hr1 : r < 1 := by linarith
  have hD : ∀ {w : ℂ}, w ∈ D ↔ ‖w‖ < 1 := fun {w} => mem_ball_zero_iff
  have hbij := hF.1.1.2.2.1
  have hFcl := hF.1.2
  have hpole : F (pt 0) = pole := hF.2.1
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hptinj : Function.Injective pt := OnePoint.coe_injective
  set Φ : ℂ → ℂ := fun w => value (F (pt w)) with hΦ
  have hcl : ∀ {w : ℂ}, ‖w‖ ≤ 1 → pt w ∈ closure disc := fun {w} hw =>
    image_closure_subset_closure_image hpt ⟨w, by
      show w ∈ closure (ball (0 : ℂ) 1)
      rw [closure_ball _ one_ne_zero]
      exact mem_closedBall_zero_iff.2 hw, rfl⟩
  have hne_pole : ∀ {w : ℂ}, ‖w‖ ≤ 1 → w ≠ 0 → F (pt w) ≠ pole := by
    intro w hw hw0 h
    rcases hw.lt_or_eq with hw1 | hw1
    · have := hbij.injOn (mem_image_of_mem pt (hD.2 hw1))
        (mem_image_of_mem pt (hD.2 (by rw [norm_zero]; exact one_pos))) (h.trans hpole.symm)
      exact hw0 (hptinj this)
    · obtain ⟨q, -, hq⟩ := N74_1Kernel.mem_of_norm_eq_one hF h0 hU hw1
      rw [← hq] at h
      exact OnePoint.coe_ne_infty q h
  have hcontΦ : ContinuousOn Φ (closedBall 0 1 \ {0}) := by
    rintro w ⟨hw, hw0⟩
    have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
    have h1 : ContinuousWithinAt (fun w => F (pt w)) (closedBall 0 1 \ {0}) w :=
      (hFcl (pt w) (hcl hw1)).comp hpt.continuousWithinAt
        (fun w' hw' => hcl (mem_closedBall_zero_iff.1 hw'.1))
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w => F (pt w))
      (N74_1Arc.continuousAt_value' (hne_pole hw1 hw0)) h1
  have hin : ∀ {w : ℂ}, w ∈ D → F (pt w) ∈ unboundedComp K := fun hw =>
    hbij.mapsTo (mem_image_of_mem pt hw)
  have hΦpt : ∀ {w : ℂ}, ‖w‖ ≤ 1 → w ≠ 0 → pt (Φ w) = F (pt w) := fun hw hw0 =>
    N17_2Chart.pt_value (hne_pole hw hw0)
  have hΦK : ∀ {w : ℂ}, w ∈ D → w ≠ 0 → Φ w ∉ K := by
    intro w hw hw0 hK
    have := hin hw
    rw [hU, ← hΦpt (hD.1 hw).le hw0] at this
    exact this (mem_image_of_mem pt hK)
  have hΦinj : ∀ {w w' : ℂ}, w ∈ D → w ≠ 0 → w' ∈ D → w' ≠ 0 → Φ w = Φ w' → w = w' := by
    intro w w' hw hw0 hw' hw0' h
    have h1 : F (pt w) = F (pt w') := by
      rw [← hΦpt (hD.1 hw).le hw0, ← hΦpt (hD.1 hw').le hw0', h]
    exact hptinj (hbij.injOn (mem_image_of_mem pt hw) (mem_image_of_mem pt hw') h1)
  -- the crosscut
  set γ := gam r with hγdef
  have hγ0 : 0 < γ := gam_pos hr0 hr1
  have hγπ : γ < π / 2 := gam_lt hr0
  set Kf : ℝ → ℂ := fun θ => Φ (cc o r θ) with hKf
  have hccD : ∀ θ ∈ Ioo (-γ) γ, cc o r θ ∈ D := fun θ hθ => cc_mem_D hr0 hr1 ho hθ
  have hcc0 : ∀ θ, cc o r θ ≠ 0 := cc_ne_zero ho hr0.le hr1
  have hcc1 : ∀ θ ∈ Icc (-γ) γ, ‖cc o r θ‖ ≤ 1 := fun θ hθ => norm_cc_le hr0 hr1 ho hθ
  obtain ⟨hend1, hend2⟩ := norm_cc_end hr0 hr1 ho
  have hKfpt : ∀ θ ∈ Icc (-γ) γ, pt (Kf θ) = F (pt (cc o r θ)) := fun θ hθ =>
    hΦpt (hcc1 θ hθ) (hcc0 θ)
  have hendK : ∀ θ, ‖cc o r θ‖ = 1 → Kf θ ∈ K := by
    intro θ hθ
    obtain ⟨q, hq, hqe⟩ := N74_1Kernel.mem_of_norm_eq_one hF h0 hU hθ
    have : pt (Kf θ) = pt q := by rw [hΦpt hθ.le (hcc0 θ), hqe]
    rw [hptinj this]
    exact hq
  have hγmem : -γ ∈ Icc (-γ) γ ∧ γ ∈ Icc (-γ) γ := ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩
  set x' := Kf (-γ) with hx'
  set y' := Kf γ with hy'
  have hx'K : x' ∈ K := hendK _ hend1
  have hy'K : y' ∈ K := hendK _ hend2
  have hKfD : ∀ θ ∈ Ioo (-γ) γ, Kf θ ∉ K := fun θ hθ => hΦK (hccD θ hθ) (hcc0 θ)
  have hKfinj : ∀ θ ∈ Ioo (-γ) γ, ∀ θ' ∈ Ioo (-γ) γ, Kf θ = Kf θ' → θ = θ' := by
    intro θ hθ θ' hθ' h
    exact cc_injOn hr0 ho (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hθ')
      (hΦinj (hccD θ hθ) (hcc0 θ) (hccD θ' hθ') (hcc0 θ') h)
  have hKfdist : ∀ θ ∈ Icc (-γ) γ, sdist (pt (Kf θ)) (pt x') ≤ δ₁ := fun θ hθ => by
    rw [hKfpt θ hθ, hx', hKfpt _ hγmem.1]
    exact hC θ hθ _ hγmem.1
  have hKfcont : ContinuousOn Kf (Icc (-γ) γ) :=
    hcontΦ.comp (continuous_cc o r).continuousOn fun θ hθ =>
      ⟨mem_closedBall_zero_iff.2 (hcc1 θ hθ), hcc0 θ⟩
  -- the parametrization on `[0, 1]`
  set κ : ℝ → ℂ := fun t => Kf (γ * (2 * t - 1)) with hκ
  have hθI : ∀ t ∈ Icc (0 : ℝ) 1, γ * (2 * t - 1) ∈ Icc (-γ) γ := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hθO : ∀ t ∈ Ioo (0 : ℝ) 1, γ * (2 * t - 1) ∈ Ioo (-γ) γ := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hκ0 : κ 0 = x' := by simp only [κ, hx']; ring_nf
  have hκ1 : κ 1 = y' := by simp only [κ, hy']; ring_nf
  have hκcont : ContinuousOn κ (Icc 0 1) :=
    hKfcont.comp (by fun_prop) fun t ht => hθI t ht
  have hκK : ∀ t ∈ Icc (0 : ℝ) 1, κ t ∈ K → t = 0 ∨ t = 1 := by
    intro t ht hK
    by_contra hne
    push Not at hne
    exact hKfD _ (hθO t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩) hK
  have hκeq : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, κ t₁ = κ t₂ →
      t₁ = t₂ ∨ (x' = y' ∧ (t₁ = 0 ∨ t₁ = 1) ∧ (t₂ = 0 ∨ t₂ = 1)) := by
    intro t₁ h₁ t₂ h₂ h
    by_cases hK : κ t₁ ∈ K
    · have hK2 : κ t₂ ∈ K := h ▸ hK
      rcases hκK t₁ h₁ hK with rfl | rfl <;> rcases hκK t₂ h₂ hK2 with rfl | rfl
      · exact Or.inl rfl
      · rw [hκ0, hκ1] at h; exact Or.inr ⟨h, Or.inl rfl, Or.inr rfl⟩
      · rw [hκ0, hκ1] at h; exact Or.inr ⟨h.symm, Or.inr rfl, Or.inl rfl⟩
      · exact Or.inl rfl
    · have hK2 : κ t₂ ∉ K := h ▸ hK
      have ho1 : t₁ ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne h₁.1 fun h' => hK ?_, lt_of_le_of_ne h₁.2 fun h' => hK ?_⟩
        · rw [← h', hκ0]; exact hx'K
        · rw [h', hκ1]; exact hy'K
      have ho2 : t₂ ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne h₂.1 fun h' => hK2 ?_, lt_of_le_of_ne h₂.2 fun h' => hK2 ?_⟩
        · rw [← h', hκ0]; exact hx'K
        · rw [h', hκ1]; exact hy'K
      have := hKfinj _ (hθO t₁ ho1) _ (hθO t₂ ho2) h
      left
      have hγ' : γ ≠ 0 := hγ0.ne'
      have := mul_left_cancel₀ hγ' this
      linarith
  have hκP2 : ∀ t ∈ Icc (0 : ℝ) 1, κ t ∈ K ∨ ∃ θ ∈ Ioo (-γ) γ, κ t = Kf θ := by
    intro t ht
    by_cases h1 : t = 0
    · left; rw [h1, hκ0]; exact hx'K
    by_cases h2 : t = 1
    · left; rw [h2, hκ1]; exact hy'K
    exact Or.inr ⟨_, hθO t ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩, rfl⟩
  have hκP3 : ∀ θ ∈ Ioo (-γ) γ, ∃ t ∈ Icc (0 : ℝ) 1, κ t = Kf θ := by
    intro θ hθ
    refine ⟨(θ / γ + 1) / 2, ⟨?_, ?_⟩, ?_⟩
    · have : -1 < θ / γ := by rw [lt_div_iff₀ hγ0]; linarith [hθ.1]
      linarith
    · have : θ / γ < 1 := by rw [div_lt_iff₀ hγ0]; linarith [hθ.2]
      linarith
    · simp only [κ]
      congr 1
      field_simp
      ring
  -- the Jordan curve
  obtain ⟨Γ, hΓJ, hP1, hP2, hP3⟩ : ∃ Γ : Set ℂ, LQGMetric.JordanMap.IsJordanCurve Γ ∧
      (∀ q ∈ Γ, sdist (pt q) (pt x') ≤ δ) ∧ (∀ q ∈ Γ, q ∈ K ∨ ∃ θ ∈ Ioo (-γ) γ, q = Kf θ) ∧
      ∀ θ ∈ Ioo (-γ) γ, Kf θ ∈ Γ := by
    by_cases hxy : x' = y'
    · refine ⟨κ '' Icc 0 1, jordan_of_loop hκcont ?_ (by rw [hκ0, hκ1, hxy]), ?_, ?_, ?_⟩
      · intro t₁ h₁ t₂ h₂ h
        rcases hκeq t₁ (Ico_subset_Icc_self h₁) t₂ (Ico_subset_Icc_self h₂) h with h | ⟨-, ha, hb⟩
        · exact h
        · rcases ha with ha | ha <;> rcases hb with hb | hb
          · rw [ha, hb]
          · exact absurd hb (ne_of_lt h₂.2)
          · exact absurd ha (ne_of_lt h₁.2)
          · exact absurd ha (ne_of_lt h₁.2)
      · rintro _ ⟨t, ht, rfl⟩
        exact (hKfdist _ (hθI t ht)).trans hδ₁
      · rintro _ ⟨t, ht, rfl⟩
        rcases hκP2 t ht with h | ⟨θ, hθ, he⟩
        · exact Or.inl h
        · exact Or.inr ⟨θ, hθ, he⟩
      · intro θ hθ
        obtain ⟨t, ht, he⟩ := hκP3 θ hθ
        exact ⟨t, ht, he⟩
    · have hd : sdist (pt x') (pt y') ≤ δ₁ := by
        have := hKfdist γ hγmem.2
        rw [← hy', CurveBorel.sdist_comm] at this
        exact this
      obtain ⟨v, hvc, hvi, hv0, hv1, hvK, hvd⟩ := hArc x' hx'K y' hy'K hxy hd
      have hκinj : InjOn κ (Icc 0 1) := by
        intro t₁ h₁ t₂ h₂ h
        rcases hκeq t₁ h₁ t₂ h₂ h with h | ⟨h', -⟩
        · exact h
        · exact absurd h' hxy
      refine ⟨κ '' Icc 0 1 ∪ v '' Icc 0 1, InteractingSLE.Sec7.isJordanCurve_image_union hκcont hvc
        hκinj hvi (by rw [hκ0, hv0]) (by rw [hκ1, hv1]) ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨⟨t, ht, rfl⟩, hv⟩
        rcases hκK t ht (hvK hv) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact (hKfdist _ (hθI t ht)).trans hδ₁
        · rw [← hv0] at hvd ⊢
          exact ((hvd t ht).trans hδ₂).trans_eq' (by rw [hv0])
      · rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · rcases hκP2 t ht with h | ⟨θ, hθ, he⟩
          · exact Or.inl h
          · exact Or.inr ⟨θ, hθ, he⟩
        · exact Or.inl (hvK (mem_image_of_mem v ht))
      · intro θ hθ
        obtain ⟨t, ht, he⟩ := hκP3 θ hθ
        exact Or.inl ⟨t, ht, he⟩
  -- the two sides
  set U := Φ '' (D ∩ ball o r) with hUdef
  set S := (D \ closedBall o r) \ {0} with hSdef
  set V := Φ '' S with hVdef
  have h0ball : (0 : ℂ) ∉ ball o r := fun h => by
    rw [mem_ball, dist_eq_norm, zero_sub, norm_neg, ho] at h
    linarith
  have hUsub : D ∩ ball o r ⊆ closedBall 0 1 \ {0} := fun w hw =>
    ⟨mem_closedBall_zero_iff.2 (hD.1 hw.1).le, fun h => h0ball (mem_singleton_iff.1 h ▸ hw.2)⟩
  have hSsub : S ⊆ closedBall 0 1 \ {0} := fun w hw =>
    ⟨mem_closedBall_zero_iff.2 (hD.1 hw.1.1).le, hw.2⟩
  have hUc : IsPreconnected U :=
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image _ (hcontΦ.mono hUsub)
  have hVc : IsPreconnected V := (isPreconnected_outer ho hr0 hr).image _ (hcontΦ.mono hSsub)
  have hΦ0 : ∀ {w : ℂ}, w ∈ D → w ≠ 0 → Φ w ≠ 0 := by
    intro w hw hw0 h
    have := hin hw
    rw [← hΦpt (hD.1 hw).le hw0, h] at this
    exact N74_1Ray.pt_zero_notMem_unboundedComp h0 this
  have hVb : ¬ IsBounded V := by
    intro hb
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    have hrc : ContinuousAt (N74_1Ray.recip F) 0 :=
      (N74_1Ray.differentiableOn_recip hF h0).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, norm_zero]; exact one_pos))
    rw [Metric.continuousAt_iff] at hrc
    obtain ⟨δ', hδ', hδ'b⟩ := hrc (1 / (|R| + 1)) (by positivity)
    set ε' := min δ' (1 - r) / 2 with hε'
    have hε'0 : 0 < ε' := by
      rw [hε']
      exact half_pos (lt_min hδ' (by linarith))
    have hε'1 : ε' < min δ' (1 - r) := by rw [hε']; linarith
    set w : ℂ := (ε' : ℂ) with hw
    have hwn : ‖w‖ = ε' := by rw [hw, Complex.norm_real, Real.norm_of_nonneg hε'0.le]
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, norm_zero] at hwn
      linarith
    have hwS : w ∈ S := ball_subset_outer ho hr0.le
      ⟨by rw [mem_ball_zero_iff, hwn]; linarith [min_le_right δ' (1 - r)], hw0⟩
    have h1 := hδ'b (show dist w 0 < δ' by
      rw [dist_zero_right, hwn]; linarith [min_le_left δ' (1 - r)])
    rw [N74_1Ray.recip_zero hF, dist_zero_right, N74_1Ray.recip_apply, norm_inv] at h1
    have hΦw0 : Φ w ≠ 0 := hΦ0 hwS.1.1 hw0
    have h2 : ‖Φ w‖ ≤ R := mem_closedBall_zero_iff.1 (hR ⟨w, hwS, rfl⟩)
    have hpos : 0 < ‖Φ w‖ := norm_pos_iff.2 hΦw0
    have h3 : 1 / (|R| + 1) * ‖Φ w‖ > 1 := by
      have := mul_lt_mul_of_pos_right h1 hpos
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    have h4 : 1 / (|R| + 1) * ‖Φ w‖ ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith [le_abs_self R]
    linarith
  -- cover and disjointness
  have hcover : Kᶜ ⊆ U ∪ V ∪ Γ := by
    intro q hq
    have hq' : pt q ∈ unboundedComp K := by
      rw [hU]
      rintro ⟨q', hq'K, hqq⟩
      exact hq (hptinj hqq ▸ hq'K)
    obtain ⟨_, ⟨w, hw, rfl⟩, hwq⟩ := hbij.surjOn hq'
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [hpole] at hwq
      exact OnePoint.coe_ne_infty q hwq.symm
    have hΦw : Φ w = q := by simp only [Φ]; rw [hwq]; rfl
    rcases lt_trichotomy (‖w - o‖) r with h | h | h
    · exact Or.inl (Or.inl ⟨w, ⟨hw, by rwa [mem_ball, dist_eq_norm]⟩, hΦw⟩)
    · obtain ⟨θ, -, hθw, hθo⟩ := exists_cc hr0 hr1 ho h (hD.1 hw).le
      rw [← hΦw, hθw]
      exact Or.inr (hP3 θ (hθo (hD.1 hw)))
    · exact Or.inl (Or.inr ⟨w, ⟨⟨hw, by rw [mem_closedBall, dist_eq_norm]; linarith⟩, hw0⟩, hΦw⟩)
  have hUΓ : Disjoint U Γ := by
    rw [disjoint_left]
    rintro _ ⟨w, ⟨hw, hwo⟩, rfl⟩ hΓ
    have hw0 : w ≠ 0 := fun h => h0ball (h ▸ hwo)
    rcases hP2 _ hΓ with hK | ⟨θ, hθ, he⟩
    · exact hΦK hw hw0 hK
    · have := hΦinj hw hw0 (hccD θ hθ) (hcc0 θ) he
      rw [mem_ball, dist_eq_norm, this, norm_cc_sub ho hr0.le] at hwo
      exact lt_irrefl _ hwo
  have hVΓ : Disjoint V Γ := by
    rw [disjoint_left]
    rintro _ ⟨w, ⟨⟨hw, hwo⟩, hw0⟩, rfl⟩ hΓ
    rcases hP2 _ hΓ with hK | ⟨θ, hθ, he⟩
    · exact hΦK hw hw0 hK
    · have := hΦinj hw hw0 (hccD θ hθ) (hcc0 θ) he
      apply hwo
      rw [mem_closedBall, dist_eq_norm, this, norm_cc_sub ho hr0.le]
  -- the side of the seed is small
  set ρ' := 2 * (1 + R₀) ^ 2 * δ with hρ'
  have hx'R : ‖x'‖ ≤ R₀ := mem_closedBall_zero_iff.1 (hKR hx'K)
  have hΓρ : Γ ⊆ closedBall x' ρ' := fun q hq => by
    rw [mem_closedBall, dist_eq_norm]
    exact euclid hR₀ hx'R (hP1 q hq) hδ
  have hUρ := N74_1Cross.crosscut_inside hΓJ hΓρ hint hcover hUc hVc hUΓ hVΓ hVb
  have hclU : ∀ {w : ℂ}, ‖w‖ ≤ 1 → ‖w - o‖ < r → Φ w ∈ closure U := by
    intro w hw1 hwo
    have hw0 : w ≠ 0 := fun h => by
      rw [h, zero_sub, norm_neg, ho] at hwo
      linarith
    have hmem : w ∈ closure (D ∩ ball o r) := by
      have := (isOpen_ball (x := o) (ε := r)).inter_closure
        ⟨mem_ball.2 (by rwa [dist_eq_norm]), (show w ∈ closure (ball (0 : ℂ) 1) by
          rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hw1)⟩
      rwa [inter_comm] at this
    exact ((hcontΦ w ⟨mem_closedBall_zero_iff.2 hw1, hw0⟩).mono hUsub).mem_closure_image hmem
  have h0U : (0 : ℂ) ∈ closure U := by
    have := hclU (le_of_eq ho) (by rw [sub_self, norm_zero]; exact hr0)
    rwa [show Φ o = 0 by simp only [Φ]; rw [hseed]; rfl] at this
  have hzU : z ∈ closure U := by
    have := hclU hζ1 hζo
    rwa [show Φ ζ = z by simp only [Φ]; rw [hζz]; rfl] at this
  have hcb : closure U ⊆ closedBall x' ρ' := closure_minimal hUρ isClosed_closedBall
  have h1 := mem_closedBall.1 (hcb h0U)
  have h2 := mem_closedBall.1 (hcb hzU)
  rw [dist_eq_norm] at h1 h2
  have h3 : ‖z‖ ≤ ‖z - x'‖ + ‖0 - x'‖ := by
    calc ‖z‖ = ‖(z - x') - (0 - x')‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  have : 2 * ρ' < 1 := by rw [hρ']; linarith
  linarith

end IGBlueprint.Lib.N74_1Jordan
