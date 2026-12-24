import IGBlueprint.Lib.N79_1FoaTxt
import IGBlueprint.Lib.N23_1FinEvent
import IGBlueprint.Lib.N27_5BankOpen
import IGBlueprint.Lib.N72_7FinAcvFld
import IGBlueprint.LogDriving

/-!
# Node 79.1, second line: a traversal of the disc as an inward traversal of the plane

`c` is a traversal of the disc from `cis v` to `0` (`Inner v c`). `lf v c` runs on the line from infinity to `cis v` up to the time `-1`, once round
the circle up to the time `0`, and then along `c`. `lf_valid`: it satisfies the hypotheses of node 45.1. Its logarithm is given by one formula,
which is measurable in `c`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fodr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Foa (left Inner)
open IGBlueprint.Lib.N23_1Fin (logIncr logIncr_eq)

/-- The logarithm of the extended traversal. -/
def Lv (v : ℝ) (c : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((max (-(t + 1)) 0 : ℝ) : ℂ) + ((v + 2 * π * max (-1) (min t 0) : ℝ) : ℂ) * Complex.I + logIncr (fun r : ℝ≥0 => c r) t.toNNReal

/-- The extended traversal. -/
def lf (v : ℝ) (c : ℝ → ℂ) : InwardLift := ⟨fun t => Complex.exp (Lv v c t), Lv v c⟩

variable {v : ℝ} {c : ℝ → ℂ} {s t : ℝ}

/-- A set without points of the circle which is connected and contains `0` is in the disc. -/
theorem in_disc {S : Set ℂ} (hS : IsPreconnected S) (h0 : (0 : ℂ) ∈ S) (h1 : ∀ z ∈ S, ‖z‖ ≠ 1) : S ⊆ D := fun z hz => by
  refine mem_ball_zero_iff.2 (not_le.1 fun h => ?_)
  obtain ⟨y, hy, e⟩ := (hS.image _ continuous_norm.continuousOn).Icc_subset (mem_image_of_mem _ h0) (mem_image_of_mem _ hz)
    (show (1 : ℝ) ∈ Icc ‖(0 : ℂ)‖ ‖z‖ from ⟨by simp, h⟩)
  exact h1 y hy e

/-- The segment from `0`: a point is in the component when the points below it are off the set. -/
theorem seg_dom {K : Set ℂ} {z : ℂ} (h : ∀ ρ ∈ Icc (0 : ℝ) 1, (ρ : ℂ) * z ∉ K) : z ∈ connectedComponentIn Kᶜ 0 := by
  have h1 : IsPreconnected ((fun ρ : ℝ => (ρ : ℂ) * z) '' Icc 0 1) :=
    isPreconnected_Icc.image _ (Complex.continuous_ofReal.mul continuous_const).continuousOn
  exact h1.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ (by rintro _ ⟨ρ, hρ, rfl⟩; exact h ρ hρ) ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩

namespace In

variable (H : Inner v c)
include H

/-- The logarithm along the curve. -/
theorem exists_L : ∃ L : ℝ≥0 → ℂ, Continuous L ∧ (∀ r, Complex.exp (L r) = c r) ∧ ∀ r, logIncr (fun r : ℝ≥0 => c r) r = L r - L 0 := by
  obtain ⟨l, h1, h2⟩ := N27_5.exists_continuous_log (fun t : ℝ => c (max t 0))
    (H.cont.comp_continuous (by fun_prop) fun t => mem_Ici.2 (le_max_right _ _)) fun t => (H.mem _ (le_max_right _ _)).2
  have h3 : ∀ r : ℝ≥0, Complex.exp (l r) = c r := fun r => by rw [h2, max_eq_left (NNReal.coe_nonneg r)]
  have h4 : Continuous fun r : ℝ≥0 => l r := h1.comp NNReal.continuous_coe
  exact ⟨fun r => l r, h4, h3, fun r => logIncr_eq h4 h3 r⟩

theorem L_cont : Continuous (Lv v c) := by
  obtain ⟨L, h1, -, h3⟩ := exists_L H
  have e : Lv v c = fun t => ((max (-(t + 1)) 0 : ℝ) : ℂ) + ((v + 2 * π * max (-1) (min t 0) : ℝ) : ℂ) * Complex.I + (L t.toNNReal - L 0) :=
    funext fun t => by rw [Lv, h3]
  rw [e]
  have h4 : Continuous fun t : ℝ => L t.toNNReal := h1.comp continuous_real_toNNReal
  fun_prop

theorem L_neg (ht : t ≤ 0) : Lv v c t = ((max (-(t + 1)) 0 : ℝ) : ℂ) + ((v + 2 * π * max (-1) t : ℝ) : ℂ) * Complex.I := by
  obtain ⟨L, -, -, h3⟩ := exists_L H
  rw [Lv, h3, Real.toNNReal_of_nonpos ht, sub_self, add_zero, min_eq_left ht]

theorem X_pos (ht : 0 ≤ t) : (lf v c).X t = c t := by
  obtain ⟨L, -, h2, h3⟩ := exists_L H
  have h0 : c 0 = cis v := H.start
  have h4 : Complex.exp (L 0) = cis v := by rw [h2]; simpa using h0
  show Complex.exp (Lv v c t) = _
  rw [Lv, h3, max_eq_right (by linarith), min_eq_right ht, max_eq_right (by norm_num), mul_zero, add_zero, Complex.ofReal_zero, zero_add,
    Complex.exp_add, Complex.exp_sub, h2, h4, Real.coe_toNNReal _ ht]
  exact mul_div_cancel₀ _ (Complex.exp_ne_zero _)

theorem X_mid (h1 : -1 ≤ t) (ht : t ≤ 0) : (lf v c).X t = cis (v + 2 * π * t) := by
  show Complex.exp (Lv v c t) = _
  rw [L_neg H ht, max_eq_right (by linarith), max_eq_right h1, Complex.ofReal_zero, zero_add]; rfl

theorem norm_neg (ht : t ≤ 0) : ‖(lf v c).X t‖ = Real.exp (max (-(t + 1)) 0) := by
  show ‖Complex.exp (Lv v c t)‖ = _
  rw [L_neg H ht, Complex.norm_exp]; simp

theorem norm_ge (ht : t ≤ 0) : 1 ≤ ‖(lf v c).X t‖ := by rw [norm_neg H ht]; exact Real.one_le_exp (le_max_right _ _)

/-- **The path never gets farther out than it was before the time `0`.** -/
theorem norm_anti (hs : s ≤ 0) (h : s ≤ t) : ‖(lf v c).X t‖ ≤ ‖(lf v c).X s‖ := by
  rcases le_total t 0 with ht | ht
  · rw [norm_neg H ht, norm_neg H hs]; exact Real.exp_le_exp.2 (max_le_max (by linarith) le_rfl)
  · rw [X_pos H ht]; exact (H.mem t ht).1.trans (norm_ge H hs)

/-- The part before the time `0` is injective in the open half-line of times. -/
theorem X_ne (hst : s < t) (ht : t < 0) : (lf v c).X s ≠ (lf v c).X t := fun e => by
  have h1 := congrArg norm e
  rw [norm_neg H (hst.trans ht).le, norm_neg H ht.le, Real.exp_eq_exp] at h1
  have h2 : -1 ≤ s := not_lt.1 fun h => by
    rw [max_eq_left (by linarith)] at h1
    rcases max_cases (-(t + 1)) 0 with h3 | h3 <;> linarith
  rw [X_mid H h2 (hst.trans ht).le, X_mid H (h2.trans hst.le) ht.le] at e
  have h3 := N72_7Fin.Acn.cis_inj e (by
    rw [show v + 2 * π * s - (v + 2 * π * t) = -(2 * π * (t - s)) by ring, abs_neg, abs_of_pos (mul_pos (by positivity) (by linarith))]
    nlinarith [Real.pi_pos])
  nlinarith [Real.pi_pos]

/-- Below the path the plane is free. -/
theorem free_lt (hs : s ≤ 0) (h : s ≤ t) (hn : (lf v c).X t ≠ 0) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) : (ρ : ℂ) * (lf v c).X t ∉ (lf v c).X '' Iic s := by
  rintro ⟨r, hr, e⟩
  have h1 := norm_anti H ((mem_Iic.1 hr).trans hs) ((mem_Iic.1 hr).trans h)
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1] at h1
  have := norm_pos_iff.2 hn
  nlinarith [hρ.2]

/-- Before the time `0` the path enters the domain which is left. -/
theorem X_dom (hst : s < t) (ht : t < 0) : (lf v c).X t ∈ (lf v c).dom s := by
  refine seg_dom fun ρ hρ => ?_
  rcases hρ.2.eq_or_lt with rfl | h
  · rw [Complex.ofReal_one, one_mul]
    rintro ⟨r, hr, e⟩
    exact X_ne H ((mem_Iic.1 hr).trans_lt hst) ht e
  · exact free_lt H (hst.trans ht).le hst.le (Complex.exp_ne_zero _) ⟨hρ.1, h⟩

omit H in
theorem dom_anti (h : s ≤ t) : (lf v c).dom t ⊆ (lf v c).dom s :=
  connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono (Iic_subset_Iic.2 h)))

theorem circle {z : ℂ} (hz : ‖z‖ = 1) : z ∈ (lf v c).X '' Iic 0 := by
  have h1 : z = cis z.arg := by
    have := Complex.norm_mul_exp_arg_mul_I z; rw [hz, Complex.ofReal_one, one_mul] at this; exact this.symm
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (z.arg - v) / (2 * π) + n ∈ Ico (-1 : ℝ) 0 := by
    refine ⟨-⌊(z.arg - v) / (2 * π)⌋ - 1, ?_, ?_⟩ <;> push_cast <;>
    linarith [Int.floor_le ((z.arg - v) / (2 * π)), Int.lt_floor_add_one ((z.arg - v) / (2 * π))]
  refine ⟨_, hn.2.le, ?_⟩
  have h2 : v + 2 * π * ((z.arg - v) / (2 * π) + n) = z.arg + n * (2 * π) := by field_simp; ring
  rw [X_mid H hn.1 hn.2.le, h2]
  refine Eq.trans ?_ h1.symm
  have h3 := Complex.exp_periodic.int_mul n ((z.arg : ℂ) * Complex.I)
  unfold cis
  rw [← h3]
  congr 1; push_cast; ring

/-- **After the time `0` the domains are those of the curve in the disc.** -/
theorem dom_eq (ht : 0 ≤ t) : (lf v c).dom t = left c t := by
  have h0 : (0 : ℂ) ∈ ((lf v c).X '' Iic t)ᶜ := by rintro ⟨r, -, e⟩; exact Complex.exp_ne_zero _ e
  have hX : (lf v c).X '' Icc 0 t = c '' Icc 0 t := image_congr fun r hr => X_pos H hr.1
  refine Subset.antisymm ?_ (connectedComponentIn_mono _ fun z hz => ?_)
  · have h1 : (lf v c).dom t ⊆ D := in_disc isPreconnected_connectedComponentIn (mem_connectedComponentIn h0) fun z hz h =>
      connectedComponentIn_subset _ _ hz (image_mono (Iic_subset_Iic.2 ht) (circle H h))
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn h0) fun z hz => ⟨h1 hz, fun h => ?_⟩
    rw [← hX] at h
    exact connectedComponentIn_subset _ _ hz (image_mono Icc_subset_Iic_self h)
  · rintro ⟨r, hr, e⟩
    rcases le_total 0 r with h | h
    · exact hz.2 (hX ▸ ⟨r, ⟨h, hr⟩, e⟩)
    · have h1 := norm_ge H h
      rw [e] at h1
      exact absurd (mem_ball_zero_iff.1 hz.1) (not_lt.2 h1)

theorem dom_zero : (lf v c).dom 0 = D := by
  rw [dom_eq H le_rfl, left, Icc_self, image_singleton, H.start, sdiff_singleton_eq_self (fun h => ?_)]
  · exact (convex_ball (0 : ℂ) 1).isPreconnected.connectedComponentIn (mem_ball_self one_pos)
  · have := mem_ball_zero_iff.1 h; rw [norm_cis] at this; exact lt_irrefl _ this

theorem dom_strict (hst : s < t) : (lf v c).dom t ⊂ (lf v c).dom s := by
  rcases le_or_gt 0 s with hs | hs
  · rw [dom_eq H hs, dom_eq H (hs.trans hst.le)]; exact H.strict s t hs hst
  · refine ⟨dom_anti hst.le, fun h => ?_⟩
    have h1 : s < min t 0 := lt_min hst hs
    have h2 := h (X_dom H (t := (s + min t 0) / 2) (by linarith) (by linarith [min_le_right t 0]))
    exact connectedComponentIn_subset _ _ h2 ⟨_, by show _ ≤ t; linarith [min_le_left t 0], rfl⟩

/-- **Before the time `0` the future is a limit of paths in the domain.** -/
theorem near_neg (ht : t < 0) : (lf v c).nearFuture t := fun u hu ε hε => by
  set M := ‖(lf v c).X t‖ with hM
  have hM0 : 0 < M := one_pos.trans_le (norm_ge H ht.le)
  set ρ := max 0 (1 - ε / (2 * M)) with hρ
  have h1 : 0 ≤ ρ := le_max_left _ _
  have h2 : ρ < 1 := max_lt one_pos (by have : 0 < ε / (2 * M) := by positivity
                                        linarith)
  have hX : Continuous (lf v c).X := Complex.continuous_exp.comp (L_cont H)
  refine ⟨fun r => ρ * (lf v c).X r, (continuous_const.mul hX).continuousOn, fun r hr => seg_dom fun a ha => ?_, fun r hr => ?_⟩
  · rw [← mul_assoc, ← Complex.ofReal_mul]
    exact free_lt H ht.le hr.1 (Complex.exp_ne_zero _) ⟨mul_nonneg ha.1 h1, by nlinarith [ha.2, ha.1]⟩
  · rw [dist_eq_norm, show (ρ : ℂ) * (lf v c).X r - (lf v c).X r = ((ρ - 1 : ℝ) : ℂ) * (lf v c).X r by push_cast; ring, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (by linarith)]
    have h3 := norm_anti H ht.le hr.1
    have h4 : -(ρ - 1) ≤ ε / (2 * M) := by linarith [le_max_right 0 (1 - ε / (2 * M))]
    calc _ ≤ ε / (2 * M) * M := mul_le_mul h4 h3 (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

theorem near_pos (ht : 0 ≤ t) (h : ∀ u > t, ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc t u) ∧
    MapsTo γ (Icc t u) (left c t) ∧ ∀ r ∈ Icc t u, dist (γ r) (c r) < ε) : (lf v c).nearFuture t := fun u hu ε hε => by
  obtain ⟨γ, h1, h2, h3⟩ := h u hu ε hε
  exact ⟨γ, h1, by rw [dom_eq H ht]; exact h2, fun r hr => by rw [X_pos H (ht.trans hr.1)]; exact h3 r hr⟩

theorem X_bot : Tendsto (pt ∘ (lf v c).X) atBot (𝓝 pole) := by
  have h1 : Tendsto (fun t => ‖(lf v c).X t‖) atBot atTop := by
    refine tendsto_atTop_mono' _ (f₁ := fun t : ℝ => Real.exp (-(t + 1))) ?_ ?_
    · filter_upwards [Iic_mem_atBot (0 : ℝ)] with t ht
      rw [norm_neg H ht]; exact Real.exp_le_exp.2 (le_max_left _ _)
    · exact Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right _ _ tendsto_id))
  exact OnePoint.tendsto_coe_infty.comp ((tendsto_norm_atTop_iff_cobounded.1 h1).trans_eq
    (Metric.cobounded_eq_cocompact.trans coclosedCompact_eq_cocompact.symm))

/-- **The extended traversal is valid.** -/
theorem lf_valid : (lf v c).valid := by
  refine ⟨Complex.continuous_exp.comp (L_cont H), X_bot H, ?_, L_cont H, fun t => ⟨rfl, Complex.exp_ne_zero _⟩, fun s t => dom_strict H,
    dense_iff_exists_between.2 fun {a b} hab => ?_⟩
  · refine H.lim.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht using (X_pos H ht).symm
  · rcases le_or_gt 0 a with ha | ha
    · obtain ⟨t, ht, h⟩ := H.near a b ha hab
      exact ⟨t, near_pos H (ha.trans ht.1.le) h, ht⟩
    · have h1 : a < min b 0 := lt_min hab ha
      exact ⟨(a + min b 0) / 2, near_neg H (by linarith [min_le_right b 0]), by linarith, by linarith [min_le_left b 0]⟩

end In

end IGBlueprint.Lib.N79_1Fodr
