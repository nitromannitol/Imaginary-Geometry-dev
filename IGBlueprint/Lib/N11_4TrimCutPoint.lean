import IGBlueprint.Lib.Koebe
import Mathlib.Analysis.Complex.Convex

/-!
# Node 11.4: a boundary value taken twice

`cut_point`: let `F` be univalent on the upper half-plane with continuous boundary values, none of them in the image, and let `F x₁ = F x₂`.
Then no connected set off the image and off `F x₁` holds both a value `F y` with `y` between `x₁` and `x₂` and a value `F y'` with `y'` outside.
So a boundary value taken twice separates what the line shows between the two places from what it shows outside.

The proof counts turns of the loop `F ∘ σ`, where `σ` is the semicircle over `[x₁, x₂]`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4CutPoint

open Set Filter Topology Complex Metric
open scoped Real

/-! ## Turns of a path -/

/-- A continuous logarithm of `γ` grows by `n` from `0` to `1`. -/
def Turns (γ : ℝ → ℂ) (n : ℂ) : Prop := ∃ L : ℝ → ℂ, Continuous L ∧ (∀ t, exp (L t) = γ t) ∧ L 1 - L 0 = n

theorem exists_log {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (x0 : X) {f : X → ℂ}
    (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) : ∃ L : X → ℂ, Continuous L ∧ ∀ x, exp (L x) = f x := by
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun x : X => (⟨_, h0 x⟩ : {z : ℂ // z ≠ 0}), hf.subtype_mk _⟩ x0 (log (f x0)) (Subtype.ext (exp_log (h0 x0)))
  exact ⟨L, L.continuous, fun x => congrArg Subtype.val (congrFun hL x)⟩

theorem exists_turns {γ : ℝ → ℂ} (hγ : Continuous γ) (h0 : ∀ t, γ t ≠ 0) : ∃ n, Turns γ n := by
  obtain ⟨L, Lc, eL⟩ := exists_log (0 : ℝ) hγ h0
  exact ⟨_, L, Lc, eL, rfl⟩

/-- Two continuous logarithms of one path differ by a constant. -/
theorem log_const {X : Type} [TopologicalSpace X] [PreconnectedSpace X] {L M : X → ℂ} (hL : Continuous L) (hM : Continuous M)
    (h : ∀ x, exp (L x) = exp (M x)) (a b : X) : L a - M a = L b - M b := by
  have : Continuous fun x => ((L x - M x) / (2 * π * I)) := (hL.sub hM).div_const _
  have int : ∀ x, ∃ k : ℤ, (L x - M x) / (2 * π * I) = k := fun x => by
    have e : exp (L x - M x) = 1 := by rw [exp_sub, h x, div_self (exp_ne_zero _)]
    obtain ⟨k, hk⟩ := exp_eq_one_iff.1 e
    exact ⟨k, by rw [hk]; field_simp [Real.pi_ne_zero, I_ne_zero]⟩
  choose k hk using int
  have kc : Continuous k := by
    have : Continuous fun x => (((k x : ℤ) : ℝ)) := by
      have e : (fun x => (((k x : ℤ) : ℝ))) = fun x => ((L x - M x) / (2 * π * I)).re := by
        funext x; rw [hk]; simp
      rw [e]; exact continuous_re.comp this
    exact Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 this
  have e : k a = k b := PreconnectedSpace.constant inferInstance kc
  have p : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have := (hk a).trans ((congrArg (fun m : ℤ => (m : ℂ)) e).trans (hk b).symm)
  exact (div_left_inj' p).1 this

theorem Turns.unique {γ : ℝ → ℂ} {m n : ℂ} (h : Turns γ m) (h' : Turns γ n) : m = n := by
  obtain ⟨L, Lc, eL, rfl⟩ := h
  obtain ⟨M, Mc, eM, rfl⟩ := h'
  have := log_const Lc Mc (fun t => (eL t).trans (eM t).symm) (1 : ℝ) 0
  linear_combination this

theorem Turns.mul {γ δ : ℝ → ℂ} {m n : ℂ} (h : Turns γ m) (h' : Turns δ n) : Turns (fun t => γ t * δ t) (m + n) := by
  obtain ⟨L, Lc, eL, rfl⟩ := h
  obtain ⟨M, Mc, eM, rfl⟩ := h'
  exact ⟨fun t => L t + M t, Lc.add Mc, fun t => by rw [exp_add, eL, eM], by ring⟩

/-- A path which stays in a rotated slit plane turns by the difference of the logarithms of its ends. -/
theorem turns_slit {γ : ℝ → ℂ} {a : ℂ} (ha : a ≠ 0) (hγ : Continuous γ) (h : ∀ t, a * γ t ∈ slitPlane) :
    Turns γ (log (a * γ 1) - log (a * γ 0)) := by
  refine ⟨fun t => log (a * γ t) - log a, ((hγ.const_mul a).clog h).sub continuous_const, fun t => ?_, by ring⟩
  rw [exp_sub, exp_log (slitPlane_ne_zero (h t)), exp_log ha, mul_div_cancel_left₀ _ ha]

/-- Paths near each other relative to their distance from `0` turn alike, if they are loops. -/
theorem turns_loop_near {γ δ : ℝ → ℂ} {n : ℂ} (hγ : Continuous γ) (hδ : Continuous δ) (h : Turns γ n) (hl : γ 1 = γ 0)
    (hl' : δ 1 = δ 0) (near : ∀ t, ‖δ t - γ t‖ < ‖γ t‖) : Turns δ n := by
  have γ0 : ∀ t, γ t ≠ 0 := fun t e => by
    have := near t; rw [e, norm_zero] at this; exact (norm_nonneg _).not_gt this
  have q : ∀ t, δ t / γ t ∈ slitPlane := fun t => by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have h1 : ‖δ t / γ t - 1‖ < 1 := by
      rw [div_sub_one (γ0 t), norm_div, div_lt_one (norm_pos_iff.2 (γ0 t))]; exact near t
    have h2 := (abs_re_le_norm (δ t / γ t - 1)).trans_lt h1
    rw [sub_re, one_re, abs_lt] at h2
    linarith [h2.1]
  have T := turns_slit (γ := fun t => δ t / γ t) one_ne_zero (hδ.div hγ γ0) (fun t => by rw [one_mul]; exact q t)
  rw [hl, hl', sub_self] at T
  have := h.mul T
  rw [add_zero] at this
  have e : (fun t => γ t * (δ t / γ t)) = δ := funext fun t => mul_div_cancel₀ _ (γ0 t)
  rwa [e] at this

/-! ## The loop and the segment -/

private def cl (t : ℝ) : ℝ := max 0 (min t 1)

private theorem cl_mem (t : ℝ) : cl t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private theorem cl_of {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : cl t = t := by rw [cl, min_eq_left h.2, max_eq_right h.1]

private theorem cl_c : Continuous cl := continuous_const.max (continuous_id.min continuous_const)

/-- The semicircle over the segment of centre `m` and radius `r`, from `m + r` to `m - r`. -/
def arc (m r t : ℝ) : ℂ := m + r * exp ((π * cl t : ℝ) * I)

/-- The segment from `m + r` to `m - r`. -/
def seg (m r t : ℝ) : ℂ := ((m + r * (1 - 2 * cl t) : ℝ) : ℂ)

theorem continuous_arc (m r : ℝ) : Continuous (arc m r) :=
  continuous_const.add (continuous_const.mul
    (continuous_exp.comp ((continuous_ofReal.comp (continuous_const.mul cl_c)).mul continuous_const)))

theorem continuous_seg (m r : ℝ) : Continuous (seg m r) :=
  continuous_ofReal.comp (continuous_const.add (continuous_const.mul (continuous_const.sub (continuous_const.mul cl_c))))

theorem arc_re (m r t : ℝ) : (arc m r t).re = m + r * Real.cos (π * cl t) := by
  simp only [arc, add_re, mul_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, zero_mul, sub_zero]

theorem arc_im (m r t : ℝ) : (arc m r t).im = r * Real.sin (π * cl t) := by
  simp only [arc, add_im, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_im, zero_mul, add_zero, zero_add]

theorem arc_norm {m r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖arc m r t - m‖ = r := by
  rw [arc, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr]

theorem arc_zero (m r : ℝ) : arc m r 0 = ((m + r : ℝ) : ℂ) := by
  rw [arc, cl_of (left_mem_Icc.2 zero_le_one)]; simp

theorem arc_one (m r : ℝ) : arc m r 1 = ((m - r : ℝ) : ℂ) := by
  rw [arc, cl_of (right_mem_Icc.2 zero_le_one), mul_one, exp_pi_mul_I]; push_cast; ring

theorem seg_zero (m r : ℝ) : seg m r 0 = ((m + r : ℝ) : ℂ) := by
  rw [seg, cl_of (left_mem_Icc.2 zero_le_one)]; push_cast; ring

theorem seg_one (m r : ℝ) : seg m r 1 = ((m - r : ℝ) : ℂ) := by
  rw [seg, cl_of (right_mem_Icc.2 zero_le_one)]; push_cast; ring

/-- From a point of the line off the segment the arc and the segment turn alike. -/
theorem turns_outside {m r y : ℝ} (hr : 0 < r) (hy : r < |y - m|) :
    ∃ n, Turns (fun t => arc m r t - y) n ∧ Turns (fun t => seg m r t - y) n := by
  set a : ℂ := if m < y then -1 else 1 with ha
  have a0 : a ≠ 0 := by rw [ha]; split_ifs <;> norm_num
  have key : ∀ u : ℝ, -r ≤ u → u ≤ r → ∀ z : ℂ, z.re = m + u - y → a * z ∈ slitPlane := fun u u1 u2 z e => by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    rcases lt_or_gt_of_ne (show m ≠ y from fun h => by rw [h, sub_self, abs_zero] at hy; linarith) with h | h
    · rw [ha, if_pos h]
      rw [abs_of_pos (by linarith)] at hy
      simp only [neg_one_mul, neg_re, e]; linarith
    · rw [ha, if_neg (not_lt.2 h.le), one_mul, e]
      rw [abs_of_neg (by linarith)] at hy; linarith
  have h1 : ∀ t, a * (arc m r t - y) ∈ slitPlane := fun t =>
    key (r * Real.cos (π * cl t)) (by nlinarith [Real.neg_one_le_cos (π * cl t)]) (by nlinarith [Real.cos_le_one (π * cl t)]) _
      (by rw [sub_re, arc_re, ofReal_re])
  have h2 : ∀ t, a * (seg m r t - y) ∈ slitPlane := fun t =>
    key (r * (1 - 2 * cl t)) (by nlinarith [(cl_mem t).2]) (by nlinarith [(cl_mem t).1]) _
      (by rw [sub_re, seg, ofReal_re, ofReal_re])
  refine ⟨_, turns_slit a0 ((continuous_arc m r).sub continuous_const) h1, ?_⟩
  rw [arc_one, arc_zero, ← seg_one m r, ← seg_zero m r]
  exact turns_slit a0 ((continuous_seg m r).sub continuous_const) h2

/-- From a point just above the centre the arc turns by one full turn more than the segment. -/
theorem turns_centre {m r : ℝ} (hr : 0 < r) :
    ∃ n, Turns (fun t => arc m r t - (m + (r / 2 : ℝ) * I)) (n + 2 * π * I) ∧
      Turns (fun t => seg m r t - (m + (r / 2 : ℝ) * I)) n := by
  set w : ℂ := (1 / 2 : ℂ) * I with hw
  have nw : ‖w‖ = 1 / 2 := by rw [hw, norm_mul, norm_I, mul_one]; norm_num
  have p1 : (1 : ℂ) + w ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp [hw]))
  have p2 : (1 : ℂ) - w ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp [hw]))
  have rz : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have e2 : ((r / 2 : ℝ) : ℂ) * I = r * w := by rw [hw]; push_cast; ring
  -- the arc
  have q : ∀ t : ℝ, (1 : ℂ) - w * exp (-((π * cl t : ℝ) * I)) ∈ slitPlane := fun t => by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have h1 : ‖w * exp (-((π * cl t : ℝ) * I))‖ = 1 / 2 := by
      rw [norm_mul, nw, show -(((π * cl t : ℝ) : ℂ) * I) = ((-(π * cl t) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
    have h2 := (re_le_norm _).trans_eq h1
    rw [sub_re, one_re]; linarith
  have A : Turns (fun t => arc m r t - (m + (r / 2 : ℝ) * I))
      (π * I + (log (1 + w) - log (1 - w))) := by
    refine ⟨fun t => log r + (π * cl t : ℝ) * I + log (1 - w * exp (-((π * cl t : ℝ) * I))), ?_, fun t => ?_, ?_⟩
    · have c0 : Continuous fun t : ℝ => (((π * cl t : ℝ) : ℂ) * I) :=
        (continuous_ofReal.comp (continuous_const.mul cl_c)).mul continuous_const
      exact (continuous_const.add c0).add
        ((continuous_const.sub (continuous_const.mul (continuous_exp.comp c0.neg))).clog q)
    · rw [exp_add, exp_add, exp_log rz, exp_log (slitPlane_ne_zero (q t))]
      unfold arc
      rw [e2, exp_neg]
      field_simp [exp_ne_zero]
      ring
    · have i1 : exp (-((π : ℂ) * I)) = -1 := by rw [exp_neg, exp_pi_mul_I]; norm_num
      simp only [cl_of (right_mem_Icc.2 (zero_le_one' ℝ)), cl_of (left_mem_Icc.2 (zero_le_one' ℝ)), mul_one, mul_zero,
        ofReal_zero, zero_mul, neg_zero, exp_zero, i1]
      rw [mul_neg_one, sub_neg_eq_add]
      ring
  -- the segment
  have s2 : ∀ t, I * (seg m r t - (m + (r / 2 : ℝ) * I)) ∈ slitPlane := fun t => by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    simp only [seg, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, sub_im, add_im, mul_im, ofReal_im, ofReal_re, zero_add]
    norm_num
    linarith
  have S := turns_slit (γ := fun t => seg m r t - (m + (r / 2 : ℝ) * I)) I_ne_zero ((continuous_seg m r).sub continuous_const) s2
  have v1 : I * (seg m r 1 - (m + (r / 2 : ℝ) * I)) = ((r : ℂ) * (-I)) * (1 + w) := by
    rw [seg_one, e2, hw]; push_cast; ring
  have v0 : I * (seg m r 0 - (m + (r / 2 : ℝ) * I)) = ((r : ℂ) * I) * (1 - w) := by
    rw [seg_zero, e2, hw]; push_cast; ring
  have l1 : log (((r : ℂ) * (-I)) * (1 + w)) = Real.log r + -(π / 2) * I + log (1 + w) := by
    rw [mul_assoc, log_ofReal_mul hr (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (slitPlane_ne_zero p1)),
      log_mul (neg_ne_zero.2 I_ne_zero) (slitPlane_ne_zero p1), log_neg_I]
    · ring
    · rw [arg_neg_I]
      have h1 := neg_pi_lt_arg (1 + w)
      have h2 : |arg (1 + w)| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simp [hw]))
      rw [abs_lt] at h2
      constructor <;> linarith [Real.pi_pos, h2.1, h2.2]
  have l0 : log (((r : ℂ) * I) * (1 - w)) = Real.log r + (π / 2) * I + log (1 - w) := by
    rw [mul_assoc, log_ofReal_mul hr (mul_ne_zero I_ne_zero (slitPlane_ne_zero p2)),
      log_mul I_ne_zero (slitPlane_ne_zero p2), log_I]
    · ring
    · rw [arg_I]
      have h2 : |arg (1 - w)| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simp [hw]))
      rw [abs_lt] at h2
      constructor <;> linarith [Real.pi_pos, h2.1, h2.2]
  have eS : log (I * (seg m r 1 - (m + (r / 2 : ℝ) * I))) - log (I * (seg m r 0 - (m + (r / 2 : ℝ) * I))) =
      -(π * I) + (log (1 + w) - log (1 - w)) := by
    rw [v1, v0, l1, l0]; ring
  rw [eS] at S
  refine ⟨_, ?_, S⟩
  have e : -(π * I) + (log (1 + w) - log (1 - w)) + 2 * π * I = π * I + (log (1 + w) - log (1 - w)) := by ring
  rwa [e]

/-! ## The separation -/

/-- **A boundary value taken twice separates.** -/
theorem cut_point {F : ℂ → ℂ} (hc : ContinuousOn F {z | 0 ≤ z.im}) (hd : DifferentiableOn ℂ F {z | 0 < z.im})
    (hi : InjOn F {z | 0 < z.im}) (hb : ∀ x : ℝ, F x ∉ F '' {z | 0 < z.im}) {x1 x2 y y' : ℝ} (h12 : x1 < x2) (hq : F x1 = F x2)
    (hy : y ∈ Ioo x1 x2) (hy' : y' ∉ Icc x1 x2) {C : Set ℂ} (hC : IsPreconnected C) (hyC : F y ∈ C) (hy'C : F y' ∈ C)
    (hqC : F x1 ∉ C) (hCU : Disjoint C (F '' {z | 0 < z.im})) : False := by
  set H : Set ℂ := {z | 0 < z.im} with hH
  set K : Set ℂ := {z | 0 ≤ z.im} with hK
  have Ho : IsOpen H := isOpen_lt continuous_const continuous_im
  have HK : H ⊆ K := fun z hz => le_of_lt (show 0 < z.im from hz)
  have rK : ∀ x : ℝ, (x : ℂ) ∈ K := fun x => by simp [hK]
  set m : ℝ := (x1 + x2) / 2 with hm
  set r : ℝ := (x2 - x1) / 2 with hr'
  have r0 : 0 < r := by rw [hr']; linarith
  have e2 : m + r = x2 := by rw [hm, hr']; ring
  have e1 : m - r = x1 := by rw [hm, hr']; ring
  have aK : ∀ t, arc m r t ∈ K := fun t => by
    show 0 ≤ (arc m r t).im
    rw [arc_im]
    exact mul_nonneg r0.le (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (cl_mem t).1)
      (mul_le_of_le_one_right Real.pi_pos.le (cl_mem t).2))
  have sK : ∀ t, seg m r t ∈ K := fun t => rK _
  have Γc : Continuous fun t => F (arc m r t) := hc.comp_continuous (continuous_arc m r) aK
  have Gc : Continuous fun t => F (seg m r t) := hc.comp_continuous (continuous_seg m r) sK
  have Γ0 : F (arc m r 0) = F x1 := by rw [arc_zero, e2, hq]
  have Γ1 : F (arc m r 1) = F x1 := by rw [arc_one, e1]
  have G0 : F (seg m r 0) = F x1 := by rw [seg_zero, e2, hq]
  have G1 : F (seg m r 1) = F x1 := by rw [seg_one, e1]
  have subc : ∀ {γ : ℝ → ℂ}, Continuous γ → ∀ w : ℂ, Continuous fun t => γ t - w := fun h _ => h.sub continuous_const
  -- what the loop misses
  have miss : ∀ w, w ∉ F '' H → w ≠ F x1 → ∀ t, F (arc m r t) - w ≠ 0 := fun w hw ne t e => by
    have e' : F (arc m r t) = w := sub_eq_zero.1 e
    have im := arc_im m r t
    rcases (cl_mem t).1.eq_or_lt with h0 | h0
    · apply ne
      have : arc m r t = arc m r 0 := by
        unfold arc; rw [← h0, cl_of (left_mem_Icc.2 zero_le_one)]
      rw [← e', this, Γ0]
    rcases (cl_mem t).2.eq_or_lt with h1 | h1
    · apply ne
      have : arc m r t = arc m r 1 := by
        unfold arc; rw [h1, cl_of (right_mem_Icc.2 zero_le_one)]
      rw [← e', this, Γ1]
    refine hw ⟨_, ?_, e'⟩
    show 0 < (arc m r t).im
    rw [im]
    exact mul_pos r0 (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos]))
  have missS : ∀ z ∈ H, ∀ t, F (seg m r t) - F z ≠ 0 := fun z hz t e =>
    hb (m + r * (1 - 2 * cl t)) ⟨z, hz, (sub_eq_zero.1 e).symm⟩
  -- the difference quotient
  set g : ℂ → ℂ → ℂ := fun z ζ => dslope F z ζ with hg
  have gc : ∀ z ∈ H, ContinuousOn (g z) K := fun z hz ζ hζ => by
    by_cases h : ζ = z
    · subst h
      have hdz : DifferentiableAt ℂ F ζ := hd.differentiableAt (Ho.mem_nhds hz)
      exact (continuousAt_dslope_same.2 hdz).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne h).2 (hc ζ hζ)
  have g0 : ∀ z ∈ H, ∀ ζ ∈ K, g z ζ ≠ 0 := fun z hz ζ hζ => by
    by_cases h : ζ = z
    · rw [h, hg]
      show dslope F z z ≠ 0
      rw [dslope_same]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn Ho hd hi hz
    · show dslope F z ζ ≠ 0
      rw [dslope_of_ne _ h, slope_def_field]
      refine div_ne_zero (sub_ne_zero.2 fun e => ?_) (sub_ne_zero.2 h)
      rcases (show 0 ≤ ζ.im from hζ).eq_or_lt with h0 | h0
      · have eζ : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h0])
        exact hb ζ.re ⟨z, hz, by rw [← eζ, e]⟩
      · exact h (hi h0 hz e)
  have gF : ∀ z ζ : ℂ, g z ζ * (ζ - z) = F ζ - F z := fun z ζ => by
    rw [mul_comm, ← smul_eq_mul]
    exact sub_smul_dslope F z ζ
  -- the turns of the quotient are the same along the arc and along the segment
  have quot : ∀ z ∈ H, ∀ n, Turns (fun t => g z (arc m r t)) n → Turns (fun t => g z (seg m r t)) n := by
    intro z hz n hn
    set P : ℝ × ℝ → ℂ := fun p => (1 - cl p.1 : ℝ) • arc m r p.2 + (cl p.1 : ℝ) • seg m r p.2 with hP
    have PK : ∀ p, P p ∈ K := fun p => by
      show 0 ≤ (P p).im
      simp only [hP, add_im, smul_im, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith [(cl_mem p.1).2]) (aK p.2)) (mul_nonneg (cl_mem p.1).1 (sK p.2))
    have Pc : Continuous P :=
      ((continuous_const.sub (cl_c.comp continuous_fst)).smul ((continuous_arc m r).comp continuous_snd)).add
        ((cl_c.comp continuous_fst).smul ((continuous_seg m r).comp continuous_snd))
    have Qc : Continuous fun p => g z (P p) := (gc z hz).comp_continuous Pc PK
    obtain ⟨L, Lc, eL⟩ := exists_log (f := fun p => g z (P p)) ((0, 0) : ℝ × ℝ) Qc (fun p => g0 z hz _ (PK p))
    have P0 : ∀ t, P (0, t) = arc m r t := fun t => by simp [hP, cl]
    have P1 : ∀ t, P (1, t) = seg m r t := fun t => by simp [hP, cl]
    have ends : ∀ s t, t = 0 ∨ t = 1 → P (s, t) = P (0, t) := fun s t ht => by
      have e : arc m r t = seg m r t := by
        rcases ht with rfl | rfl
        · rw [arc_zero, seg_zero]
        · rw [arc_one, seg_one]
      simp only [hP, ← e]
      rw [← add_smul, ← add_smul]
      simp
    have inv : ∀ t, t = 0 ∨ t = 1 → L (1, t) - L (0, t) = L (0, t) - L (0, t) := fun t ht => by
      have c1 : Continuous fun s : ℝ => L (s, t) := Lc.comp (continuous_id.prodMk continuous_const)
      have := log_const c1 continuous_const (fun s => by
        show exp (L (s, t)) = exp (L (0, t))
        rw [eL, eL, ends s t ht]) (1 : ℝ) 0
      exact this
    have i0 := sub_eq_zero.1 ((inv 0 (Or.inl rfl)).trans (sub_self _))
    have i1 := sub_eq_zero.1 ((inv 1 (Or.inr rfl)).trans (sub_self _))
    have A : Turns (fun t => g z (arc m r t)) (L (0, 1) - L (0, 0)) :=
      ⟨fun t => L (0, t), Lc.comp (continuous_const.prodMk continuous_id), fun t => by rw [eL, P0], rfl⟩
    have B : Turns (fun t => g z (seg m r t)) (L (1, 1) - L (1, 0)) :=
      ⟨fun t => L (1, t), Lc.comp (continuous_const.prodMk continuous_id), fun t => by rw [eL, P1], rfl⟩
    rwa [hn.unique A, ← i0, ← i1]
  -- turns of the loop about a value at a point of the half-plane
  have main : ∀ z ∈ H, (∀ t, arc m r t ≠ z) → ∀ k n a s, Turns (fun t => F (seg m r t) - F z) k →
      Turns (fun t => arc m r t - z) a → Turns (fun t => seg m r t - z) s → Turns (fun t => F (arc m r t) - F z) n →
      n + s = k + a := by
    intro z hz off k n a s hk ha hs hn
    have sz : ∀ t, seg m r t - z ≠ 0 := fun t e => by
      have : z.im = 0 := by rw [← sub_eq_zero.1 e]; exact ofReal_im _
      exact (ne_of_gt (show 0 < z.im from hz)) this
    have Qc : Continuous fun t => g z (arc m r t) := (gc z hz).comp_continuous (continuous_arc m r) aK
    obtain ⟨n1, h1⟩ := exists_turns Qc (fun t => g0 z hz _ (aK t))
    have h2 := quot z hz n1 h1
    have A := h1.mul ha
    have B := h2.mul hs
    simp only [gF] at A B
    rw [hn.unique A, hk.unique B]
    ring
  -- the two points
  have far : F y' ≠ F x1 := fun e => hqC (e ▸ hy'C)
  have near : F y ≠ F x1 := fun e => hqC (e ▸ hyC)
  have CF : ∀ w ∈ C, w ∉ F '' H ∧ w ≠ F x1 := fun w hw => ⟨fun h => disjoint_left.1 hCU hw h, fun e => hqC (e ▸ hw)⟩
  -- turns of the loop are locally constant off it
  have loc : ∀ w, w ∉ F '' H → w ≠ F x1 → ∀ n, Turns (fun t => F (arc m r t) - w) n →
      ∀ᶠ w' in 𝓝 w, Turns (fun t => F (arc m r t) - w') n := by
    intro w hw ne n hn
    have T : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
    have cn : ContinuousOn (fun t => ‖F (arc m r t) - w‖) (Icc 0 1) := (subc Γc _).norm.continuousOn
    obtain ⟨t0, -, ht0⟩ := T.exists_isMinOn (nonempty_Icc.2 zero_le_one) cn
    have d0 : 0 < ‖F (arc m r t0) - w‖ := norm_pos_iff.2 (miss w hw ne t0)
    have all : ∀ t, ‖F (arc m r t0) - w‖ ≤ ‖F (arc m r t) - w‖ := fun t => by
      have e : arc m r t = arc m r (cl t) := by unfold arc; rw [cl_of (cl_mem t)]
      rw [e]; exact ht0 (cl_mem t)
    refine Metric.eventually_nhds_iff.2 ⟨_, d0, fun w' hw' => ?_⟩
    refine turns_loop_near (subc Γc _) (subc Γc _) hn (by rw [Γ0, Γ1]) (by rw [Γ0, Γ1])
      fun t => ?_
    have e : F (arc m r t) - w' - (F (arc m r t) - w) = w - w' := by ring
    rw [e, ← dist_eq_norm, dist_comm]
    exact hw'.trans_le (all t)
  have ex : ∀ w : C, ∃ n, Turns (fun t => F (arc m r t) - (w : ℂ)) n := fun w =>
    exists_turns (subc Γc _) (miss w (CF w w.2).1 (CF w w.2).2)
  choose N hN using ex
  have Nc : IsLocallyConstant N := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    have h1 := (loc w (CF w w.2).1 (CF w w.2).2 (N w) (hN w))
    refine (continuous_subtype_val.continuousAt.eventually h1).mono fun w' h => (hN w').unique h
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hC
  have Ne : N ⟨F y, hyC⟩ = N ⟨F y', hy'C⟩ := Nc.apply_eq_of_preconnectedSpace _ _
  -- the constant of the segment
  have exk : ∀ z : H, ∃ k, Turns (fun t => F (seg m r t) - F z) k := fun z =>
    exists_turns (subc Gc _) (missS z z.2)
  choose k hk using exk
  have kc : IsLocallyConstant k := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
    have cn : ContinuousOn (fun t => ‖F (seg m r t) - F z‖) (Icc 0 1) := (subc Gc _).norm.continuousOn
    obtain ⟨t0, -, ht0⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ)) cn
    have d0 : 0 < ‖F (seg m r t0) - F z‖ := norm_pos_iff.2 (missS z z.2 t0)
    have all : ∀ t, ‖F (seg m r t0) - F z‖ ≤ ‖F (seg m r t) - F z‖ := fun t => by
      have e : seg m r t = seg m r (cl t) := by unfold seg; rw [cl_of (cl_mem t)]
      rw [e]; exact ht0 (cl_mem t)
    have Fc : ContinuousAt (fun z' : H => F z') z :=
      (hd.differentiableAt (Ho.mem_nhds z.2)).continuousAt.comp continuous_subtype_val.continuousAt
    filter_upwards [Metric.tendsto_nhds.1 Fc.tendsto _ d0] with z' hz'
    refine (hk z').unique (turns_loop_near (subc Gc _) (subc Gc _) (hk z)
      (by rw [G0, G1]) (by rw [G0, G1]) fun t => ?_)
    have e : F (seg m r t) - F z' - (F (seg m r t) - F z) = F z - F z' := by ring
    rw [e, ← dist_eq_norm, dist_comm]
    exact hz'.trans_le (all t)
  have : PreconnectedSpace H :=
    isPreconnected_iff_preconnectedSpace.1 (convex_halfSpace_im_gt 0).isPreconnected
  -- near a point of the line, off the semicircle, the turns are those at the point
  have off : ∀ x : ℝ, |x - m| ≠ r → ∀ t, arc m r t - (x : ℂ) ≠ 0 := fun x hx t e => by
    refine hx ?_
    rw [← arc_norm (m := m) r0.le t, sub_eq_zero.1 e, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  have offS : ∀ (z : ℂ) (t : ℝ), z.im ≠ 0 → seg m r t - z ≠ 0 := fun z t hz e =>
    hz (by rw [← sub_eq_zero.1 e]; exact ofReal_im _)
  have stable : ∀ (γ : ℝ → ℂ), Continuous γ → (∀ t, γ t = γ (cl t)) → ∀ (x : ℂ), (∀ t, γ t - x ≠ 0) →
      ∃ δ > 0, ∀ z, dist z x < δ → ∀ t, ‖(γ t - z) - (γ t - x)‖ < ‖γ t - x‖ := by
    intro γ γc γcl x hx
    obtain ⟨t0, -, ht0⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ))
      (γc.sub continuous_const).norm.continuousOn (f := fun t => ‖γ t - x‖)
    refine ⟨_, norm_pos_iff.2 (hx t0), fun z hz t => ?_⟩
    have e : (γ t - z) - (γ t - x) = x - z := by ring
    rw [e, ← dist_eq_norm, dist_comm]
    refine hz.trans_le ?_
    rw [γcl t]; exact ht0 (cl_mem t)
  have acl : ∀ t, arc m r t = arc m r (cl t) := fun t => by unfold arc; rw [cl_of (cl_mem t)]
  -- the two ends of the arc relative to a nearby point
  have loop : ∀ (x z : ℂ) n, (∀ t, arc m r t - x ≠ 0) → (∀ t, seg m r t - x ≠ 0 ∨ True) →
      Turns (fun t => arc m r t - x) n → True := fun _ _ _ _ _ _ => trivial
  clear loop
  have end_y : y ∈ Ioo (m - r) (m + r) := by rw [e1, e2]; exact hy
  have value : ∀ x : ℝ, |x - m| ≠ r → F x ≠ F x1 → ∀ n, ∀ hxC : F x ∈ C, N ⟨F x, hxC⟩ = n →
      ∃ δ > 0, ∀ z ∈ H, dist z (x : ℂ) < δ → Turns (fun t => F (arc m r t) - F z) n := by
    intro x hx ne n hxC e
    have h1 := loc (F x) (CF _ hxC).1 ne n (e ▸ hN ⟨F x, hxC⟩)
    have h2 : Tendsto F (𝓝[K] (x : ℂ)) (𝓝 (F x)) := hc _ (rK x)
    obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhdsWithin_iff.1 (h2.eventually h1)
    exact ⟨δ, δ0, fun z hz hzx => hδ ⟨hzx, HK hz⟩⟩
  have nr : |y - m| ≠ r := by
    refine (ne_of_lt ?_)
    rw [abs_lt]; constructor <;> linarith [end_y.1, end_y.2]
  have far' : r < |y' - m| := by
    rw [lt_abs]
    rcases not_and_or.1 hy' with h | h
    · exact Or.inr (by rw [not_le] at h; linarith)
    · exact Or.inl (by rw [not_le] at h; linarith)
  obtain ⟨δ1, δ10, V1⟩ := value y nr near _ hyC rfl
  obtain ⟨δ2, δ20, V2⟩ := value y' far'.ne' far _ hy'C Ne.symm
  set n := N ⟨F y, hyC⟩ with hn
  -- outside
  obtain ⟨b, ab, sb⟩ := turns_outside r0 far'
  obtain ⟨η1, η10, S1⟩ := stable (arc m r) (continuous_arc m r) acl (y' : ℂ) (off y' far'.ne')
  have segy : ∀ t, seg m r t - (y' : ℂ) ≠ 0 := fun t e => by
    have h1 : m + r * (1 - 2 * cl t) = y' := by
      have := sub_eq_zero.1 e
      unfold seg at this
      exact_mod_cast this
    have h2 : |y' - m| ≤ r := by
      rw [abs_le, ← h1]; constructor <;> nlinarith [(cl_mem t).1, (cl_mem t).2]
    exact absurd far' (not_lt.2 h2)
  obtain ⟨η2, η20, S2⟩ := stable (seg m r) (continuous_seg m r)
    (fun t => by unfold seg; rw [cl_of (cl_mem t)]) (y' : ℂ) segy
  have small : ∀ (x : ℝ) (δ : ℝ), 0 < δ → ∃ z ∈ H, dist z (x : ℂ) < δ := fun x δ δ0 => by
    refine ⟨x + (δ / 2 : ℝ) * I, ?_, ?_⟩
    · show 0 < (x + (δ / 2 : ℝ) * I : ℂ).im
      simp; linarith
    · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  obtain ⟨z', z'H, z'd⟩ := small y' (min δ2 (min η1 η2)) (lt_min δ20 (lt_min η10 η20))
  have z'1 := z'd.trans_le (min_le_left _ _)
  have z'2 := z'd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have z'3 := z'd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have lp : ∀ c : ℂ, arc m r 1 - c - (arc m r 0 - c) = seg m r 1 - c - (seg m r 0 - c) := fun c => by
    rw [arc_zero, arc_one, seg_zero, seg_one]
  -- turns of the arc minus turns of the segment at a point near `y'`
  obtain ⟨a', ha'⟩ := exists_turns (subc (continuous_arc m r) z') (fun t e => by
    have := S1 z' z'2 t
    rw [e, zero_sub, norm_neg] at this
    exact lt_irrefl _ this)
  obtain ⟨s', hs'⟩ := exists_turns (subc (continuous_seg m r) z')
    (fun t => offS z' t (ne_of_gt z'H))
  -- the difference of the two logarithms is stable
  have diff : ∀ (x z : ℂ) (p q p' q' : ℂ), Turns (fun t => arc m r t - x) p → Turns (fun t => seg m r t - x) q →
      Turns (fun t => arc m r t - z) p' → Turns (fun t => seg m r t - z) q' →
      (∀ t, ‖(arc m r t - z) - (arc m r t - x)‖ < ‖arc m r t - x‖) →
      (∀ t, ‖(seg m r t - z) - (seg m r t - x)‖ < ‖seg m r t - x‖) → p - q = p' - q' := by
    intro x z p q p' q' hp hq' hp' hq'' n1 n2
    have key : ∀ (γ : ℝ → ℂ), Continuous γ → ∀ a b : ℂ, Turns (fun t => γ t - x) a → Turns (fun t => γ t - z) b →
        (∀ t, ‖(γ t - z) - (γ t - x)‖ < ‖γ t - x‖) →
        b - a = log ((γ 1 - z) / (γ 1 - x)) - log ((γ 0 - z) / (γ 0 - x)) := by
      intro γ γc a b ha hb' near'
      have x0 : ∀ t, γ t - x ≠ 0 := fun t e => by
        have := near' t; rw [e, norm_zero] at this; exact (norm_nonneg _).not_gt this
      have qs : ∀ t, (γ t - z) / (γ t - x) ∈ slitPlane := fun t => by
        refine mem_slitPlane_iff.2 (Or.inl ?_)
        have h1 : ‖(γ t - z) / (γ t - x) - 1‖ < 1 := by
          rw [div_sub_one (x0 t), norm_div, div_lt_one (norm_pos_iff.2 (x0 t))]; exact near' t
        have h2 := (abs_re_le_norm _).trans_lt h1
        rw [sub_re, one_re, abs_lt] at h2
        linarith [h2.1]
      have T := turns_slit (γ := fun t => (γ t - z) / (γ t - x)) one_ne_zero
        ((γc.sub continuous_const).div (γc.sub continuous_const) x0) (fun t => by rw [one_mul]; exact qs t)
      simp only [one_mul] at T
      have M := ha.mul T
      have e : (fun t => (γ t - x) * ((γ t - z) / (γ t - x))) = fun t => γ t - z := funext fun t => mul_div_cancel₀ _ (x0 t)
      rw [e] at M
      rw [hb'.unique M]; ring
    have A := key _ (continuous_arc m r) p p' hp hp' n1
    have B := key _ (continuous_seg m r) q q' hq' hq'' n2
    rw [arc_zero, arc_one, ← seg_zero m r, ← seg_one m r, ← B] at A
    linear_combination -A
  have out : a' - s' = 0 := by
    rw [← diff (y' : ℂ) z' b b a' s' ab sb ha' hs' (S1 z' z'2) (S2 z' z'3), sub_self]
  have off' : ∀ t, arc m r t ≠ z' := fun t e => by
    have := S1 z' z'2 t
    rw [e, sub_self, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  have E2 := main z' z'H off' (k ⟨z', z'H⟩) n a' s' (hk ⟨z', z'H⟩) ha' hs' (V2 z' z'H z'1)
  -- inside
  set D : Set ℂ := ball (m : ℂ) r ∩ H with hD
  have Dc : Convex ℝ D := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have Doff : ∀ z ∈ D, ∀ t, arc m r t - z ≠ 0 := fun z hz t e => by
    have h1 : ‖z - m‖ < r := by rw [← dist_eq_norm]; exact hz.1
    rw [← sub_eq_zero.1 e, arc_norm r0.le] at h1
    exact lt_irrefl _ h1
  set c0 : ℂ := m + (r / 2 : ℝ) * I with hc0
  have c0D : c0 ∈ D := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, hc0, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    · show 0 < (m + (r / 2 : ℝ) * I : ℂ).im
      simp; linarith
  have exd : ∀ z : D, ∃ d, ∃ a s, Turns (fun t => arc m r t - (z : ℂ)) a ∧ Turns (fun t => seg m r t - (z : ℂ)) s ∧
      d = a - s := fun z => by
    obtain ⟨a, ha⟩ := exists_turns (subc (continuous_arc m r) (z : ℂ)) (Doff z z.2)
    obtain ⟨s, hs⟩ := exists_turns (subc (continuous_seg m r) (z : ℂ))
      (fun t => offS z t (ne_of_gt z.2.2))
    exact ⟨_, a, s, ha, hs, rfl⟩
  choose d da ds hda hds hdd using exd
  have dc : IsLocallyConstant d := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
    obtain ⟨η1, η10, S1⟩ := stable (arc m r) (continuous_arc m r) acl (z : ℂ) (Doff z z.2)
    obtain ⟨η2, η20, S2⟩ := stable (seg m r) (continuous_seg m r)
      (fun t => by unfold seg; rw [cl_of (cl_mem t)]) (z : ℂ) (fun t => offS z t (ne_of_gt z.2.2))
    filter_upwards [Metric.ball_mem_nhds z (lt_min η10 η20)] with z' hz'
    have h1 : dist (z' : ℂ) z < min η1 η2 := hz'
    rw [hdd z', hdd z]
    exact (diff z z' _ _ _ _ (hda z) (hds z) (hda z') (hds z') (S1 _ (h1.trans_le (min_le_left _ _)))
      (S2 _ (h1.trans_le (min_le_right _ _)))).symm
  have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.1 Dc.isPreconnected
  have dval : ∀ z : D, d z = 2 * π * I := fun z => by
    rw [dc.apply_eq_of_preconnectedSpace z ⟨c0, c0D⟩]
    obtain ⟨c, A, B⟩ := turns_centre (m := m) r0
    rw [hdd, (hda ⟨c0, c0D⟩).unique A, (hds ⟨c0, c0D⟩).unique B]
    ring
  obtain ⟨z, zH, zd⟩ : ∃ z ∈ D, dist z (y : ℂ) < δ1 := by
    have h1 : |y - m| < r := by rw [abs_lt]; constructor <;> linarith [end_y.1, end_y.2]
    set ε : ℝ := min δ1 (r - |y - m|) / 2 with hε
    have ε0 : 0 < ε := by rw [hε]; exact half_pos (lt_min δ10 (by linarith))
    have εδ : ε < δ1 := by rw [hε]; linarith [min_le_left δ1 (r - |y - m|), lt_min δ10 (sub_pos.2 h1)]
    have εr : ε < r - |y - m| := by rw [hε]; linarith [min_le_right δ1 (r - |y - m|), lt_min δ10 (sub_pos.2 h1)]
    have de : dist ((y : ℂ) + (ε : ℂ) * I) (y : ℂ) = ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg ε0.le]
    refine ⟨y + (ε : ℂ) * I, ⟨?_, ?_⟩, by rw [de]; exact εδ⟩
    · rw [mem_ball]
      refine (dist_triangle _ (y : ℂ) _).trans_lt ?_
      rw [de, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      linarith
    · show 0 < ((y : ℂ) + (ε : ℂ) * I).im
      simpa using ε0
  have E1 := main z zH.2 (fun t e => Doff z zH t (sub_eq_zero.2 e)) (k ⟨z, zH.2⟩) n (da ⟨z, zH⟩) (ds ⟨z, zH⟩)
    (hk ⟨z, zH.2⟩) (hda ⟨z, zH⟩) (hds ⟨z, zH⟩) (V1 z zH.2 zd)
  have ke : k ⟨z, zH.2⟩ = k ⟨z', z'H⟩ := kc.apply_eq_of_preconnectedSpace _ _
  have dz := (hdd ⟨z, zH⟩).symm.trans (dval ⟨z, zH⟩)
  have : (2 * π * I : ℂ) = 0 := by
    have h1 : n = k ⟨z, zH.2⟩ + 2 * π * I := by linear_combination E1 + dz
    have h2 : n = k ⟨z', z'H⟩ := by linear_combination E2 + out
    rw [ke] at h1
    linear_combination h2 - h1
  exact (by simp [Real.pi_ne_zero, I_ne_zero] : (2 * π * I : ℂ) ≠ 0) this

end IGBlueprint.Lib.N11_4CutPoint
