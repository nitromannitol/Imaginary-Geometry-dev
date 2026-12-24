import IGBlueprint.Lib.N79_1FedPtrWnd
import IGBlueprint.Lib.N11_4CardMUsable

/-!
# Node 11.4, `AccessOrder`: the winding number of two chords

`lp f g` runs along `f` and back along `g`. The two chords are seen in the disc with centre `mc` and radius `1/2`; `-I` is the point `0` of the line and `0` is the pole.
`wind_in`: if a point is joined off the left chord to the right half of the circle, and off the right chord to the left half, the loop turns once about it, in the
negative direction. `wind_out`: about a point which is joined off both to the circle it does not turn. `wind_same`: two loops which run together for a while.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N11_4Aco

open IGBlueprint.Lib.N11_4 (mc)
open InteractingSLE.Orientation

/-- Along `f` and back along `g`. -/
def lp (f g : ℝ → ℂ) (t : ℝ) : ℂ := if t ≤ 1 / 2 then f (2 * t) else g (2 - 2 * t)

variable {f g h : ℝ → ℂ}

theorem lp_low {t : ℝ} (ht : t ≤ 1 / 2) : lp f g t = f (2 * t) := by simp only [lp, ht, ↓reduceIte]

theorem lp_high (h1 : f 1 = g 1) {t : ℝ} (ht : 1 / 2 ≤ t) : lp f g t = g (2 - 2 * t) := by
  rcases ht.eq_or_lt with h2 | h2
  · rw [← h2, lp_low le_rfl]; norm_num [h1]
  · simp only [lp, not_le.2 h2, ↓reduceIte]

theorem lp_cont (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (h1 : f 1 = g 1) : ContinuousOn (lp f g) (Icc 0 1) := by
  have k1 : ContinuousOn (lp f g) (Icc 0 (1 / 2)) := by
    refine ContinuousOn.congr (f := fun t => f (2 * t)) ?_ fun t ht => lp_low ht.2
    exact hf.comp (continuous_const.mul continuous_id).continuousOn fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have k2 : ContinuousOn (lp f g) (Icc (1 / 2) 1) := by
    refine ContinuousOn.congr (f := fun t => g (2 - 2 * t)) ?_ fun t ht => lp_high h1 ht.1
    exact hg.comp (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have := k1.union_of_isClosed k2 isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this

theorem lp_zero : lp f g 0 = f 0 := by rw [lp_low (by norm_num), mul_zero]

theorem lp_one (h1 : f 1 = g 1) : lp f g 1 = g 0 := by rw [lp_high h1 (by norm_num)]; norm_num

theorem lp_mem (h1 : f 1 = g 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : lp f g t ∈ f '' Icc 0 1 ∪ g '' Icc 0 1 := by
  rcases le_total t (1 / 2) with k | k
  · rw [lp_low k]; exact Or.inl ⟨_, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
  · rw [lp_high h1 k]; exact Or.inr ⟨_, ⟨by linarith [ht.2], by linarith⟩, rfl⟩

theorem lp_ne (h1 : f 1 = g 1) {w : ℂ} (hf : w ∉ f '' Icc 0 1) (hg : w ∉ g '' Icc 0 1) : ∀ t ∈ Icc (0 : ℝ) 1, lp f g t ≠ w := fun _ ht e =>
  (lp_mem h1 ht).elim (fun k => hf (e ▸ k)) fun k => hg (e ▸ k)

/-- The increments of the logarithms along the two arcs. -/
theorem wind_lp (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (h0 : f 0 = g 0) (h1 : f 1 = g 1) {w : ℂ}
    (nf : w ∉ f '' Icc 0 1) (ng : w ∉ g '' Icc 0 1) {F G : ℝ → ℂ} (cF : ContinuousOn F (Icc 0 1)) (cG : ContinuousOn G (Icc 0 1))
    (eF : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (F t) = f t - w) (eG : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (G t) = g t - w) :
    F 1 - F 0 - (G 1 - G 0) = (windNum (lp f g) w : ℂ) * (2 * π * Complex.I) := by
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e1 : F 1 = (fun t => G t + (F 1 - G 1)) 1 := by ring
  have ex : Complex.exp (F 1 - G 1) = 1 := by
    rw [Complex.exp_sub, eF 1 i1, eG 1 i1, h1, div_self]
    exact sub_ne_zero.2 fun e => ng ⟨1, i1, e⟩
  have := windNum_spec (lp_cont hf hg h1) (lp_ne h1 nf ng) (by rw [lp_zero, lp_one h1, h0]) (L := lp F fun t => G t + (F 1 - G 1))
    (lp_cont cF (cG.add continuousOn_const) e1) fun t ht => by
      rcases le_total t (1 / 2) with k | k
      · rw [lp_low k, lp_low k]; exact eF _ ⟨by linarith [ht.1], by linarith⟩
      · rw [lp_high e1 k, lp_high h1 k, Complex.exp_add, ex, mul_one]; exact eG _ ⟨by linarith [ht.2], by linarith⟩
  rw [← this, lp_zero, lp_one e1]
  ring

/-- Loops with a common arc. -/
theorem wind_sum (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (hh : ContinuousOn h (Icc 0 1)) (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h0' : h 0 = g 0) (h1' : h 1 = g 1) {w : ℂ} (nf : w ∉ f '' Icc 0 1) (ng : w ∉ g '' Icc 0 1) (nh : w ∉ h '' Icc 0 1) :
    windNum (lp f h) w = windNum (lp f g) w - windNum (lp h g) w := by
  have nn : ∀ {k : ℝ → ℂ}, w ∉ k '' Icc 0 1 → ∀ t ∈ Icc (0 : ℝ) 1, k t ≠ w := fun n t ht e => n ⟨t, ht, e⟩
  obtain ⟨F, cF, eF⟩ := exists_lift hf (nn nf)
  obtain ⟨G, cG, eG⟩ := exists_lift hg (nn ng)
  obtain ⟨H, cH, eH⟩ := exists_lift hh (nn nh)
  have a1 := wind_lp hf hg h0 h1 nf ng cF cG eF eG
  have a2 := wind_lp hh hg h0' h1' nh ng cH cG eH eG
  have a3 := wind_lp hf hh (h0.trans h0'.symm) (h1.trans h1'.symm) nf nh cF cH eF eH
  have : ((windNum (lp f h) w : ℤ) : ℂ) * (2 * π * Complex.I) = ((windNum (lp f g) w - windNum (lp h g) w : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast; rw [sub_mul, ← a1, ← a2, ← a3]; ring
  exact_mod_cast mul_right_cancel₀ QuantumZipper.CA.Topo.two_pi_I_ne_zero' this

/-! ### The arcs outside the disc -/

/-- The arc from `-I` to `0` outside the disc, on the right for `σ = 1`, on the left for `σ = -1`. -/
def out (σ t : ℝ) : ℂ := mc + ((1 / 2 * (1 + Real.sin (π * t)) : ℝ) : ℂ) * Complex.exp (((-(π / 2) + σ * (π * t) : ℝ) : ℂ) * Complex.I)

theorem out_cont (σ : ℝ) : Continuous (out σ) := by unfold out; fun_prop

theorem sin_nn {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ Real.sin (π * t) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1) (by nlinarith [Real.pi_pos, ht.2])

theorem out_norm (σ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖out σ t - mc‖ = 1 / 2 * (1 + Real.sin (π * t)) := by
  rw [out, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [sin_nn ht])]

theorem mc_re : mc.re = 0 := by simp [mc]

theorem out_zero (σ : ℝ) : out σ 0 = -Complex.I := by
  rw [out, mul_zero, mul_zero, add_zero, Real.sin_zero, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two, mc]
  push_cast; ring

theorem out_one {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : out σ 1 = 0 := by
  rw [out, mul_one, Real.sin_pi, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mc]
  rcases hσ with rfl | rfl
  · rw [show -(π / 2) + 1 * π = π / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring
  · rw [show -(π / 2) + -1 * π = π / 2 - 2 * π by ring, Real.cos_sub_two_pi, Real.sin_sub_two_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring

theorem out_re {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ) : (out σ t).re = σ * (1 / 2 * (1 + Real.sin (π * t)) * Real.sin (π * t)) := by
  have e : Real.cos (-(π / 2) + σ * (π * t)) = σ * Real.sin (π * t) := by
    rcases hσ with rfl | rfl
    · rw [show -(π / 2) + 1 * (π * t) = π * t - π / 2 by ring, Real.cos_sub_pi_div_two, one_mul]
    · rw [show -(π / 2) + -1 * (π * t) = -(π * t + π / 2) by ring, Real.cos_neg, Real.cos_add_pi_div_two]; ring
  rw [out, Complex.add_re, mc_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, e]; ring

/-- A point of the arc on the circle is an end. -/
theorem out_end {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : ‖out σ t - mc‖ ≤ 1 / 2) : out σ t = -Complex.I ∨ out σ t = 0 := by
  rw [out_norm σ ht] at h
  have h1 : Real.sin (π * t) = 0 := le_antisymm (by linarith) (sin_nn ht)
  rcases ht.1.eq_or_lt with h2 | h2
  · left; rw [← h2, out_zero]
  rcases ht.2.eq_or_lt with h3 | h3
  · right; rw [h3, out_one hσ]
  exact absurd h1 (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h2) (by nlinarith [Real.pi_pos])).ne'

theorem out_ends (σ : ℝ) {σ' : ℝ} : out σ 0 = out σ' 0 := by rw [out_zero, out_zero]

/-- The loop of the two outer arcs. -/
theorem wind_outer {w : ℂ} (hw : ‖w - mc‖ < 1 / 2) : windNum (lp (out (-1)) (out 1)) w = -1 := by
  have e1 : out (-1) 1 = out 1 1 := by rw [out_one (Or.inr rfl), out_one (Or.inl rfl)]
  have off : ∀ (σ : ℝ) (v : ℂ), ‖v - mc‖ < 1 / 2 → v ∉ out σ '' Icc 0 1 := by
    rintro σ v hv ⟨t, ht, rfl⟩
    rw [out_norm σ ht] at hv; linarith [sin_nn ht]
  have hc : ‖mc - mc‖ < 1 / 2 := by simp
  rw [windNum_eq_of_isPreconnected (lp_cont (out_cont _).continuousOn (out_cont _).continuousOn e1) (by rw [lp_zero, lp_one e1, out_ends])
    (S := ball mc (1 / 2)) (convex_ball _ _).isPreconnected (disjoint_left.2 (by
      rintro v hv ⟨t, ht, rfl⟩
      rw [mem_ball, dist_eq_norm] at hv
      exact lp_ne e1 (off _ _ hv) (off _ _ hv) t ht rfl)) (by rwa [mem_ball, dist_eq_norm]) (w' := mc) (mem_ball_self (by norm_num))]
  have lift : ∀ σ : ℝ, ContinuousOn (fun t => ((Real.log (1 / 2 * (1 + Real.sin (π * t))) : ℝ) : ℂ) + ((-(π / 2) + σ * (π * t) : ℝ) : ℂ) * Complex.I) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (((Real.log (1 / 2 * (1 + Real.sin (π * t))) : ℝ) : ℂ) + ((-(π / 2) + σ * (π * t) : ℝ) : ℂ) * Complex.I) = out σ t - mc := by
    intro σ
    constructor
    · refine ContinuousOn.add (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.log (by fun_prop) fun t ht => ?_)) (by fun_prop)
      linarith [sin_nn ht]
    · intro t ht
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith [sin_nn ht]), out, add_sub_cancel_left]
  have := wind_lp (out_cont (-1)).continuousOn (out_cont 1).continuousOn (out_ends _) e1 (off _ _ hc) (off _ _ hc) (lift _).1 (lift _).1 (lift _).2 (lift _).2
  have h2 : ((windNum (lp (out (-1)) (out 1)) mc : ℤ) : ℂ) * (2 * π * Complex.I) = ((-1 : ℤ) : ℂ) * (2 * π * Complex.I) := by
    rw [← this]
    simp only [mul_one, mul_zero, Real.sin_pi, Real.sin_zero]
    push_cast; ring
  exact_mod_cast mul_right_cancel₀ QuantumZipper.CA.Topo.two_pi_I_ne_zero' h2

/-! ### Rays from the circle to infinity -/

/-- The ray from the centre through `q`, beyond `q`. -/
def beam (q : ℂ) : Set ℂ := (fun s : ℝ => mc + (s : ℂ) * (q - mc)) '' Ici 1

theorem beam_conn (q : ℂ) : IsPreconnected (beam q) := isPreconnected_Ici.image _ (by fun_prop)

theorem beam_self (q : ℂ) : q ∈ beam q := ⟨1, self_mem_Ici, by simp⟩

theorem beam_norm {q v : ℂ} (hq : ‖q - mc‖ = 1 / 2) (hv : v ∈ beam q) : v = q ∨ 1 / 2 < ‖v - mc‖ := by
  obtain ⟨s, hs, rfl⟩ := hv
  rcases (show (1 : ℝ) ≤ s from hs).eq_or_lt with h | h
  · left; simp [← h]
  · right
    show 1 / 2 < ‖mc + (s : ℂ) * (q - mc) - mc‖
    rw [add_sub_cancel_left, norm_mul, hq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith

theorem beam_unbounded {q : ℂ} (hq : ‖q - mc‖ = 1 / 2) : ¬ IsBounded (beam q) := fun h => by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  have h1 := hC (mc + ((2 * (|C| + ‖mc‖) + 2 : ℝ) : ℂ) * (q - mc)) ⟨_, by show (1 : ℝ) ≤ _; linarith [abs_nonneg C, norm_nonneg mc], rfl⟩
  have h2 : ‖((2 * (|C| + ‖mc‖) + 2 : ℝ) : ℂ) * (q - mc)‖ = |C| + ‖mc‖ + 1 := by
    rw [norm_mul, hq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [abs_nonneg C, norm_nonneg mc])]; ring
  have h3 := norm_sub_le (mc + ((2 * (|C| + ‖mc‖) + 2 : ℝ) : ℂ) * (q - mc)) mc
  rw [add_sub_cancel_left, h2] at h3
  linarith [le_abs_self C]

theorem beam_re (q : ℂ) {v : ℂ} (hv : v ∈ beam q) : ∃ s : ℝ, 0 < s ∧ v.re = s * q.re := by
  obtain ⟨s, hs, rfl⟩ := hv
  refine ⟨s, one_pos.trans_le hs, ?_⟩
  simp [mc_re]

/-- **Off both chords and joined to the circle: no turn.** -/
theorem wind_out (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (bf : f '' Icc 0 1 ⊆ closedBall mc (1 / 2)) (bg : g '' Icc 0 1 ⊆ closedBall mc (1 / 2)) {S : Set ℂ} (hS : IsPreconnected S)
    (df : Disjoint S (f '' Icc 0 1)) (dg : Disjoint S (g '' Icc 0 1)) {w q : ℂ} (hw : w ∈ S) (hq : q ∈ S) (hq1 : ‖q - mc‖ = 1 / 2) :
    windNum (lp f g) w = 0 := by
  refine windNum_eq_zero_of_isPreconnected (lp_cont hf hg h1) (by rw [lp_zero, lp_one h1, h0]) (S := S ∪ beam q)
    (hS.union q hq (beam_self q) (beam_conn q)) (fun h => beam_unbounded hq1 (h.subset subset_union_right)) ?_ (Or.inl hw)
  rw [disjoint_left]
  rintro v hv ⟨t, ht, rfl⟩
  have key : ∀ A : Set ℂ, A ⊆ closedBall mc (1 / 2) → Disjoint S A → lp f g t ∉ A := fun A hA hd h => by
    rcases hv with hv | hv
    · exact disjoint_left.1 hd hv h
    · rcases beam_norm hq1 hv with e | e
      · exact disjoint_left.1 hd hq (e ▸ h)
      · have := hA h; rw [mem_closedBall, dist_eq_norm] at this; linarith
  exact (lp_mem h1 ht).elim (key _ bf df) (key _ bg dg)

/-- Off one chord and joined to the other half of the circle: the chord does not turn against the outer arc on its side. -/
theorem wind_side {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 = -Complex.I) (h1 : f 1 = 0)
    (bf : f '' Icc 0 1 ⊆ closedBall mc (1 / 2)) {S : Set ℂ} (hS : IsPreconnected S) (hSb : S ⊆ closedBall mc (1 / 2)) (df : Disjoint S (f '' Icc 0 1))
    {w q : ℂ} (hw : w ∈ S) (hq : q ∈ S) (hq1 : ‖q - mc‖ = 1 / 2) (hq2 : 0 < σ * q.re) : windNum (lp f (out (-σ))) w = 0 := by
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1' : f 1 = out (-σ) 1 := by rw [h1, out_one hσ']
  refine windNum_eq_zero_of_isPreconnected (lp_cont hf (out_cont _).continuousOn h1') (by rw [lp_zero, lp_one h1', h0, out_zero]) (S := S ∪ beam q)
    (hS.union q hq (beam_self q) (beam_conn q)) (fun h => beam_unbounded hq1 (h.subset subset_union_right)) ?_ (Or.inl hw)
  rw [disjoint_left]
  rintro v hv ⟨t, ht, rfl⟩
  rcases lp_mem h1' ht with h | ⟨u, hu, e⟩
  · rcases hv with hv | hv
    · exact disjoint_left.1 df hv h
    · rcases beam_norm hq1 hv with e | e
      · exact disjoint_left.1 df hq (e ▸ h)
      · have := bf h; rw [mem_closedBall, dist_eq_norm] at this; linarith
  · rw [← e] at hv
    rcases hv with hv | hv
    · have h2 := hSb hv
      rw [mem_closedBall, dist_eq_norm] at h2
      rcases out_end hσ' hu h2 with h3 | h3
      · rw [h3, ← h0] at hv; exact disjoint_left.1 df hv ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      · rw [h3, ← h1] at hv; exact disjoint_left.1 df hv ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · obtain ⟨s, hs, h2⟩ := beam_re q hv
      rw [out_re hσ'] at h2
      have h3 : 0 ≤ 1 / 2 * (1 + Real.sin (π * u)) * Real.sin (π * u) := mul_nonneg (by linarith [sin_nn hu]) (sin_nn hu)
      have h4 := mul_pos hs hq2
      have h5 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      nlinarith [congrArg (fun x => σ * x) h2]

/-- **Between the chords: one negative turn.** -/
theorem wind_in (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (f0 : f 0 = -Complex.I) (f1 : f 1 = 0) (g0 : g 0 = -Complex.I) (g1 : g 1 = 0)
    (bf : f '' Icc 0 1 ⊆ closedBall mc (1 / 2)) (bg : g '' Icc 0 1 ⊆ closedBall mc (1 / 2)) {S T : Set ℂ} (hS : IsPreconnected S) (hT : IsPreconnected T)
    (hSb : S ⊆ closedBall mc (1 / 2)) (hTb : T ⊆ closedBall mc (1 / 2)) (df : Disjoint S (f '' Icc 0 1)) (dg : Disjoint T (g '' Icc 0 1))
    {w q r : ℂ} (hwS : w ∈ S) (hwT : w ∈ T) (hq : q ∈ S) (hr : r ∈ T) (hq1 : ‖q - mc‖ = 1 / 2) (hr1 : ‖r - mc‖ = 1 / 2) (hq2 : 0 < q.re) (hr2 : r.re < 0)
    (hw : ‖w - mc‖ < 1 / 2) : windNum (lp f g) w = -1 := by
  have a1 := wind_side (Or.inl rfl) hf f0 f1 bf hS hSb df hwS hq hq1 (by linarith)
  have a2 := wind_side (Or.inr rfl) hg g0 g1 bg hT hTb dg hwT hr hr1 (by linarith)
  rw [neg_neg] at a2
  have off : ∀ σ : ℝ, w ∉ out σ '' Icc 0 1 := by
    rintro σ ⟨t, ht, rfl⟩
    rw [out_norm σ ht] at hw; linarith [sin_nn ht]
  have c := fun σ => (out_cont σ).continuousOn (s := Icc 0 1)
  have o1 := out_one (Or.inl rfl)
  have o2 := out_one (Or.inr rfl)
  have a3 := wind_sum hf (c 1) hg (f0.trans (out_zero _).symm) (f1.trans o1.symm) (g0.trans (out_zero _).symm) (g1.trans o1.symm)
    (disjoint_left.1 df hwS) (off 1) (disjoint_left.1 dg hwT)
  have a7 := wind_sum hf (c (-1)) (c 1) (f0.trans (out_zero _).symm) (f1.trans o2.symm) (out_ends _) (o1.trans o2.symm) (disjoint_left.1 df hwS) (off _) (off 1)
  have a8 := wind_sum (c (-1)) (c (-1)) (c 1) rfl rfl (out_ends _) (o1.trans o2.symm) (off _) (off _) (off 1)
  have a9 := wind_sum (c (-1)) (c (-1)) (c (-1)) rfl rfl rfl rfl (off _) (off _) (off _)
  have b1 := wind_outer hw
  rw [a3, a2, a7, a1]
  omega

/-- **Two loops which are equal at the times when one of them is in the open set `Z'`** turn in the same way near a point of `Z'`. -/
theorem wind_same {γ β : ℝ → ℂ} {Z' : Set ℂ} (hZ : IsOpen Z') {P : ℂ} (hP : P ∈ Z') (hγ : ContinuousOn γ (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (lγ : γ 0 = γ 1) (lβ : β 0 = β 1) (hin : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ Z' ∨ β t ∈ Z' → β t = γ t) :
    ∃ r > 0, ∀ z₁ ∈ ball P r, ∀ z₂ ∈ ball P r, z₁ ∉ γ '' Icc 0 1 → z₂ ∉ γ '' Icc 0 1 →
      windNum β z₁ + windNum γ z₂ = windNum β z₂ + windNum γ z₁ := by
  obtain ⟨δ, hδ, hδZ⟩ := Metric.isOpen_iff.1 hZ P hP
  refine ⟨δ / 16, by positivity, fun z₁ h₁ z₂ h₂ n₁ n₂ => ?_⟩
  have k₁ : ‖z₁ - P‖ < δ / 16 := by rwa [mem_ball, dist_eq_norm] at h₁
  have k₂ : ‖z₂ - P‖ < δ / 16 := by rwa [mem_ball, dist_eq_norm] at h₂
  have offγ : ∀ {z : ℂ}, z ∉ γ '' Icc 0 1 → ∀ t ∈ Icc (0:ℝ) 1, γ t ≠ z := fun n t ht e => n ⟨t, ht, e⟩
  have offβ : ∀ {z : ℂ}, z ∈ ball P (δ / 16) → z ∉ γ '' Icc 0 1 → ∀ t ∈ Icc (0:ℝ) 1, β t ≠ z := fun {z} hz n t ht e => by
    have h1 : β t ∈ Z' := hδZ (e ▸ ball_subset_ball (by linarith) hz)
    exact n ⟨t, ht, (hin t ht (Or.inr h1)).symm.trans e⟩
  refine N79_1FedPtr.wind_four hβ hγ hβ hγ lβ lγ lβ lγ (offβ h₁ n₁) (offγ n₂) (offβ h₂ n₂) (offγ n₁) fun t ht => ?_
  have b1 := sub_ne_zero.2 (offβ h₁ n₁ t ht)
  have b2 := sub_ne_zero.2 (offβ h₂ n₂ t ht)
  have g1 := sub_ne_zero.2 (offγ n₁ t ht)
  have g2 := sub_ne_zero.2 (offγ n₂ t ht)
  by_cases hm : γ t ∈ Z' ∨ β t ∈ Z'
  · rw [hin t ht hm, mul_comm, div_self (mul_ne_zero g2 g1)]; norm_num
  · have far : ∀ v : ℂ, v ∉ Z' → v - z₂ ≠ 0 → ‖(v - z₁) / (v - z₂) - 1‖ ≤ 1 / 4 := fun v hv h0 => by
      have h3 : δ ≤ ‖v - P‖ := not_lt.1 fun h => hv (hδZ (by rwa [mem_ball, dist_eq_norm]))
      have h4 : ‖v - P‖ ≤ ‖v - z₂‖ + ‖z₂ - P‖ := by simpa using norm_add_le (v - z₂) (z₂ - P)
      have h5 : ‖z₂ - z₁‖ ≤ ‖z₂ - P‖ + ‖z₁ - P‖ := by simpa using norm_sub_le (z₂ - P) (z₁ - P)
      rw [show (v - z₁) / (v - z₂) - 1 = (z₂ - z₁) / (v - z₂) by field_simp; ring, norm_div, div_le_iff₀ (norm_pos_iff.2 h0)]
      linarith
    have := N79_1FedPtr.re_quot (far _ (fun h => hm (Or.inr h)) b2) (far _ (fun h => hm (Or.inl h)) g2)
    rwa [show (β t - z₁) * (γ t - z₂) / ((β t - z₂) * (γ t - z₁)) = (β t - z₁) / (β t - z₂) / ((γ t - z₁) / (γ t - z₂)) by field_simp]

end IGBlueprint.Lib.N11_4Aco
