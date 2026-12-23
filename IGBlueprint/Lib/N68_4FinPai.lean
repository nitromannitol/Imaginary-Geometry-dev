import IGBlueprint.Lib.N68_4FinBox

/-!
# Node 68.4: a continuous injective map multiplies the winding of a pair by an odd number

`pair_odd`: let `F` be continuous and injective on a convex set `S` with an inner point. There is an odd `k` such that the winding of `(F ∘ P, F ∘ Q)` is `k` times
the winding of `(P, Q)`. A pair `z ≠ w` of `S` is moved to the pair `c ± δ e`, where `e` is the direction of `z - w`; there `F` is an odd function of `e`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

/-- The four sides of a square of non-zero values. -/
theorem inc_square {G : ℝ × ℝ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hG : ContinuousOn G (Icc a b ×ˢ Icc c d)) (h0 : ∀ p ∈ Icc a b ×ˢ Icc c d, G p ≠ 0) :
    inc (fun s => G (s, c)) a b + inc (fun t => G (b, t)) c d = inc (fun t => G (a, t)) c d + inc (fun s => G (s, d)) a b := by
  obtain ⟨L, h1, h2⟩ := log_open (E := ℝ × ℝ) (F := fun p => G (cl a b p.1, cl c d p.2)) isOpen_univ convex_univ
    (hG.comp_continuous ((cl_cont.comp continuous_fst).prodMk (cl_cont.comp continuous_snd)) fun p => ⟨cl_mem hab _, cl_mem hcd _⟩).continuousOn
    fun p _ => h0 _ ⟨cl_mem hab _, cl_mem hcd _⟩
  have hL : Continuous L := continuousOn_univ.1 h1
  have e1 : ∀ t ∈ Icc c d, IsLog (fun s => G (s, t)) (fun s => L (s, t)) a b := fun t ht =>
    ⟨(hL.comp (by fun_prop)).continuousOn, fun s hs => by rw [h2 _ (mem_univ _)]; simp only [cl_of hs, cl_of ht]⟩
  have e2 : ∀ s ∈ Icc a b, IsLog (fun t => G (s, t)) (fun t => L (s, t)) c d := fun s hs =>
    ⟨(hL.comp (by fun_prop)).continuousOn, fun t ht => by rw [h2 _ (mem_univ _)]; simp only [cl_of hs, cl_of ht]⟩
  rw [inc_eq (e1 c (left_mem_Icc.2 hcd)) hab, inc_eq (e1 d (right_mem_Icc.2 hcd)) hab, inc_eq (e2 a (left_mem_Icc.2 hab)) hcd, inc_eq (e2 b (right_mem_Icc.2 hab)) hcd]
  ring

/-- The direction of a non-zero number. -/
def dr (x : ℂ) : ℂ := x / ‖x‖

theorem dr_norm {x : ℂ} (h : x ≠ 0) : ‖dr x‖ = 1 := by
  rw [dr, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

theorem dr_mul (x : ℂ) (h : x ≠ 0) : (‖x‖ : ℂ) * dr x = x := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))

theorem dr_exp (ℓ : ℂ) : dr (Complex.exp ℓ) = Complex.exp (ℓ.im * Complex.I) := by
  have h : (‖Complex.exp ℓ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))
  rw [dr, div_eq_iff h, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, add_comm, Complex.re_add_im]

theorem dr_cont : ContinuousOn dr {0}ᶜ :=
  continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn fun _ hx => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)

/-- The motion of a pair to the standard pair: the first point for the sign `1`, the second one for `-1`. -/
def mv (c : ℂ) (δ : ℝ) (σ : ℝ) (x e : ℂ) (τ : ℝ) : ℂ := ((1 - τ : ℝ) : ℂ) * x + (τ : ℂ) * (c + (σ * δ : ℝ) * e)

theorem mv_cont {X : Type*} [TopologicalSpace X] {A : Set X} {x e : X → ℂ} {τ : X → ℝ} {c : ℂ} {δ σ : ℝ} (hx : ContinuousOn x A) (he : ContinuousOn e A)
    (hτ : ContinuousOn τ A) : ContinuousOn (fun y => mv c δ σ (x y) (e y) (τ y)) A :=
  have h := Complex.continuous_ofReal
  ((h.comp_continuousOn (continuousOn_const.sub hτ)).mul hx).add ((h.comp_continuousOn hτ).mul (continuousOn_const.add (continuousOn_const.mul he)))

section Pair

variable {S : Set ℂ} {F : ℂ → ℂ} {c : ℂ} {δ : ℝ}

/-- The function on pairs. -/
def Ph (F : ℂ → ℂ) (c : ℂ) (δ : ℝ) (p : ℂ × ℂ) (τ : ℝ) : ℂ := F (mv c δ 1 p.1 (dr (p.1 - p.2)) τ) - F (mv c δ (-1) p.2 (dr (p.1 - p.2)) τ)

theorem mv_mem (hS : Convex ℝ S) (hB : closedBall c δ ⊆ S) {σ : ℝ} (hσ : |σ| = 1) (hδ : 0 < δ) {x e : ℂ} (hx : x ∈ S) (he : ‖e‖ = 1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    mv c δ σ x e τ ∈ S := by
  have h1 : c + (σ * δ : ℝ) * e ∈ S := hB (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos hδ])
  have := hS hx h1 (sub_nonneg.2 hτ.2) hτ.1 (by ring)
  simpa only [mv, Complex.real_smul] using this

theorem Ph_ne (hS : Convex ℝ S) (hB : closedBall c δ ⊆ S) (hδ : 0 < δ) (hi : InjOn F S) {p : ℂ × ℂ} (h1 : p.1 ∈ S) (h2 : p.2 ∈ S) (hne : p.1 ≠ p.2) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : Ph F c δ p τ ≠ 0 := by
  have h0 := sub_ne_zero.2 hne
  have hn := dr_norm h0
  intro h
  have e := hi (mv_mem hS hB (by simp) hδ h1 hn hτ) (mv_mem hS hB (by simp) hδ h2 hn hτ) (sub_eq_zero.1 h)
  have e2 : (((1 - τ) * ‖p.1 - p.2‖ + 2 * δ * τ : ℝ) : ℂ) * dr (p.1 - p.2) = 0 := by
    have k := dr_mul _ h0
    have : (((1 - τ) * ‖p.1 - p.2‖ + 2 * δ * τ : ℝ) : ℂ) * dr (p.1 - p.2) = ((1 - τ : ℝ) : ℂ) * ((‖p.1 - p.2‖ : ℂ) * dr (p.1 - p.2)) + 2 * δ * τ * dr (p.1 - p.2) := by
      push_cast; ring
    rw [this, k]
    simp only [mv] at e
    push_cast at e ⊢
    linear_combination e
  rcases mul_eq_zero.1 e2 with h3 | h3
  · have h4 : (1 - τ) * ‖p.1 - p.2‖ + 2 * δ * τ = 0 := by exact_mod_cast h3
    have h5 := norm_pos_iff.2 h0
    have h6 : 0 ≤ (1 - τ) * ‖p.1 - p.2‖ := mul_nonneg (sub_nonneg.2 hτ.2) h5.le
    have h7 : 0 ≤ 2 * δ * τ := by have := hτ.1; positivity
    have h8 : τ = 0 := by
      by_contra h9
      have : 0 < τ := hτ.1.lt_of_ne' h9
      have : 0 < 2 * δ * τ := by positivity
      linarith
    rw [h8] at h4; simp at h4; exact h0 h4
  · rw [h3, norm_zero] at hn; exact zero_ne_one hn

/-- The part of the increment which depends only on the pair. -/
def Vp (F : ℂ → ℂ) (c : ℂ) (δ : ℝ) (p : ℂ × ℂ) : ℂ := inc (Ph F c δ p) 0 1

/-- The odd function on the circle. -/
def gg (F : ℂ → ℂ) (c : ℂ) (δ : ℝ) (e : ℂ) : ℂ := F (c + δ * e) - F (c - δ * e)

theorem gg_neg (e : ℂ) : gg F c δ (-e) = -gg F c δ e := by unfold gg; rw [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, neg_sub]

/-- **The number `k`** of the odd function, and the function without its winding. -/
theorem exists_odd (hB : closedBall c δ ⊆ S) (hδ : 0 < δ) (hc : ContinuousOn F S) (hi : InjOn F S) : ∃ (k : ℤ) (l : ℝ → ℂ), k ≠ 0 ∧ Continuous l ∧
    (∀ θ, Complex.exp (l θ) = gg F c δ (Complex.exp (θ * Complex.I))) ∧ ∀ (θ : ℝ) (n : ℤ), l (θ + n * (2 * π)) = l θ + n * (2 * π * k * Complex.I) := by
  have hm : ∀ (θ : ℝ) (s : ℝ), |s| = 1 → c + (s * δ : ℝ) * Complex.exp (θ * Complex.I) ∈ S := fun θ s hs => hB (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, hs,
      one_mul, abs_of_pos hδ])
  have hm1 : ∀ θ : ℝ, c + δ * Complex.exp (θ * Complex.I) ∈ S := fun θ => by simpa using hm θ 1 (by simp)
  have hm2 : ∀ θ : ℝ, c - δ * Complex.exp (θ * Complex.I) ∈ S := fun θ => by simpa [sub_eq_add_neg] using hm θ (-1) (by simp)
  have hgc : Continuous fun θ : ℝ => gg F c δ (Complex.exp (θ * Complex.I)) :=
    (hc.comp_continuous (by fun_prop) hm1).sub (hc.comp_continuous (by fun_prop) hm2)
  have hg0 : ∀ θ : ℝ, gg F c δ (Complex.exp (θ * Complex.I)) ≠ 0 := fun θ h => by
    have e := hi (hm1 θ) (hm2 θ) (sub_eq_zero.1 h)
    have : (δ : ℂ) * Complex.exp (θ * Complex.I) = 0 := by linear_combination e / 2
    exact (mul_ne_zero (Complex.ofReal_ne_zero.2 hδ.ne') (Complex.exp_ne_zero _)) this
  obtain ⟨l, h1, h2⟩ := log_open (E := ℝ) isOpen_univ convex_univ hgc.continuousOn fun θ _ => hg0 θ
  have hl : Continuous l := continuousOn_univ.1 h1
  replace h2 : ∀ θ : ℝ, Complex.exp (l θ) = gg F c δ (Complex.exp (θ * Complex.I)) := fun θ => h2 θ (mem_univ _)
  -- half a turn
  have hpi : ∀ θ : ℝ, Complex.exp (((θ + π : ℝ) : ℂ) * Complex.I) = -Complex.exp (θ * Complex.I) := fun θ => by
    push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hc2 : ∀ θ : ℝ, l (θ + π) - l θ = l (0 + π) - l 0 := fun θ => by
    have := QuantumZipper.FieldLawler.flts_sub_const (f := fun θ => l (θ + π)) (g := fun θ => l θ + π * Complex.I) isPreconnected_univ
      (hl.comp (by fun_prop)).continuousOn (by fun_prop) (fun θ _ => by
        rw [h2, hpi, gg_neg, Complex.exp_add, h2, Complex.exp_pi_mul_I, mul_neg_one]) (mem_univ θ) (mem_univ 0)
    linear_combination this
  obtain ⟨m, hm'⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show Complex.exp (l (0 + π)) = Complex.exp (l 0 + π * Complex.I) by
    rw [h2, hpi, gg_neg, Complex.exp_add, h2, Complex.exp_pi_mul_I, mul_neg_one])
  have h3 : ∀ θ : ℝ, l (θ + π) = l θ + (2 * m + 1) * (π * Complex.I) := fun θ => by
    have := hc2 θ
    linear_combination this + hm'
  have h4 : ∀ θ : ℝ, l (θ + 2 * π) = l θ + 2 * π * ((2 * m + 1 : ℤ) : ℂ) * Complex.I := fun θ => by
    rw [show θ + 2 * π = θ + π + π by ring, h3, h3]; push_cast; ring
  refine ⟨2 * m + 1, l, by omega, hl, h2, fun θ n => ?_⟩
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have := h4 (θ + (i : ℤ) * (2 * π))
    rw [show θ + ((i + 1 : ℤ) : ℝ) * (2 * π) = θ + ((i : ℤ) : ℝ) * (2 * π) + 2 * π by push_cast; ring, this, ih]
    push_cast; ring
  | pred i ih =>
    have := h4 (θ + ((-i - 1 : ℤ) : ℝ) * (2 * π))
    rw [show θ + ((-i - 1 : ℤ) : ℝ) * (2 * π) + 2 * π = θ + ((-i : ℤ) : ℝ) * (2 * π) by push_cast; ring, ih] at this
    linear_combination (norm := (push_cast; ring)) -this

/-- **One side**: the increment is `k` times the change of the angle, and a difference of a function of the pair. -/
theorem edge (hS : Convex ℝ S) (hB : closedBall c δ ⊆ S) (hδ : 0 < δ) (hc : ContinuousOn F S) (hi : InjOn F S) : ∃ (k : ℤ) (C : ℂ → ℂ → ℂ), k ≠ 0 ∧
    ∀ (p q : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn p (Icc a b) → ContinuousOn q (Icc a b) → MapsTo p (Icc a b) S → MapsTo q (Icc a b) S →
      (∀ s ∈ Icc a b, p s ≠ q s) → inc (fun s => F (p s) - F (q s)) a b = k * (inc (fun s => p s - q s) a b).im * Complex.I + C (p b) (q b) - C (p a) (q a) := by
  obtain ⟨k, l, hk, hl, h1, h2⟩ := exists_odd hB hδ hc hi
  refine ⟨k, fun x y => l (x - y).arg - k * (x - y).arg * Complex.I - Vp F c δ (x, y), hk, fun p q a b hab cp cq mp mq hne => ?_⟩
  have hn : Nz (fun s => p s - q s) a b := ⟨cp.sub cq, fun s hs => sub_ne_zero.2 (hne s hs)⟩
  have hd : ContinuousOn (fun s => dr (p s - q s)) (Icc a b) := dr_cont.comp hn.1 hn.2
  have key := inc_square (G := fun x => Ph F c δ (p x.1, q x.1) x.2) hab zero_le_one (by
    have cp' : ContinuousOn (fun x : ℝ × ℝ => p x.1) (Icc a b ×ˢ Icc 0 1) := cp.comp continuousOn_fst fun x hx => hx.1
    have cq' : ContinuousOn (fun x : ℝ × ℝ => q x.1) (Icc a b ×ˢ Icc 0 1) := cq.comp continuousOn_fst fun x hx => hx.1
    have cd' : ContinuousOn (fun x : ℝ × ℝ => dr (p x.1 - q x.1)) (Icc a b ×ˢ Icc 0 1) := hd.comp continuousOn_fst fun x hx => hx.1
    refine (hc.comp (mv_cont cp' cd' continuousOn_snd) fun x hx => ?_).sub (hc.comp (mv_cont cq' cd' continuousOn_snd) fun x hx => ?_)
    · exact mv_mem hS hB (by simp) hδ (mp hx.1) (dr_norm (hn.2 _ hx.1)) hx.2
    · exact mv_mem hS hB (by simp) hδ (mq hx.1) (dr_norm (hn.2 _ hx.1)) hx.2)
    fun x hx => Ph_ne hS hB hδ hi (mp hx.1) (mq hx.1) (hne _ hx.1) hx.2
  have e0 : (fun s => Ph F c δ (p s, q s) 0) = fun s => F (p s) - F (q s) := by funext s; simp [Ph, mv]
  have e1 : (fun s => Ph F c δ (p s, q s) 1) = fun s => gg F c δ (dr (p s - q s)) := by funext s; simp [Ph, mv, gg, sub_eq_add_neg]
  simp only [e0, e1] at key
  change _ + Vp F c δ (p b, q b) = Vp F c δ (p a, q a) + _ at key
  obtain ⟨L, hL⟩ := hn.log hab
  have e2 : inc (fun s => gg F c δ (dr (p s - q s))) a b = l (L b).im - l (L a).im :=
    inc_eq (L := fun s => l (L s).im) ⟨hl.comp_continuousOn (Complex.continuous_im.comp_continuousOn hL.1), fun s hs => by rw [h1, ← dr_exp, hL.2 s hs]⟩ hab
  have e3 : ∀ s ∈ Icc a b, l (L s).im = l (p s - q s).arg + k * ((L s).im - (p s - q s).arg) * Complex.I := fun s hs => by
    have h3 : Complex.exp (L s) = Complex.exp (Complex.log (p s - q s)) := by rw [hL.2 s hs, Complex.exp_log (hn.2 s hs)]
    obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    have h4 := congrArg Complex.im hn'
    have h5 : (L s).im = (p s - q s).arg + n * (2 * π) := by rw [h4]; simp [Complex.log_im]
    rw [h5, h2]; push_cast; ring
  rw [e2, e3 b (right_mem_Icc.2 hab), e3 a (left_mem_Icc.2 hab)] at key
  rw [inc_eq hL hab, Complex.sub_im]
  push_cast
  linear_combination key

/-- **The winding of a pair under an injective map.** -/
theorem pair_odd (hS : Convex ℝ S) (hB : closedBall c δ ⊆ S) (hδ : 0 < δ) (hc : ContinuousOn F S) (hi : InjOn F S) : ∃ k : ℤ, k ≠ 0 ∧
    ∀ (P Q : ℝ → ℂ) (a b u v : ℝ), Gd P a b Q u v → MapsTo P (Icc a b) S → MapsTo Q (Icc u v) S →
      box (F ∘ P) a b (F ∘ Q) u v = k * (box P a b Q u v).im * Complex.I := by
  obtain ⟨k, C, hk, h⟩ := edge hS hB hδ hc hi
  refine ⟨k, hk, fun P Q a b u v g mP mQ => ?_⟩
  have ha := left_mem_Icc.2 g.hab
  have hb := right_mem_Icc.2 g.hab
  have hu := left_mem_Icc.2 g.hcd
  have hv := right_mem_Icc.2 g.hcd
  have i1 := h P (fun _ => Q u) a b g.hab g.cP continuousOn_const mP (fun _ _ => mQ hu) g.q0
  have i2 := h (fun _ => P b) Q u v g.hcd continuousOn_const g.cQ (fun _ _ => mP hb) mQ g.p1
  have i3 := h P (fun _ => Q v) a b g.hab g.cP continuousOn_const mP (fun _ _ => mQ hv) g.q1
  have i4 := h (fun _ => P a) Q u v g.hcd continuousOn_const g.cQ (fun _ _ => mP ha) mQ g.p0
  simp only [box, Function.comp_apply, i1, i2, i3, i4, Complex.sub_im, Complex.add_im]
  push_cast; ring

end Pair

end IGBlueprint.Lib.N68_4Fin
