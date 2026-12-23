import IGBlueprint.Lib.N53_3FinChC
import IGBlueprint.Lib.N53_3FinLoB

/-!
# Node 53.3: the heights on the two shores of a cut

`up_shore`: the height on the upper wall, seen from the target. `lo_shore`: the height on the next lower wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Ch

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (Chart lift lift_deck)
open IGBlueprint.Lib.N53_2Fin (Om Cell Fl lo up ShrU ShrD imp)
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt)
open IGBlueprint.Lib.N46_3Fin.RdX (Et Lbk)
open IGBlueprint.Lib.N29_5Fin (pk lt lineArc lineArc_mid pk_injective pk_mem lt_strictMono)
open IGBlueprint.Lib.N48_4Fin (sig_mem lt_sig)
open IGBlueprint.Lib.N40_4Fin (LineP)

variable {U : Window} {s : ℝ} {f : SphereMap}

/-- The inverse of a strictly monotone continuous function on an interval. -/
theorem inv_mono {c : ℝ → ℝ} {μ ν : ℝ} (hμν : μ ≤ ν) (h1 : StrictMonoOn c (Icc μ ν)) (h2 : ContinuousOn c (Icc μ ν)) :
    ∃ g : ℝ → ℝ, StrictMonoOn g (Ioo (c μ) (c ν)) ∧ ContinuousOn g (Ioo (c μ) (c ν)) ∧ ∀ x ∈ Ioo (c μ) (c ν), g x ∈ Ioo μ ν ∧ c (g x) = x := by
  rcases hμν.eq_or_lt with rfl | hμ
  · refine ⟨id, strictMonoOn_id, continuousOn_id, fun x hx => absurd (hx.1.trans hx.2) (lt_irrefl _)⟩
  have h3 : ∀ x ∈ Ioo (c μ) (c ν), ∃ q ∈ Ioo μ ν, c q = x := fun x hx => by
    obtain ⟨q, hq, e⟩ := intermediate_value_Icc hμ.le h2 (Ioo_subset_Icc_self hx)
    exact ⟨q, ⟨lt_of_le_of_ne hq.1 fun h => hx.1.ne (by rw [h, e]), lt_of_le_of_ne hq.2 fun h => hx.2.ne (by rw [← h, e])⟩, e⟩
  choose! g g1 g2 using h3
  have g3 : StrictMonoOn g (Ioo (c μ) (c ν)) := fun x hx y hy hxy =>
    (h1.lt_iff_lt (Ioo_subset_Icc_self (g1 x hx)) (Ioo_subset_Icc_self (g1 y hy))).1 (by rwa [g2 x hx, g2 y hy])
  refine ⟨g, g3, fun x hx => (g3.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hx) (mem_of_superset (isOpen_Ioo.mem_nhds (g1 x hx)) fun q hq => ?_)).continuousWithinAt,
    fun x hx => ⟨g1 x hx, g2 x hx⟩⟩
  have hm : c q ∈ Ioo (c μ) (c ν) := ⟨h1 ⟨le_rfl, hμ.le⟩ (Ioo_subset_Icc_self hq) hq.1, h1 (Ioo_subset_Icc_self hq) ⟨hμ.le, le_rfl⟩ hq.2⟩
  exact ⟨c q, hm, h1.injOn (Ioo_subset_Icc_self (g1 _ hm)) (Ioo_subset_Icc_self hq) (g2 _ hm)⟩

/-- The value of the lifted chart from the packed value. -/
theorem val_of_imp {x : ℝ} {z : ℂ} (h : imp f s x = pt (pk z)) : Fn f x ∧ lift f s x = z := by
  unfold imp at h
  split_ifs at h with h1
  · exact absurd (OnePoint.coe_injective h) fun e => by
      have := pk_mem z
      rw [← e] at this
      simp [N29_5Fin.Diam] at this
  · refine ⟨?_, pk_injective (OnePoint.coe_injective h)⟩
    show f (pt (Complex.exp (Complex.I * x))) ≠ pole
    rw [N45_1Fin.cis_eq]; exact h1

variable {c : ThinCut} {T : Set ℂ} {l h : ℝ} {a : ℝ → ℝ} {σ₁ τ₁ β : ℝ} {F : PlaneField}

theorem lt_cont : ContinuousOn lt (Ioo 0 1) := fun q hq => by
  refine (lt_strictMono.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hq) (mem_of_superset univ_mem fun t _ => ?_)).continuousWithinAt
  exact ⟨Real.sigmoid t, sig_mem t, lt_sig t⟩

theorem lt_ge {t q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (h : Real.sigmoid t ≤ q) : t ≤ lt q := by
  rw [← lt_sig t]; exact lt_strictMono.monotoneOn (sig_mem t) hq h

/-- The past is outside. -/
theorem off_T (C : Cell c U T l h) {z : ℂ} (hz : z ∈ T) : z ∉ Om U := fun hO => C.dom.off z hO ⟨0, by rw [N53_2Fin.deck_zero']; exact hz⟩

/-- **The height on the upper wall, seen from the target.** -/
theorem up_shore (C : Cell c U T l h) (t : Turn c U l h s f a σ₁ τ₁ β) (hb : LineP (wallLines c.p c.d).2)
    (hL : ∀ s, Lbk c.p F (wallLines c.p c.d).2 s) {x₀ : ℝ} (hx : x₀ ∈ Ioo (a (c.newEdge .right)) β) :
    RdAt F (Complex.exp ∘ lift f s) (Et c.p (thE f s) (lift f s)) x₀ (-lam c.p.q - 3 * π / 2 * c.p.σ) := by
  obtain ⟨k, k1, k2, k3, k4, k5⟩ := t.shU
  obtain ⟨g, g1, g2, g3⟩ := inv_mono t.jo.s1.1 k1 k2
  rw [k3, k4] at g1 g2 g3
  have hh := sig_mem h
  have hq : ∀ x ∈ Ioo (a (c.newEdge .right)) β, g x ∈ Ioo (0 : ℝ) 1 := fun x hx => ⟨hh.1.trans (g3 x hx).1.1, (g3 x hx).1.2.trans_le t.jo.s1.2⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 isOpen_Ioo _ hx
  rw [Real.ball_eq_Ioo] at hsub
  have hv : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), Fn f x ∧ lift f s x = up c (lt (g x)) := fun x hx => by
    refine val_of_imp ?_
    have h1 := g3 x (hsub hx)
    rw [← lineArc_mid (hq x (hsub hx)), ← k5 _ (Ioo_subset_Icc_self h1.1), h1.2]
  have := shore t.ch (T := F) (p := c.p) hb.line hb.I hb.arg (τ₀ := h) (fun t ht => off_T C ((C.raw.memP t).2 ht)) hδ (ρ := fun x => lt (g x))
    (lt_cont.comp (g2.mono hsub) fun x hx => hq x (hsub hx)) (σ := .left)
    (fun x hx y hy hxy => by simpa [Side.opp, Side.sign] using lt_strictMono (hq x (hsub hx)) (hq y (hsub hy)) (g1 (hsub hx) (hsub hy) hxy))
    (fun x hx => lt_ge (hq x (hsub hx)) (g3 x (hsub hx)).1.1.le) (fun x hx => (hv x hx).1) (fun x hx => (hv x hx).2) (hL _)
  convert this using 1
  have ho : (wallLines c.p c.d).2.offset = -(3 * π / 2) * c.p.σ - ((0 : ℤ) : ℝ) * c.p.r := rfl
  rw [ho]; simp [Side.sign, Side.select]; ring

/-- **The height on the lower wall, seen from the target.** -/
theorem lo_shore (C : Cell c U T l h) (t : Turn c U l h s f a σ₁ τ₁ β) (hb : LineP (wallLines c.p c.d).1)
    (hL : ∀ s, Lbk c.p F (wallLines c.p c.d).1 s) {x₀ : ℝ} (hx : x₀ ∈ Ioo (β - 2 * π) (a (c.newEdge .left))) :
    RdAt F (Complex.exp ∘ lift f s) (Et c.p (thE f s) (lift f s)) x₀ (lam c.p.q - 5 * π / 2 * c.p.σ) := by
  obtain ⟨k, k1, k2, k3, k4, k5⟩ := t.shD
  obtain ⟨g, g1, g2, g3⟩ := inv_mono (c := fun q => -k q) t.jo.t1.1 (fun x hx y hy hxy => neg_lt_neg (k1 hx hy hxy)) k2.neg
  rw [k3, k4] at g1 g2 g3
  have hh := sig_mem l
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 isOpen_Ioo _ hx
  rw [Real.ball_eq_Ioo] at hsub
  have hm : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), -(x + 2 * π) ∈ Ioo (-(a (c.newEdge .left) + 2 * π)) (-β) := fun x hx => by
    have := hsub hx; constructor <;> linarith [this.1, this.2]
  have hq : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), g (-(x + 2 * π)) ∈ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨hh.1.trans (g3 _ (hm x hx)).1.1, (g3 _ (hm x hx)).1.2.trans_le t.jo.t1.2⟩
  have hv : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), Fn f x ∧ lift f s x = lo c (lt (g (-(x + 2 * π)))) := fun x hx => by
    have h1 := g3 _ (hm x hx)
    have h2 : k (g (-(x + 2 * π))) = x + 2 * π := by linarith [h1.2]
    obtain ⟨a1, a2⟩ := val_of_imp (f := f) (s := s) (x := x + 2 * π) (z := deck 1 (lo c (lt (g (-(x + 2 * π)))))) (by
      have h3 := k5 _ (Ioo_subset_Icc_self h1.1)
      rw [h2, lineArc_mid (hq x hx)] at h3; exact h3)
    have e1 : ((x + 2 * π : ℝ) : ℂ) = (x : ℂ) + 2 * π * ((1 : ℤ) : ℂ) := by push_cast; ring
    constructor
    · unfold Fn at a1 ⊢
      rw [e1] at a1
      convert a1 using 3
      rw [mul_add, Complex.exp_add, show Complex.I * (2 * π * ((1 : ℤ) : ℂ)) = 2 * π * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I, mul_one]
    · rw [e1, lift_deck] at a2
      have e2 : deck 1 (lo c (lt (g (-(x + 2 * π))))) = lo c (lt (g (-(x + 2 * π)))) + 2 * π * ((1 : ℤ) : ℂ) * Complex.I := by
        unfold deck fullTurn; push_cast; ring
      rw [e2] at a2
      exact add_right_cancel a2
  have := shore t.ch (T := F) (p := c.p) hb.line hb.I hb.arg (τ₀ := l) (fun t ht => off_T C ((C.raw.memA t).2 ht)) hδ (ρ := fun x => lt (g (-(x + 2 * π))))
    (lt_cont.comp (g2.comp (by fun_prop) hm) hq) (σ := .right)
    (fun x hx y hy hxy => by
      have := lt_strictMono (hq y hy) (hq x hx) (g1 (hm y hy) (hm x hx) (by linarith))
      simpa [Side.opp, Side.sign] using this)
    (fun x hx => lt_ge (hq x hx) (g3 _ (hm x hx)).1.1.le) (fun x hx => (hv x hx).1) (fun x hx => (hv x hx).2) (hL _)
  convert this using 1
  have ho : (wallLines c.p c.d).1.offset = -(π / 2) * c.p.σ - ((0 : ℤ) : ℝ) * c.p.r := rfl
  rw [ho, show chi c.p.q = c.p.σ from rfl]; simp [Side.sign, Side.select]; ring

end IGBlueprint.Lib.N53_3Fin.Ch
