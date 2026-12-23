import IGBlueprint.Lib.N11_4WlkRchBas
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4, `ChartStepR`: crosscuts of the domain of a key

`Ctx.cross`: a point `b` of the line lies between `0` and `u`. If the points over `0` and `u` are joined by a simple arc off the domain,
no connected set off the domain and off the arc holds the points over `b` and over the pole. `Ctx.cross_line`: the same when the point over `u`
is on the line in the window; the arc is a half circle below the line.

Copy of `N11_4RchCrs` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Wlk.Rch

open IGBlueprint.Lib.N11_4Rch

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg
open IGBlueprint.Lib.N11_4FrC (wl on_line line_off line_cl pole_off U_half turn_ne turn_cl line_turn turn_win turn_holo)

variable {J : Junction} {r₀ : ℝ} {K₁ U₀ S : Set Sph} {k : Key} {U : Set Sph} {f : SphereMap}

theorem turn_turn (e : End) (p : Sph) : e.turn (e.turn p) = p := (turnHomeo e).symm_apply_apply p

theorem turn_inj (e : End) {p q : Sph} (h : e.turn p = e.turn q) : p = q := (turnHomeo e).injective h

/-- **The crosscut lemma for the domain of a key**, in the coordinates of the end. -/
theorem Ctx.cross (X : Ctx J r₀ K₁ U₀ S k U f) {b u : ℝ} (hbu : (0 < b ∧ b < u) ∨ (u < b ∧ b < 0)) {τ : ℝ → ℂ}
    (hτ : ContinuousOn τ (Icc 0 1)) (hi : InjOn τ (Icc 0 1)) (h0 : τ 0 = 0) (h1 : f (realPt u) = J.e.turn (pt (τ 1)))
    (hoff : ∀ t ∈ Icc (0 : ℝ) 1, J.e.turn (pt (τ t)) ∉ U) {N : Set Sph} (hN : IsPreconnected N) (hNU : Disjoint N U)
    (hNτ : ∀ t ∈ Icc (0 : ℝ) 1, J.e.turn (pt (τ t)) ∉ N) (hb : f (realPt b) ∈ N) (hd : f pole ∈ N) : False := by
  have hψ := N77_3Fin.Sup.ext_post X.chart.1 (turnHomeo J.e) (turn_holo J.e)
  have hm : ∀ (A : Set Sph) (p : Sph), p ∈ turnHomeo J.e '' A ↔ J.e.turn p ∈ A := fun A p => by
    constructor
    · rintro ⟨q, hq, rfl⟩
      rwa [show J.e.turn (turnHomeo J.e q) = q from turn_turn _ _]
    · exact fun h => ⟨_, h, turn_turn _ _⟩
  have hV : pole ∉ turnHomeo J.e '' U := fun h =>
    pole_off ((turn_mem_half J.e _).1 (R_half X.dom X.red ((hm _ _).1 h)))
  have e0 : (turnHomeo J.e ∘ f) (realPt 0) = pt (τ 0) := by
    show J.e.turn (f (realPt 0)) = _
    rw [show realPt 0 = pt 0 by simp [realPt], X.chart.2.1, turn_turn, h0]
  have e1 : (turnHomeo J.e ∘ f) (realPt u) = pt (τ 1) := by
    show J.e.turn (f (realPt u)) = _
    rw [h1, turn_turn]
  have hN' : IsPreconnected (turnHomeo J.e '' N) := hN.image _ (turnHomeo J.e).continuous.continuousOn
  have hd' : Disjoint (turnHomeo J.e '' N) (turnHomeo J.e '' U) := (disjoint_image_iff (turnHomeo J.e).injective).2 hNU
  rcases hbu with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact crosscut hψ hV h2 h3 hτ hi e0 e1 (fun t ht h => hoff t ht ((hm _ _).1 h)) hN' hd' (fun t ht h => hNτ t ht ((hm _ _).1 h))
      (mem_image_of_mem _ hb) (mem_image_of_mem _ hd)
  · have m : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact crosscut (τ := fun t => τ (1 - t)) hψ hV h2 h3 (hτ.comp (by fun_prop) m)
      (fun s hs t ht e => by have := hi (m s hs) (m t ht) e; linarith) (by simpa using e1) (by simpa using e0)
      (fun t ht h => hoff _ (m t ht) ((hm _ _).1 h)) hN' hd' (fun t ht h => hNτ _ (m t ht) ((hm _ _).1 h))
      (mem_image_of_mem _ hb) (mem_image_of_mem _ hd)

/-- The half circle below the line from `0` to `x`. -/
def low (x t : ℝ) : ℂ := ⟨x / 2 - x / 2 * Real.cos (Real.pi * t), -(|x| / 2 * Real.sin (Real.pi * t))⟩

theorem low_cont (x : ℝ) : Continuous (low x) := by
  have e : low x = fun t : ℝ => ((x / 2 - x / 2 * Real.cos (Real.pi * t) : ℝ) : ℂ) + ((-(|x| / 2 * Real.sin (Real.pi * t)) : ℝ) : ℂ) * I := by
    ext t
    apply Complex.ext
    · rw [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]; rfl
    · rw [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]; rfl
  rw [e]
  fun_prop

theorem low_zero (x : ℝ) : low x 0 = 0 := by
  apply Complex.ext <;> simp [low]

theorem low_one (x : ℝ) : low x 1 = (x : ℂ) := by
  apply Complex.ext <;> simp [low]

theorem low_inj {x : ℝ} (hx : x ≠ 0) : InjOn (low x) (Icc 0 1) := by
  intro s hs t ht e
  have h1 : x / 2 - x / 2 * Real.cos (Real.pi * s) = x / 2 - x / 2 * Real.cos (Real.pi * t) := congrArg Complex.re e
  have h2 : Real.cos (Real.pi * s) = Real.cos (Real.pi * t) :=
    mul_left_cancel₀ (div_ne_zero hx two_ne_zero) (by linarith)
  have h3 := Real.injOn_cos ⟨mul_nonneg Real.pi_pos.le hs.1, by nlinarith [hs.2, Real.pi_pos]⟩
    ⟨mul_nonneg Real.pi_pos.le ht.1, by nlinarith [ht.2, Real.pi_pos]⟩ h2
  exact mul_left_cancel₀ Real.pi_pos.ne' h3

theorem low_im {x t : ℝ} (hx : x ≠ 0) (ht : t ∈ Ioo (0 : ℝ) 1) : (low x t).im < 0 := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [ht.2, Real.pi_pos])
  have h2 := abs_pos.2 hx
  show -(|x| / 2 * _) < 0
  have := mul_pos (half_pos h2) h1
  linarith

theorem low_norm (x t : ℝ) : ‖low x t‖ ≤ |x| := by
  have h : ‖low x t‖ ^ 2 ≤ |x| ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    show (x / 2 - x / 2 * Real.cos (Real.pi * t)) * (x / 2 - x / 2 * Real.cos (Real.pi * t)) +
      -(|x| / 2 * Real.sin (Real.pi * t)) * -(|x| / 2 * Real.sin (Real.pi * t)) ≤ _
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * t)
    have h2 := Real.neg_one_le_cos (Real.pi * t)
    have h3 := sq_abs x
    have e : (x / 2 - x / 2 * Real.cos (Real.pi * t)) * (x / 2 - x / 2 * Real.cos (Real.pi * t)) +
      -(|x| / 2 * Real.sin (Real.pi * t)) * -(|x| / 2 * Real.sin (Real.pi * t)) = |x| ^ 2 * ((1 - Real.cos (Real.pi * t)) / 2) := by
      linear_combination (|x| ^ 2 / 4) * h1 - ((1 - Real.cos (Real.pi * t)) ^ 2 / 4) * h3
    rw [e]
    nlinarith [sq_nonneg |x|]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 h

/-- The points below the line are not in the closed half plane. -/
theorem below_off (e : End) {w : ℂ} (hw : w.im < 0) : e.turn (pt w) ∉ closure half := fun h => by
  have h1 := turn_cl e h
  rw [turn_turn] at h1
  exact absurd (im_nonneg_of_mem_closure_half h1) (not_le.2 hw)

/-- Where the points in a window lie. -/
theorem ball_near (e : End) {d : ℝ} {w : ℂ} (hw : ‖w‖ < Real.exp d) : e.turn (pt w) ∈ e.near (-d) := by
  rw [near_eq_preimage, neg_neg, mem_preimage, show turnHomeo e (e.turn (pt w)) = pt w from turn_turn _ _]
  exact ⟨w, mem_ball_zero_iff.2 hw, rfl⟩

/-- A point of the line in the window. -/
theorem line_pt {p : Sph} (hc : p ∈ closure half) (hn : p ∉ half) (hw : p ∈ Win J) :
    ∃ x : ℝ, |x| < Real.exp (12 * J.L) ∧ p = J.e.turn (realPt x) := by
  have h3 := turn_cl J.e hc
  have h4 : J.e.turn p ∉ half := fun h => hn ((turn_mem_half J.e _).1 h)
  have h5 : J.e.turn (J.e.turn p) = p := turn_turn _ _
  rcases on_line h3 h4 with h | ⟨x, h⟩
  · rw [h] at h5
    exact absurd (h5 ▸ hw) (goal_out J.e _)
  · rw [h] at h5
    exact ⟨x, (turn_win J).1 (h5 ▸ hw), h5.symm⟩

/-- **The crosscut lemma, closed below the line.** -/
theorem Ctx.cross_line (X : Ctx J r₀ K₁ U₀ S k U f) {b u : ℝ} (hbu : (0 < b ∧ b < u) ∨ (u < b ∧ b < 0))
    (hu : f (realPt u) ∉ half) (huw : f (realPt u) ∈ Win J) {N : Set Sph} (hN : IsPreconnected N) (hNU : Disjoint N U)
    (hNw : ∀ p ∈ N, p ∈ Win J → p ∈ closure half) (h0 : J.e.turn (pt 0) ∉ N) (h1 : f (realPt u) ∉ N) (hb : f (realPt b) ∈ N)
    (hd : f pole ∈ N) : False := by
  obtain ⟨x, hx, e⟩ := line_pt (X.im_half (line_cl u)) hu huw
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h2 : f (realPt u) = f (pt 0) := by rw [e, X.chart.2.1]; simp [realPt]
    have h3 := X.uniq_off (u := pt 0) (v := realPt u) N11_4.zero_mem_closure_half (line_cl u) X.end_off h2
    have h4 : (u : ℂ) = 0 := OnePoint.coe_injective h3
    have h5 : u = 0 := by exact_mod_cast h4
    rcases hbu with h | h <;> linarith [h.1, h.2]
  have ends : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (0 : ℝ) 1 ∨ t = 0 ∨ t = 1 := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inr (Or.inl h.symm)
    · rcases ht.2.eq_or_lt with k | k
      · exact Or.inr (Or.inr k)
      · exact Or.inl ⟨h, k⟩
  refine X.cross hbu (τ := low x) (low_cont x).continuousOn (low_inj hx0) (low_zero x) (by rw [low_one]; exact e)
    (fun t ht h => ?_) hN hNU (fun t ht h => ?_) hb hd
  · have h2 := R_half X.dom X.red h
    rcases ends t ht with k | rfl | rfl
    · exact below_off J.e (low_im hx0 k) (subset_closure h2)
    · rw [low_zero] at h2; exact turn_ne _ h2
    · rw [low_one] at h2; exact line_turn _ _ h2
  · rcases ends t ht with k | rfl | rfl
    · exact below_off J.e (low_im hx0 k) (hNw _ h (ball_near J.e ((low_norm x t).trans_lt hx)))
    · rw [low_zero] at h; exact h0 h
    · rw [low_one] at h; exact h1 (e ▸ h)

end Lib.N11_4Wlk.Rch
end IGBlueprint
