import IGBlueprint.Lib.N79_1RulWalRai
import IGBlueprint.Lib.N79_1RulWalTur
import IGBlueprint.Lib.N79_1RulWalEdg

/-!
# `WallStep` (step 1b of 79.1): the walls of one ray

`Flank e f G a a' T ρ`: the ray on the side `e` runs along `G`, and `T` reads the secants of `G`. `Flank.rail`, `Flank.base`, `Flank.edge`: the
three kinds of places, with the limits of the turn on the two edges.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulWal

open IGBlueprint N29_1 N29_5Fin N79_1RulHld

theorem ray_abs {e : Side} {x : ℝ} (hx : x ∈ e.ray) : e.sign * |x| = x ∧ 0 < |x| := by
  have h : 0 < e.sign * x := hx
  cases e
  · simp only [Side.sign] at h ⊢
    have : x < 0 := by linarith
    rw [abs_of_neg this]; constructor <;> linarith
  · simp only [Side.sign] at h ⊢
    have : 0 < x := by linarith
    rw [abs_of_pos this]; constructor <;> linarith

theorem ray_mk (e : Side) {r : ℝ} (hr : 0 < r) : e.sign * r ∈ e.ray ∧ |e.sign * r| = r ∧ e.sign * (e.sign * r) = r := by
  cases e
  · refine ⟨show 0 < Side.left.sign * (Side.left.sign * r) by simp only [Side.sign]; linarith, ?_, by simp only [Side.sign]; ring⟩
    simp only [Side.sign]; rw [abs_of_neg] <;> linarith
  · refine ⟨show 0 < Side.right.sign * (Side.right.sign * r) by simp only [Side.sign]; linarith, ?_, by simp only [Side.sign]; ring⟩
    simp only [Side.sign]; rw [abs_of_pos] <;> linarith

structure Flank (e : Side) (f : ℂ → ℂ) (G : ℝ → ℂ) (a a' : ℝ) (T : ℂ → ℂ → ℝ) (ρ : ℝ → ℝ) : Prop where
  run : Runs (fun x : ℝ => f ((e.sign * x : ℝ) : ℂ)) G a a' ρ
  sec : ∀ x ∈ e.ray, ∀ y ∈ e.ray, |x| < |y| → logSecants univ G (ρ |x|) (ρ |y|) = T x y + e.select π 0

/-- **The two rays.** -/
theorem Wall.flanks {f : ℂ → ℂ} {F K : ℝ → ℂ} {a a' b b' : ℝ} (h : Wall f F K a a' b b') (hf : DifferentiableOn ℂ f H)
    (hd : ∀ s ≤ a, ∀ v, b' ≤ v → F s ≠ K v) : ∃ (T : ℂ → ℂ → ℝ) (τ σ : ℝ → ℝ), PairLift (closure H) f T ∧
      Flank .right f F a a' T τ ∧ Flank .left f K b b' T σ := by
  obtain ⟨T, τ, σ, hT, h1, h2, h3, h4⟩ := h.turns hf hd
  refine ⟨T, τ, σ, hT, ⟨h1, fun x hx y hy hxy => ?_⟩, ⟨h2, fun x hx y hy hxy => ?_⟩⟩
  · have ex : |x| = x := by have := (ray_abs hx).1; simpa [Side.sign] using this
    have ey : |y| = y := by have := (ray_abs hy).1; simpa [Side.sign] using this
    rw [h3 _ _ (abs_nonneg x) hxy, ex, ey]
    show _ = _ + (0:ℝ); rw [add_zero]
  · have ex : -|x| = x := by have := (ray_abs hx).1; simpa [Side.sign] using this
    have ey : -|y| = y := by have := (ray_abs hy).1; simpa [Side.sign] using this
    rw [h4 _ _ (abs_nonneg x) hxy, ex, ey]; rfl

namespace Flank
variable {e : Side} {f : ℂ → ℂ} {G : ℝ → ℂ} {a a' : ℝ} {T : ℂ → ℂ → ℝ} {ρ : ℝ → ℝ} (L : Flank e f G a a' T ρ)
include L

theorem eq {x : ℝ} (hx : x ∈ e.ray) : G (ρ |x|) = f x := by
  have := L.run.eq |x| (abs_nonneg x)
  rwa [(ray_abs hx).1] at this

theorem gt {x : ℝ} (hx : x ∈ e.ray) : a < ρ |x| := L.run.gt (ray_abs hx).2
theorem lt (x : ℝ) : ρ |x| < a' := L.run.lt (abs_nonneg x)
theorem mono {x y : ℝ} (h : |x| < |y|) : ρ |x| < ρ |y| := L.run.mono (abs_nonneg x) (abs_nonneg y) h
theorem abs_lt {x y : ℝ} (h : ρ |x| < ρ |y|) : |x| < |y| := (L.run.mono.lt_iff_lt (abs_nonneg x) (abs_nonneg y)).1 h

theorem surj {t : ℝ} (ht : t ∈ Ioo a a') : ∃ x ∈ e.ray, ρ |x| = t := by
  obtain ⟨r, hr, h⟩ := L.run.surj ht
  obtain ⟨h1, h2, -⟩ := ray_mk e hr
  exact ⟨_, h1, by rw [h2, h]⟩

theorem cont : Continuous fun t : ℝ => ρ |t| := L.run.cont.comp_continuous continuous_abs fun t => abs_nonneg t

/-- An open condition on the time holds near `x`. -/
theorem near {x p q : ℝ} (hx : x ∈ e.ray) (h : ρ |x| ∈ Ioo p q) : ∃ r > 0, ∀ y ∈ Ioo (x - r) (x + r), y ∈ e.ray ∧ ρ |y| ∈ Ioo p q := by
  have h1 : IsOpen {y : ℝ | y ∈ e.ray ∧ ρ |y| ∈ Ioo p q} :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter (isOpen_Ioo.preimage L.cont)
  obtain ⟨r, hr, h2⟩ := Metric.isOpen_iff.1 h1 x ⟨hx, h⟩
  exact ⟨r, hr, fun y hy => h2 (by rwa [Real.ball_eq_Ioo])⟩

theorem ev {x p q : ℝ} (hx : x ∈ e.ray) (h : ρ |x| ∈ Ioo p q) : ∀ᶠ y in 𝓝 x, y ∈ e.ray ∧ ρ |y| ∈ Ioo p q := by
  obtain ⟨r, hr, h1⟩ := L.near hx h
  filter_upwards [Ioo_mem_nhds (by linarith : x - r < x) (by linarith : x < x + r)] with y hy using h1 y hy

theorem turn (hf : DifferentiableOn ℂ f H) (hc : ContinuousOn f (closure H)) (hi : InjOn f H) (hT : PairLift (closure H) f T)
    {α : ℂ → ℝ} (hα : ∀ z ∈ H, Tendsto (Function.uncurry T) (𝓝[{w | w.1 ≠ w.2}] (z,z)) (𝓝 (α z)))
    {θ p q : ℝ} {b : ℂ} {x : ℝ} (hx : x ∈ e.ray) (hpq : ρ |x| ∈ Ioo p q) (hm : ∀ z ∈ H, 0 < ((f z - b) * cis (-θ)).im)
    (hl : ∀ u ∈ Ioo p q, a < u → u < a' → ((G u - b) * cis (-θ)).im = 0)
    (hs : ∀ u ∈ Ioo p q, ∀ v ∈ Ioo p q, a < u → u < v → v < a' → logSecants univ G u v = θ + e.select π 0) :
    Tendsto α (𝓝[H] (x : ℂ)) (𝓝 θ) := by
  obtain ⟨r, hr, h1⟩ := L.near hx hpq
  refine edge_turn hf hc hi hT hα hr hm (fun y hy => ?_) fun u hu v hv huv => ?_
  · obtain ⟨h2, h3⟩ := h1 y hy
    rw [← L.eq h2]; exact hl _ h3 (L.gt h2) (L.lt y)
  · obtain ⟨u1, u2⟩ := h1 u hu
    obtain ⟨v1, v2⟩ := h1 v hv
    have key : ∀ y ∈ e.ray, ∀ z ∈ e.ray, ρ |y| ∈ Ioo p q → ρ |z| ∈ Ioo p q → |y| < |z| → T y z = θ := fun y hy z hz hy' hz' hlt => by
      have h2 := L.sec y hy z hz hlt
      rw [hs _ hy' _ hz' (L.gt hy) (L.mono hlt) (L.lt z)] at h2
      linarith
    have hne : (u : ℂ) ≠ v := fun h => huv.ne (Complex.ofReal_injective h)
    rcases lt_trichotomy |u| |v| with h | h | h
    · exact key u u1 v v1 u2 v2 h
    · exact absurd ((ray_abs u1).1.symm.trans ((congrArg (e.sign * ·) h).trans (ray_abs v1).1)) huv.ne
    · rw [(hT.2 _ (real_cl u) _ (real_cl v) hne).2]; exact key v v1 u u1 v2 u2 h

end Flank

theorem im_down (z : ℂ) : (z * cis (-(-(π/2)))).im = z.re := by
  have : cis (-(-(π/2))) = Complex.I := by unfold cis; rw [neg_neg]; push_cast; exact Complex.exp_pi_div_two_mul_I
  rw [this]; simp

theorem im_up (e : Side) (z : ℂ) : (z * cis (-(e.select (-(3*π/2)) (π/2)))).im = -z.re := by
  have h0 : cis (-(π/2)) = -Complex.I := by
    unfold cis; push_cast; rw [← neg_div]; exact Complex.exp_neg_pi_div_two_mul_I
  cases e
  · have : cis (-(-(3*π/2))) = -Complex.I := by
      rw [← h0]; unfold cis
      rw [show ((-(-(3*π/2)) : ℝ) : ℂ) * Complex.I = ((-(π/2) : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
        Complex.exp_periodic]
    show (z * cis (-(-(3*π/2)))).im = _
    rw [this]; simp
  · show (z * cis (-(π/2))).im = _
    rw [h0]; simp

/-! ### The three kinds of places -/

section
variable {e : Side} {f : ℂ → ℂ} {l R G : ℝ → ℂ} {φ : ℝ → ℝ} {c s₀ h₀ T₁ M Y h a a' : ℝ} {T : ℂ → ℂ → ℝ} {ρ : ℝ → ℝ}
variable (B : Bank l R G φ c s₀ h₀ T₁ M Y h) (L : Flank e f G a a' T ρ)
include B L

theorem rail_at {x : ℝ} (hx : x ∈ e.ray) (h1 : 1 < ρ |x|) (h2 : ρ |x| < 2 - s₀) :
    ∀ᶠ y : ℝ in 𝓝 x, (f (y : ℂ)).re < M ∧ ∃ s ∈ Ioo (0:ℝ) 1, f (y : ℂ) = R s := by
  filter_upwards [L.ev hx ⟨h1, h2⟩] with y hy
  rw [← L.eq hy.1]; exact B.rail_open hy.2.1 hy.2.2

theorem rail_fits (ha : 0 ≤ a) {x y s t : ℝ} (hx : x ∈ e.ray) (hy : y ∈ e.ray) (hxy : |x| < |y|) (hs : s < 1) (ht : t < 1)
    (h1 : f (x : ℂ) = R s) (h2 : f (y : ℂ) = R t) : s < t ∧ logSecants univ R s t = T x y + e.select π 0 := by
  rw [← L.sec x hx y hy hxy]
  exact B.rail_sec (ha.trans (L.gt hx).le) (L.mono hxy) hs ht ((L.eq hx).trans h1) ((L.eq hy).trans h2)

variable (hf : DifferentiableOn ℂ f H) (hc : ContinuousOn f (closure H)) (hi : InjOn f H) (hT : PairLift (closure H) f T)
  {α : ℂ → ℝ} (hα : ∀ z ∈ H, Tendsto (Function.uncurry T) (𝓝[{w | w.1 ≠ w.2}] (z,z)) (𝓝 (α z)))
  (hU : ∀ z ∈ H, (f z).re ∈ Ioo 0 M)
include hf hc hi hT hα hU

theorem base_at (ha : 0 ≤ a) (hH : e.select (h₀ < (l s₀).im) ((l s₀).im < h₀)) {x : ℝ} (hx : x ∈ e.ray) (h1 : ρ |x| < 1) :
    f (x : ℂ) = ((h₀ + ρ |x| * ((l s₀).im - h₀) : ℝ) : ℂ) * Complex.I ∧ (∀ᶠ y : ℝ in 𝓝 x, (f (y : ℂ)).re = 0) ∧
      Tendsto α (𝓝[H] (x : ℂ)) (𝓝 (-(π/2))) := by
  have h0 := ha.trans_lt (L.gt hx)
  refine ⟨by rw [← L.eq hx, B.mid h0.le h1.le], ?_, ?_⟩
  · filter_upwards [L.ev hx ⟨h0, h1⟩] with y hy
    rw [← L.eq hy.1, B.mid hy.2.1.le hy.2.2.le]; simp
  · refine L.turn hf hc hi hT hα (b := 0) hx ⟨h0, h1⟩ (fun z hz => ?_) (fun u hu _ _ => ?_) fun u hu v hv _ huv _ => ?_
    · rw [im_down, sub_zero]; exact (hU z hz).1
    · rw [im_down, sub_zero, B.mid hu.1.le hu.2.le]; simp
    · cases e
      · rw [B.base_up hH hu.1.le huv hv.2.le]; show _ = _ + π; ring
      · rw [B.base_down hH hu.1.le huv hv.2.le]; show _ = _ + (0:ℝ); ring

theorem edge_at (ha' : a' ≤ T₁) (hY : e.select (h ≤ Y) (Y ≤ h)) {x : ℝ} (hx : x ∈ e.ray) (h1 : 2 - s₀ < ρ |x|) :
    (f (x : ℂ)).re = M ∧ (∀ᶠ y : ℝ in 𝓝 x, (f (y : ℂ)).re = M) ∧
      Tendsto α (𝓝[H] (x : ℂ)) (𝓝 (e.select (-(3*π/2)) (π/2))) := by
  have key : ∀ y ∈ e.ray, 2 - s₀ < ρ |y| → (f (y : ℂ)).re = M := fun y hy h => by
    rw [← L.eq hy]; exact B.X.re _ ⟨h.le, (L.lt y).le.trans ha'⟩
  refine ⟨key x hx h1, ?_, ?_⟩
  · filter_upwards [L.ev hx ⟨h1, L.lt x⟩] with y hy using key y hy.1 hy.2.1
  · refine L.turn hf hc hi hT hα (b := (M : ℂ)) hx ⟨h1, L.lt x⟩ (fun z hz => ?_) (fun u hu _ _ => ?_) fun u hu v hv _ huv _ => ?_
    · rw [im_up]; have := (hU z hz).2; simp; linarith
    · rw [im_up, Complex.sub_re, B.X.re u ⟨hu.1.le, hu.2.le.trans ha'⟩]; simp
    · cases e
      · rw [B.edge_down hY hu.1.le huv (hv.2.le.trans ha')]; show _ = -(3*π/2) + π; ring
      · rw [B.edge_up hY hu.1.le huv (hv.2.le.trans ha')]; show _ = π/2 + (0:ℝ); ring

omit hf hc hi hT hα hU in
/-- Each place of the edge is a limit of places inside the edge. -/
theorem edge_dense {x : ℝ} (hx : x ∈ e.ray) (h1 : (f (x : ℂ)).re = M) :
    x ∈ closure {y ∈ e.ray | 2 - s₀ < ρ |y|} := by
  have h2 : 2 - s₀ ≤ ρ |x| := by
    by_contra h
    have h3 := B.S.re _ (not_le.1 h)
    rw [← B.early (not_le.1 h).le, L.eq hx] at h3; exact h3.ne h1
  have h0 := (ray_abs hx).2
  have h3 : ∀ δ : ℝ, 0 < δ → e.sign * (|x| + δ) ∈ {y ∈ e.ray | 2 - s₀ < ρ |y|} := fun δ hδ => by
    obtain ⟨p1, p2, -⟩ := ray_mk e (by linarith : 0 < |x| + δ)
    exact ⟨p1, h2.trans_lt (L.mono (by rw [p2]; linarith))⟩
  have h4 : Tendsto (fun δ : ℝ => e.sign * (|x| + δ)) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun δ : ℝ => e.sign * (|x| + δ) := by fun_prop
    have h5 := this.tendsto 0
    rw [add_zero, (ray_abs hx).1] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto h4 (by filter_upwards [self_mem_nhdsWithin] with δ hδ using h3 δ hδ)

end

end IGBlueprint.Lib.N79_1RulWal
