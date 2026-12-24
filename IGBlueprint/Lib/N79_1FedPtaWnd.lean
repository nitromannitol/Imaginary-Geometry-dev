import IGBlueprint.Lib.N34_4BounceSide
import IGBlueprint.Lib.N27_5BankRev

/-!
# Part O1a of `LateDoorS` (node 79.1): the pocket under a curve

A simple curve `γ` in the closed upper half-plane goes from the real point `a` to the real point `Y` at the time `τ` and then on to a point which sees all of this from outside.
`tail_total`: from each later point the piece up to `Y` has the same turning as the path from `a` to `Y` below the real line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPta

open IGBlueprint.Lib.N34_4 (log_upper lift_total)
open IGBlueprint.Lib.N27_5 (exists_log_Icc)

/-- Two continuous lifts of one path have the same total change. -/
theorem lift_same {a b : ℝ} (hab : a ≤ b) {L M : ℝ → ℂ} (Lc : ContinuousOn L (Icc a b)) (Mc : ContinuousOn M (Icc a b))
    (h : ∀ t ∈ Icc a b, exp (L t) = exp (M t)) : L b - L a = M b - M a := by
  have hm : MapsTo (fun s : ℝ => a + (b - a) * s) (Icc 0 1) (Icc a b) := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have := lift_total (L := fun s => L (a + (b - a) * s)) (M := fun s => M (a + (b - a) * s)) (Lc.comp (by fun_prop) hm) (Mc.comp (by fun_prop) hm)
    fun t ht => h _ (hm ht)
  simpa using this

/-- The change of the logarithm of `p - γ` on `[0, τ]`. -/
def Tot (γ : ℝ → ℂ) (τ : ℝ) (p : ℂ) : ℂ :=
  let L : ℝ → ℂ := Classical.epsilon fun L => ContinuousOn L (Icc 0 τ) ∧ ∀ t ∈ Icc 0 τ, exp (L t) = p - γ t
  L τ - L 0

variable {γ : ℝ → ℂ} {τ : ℝ} {p p₀ : ℂ}

theorem tot_eq (hτ : 0 ≤ τ) {L : ℝ → ℂ} (Lc : ContinuousOn L (Icc 0 τ)) (h : ∀ t ∈ Icc 0 τ, exp (L t) = p - γ t) : Tot γ τ p = L τ - L 0 := by
  have := Classical.epsilon_spec (p := fun L : ℝ → ℂ => ContinuousOn L (Icc 0 τ) ∧ ∀ t ∈ Icc 0 τ, exp (L t) = p - γ t) ⟨L, Lc, h⟩
  exact lift_same hτ this.1 Lc fun t ht => (this.2 t ht).trans (h t ht).symm

theorem exists_lift (hτ : 0 < τ) (hγ : ContinuousOn γ (Icc 0 τ)) (h : ∀ t ∈ Icc 0 τ, γ t ≠ p) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 τ) ∧ ∀ t ∈ Icc 0 τ, exp (L t) = p - γ t := by
  obtain ⟨L, h1, h2⟩ := exists_log_Icc hτ (f := fun t => -γ t) hγ.neg (w := -p) fun t ht e => h t ht (neg_injective e)
  exact ⟨L, h1, fun t ht => (h2 t ht).trans (by ring)⟩

theorem re_pos {z : ℂ} (h : ‖z‖ < 1) : 0 < (1 + z).re := by
  have h1 := (abs_le.1 (abs_re_le_norm z)).1
  rw [add_re, one_re]; linarith

/-- A lift for a near point. -/
theorem lift_move {L : ℝ → ℂ} {a b ρ : ℝ} (hγ : ContinuousOn γ (Icc a b)) (Lc : ContinuousOn L (Icc a b)) (h : ∀ t ∈ Icc a b, exp (L t) = p₀ - γ t)
    (hρ : ∀ t ∈ Icc a b, ρ ≤ ‖p₀ - γ t‖) (hp : ‖p - p₀‖ < ρ) :
    ContinuousOn (fun t => L t + log (1 + (p - p₀) / (p₀ - γ t))) (Icc a b) ∧ ∀ t ∈ Icc a b, exp (L t + log (1 + (p - p₀) / (p₀ - γ t))) = p - γ t := by
  have h0 : 0 < ρ := (norm_nonneg _).trans_lt hp
  have hne : ∀ t ∈ Icc a b, p₀ - γ t ≠ 0 := fun t ht => norm_pos_iff.1 (h0.trans_le (hρ t ht))
  have hs : ∀ t ∈ Icc a b, 0 < (1 + (p - p₀) / (p₀ - γ t)).re := fun t ht => re_pos (by
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hne t ht))]; exact hp.trans_le (hρ t ht))
  refine ⟨Lc.add ((continuousOn_const.add (continuousOn_const.div (continuousOn_const.sub hγ) hne)).clog fun t ht => Or.inl (hs t ht)), fun t ht => ?_⟩
  rw [exp_add, h t ht, exp_log fun e => by have := hs t ht; rw [e] at this; simp at this]
  field_simp [hne t ht]; ring

/-- The change of the logarithm depends continuously on the point. -/
theorem tot_cont (hτ : 0 < τ) (hγ : ContinuousOn γ (Icc 0 τ)) (h : ∀ t ∈ Icc 0 τ, γ t ≠ p₀) : ContinuousAt (Tot γ τ) p₀ := by
  obtain ⟨L, Lc, Le⟩ := exists_lift hτ hγ h
  have m0 : (0:ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ.le⟩
  have m1 : τ ∈ Icc 0 τ := ⟨hτ.le, le_rfl⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, m0⟩ (continuousOn_const.sub hγ).norm (f := fun t => ‖p₀ - γ t‖)
  have hρ : 0 < ‖p₀ - γ t₀‖ := norm_pos_iff.2 (sub_ne_zero.2 (h t₀ ht₀).symm)
  have hc : ContinuousAt (fun p => L τ + log (1 + (p - p₀) / (p₀ - γ τ)) - (L 0 + log (1 + (p - p₀) / (p₀ - γ 0)))) p₀ := by
    have : ∀ z : ℂ, ContinuousAt (fun p => log (1 + (p - p₀) / z)) p₀ := fun z =>
      (show ContinuousAt (fun p => 1 + (p - p₀) / z) p₀ by fun_prop).clog (by simp)
    exact (continuousAt_const.add (this _)).sub (continuousAt_const.add (this _))
  refine hc.congr ?_
  filter_upwards [ball_mem_nhds p₀ hρ] with p hp
  obtain ⟨h1, h2⟩ := lift_move (p := p) hγ Lc Le (fun t ht => hmin ht) (mem_ball_iff_norm.1 hp)
  exact (tot_eq hτ.le h1 h2).symm

/-- The point `p` sees the real points `a`, `Y` and the points `γ t`, `t ≤ τ`, from outside. -/
def Far (γ : ℝ → ℂ) (τ a Y : ℝ) (p : ℂ) : Prop := ∃ (S : Set ℂ) (Λ : ℂ → ℂ), ContinuousOn Λ S ∧ (∀ z ∈ S, exp (Λ z) = p - z) ∧ (∀ t ∈ Icc 0 τ, γ t ∈ S) ∧
  ∀ r ∈ uIcc a Y, ((r : ℝ) : ℂ) ∈ S

variable {a Y : ℝ}

/-- The change along the real line, seen from the closed upper half-plane, below the line. -/
theorem tot_far (hτ : 0 ≤ τ) (hγ : ContinuousOn γ (Icc 0 τ)) (h0 : γ 0 = a) (h1 : γ τ = Y) (hp : 0 ≤ p.im) (H : Far γ τ a Y p) :
    Tot γ τ p = log (p - Y) - log (p - a) := by
  obtain ⟨S, Λ, Λc, Λe, hS, hr⟩ := H
  rw [tot_eq hτ (Λc.comp hγ hS) fun t ht => Λe _ (hS t ht)]
  show Λ (γ τ) - Λ (γ 0) = _
  rw [h0, h1]
  have hm : MapsTo (fun s : ℝ => a + (Y - a) * s) (Icc 0 1) (uIcc a Y) := fun s hs => by
    rw [mem_uIcc]
    rcases le_total a Y with h | h
    · left; constructor <;> nlinarith [hs.1, hs.2]
    · right; constructor <;> nlinarith [hs.1, hs.2]
  have hne : ∀ r ∈ uIcc a Y, p - ((r : ℝ) : ℂ) ≠ 0 := fun r h => by rw [← Λe _ (hr r h)]; exact exp_ne_zero _
  have c0 : Continuous fun s : ℝ => (((a + (Y - a) * s : ℝ)) : ℂ) := by fun_prop
  have := lift_same zero_le_one (L := fun s : ℝ => Λ ((a + (Y - a) * s : ℝ) : ℂ)) (M := fun s : ℝ => log (p - ((a + (Y - a) * s : ℝ) : ℂ)))
    (Λc.comp c0.continuousOn fun s hs => hr _ (hm hs))
    (log_upper.comp (continuous_const.sub c0).continuousOn fun s hs => ⟨by simpa using hp, hne _ (hm hs)⟩)
    fun s hs => by rw [Λe _ (hr _ (hm hs)), exp_log (hne _ (hm hs))]
  simpa using this

/-- **The turning seen from the later points.** -/
theorem tail_total (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) (him : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (γ t).im) (hτ : τ ∈ Ioo (0:ℝ) 1) (h0 : γ 0 = a)
    (h1 : γ τ = Y) (H : Far γ τ a Y (γ 1)) {s : ℝ} (hs : s ∈ Ioc τ 1) : Tot γ τ (γ s) = log (γ s - Y) - log (γ s - a) := by
  have hγ' := hγ.mono (Icc_subset_Icc_right hτ.2.le)
  have hsub : Icc s 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left (hτ.1.trans hs.1).le
  have hne : ∀ r ∈ Icc s 1, ∀ t ∈ Icc 0 τ, γ t ≠ γ r := fun r hr t ht e =>
    (ht.2.trans_lt (hs.1.trans_le hr.1)).ne (hi ⟨ht.1, ht.2.trans hτ.2.le⟩ (hsub hr) e)
  have m0 : (0:ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ.1.le⟩
  have m1 : τ ∈ Icc 0 τ := ⟨hτ.1.le, le_rfl⟩
  have na : ∀ r ∈ Icc s 1, γ r - (a : ℂ) ≠ 0 := fun r hr e => hne r hr 0 m0 (by rw [h0, sub_eq_zero.1 e])
  have nY : ∀ r ∈ Icc s 1, γ r - (Y : ℂ) ≠ 0 := fun r hr e => hne r hr τ m1 (by rw [h1, sub_eq_zero.1 e])
  have hc := hγ.mono hsub
  have key := lift_same hs.2 (L := fun r => Tot γ τ (γ r)) (M := fun r => log (γ r - Y) - log (γ r - a))
    (fun r hr => ContinuousAt.comp_continuousWithinAt (f := γ) (g := Tot γ τ) (tot_cont hτ.1 hγ' (hne r hr)) (hc r hr))
    ((log_upper.comp (hc.sub continuousOn_const) fun r hr => ⟨by simpa using him r (hsub hr), nY r hr⟩).sub
      (log_upper.comp (hc.sub continuousOn_const) fun r hr => ⟨by simpa using him r (hsub hr), na r hr⟩)) fun r hr => by
      obtain ⟨L, Lc, Le⟩ := exists_lift hτ.1 hγ' (hne r hr)
      rw [tot_eq hτ.1.le Lc Le, exp_sub, exp_sub, Le τ m1, Le 0 m0, exp_log (nY r hr), exp_log (na r hr), h0, h1]
  have h2 := tot_far hτ.1.le hγ' h0 h1 (him 1 ⟨zero_le_one, le_rfl⟩) H
  rw [h2] at key
  linear_combination -key

end IGBlueprint.Lib.N79_1FedPta
