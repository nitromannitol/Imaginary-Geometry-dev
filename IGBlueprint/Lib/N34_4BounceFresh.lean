import IGBlueprint.Lib.N34_4BounceAccum
import IGBlueprint.Lib.N28_4FinRule
import IGBlueprint.Lib.N28_4FinRay
import IGBlueprint.Lib.N21_2Anchor

/-!
# Node 34.4, B3: a ray and a wall which have not been at the contact point before

The case split at the bounce. The rational frames are a hypothesis here (`FrameCuts`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P5
open IGBlueprint.Lib.N28_2Fin (ratC neg Co Fol LocArc)
open IGBlueprint.Lib.N28_4Fin (pass CR Nice pos)

/-- The rational frame of two paths at a fresh contact. -/
def FrameCuts : Prop :=
  ∀ {x w : ℝ → ℂ} {p q : ℝ}, Continuous x → Continuous w → LocArc x p → LocArc w q → w q = x p →
    (∀ r < p, x p ∉ (pass x).earlier r) → (∀ r < q, w q ∉ (pass w).earlier r) →
    (∃ η > 0, ∀ r < p, ∃ r' ∈ Ioo r p, x r' ∉ w '' Icc (q - η) (q + η)) →
    (∃ η > 0, ∀ r ∈ Ioc (p - η) p, ∀ r' ∈ Ioc (p - η) p, ∀ ρ ∈ Icc (q - η) (q + η), ∀ ρ' ∈ Icc (q - η) (q + η),
      x r = w ρ → x r' = w ρ' → r < r' → ρ < ρ') → ∀ {ε : ℝ}, 0 < ε →
    ∃ (s₀ s₁ t₀ t₁ : ℚ) (T s' t' : ℝ), (s₀ : ℝ) ∈ Ioo (q - ε) q ∧ (s₁ : ℝ) ∈ Ioo q (q + ε) ∧
      (t₀ : ℝ) ∈ Ioo (p - ε) p ∧ (t₁ : ℝ) ∈ Ioo p (p + ε) ∧
      (∃ D₀ ∈ regions, Bornology.IsBounded D₀ ∧ closure D₀ ⊆ points (⊤ : Window) ∧
        Frm D₀ (pass w) (pass x) s₀ s₁ t₀ t₁) ∧
      T ∈ Ioo (t₀ : ℝ) t₁ ∧ w s₁ ∉ x '' Icc (t₀ : ℝ) T ∧ s' ∈ Ioo (s₀ : ℝ) s₁ ∧ t' ∈ Ioc (t₀ : ℝ) T ∧
      w s' = x t' ∧ (∀ v ∈ Ioo (t₀ : ℝ) t', x v ∉ w '' Icc (s₀ : ℝ) s₁) ∧ p ∈ Icc (t₀ : ℝ) T

/-- The ray of a sample is a simple arc near every time. -/
theorem locArc_pos {e : PlaneRay} (h : Nice e) (z : ℂ) (s : ℝ) : LocArc (pos e z) s := by
  obtain ⟨l, lc, li, le⟩ := (h.ord (s + 1)).2.1
  have c : ContinuousAt l s := lc.continuousAt (Iic_mem_nhds (by linarith))
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 (c.eventually (ball_mem_nhds _ one_pos))
  set d := min (δ / 2) 1 with hd
  have d0 : 0 < d := lt_min (by linarith) one_pos
  have near : ∀ v ∈ Icc (s - d) (s + d), v ≤ s + 1 ∧ dist (l v) (l s) < 1 := fun v hv => by
    refine ⟨hv.2.trans (by linarith [min_le_right (δ / 2) (1 : ℝ)]), hδ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have := min_le_left (δ / 2) (1 : ℝ)
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  refine ⟨d, d0, (h.cont.add continuous_const).continuousOn, fun x hx y hy e1 => ?_⟩
  have e2 : Complex.exp (l x) = Complex.exp (l y) := by
    rw [le x (near x hx).1, le y (near y hy).1]
    exact add_right_cancel e1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e2
  have h2 : ‖l x - l y‖ < 2 := by
    rw [← dist_eq_norm]
    have := dist_triangle_right (l x) (l y) (l s)
    linarith [(near x hx).2, (near y hy).2]
  have n0 : n = 0 := by
    by_contra n0
    have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs n0
    rw [hn, add_sub_cancel_left, norm_mul, Complex.norm_intCast] at h2
    have h4 : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    rw [h4] at h2
    nlinarith [Real.pi_gt_three]
  rw [n0] at hn
  simp only [Int.cast_zero, zero_mul, add_zero] at hn
  exact li (near x hx).1 (near y hy).1 hn

/-- Near a straight point, the line of the flattening is the path itself. -/
theorem line_of_straight {f : Flattening} {a : ℝ → ℂ} {s ε : ℝ} (ac : Continuous a) (hs : f.straight (pass a) s)
    (hε : 0 < ε) : ∀ᶠ z in 𝓝 (a s), (f.F z).im = 0 → z ∈ a '' Ioo (s - ε) (s + ε) := by
  obtain ⟨-, f0, N, Nn, mono, real⟩ := hs
  change f.F (a s) = 0 at f0
  change StrictMonoOn (fun t => (f.F (a t)).re) N at mono
  change ∀ t ∈ N, (f.F (a t)).im = 0 at real
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 Nn
  set d := min (δ / 2) (ε / 2) with hd
  have d0 : 0 < d := lt_min (by linarith) (by linarith)
  have dN : Icc (s - d) (s + d) ⊆ N := fun v hv => hδ (by
    rw [Real.ball_eq_Ioo]
    have := min_le_left (δ / 2) (ε / 2)
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  set g := fun t => (f.F (a t)).re with hg
  have gc : Continuous g := Complex.continuous_re.comp (f.F.continuous.comp ac)
  have g0 : g s = 0 := by simp only [hg, f0, Complex.zero_re]
  have sm : s ∈ Icc (s - d) (s + d) := ⟨by linarith, by linarith⟩
  have l0 : g (s - d) < 0 := g0 ▸ mono (dN (left_mem_Icc.2 (by linarith))) (dN sm) (by linarith)
  have r0 : 0 < g (s + d) := g0 ▸ mono (dN sm) (dN (right_mem_Icc.2 (by linarith))) (by linarith)
  have op : IsOpen {z : ℂ | (f.F z).re ∈ Ioo (g (s - d)) (g (s + d))} :=
    isOpen_Ioo.preimage (Complex.continuous_re.comp f.F.continuous)
  have mem : a s ∈ {z : ℂ | (f.F z).re ∈ Ioo (g (s - d)) (g (s + d))} := by
    simp only [mem_setOf_eq, f0, Complex.zero_re]
    exact ⟨l0, r0⟩
  filter_upwards [op.mem_nhds mem] with z hz h0
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by linarith : s - d ≤ s + d) gc.continuousOn (Ioo_subset_Icc_self hz)
  have := min_le_right (δ / 2) (ε / 2)
  refine ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, f.F.injective (Complex.ext e ?_)⟩
  rw [real t (dN ht), h0]

/-- Two flattenings with the same line agree about the two sides. -/
theorem side_agree (F G : ℂ ≃ₜ ℂ) {p : ℂ} (G0 : G p = 0) (line : ∀ᶠ z in 𝓝 p, ((F z).im = 0 ↔ (G z).im = 0))
    {d e : ℝ} (hd : d ≠ 0) (he : e ≠ 0) :
    ∃ ρ > 0, ∀ q ∈ ball p ρ, ∀ z ∈ ball p ρ, 0 < e * (G q).im → 0 < e * (G z).im → 0 < d * (F q).im →
      0 < d * (F z).im := by
  obtain ⟨ρ₀, ρ0, h0⟩ := Metric.eventually_nhds_iff_ball.1 line
  have c1 : ∀ᶠ w in 𝓝 (0 : ℂ), G.symm w ∈ ball p ρ₀ := by
    have : G.symm 0 = p := by rw [← G0, G.symm_apply_apply]
    exact G.symm.continuous.continuousAt.eventually (by rw [this]; exact ball_mem_nhds _ ρ0)
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.1 c1
  obtain ⟨ρ, ρp, h1⟩ := Metric.eventually_nhds_iff_ball.1
    (G.continuous.continuousAt.eventually (show ball (0 : ℂ) r ∈ 𝓝 (G p) by rw [G0]; exact ball_mem_nhds _ r0))
  refine ⟨ρ, ρp, fun q hq z hz eq ez dq => ?_⟩
  set H : Set ℂ := ball 0 r ∩ (e • Complex.imLm) ⁻¹' Ioi 0 with hH
  have Hc : IsPreconnected (G.symm '' H) :=
    (((convex_ball _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage _)).isPreconnected).image _
      G.symm.continuous.continuousOn
  have mem : ∀ y ∈ ball p ρ, 0 < e * (G y).im → y ∈ G.symm '' H := fun y hy ey =>
    ⟨G y, ⟨h1 y hy, by simpa using ey⟩, G.symm_apply_apply y⟩
  have ne : ∀ y ∈ G.symm '' H, d * (F y).im ≠ 0 := by
    rintro y ⟨w, ⟨wb, wp⟩, rfl⟩ h
    have h2 : (F (G.symm w)).im = 0 := (mul_eq_zero.1 h).resolve_left hd
    have h3 := (h0 _ (hr w wb)).1 h2
    rw [G.apply_symm_apply] at h3
    simp [h3] at wp
  by_contra hz'
  have cont : ContinuousOn (fun y => d * (F y).im) (G.symm '' H) :=
    (continuous_const.mul (Complex.continuous_im.comp F.continuous)).continuousOn
  obtain ⟨y, hy, y0⟩ := Hc.intermediate_value (mem z hz ez) (mem q hq eq) cont ⟨not_lt.1 hz', dq.le⟩
  exact ne y hy y0

/-- A path which stays on the wall after a contact follows it. -/
theorem co_of_stays {a c : ℝ → ℂ} (ac : Continuous a) (cc : Continuous c) {s₀ s₁ τ q lo hi : ℝ}
    (ai : InjOn a (Icc s₀ s₁)) (ci : InjOn c (Ioo lo hi)) (hlo : lo < τ) (hhi : τ < hi)
    (hq : q ∈ Ioo s₀ s₁) (meet : a q = c τ) (norev : ¬ Co c (neg a) τ (-q))
    (stays : ¬ ∃ᶠ v in 𝓝[>] τ, c v ∉ a '' Icc s₀ s₁) : Co c a τ q := by
  rw [not_frequently] at stays
  have h' : ∀ᶠ v in 𝓝[>] τ, c v ∈ a '' Icc s₀ s₁ := stays.mono fun v hv => not_not.1 hv
  obtain ⟨u₀, hu₀, hsub⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 h'
  set u := min u₀ ((τ + hi) / 2) with hu
  have τu : τ < u := lt_min hu₀ (by linarith)
  have uhi : u < hi := (min_le_right _ _).trans_lt (by linarith)
  have all : ∀ v ∈ Icc τ u, c v ∈ a '' Icc s₀ s₁ := fun v hv => by
    rcases hv.1.lt_or_eq with h | h
    · exact hsub ⟨h, hv.2.trans (min_le_left _ _)⟩
    · rw [← h, ← meet]
      exact ⟨q, Ioo_subset_Icc_self hq, rfl⟩
  obtain ⟨g, gc, hg⟩ := arc_read (α := a) (β := c) (I := Icc s₀ s₁) (J := Icc τ u) isCompact_Icc ac.continuousOn ai
    cc.continuousOn (by
      rintro _ ⟨v, hv, rfl⟩
      exact all v hv)
  have gi : InjOn g (Icc τ u) := fun v hv w hw e => by
    have := congrArg a e
    rw [(hg v hv).2, (hg w hw).2] at this
    exact ci ⟨hlo.trans_le hv.1, hv.2.trans_lt uhi⟩ ⟨hlo.trans_le hw.1, hw.2.trans_lt uhi⟩ this
  have τm : τ ∈ Icc τ u := left_mem_Icc.2 τu.le
  have gτ : g τ = q := ai (hg τ τm).1 (Ioo_subset_Icc_self hq) ((hg τ τm).2.trans meet.symm)
  rcases gc.strictMonoOn_of_injOn_Icc' τu.le gi with mono | anti
  · exact ⟨u, τu, g, gτ, ⟨gc, mono, fun r hr => (hg r hr).2⟩⟩
  refine absurd ⟨u, τu, fun r => -g r, by simp only [gτ], gc.neg, fun v hv w hw h => neg_lt_neg (anti hv hw h), ?_⟩ norev
  intro r hr
  simp only [neg, neg_neg]
  exact (hg r hr).2

/-- A wall which follows the path holds it for a while. -/
theorem stays_of_co {a c : ℝ → ℂ} {s₀ s₁ q τ : ℝ} (hq : q ∈ Ioo s₀ s₁) (h : Co a c q τ) :
    ¬ ∃ᶠ v in 𝓝[>] τ, c v ∉ a '' Icc s₀ s₁ := by
  obtain ⟨u, qu, g, gq, F⟩ := h
  set u' := min u s₁ with hu'
  have qu' : q < u' := lt_min qu hq.2
  have sub : Icc q u' ⊆ Icc q u := Icc_subset_Icc_right (min_le_left _ _)
  have τg : τ < g u' := gq ▸ F.mono (sub (left_mem_Icc.2 qu'.le)) (sub (right_mem_Icc.2 qu'.le)) qu'
  rw [not_frequently]
  filter_upwards [Ioo_mem_nhdsGT τg] with v hv
  refine not_not.2 ?_
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc qu'.le (F.cont.mono sub)
    (show v ∈ Icc (g q) (g u') from ⟨by rw [gq]; exact hv.1.le, hv.2.le⟩)
  exact ⟨r, ⟨hq.1.le.trans hr.1, hr.2.trans (min_le_right _ _)⟩, by rw [← e]; exact (F.pos r (sub hr)).symm⟩

/-- Both samples follow the wall: they agree a little further. -/
theorem beyond_of_follows {a a2 c c2 : ℝ → ℂ} {sc tc r₁' r₂' εg lo hi : ℝ}
    (σ : Iic sc ≃o Iic tc) (hσ : ∀ r : Iic sc, c2 (σ r) = c r)
    (σw : ℝ ≃o ℝ) (σr : σw r₁' = r₂') (εg0 : 0 < εg) (germ : ∀ r, |r - r₁'| < εg → a2 (σw r) = a r)
    (F₁ : Co c a sc r₁') (F₂ : Co c2 a2 tc r₂') (ci : InjOn c2 (Ioo lo hi)) (hlo : lo < tc) (hhi : tc < hi) :
    ∃ s' > sc, ∃ t' > tc, ∃ σ' : Iic s' ≃o Iic t', ∀ r : Iic s', c2 (σ' r) = c r := by
  obtain ⟨v₁, hv₁, φ, φs, P⟩ := F₁
  obtain ⟨v₂, hv₂, ψ, ψt, Q⟩ := F₂
  have φv : r₁' < φ v₁ := φs ▸ P.mono (left_mem_Icc.2 hv₁.le) (right_mem_Icc.2 hv₁.le) hv₁
  have ψv : r₂' < ψ v₂ := ψt ▸ Q.mono (left_mem_Icc.2 hv₂.le) (right_mem_Icc.2 hv₂.le) hv₂
  have r₁w : r₁' < σw.symm (ψ v₂) := by
    have := σw.symm.strictMono ψv
    rwa [← σr, σw.symm_apply_apply] at this
  set Δ := min (min (φ v₁ - r₁') (σw.symm (ψ v₂) - r₁')) (εg / 2) with hΔ
  have Δ0 : 0 < Δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have Δ1 : r₁' + Δ ≤ φ v₁ := by linarith [(min_le_left (min (φ v₁ - r₁') (σw.symm (ψ v₂) - r₁')) (εg / 2)).trans (min_le_left _ _)]
  have Δ2 : r₁' + Δ ≤ σw.symm (ψ v₂) := by
    linarith [(min_le_left (min (φ v₁ - r₁') (σw.symm (ψ v₂) - r₁')) (εg / 2)).trans (min_le_right _ _)]
  have Δ3 : Δ < εg := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨τ₁, hτ₁, e₁⟩ := intermediate_value_Icc hv₁.le P.cont
    (show r₁' + Δ ∈ Icc (φ sc) (φ v₁) from ⟨by rw [φs]; linarith, Δ1⟩)
  have σΔ : r₂' < σw (r₁' + Δ) := by
    rw [← σr]
    exact σw.strictMono (by linarith)
  obtain ⟨τ₂, hτ₂, e₂⟩ := intermediate_value_Icc hv₂.le Q.cont
    (show σw (r₁' + Δ) ∈ Icc (ψ tc) (ψ v₂) from ⟨by rw [ψt]; exact σΔ.le, by
      have := σw.monotone Δ2
      rwa [σw.apply_symm_apply] at this⟩)
  have lt₁ : sc < τ₁ := lt_of_le_of_ne hτ₁.1 fun h => by
    rw [← h, φs] at e₁
    linarith
  have lt₂ : tc < τ₂ := lt_of_le_of_ne hτ₂.1 fun h => by
    rw [← h, ψt] at e₂
    exact σΔ.ne e₂
  have s₁ : Icc sc τ₁ ⊆ Icc sc v₁ := Icc_subset_Icc_right hτ₁.2
  have s₂ : Icc tc τ₂ ⊆ Icc tc v₂ := Icc_subset_Icc_right hτ₂.2
  have range : ∀ w ∈ Icc tc τ₂, σw.symm (ψ w) ∈ Icc r₁' (r₁' + Δ) := fun w hw => by
    have h1 : r₂' ≤ ψ w := ψt ▸ Q.mono.monotoneOn (left_mem_Icc.2 hv₂.le) (s₂ hw) hw.1
    have h2 : ψ w ≤ σw (r₁' + Δ) := e₂ ▸ Q.mono.monotoneOn (s₂ hw) hτ₂ hw.2
    have h3 := σw.symm.monotone h1
    have h4 := σw.symm.monotone h2
    rw [← σr, σw.symm_apply_apply] at h3
    rw [σw.symm_apply_apply] at h4
    exact ⟨h3, h4⟩
  obtain ⟨σg, σgs, σgv⟩ := past_extend σ
  refine ride_beyond (x := c) (y := c2) (g := fun l => a (r₁' + l * Δ)) (ρ₁ := fun v => (φ v - r₁') / Δ)
    (ρ₂ := fun w => (σw.symm (ψ w) - r₁') / Δ) (τ₁ := sc) (τ₂ := tc) (s := sc) (t := tc) (lo := lo) (hi := hi)
    σ hσ le_rfl (by rw [← σgv sc le_rfl, σgs]) lt₁ lt₂
    (((P.cont.mono s₁).sub continuousOn_const).div_const _) (fun x hx y hy h => ?_) (by simp [φs])
    (by simp only [e₁, add_sub_cancel_left, div_self Δ0.ne']) (fun v hv => ?_)
    (((σw.symm.continuous.comp_continuousOn (Q.cont.mono s₂)).sub continuousOn_const).div_const _)
    (fun x hx y hy h => ?_) (by simp [ψt, ← σr]) (by
      simp only [e₂, σw.symm_apply_apply, add_sub_cancel_left, div_self Δ0.ne'])
    (fun w hw => ?_) lt₁ ci hlo hhi
  · exact div_lt_div_of_pos_right (sub_lt_sub_right (P.mono (s₁ hx) (s₁ hy) h) _) Δ0
  · simp only [div_mul_cancel₀ _ Δ0.ne', add_sub_cancel]
    exact (P.pos v (s₁ hv)).symm
  · exact div_lt_div_of_pos_right (sub_lt_sub_right (σw.symm.strictMono (Q.mono (s₂ hx) (s₂ hy) h)) _) Δ0
  · simp only [div_mul_cancel₀ _ Δ0.ne', add_sub_cancel]
    have h1 := range w hw
    have h2 := germ (σw.symm (ψ w)) (by
      rw [abs_lt]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    rw [σw.apply_symm_apply] at h2
    rw [← h2]
    exact (Q.pos w (s₂ hw)).symm

/-- **A ray and a wall which have not been at the contact point before**: the samples agree a little beyond. -/
theorem fresh_beyond (frames : FrameCuts) {k : ℝ} (hk : flowing k) {h₁ h₂ : PlaneField} {a a2 c c2 : ℝ → ℂ}
    (ac : Continuous a) (a2c : Continuous a2) (cc : Continuous c) (c2c : Continuous c2)
    (L₁ : PairLand Kn k h₁ (pass a) (pass c)) (L₂ : PairLand Kn k h₂ (pass a2) (pass c2))
    {W : Window} {K : ℝ} (hW : restrictField W h₂ = shift (restrictField W h₁) K)
    {sc tc r₁' r₂' : ℝ}
    (hp : ∃ σ : Iic sc ≃o Iic tc, ∀ r : Iic sc, c2 (σ r) = c r)
    (hg : ∃ ε > 0, ∃ σw : ℝ ≃o ℝ, σw r₁' = r₂' ∧ ∀ r, |r - r₁'| < ε → a2 (σw r) = a r)
    (meet : a r₁' = c sc)
    (cA : LocArc c sc) (aA : LocArc a r₁') (c2A : LocArc c2 tc) (a2A : LocArc a2 r₂')
    (hfx : ∀ r < sc, c sc ∉ (pass c).earlier r) (hfa : ∀ r < r₁', a r₁' ∉ (pass a).earlier r)
    (hfa2 : ∀ r < r₂', a2 r₂' ∉ (pass a2).earlier r) (hfx2 : ∀ r < tc, c2 tc ∉ (pass c2).earlier r)
    (O₁ : ∃ η > 0, ∀ r ∈ Ioc (sc - η) sc, ∀ r' ∈ Ioc (sc - η) sc, ∀ ρ ∈ Icc (r₁' - η) (r₁' + η),
      ∀ ρ' ∈ Icc (r₁' - η) (r₁' + η), c r = a ρ → c r' = a ρ' → r < r' → ρ < ρ')
    (O₂ : ∃ η > 0, ∀ r ∈ Ioc (tc - η) tc, ∀ r' ∈ Ioc (tc - η) tc, ∀ ρ ∈ Icc (r₂' - η) (r₂' + η),
      ∀ ρ' ∈ Icc (r₂' - η) (r₂' + η), c2 r = a2 ρ → c2 r' = a2 ρ' → r < r' → ρ < ρ')
    (Q₁ : ∀ D₀ ∈ regions, Bornology.IsBounded D₀ → ∀ s₀ s₁ t₀ t₁ : ℚ, Frm D₀ (pass a) (pass c) s₀ s₁ t₀ t₁ →
      ∀ s' ∈ Ioo (s₀ : ℝ) s₁, ∀ t' ∈ Ioo (t₀ : ℝ) t₁, a s' = c t' →
      (∀ v ∈ Ioo (t₀ : ℝ) t', c v ∉ a '' Icc (s₀ : ℝ) s₁) →
      ∃ δ > 0, ∀ D ∈ regions, D ⊆ ball (c t') δ → ∀ N ∈ Kn, ∀ (i : ℚ × ℚ) (e : Side) (χ : ℂ → ℂ),
        Lands D (a '' Ioc (s₀ : ℝ) s₁ ∪ c '' Ioc (t₀ : ℝ) t') (ratC i) N e c t' χ →
        Ahead D (a '' Ioc (s₀ : ℝ) s₁ ∪ c '' Ioc (t₀ : ℝ) t') (ratC i) N e c t' χ a s')
    (Q₂ : ∀ D₀ ∈ regions, Bornology.IsBounded D₀ → ∀ s₀ s₁ t₀ t₁ : ℚ, Frm D₀ (pass a2) (pass c2) s₀ s₁ t₀ t₁ →
      ∀ s' ∈ Ioo (s₀ : ℝ) s₁, ∀ t' ∈ Ioo (t₀ : ℝ) t₁, a2 s' = c2 t' →
      (∀ v ∈ Ioo (t₀ : ℝ) t', c2 v ∉ a2 '' Icc (s₀ : ℝ) s₁) →
      ∃ δ > 0, ∀ D ∈ regions, D ⊆ ball (c2 t') δ → ∀ N ∈ Kn, ∀ (i : ℚ × ℚ) (e : Side) (χ : ℂ → ℂ),
        Lands D (a2 '' Ioc (s₀ : ℝ) s₁ ∪ c2 '' Ioc (t₀ : ℝ) t') (ratC i) N e c2 t' χ →
        Ahead D (a2 '' Ioc (s₀ : ℝ) s₁ ∪ c2 '' Ioc (t₀ : ℝ) t') (ratC i) N e c2 t' χ a2 s')
    (norev₁ : ∀ s t, c s = a t → ¬ Co c (neg a) s (-t))
    (norev₂ : ∀ s t, c2 s = a2 t → ¬ Co c2 (neg a2) s (-t))
    (wrev₁ : ¬ Co a (neg c) r₁' (-sc)) (wrev₂ : ¬ Co a2 (neg c2) r₂' (-tc))
    (rule : ((∀ s t, c s = a t → ¬ Co c a s t) ∧ (∀ s t, c2 s = a2 t → ¬ Co c2 a2 s t)) ∨
      ((∀ s t, c s = a t → CR c a s t) ∧ (∀ s t, c2 s = a2 t → CR c2 a2 s t) ∧ CR a2 c2 r₂' tc))
    (f : Flattening) (d : Side) (hs : f.straight (pass a) r₁')
    (hWc : ∀ᶠ p in 𝓝 (a r₁'), 0 < d.sign * (f.F p).im → p ∈ points W)
    (side : ∀ᶠ r in 𝓝 sc, 0 ≤ d.sign * (f.F (c r)).im)
    (hin : ¬ Co (neg a) (neg c) (-r₁') (-sc)) :
    ∃ s' > sc, ∃ t' > tc, ∃ σ' : Iic s' ≃o Iic t', ∀ r : Iic s', c2 (σ' r) = c r := by
  obtain ⟨σ, hσ⟩ := hp
  obtain ⟨εg, εg0, σw, σr, germ⟩ := hg
  obtain ⟨σg, σgs, σgv⟩ := past_extend σ
  have past : ∀ r ≤ sc, c2 (σg r) = c r := fun r hr => by
    rw [σgv r hr]
    exact hσ ⟨r, hr⟩
  have σgsi : σg.symm tc = sc := by rw [← σgs, σg.symm_apply_apply]
  have σm : ∀ r ≤ tc, σg.symm r ≤ sc := fun r hr => σgsi ▸ σg.symm.monotone hr
  have past' : ∀ r ≤ tc, c (σg.symm r) = c2 r := fun r hr => by
    have h2 := past _ (σm r hr)
    rw [σg.apply_symm_apply] at h2
    exact h2.symm
  have σsr : σw.symm r₂' = r₁' := by rw [← σr, σw.symm_apply_apply]
  have meet₂ : a2 r₂' = c2 tc := by
    rw [← σr, germ r₁' (by simpa using εg0), meet, ← σgs, past sc le_rfl]
  have hQ : a2 r₂' = a r₁' := by rw [← σr, germ r₁' (by simpa using εg0)]
  have wrev₀ : ¬ Co (neg a2) (neg c2) (-r₂') (-tc) := noback_transfer σ hσ εg0 σw σr germ hin
  obtain ⟨η₁, η₁0, off₁⟩ := off_of_norev cc ac cA aA meet hin wrev₁
  obtain ⟨η₂, η₂0, off₂⟩ := off_of_norev c2c a2c c2A a2A meet₂ wrev₀ wrev₂
  -- the straight piece of the wall
  have hs' := hs
  obtain ⟨hPL, f0, N, Nn, mono, real⟩ := hs'
  change f.F (a r₁') = 0 at f0
  change StrictMonoOn (fun t => (f.F (a t)).re) N at mono
  change ∀ t ∈ N, (f.F (a t)).im = 0 at real
  obtain ⟨ρN, ρN0, hρN⟩ := Metric.mem_nhds_iff.1 Nn
  set ρ := min ρN εg with hρ
  have ρ0 : 0 < ρ := lt_min ρN0 εg0
  set N₀ : Set ℝ := ball r₁' ρ with hN₀
  have N₀N : N₀ ⊆ N := (ball_subset_ball (min_le_left _ _)).trans hρN
  have germN : ∀ r ∈ N₀, a2 (σw r) = a r := fun r hr => germ r (by
    have := ball_subset_ball (min_le_right ρN εg) hr
    rwa [mem_ball, Real.dist_eq] at this)
  have germE : ∀ᶠ r in 𝓝 r₁', a2 (σw r) = a r :=
    Filter.mem_of_superset (ball_mem_nhds _ ρ0) germN
  -- the side of the path
  obtain ⟨ρs, ρs0, hside⟩ := Metric.eventually_nhds_iff_ball.1 side
  set l := sc - ρs / 2 with hl
  have lsc : l < sc := by rw [hl]; linarith
  have sideI : ∀ r ∈ Icc l sc, 0 ≤ d.sign * (f.F (c r)).im := fun r hr => hside r (by
    rw [Real.ball_eq_Ioo]
    exact ⟨by rw [hl] at hr; linarith [hr.1], by linarith [hr.2]⟩)
  have σl : σg l < tc := σgs ▸ σg.strictMono lsc
  -- continuity of the reparametrisation of the wall
  have near : ∀ δ > (0 : ℝ), ∃ e > 0, ∀ y ∈ Icc (r₂' - e) (r₂' + e), σw.symm y ∈ ball r₁' δ := fun δ δ0 => by
    have h1 : ∀ᶠ y in 𝓝 r₂', σw.symm y ∈ ball r₁' δ :=
      σw.symm.continuous.continuousAt.eventually (by rw [σsr]; exact ball_mem_nhds _ δ0)
    obtain ⟨e, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨e / 2, by linarith, fun y hy => he y ?_⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have O₁' := O₁
  obtain ⟨ηo, ηo0, ord₁⟩ := O₁'
  -- the window: small enough for everything, and for `E` further
  have frm : ∀ E > (0 : ℝ), ∃ (s₀ s₁ t₀ t₁ u₀ u₁ v₀ v₁ : ℚ) (T T₂ s' t' s'' t'' : ℝ),
      Met (pass a) (pass c) s₀ s₁ t₀ t₁ s' t' ∧ Met (pass a2) (pass c2) u₀ u₁ v₀ v₁ s'' t'' ∧
      r₁' ∈ Ioo (s₀ : ℝ) s₁ ∧ r₂' ∈ Ioo (u₀ : ℝ) u₁ ∧ sc ∈ Ioo (t₀ : ℝ) t₁ ∧ tc ∈ Ioo (v₀ : ℝ) v₁ ∧
      T ∈ Ioo (t₀ : ℝ) t₁ ∧ sc ≤ T ∧ a s₁ ∉ c '' Icc (t₀ : ℝ) T ∧ T₂ ∈ Ioo (v₀ : ℝ) v₁ ∧ tc ≤ T₂ ∧
      a2 u₁ ∉ c2 '' Icc (v₀ : ℝ) T₂ ∧ Icc (s₀ : ℝ) s₁ ⊆ N₀ ∧
      (∀ r ∈ Icc (u₀ : ℝ) u₁, a2 r = a (σw.symm r) ∧ σw.symm r ∈ N₀ ∧ σw.symm r ∈ ball r₁' E) ∧
      l ≤ t₀ ∧ (∀ r : Iic sc, (v₀ : ℝ) ≤ σ r → l ≤ r) ∧
      Icc (s₀ : ℝ) s₁ ⊆ Icc (r₁' - η₁) (r₁' + η₁) ∧ Icc (u₀ : ℝ) u₁ ⊆ Icc (r₂' - η₂) (r₂' + η₂) ∧
      Icc (s₀ : ℝ) s₁ ⊆ Icc (r₁' - E) (r₁' + E) ∧ sc - E ≤ t₀ ∧ sc - ηo < t₀ ∧
      Icc (s₀ : ℝ) s₁ ⊆ Icc (r₁' - ηo) (r₁' + ηo) ∧ (∀ r : Iic sc, (v₀ : ℝ) ≤ σ r → sc - E ≤ r) := by
    intro E E0
    obtain ⟨e, e0, he⟩ := near (min ρ E) (lt_min ρ0 E0)
    set lE := sc - E / 2 with hlE
    have lEsc : lE < sc := by rw [hlE]; linarith
    have σlE : σg lE < tc := σgs ▸ σg.strictMono lEsc
    set ε₁ := min (min (min (ρ / 2) E) (min η₁ (sc - l))) (min (ηo / 2) (tc - σg lE)) with hε₁
    set ε₂ := min (min e η₂) (min (tc - σg l) (tc - σg lE)) with hε₂
    set ε := min ε₁ ε₂ with hε
    have ε0 : 0 < ε := lt_min (lt_min (lt_min (lt_min (by linarith) E0) (lt_min η₁0 (by linarith)))
      (lt_min (by linarith) (by linarith))) (lt_min (lt_min e0 η₂0) (lt_min (by linarith) (by linarith)))
    have e1 : ε ≤ ε₁ := min_le_left _ _
    have e2 : ε ≤ ε₂ := min_le_right _ _
    have f1 : ε ≤ ρ / 2 := e1.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have f2 : ε ≤ E := e1.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have f3 : ε ≤ η₁ := e1.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have f4 : ε ≤ sc - l := e1.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have f5 : ε ≤ ηo / 2 := e1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have g1 : ε ≤ e := e2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have g2 : ε ≤ η₂ := e2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have g3 : ε ≤ tc - σg l := e2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have g4 : ε ≤ tc - σg lE := e2.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨s₀, s₁, t₀, t₁, T, s', t', hs₀, hs₁, ht₀, ht₁, ⟨D₀, hD₀, hb, hU, F₁⟩, hT, e₁, hs'', ht', m, fi, pT⟩ :=
      frames cc ac cA aA meet hfx hfa ⟨η₁, η₁0, off₁⟩ O₁ ε0
    obtain ⟨u₀, u₁, v₀, v₁, T₂, s'', t'', hu₀, hu₁, hv₀, hv₁, ⟨D₂, hD₂, hb₂, hU₂, F₂⟩, hT₂, e₂, hu', hv', m₂, fi₂, pT₂⟩ :=
      frames c2c a2c c2A a2A meet₂ hfx2 hfa2 ⟨η₂, η₂0, off₂⟩ O₂ ε0
    have win : ∀ {x : ℚ} {y : ℚ} {z δ : ℝ}, (x : ℝ) ∈ Ioo (z - ε) z → (y : ℝ) ∈ Ioo z (z + ε) → ε ≤ δ →
        Icc (x : ℝ) y ⊆ Icc (z - δ) (z + δ) := fun hx hy h v hv =>
      ⟨by linarith [hx.1, hv.1], by linarith [hy.2, hv.2]⟩
    have low : ∀ (L : ℝ), L ≤ sc → ε ≤ tc - σg L → ∀ r : Iic sc, (v₀ : ℝ) ≤ σ r → L ≤ r := by
      intro L _ h r hr
      have h1 : σg L ≤ σg r := by
        rw [σgv r.1 r.2]
        exact (by linarith [hv₀.1] : σg L ≤ v₀).trans hr
      exact σg.le_iff_le.1 h1
    refine ⟨s₀, s₁, t₀, t₁, u₀, u₁, v₀, v₁, T, T₂, s', t', s'', t'',
      ⟨⟨D₀, hD₀, hb, hU, F₁⟩, hs'', ⟨ht'.1, ht'.2.trans_lt hT.2⟩, m, fi, T, hT, ht'.2, e₁⟩,
      ⟨⟨D₂, hD₂, hb₂, hU₂, F₂⟩, hu', ⟨hv'.1, hv'.2.trans_lt hT₂.2⟩, m₂, fi₂, T₂, hT₂, hv'.2, e₂⟩,
      ⟨hs₀.2, hs₁.1⟩, ⟨hu₀.2, hu₁.1⟩, ⟨ht₀.2, ht₁.1⟩, ⟨hv₀.2, hv₁.1⟩, hT, pT.2, e₁, hT₂, pT₂.2, e₂,
      fun v hv => ?_, fun r hr => ?_, by linarith [ht₀.1], low l lsc.le g3, win hs₀ hs₁ f3, win hu₀ hu₁ g2,
      win hs₀ hs₁ f2, by linarith [ht₀.1], by linarith [ht₀.1], win hs₀ hs₁ (by linarith),
      fun r hr => ?_⟩
    · have h1 := win hs₀ hs₁ f1 hv
      rw [hN₀, Real.ball_eq_Ioo]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · have h1 := he r (win hu₀ hu₁ g1 hr)
      have h2 : σw.symm r ∈ N₀ := ball_subset_ball (min_le_left _ _) h1
      refine ⟨?_, h2, ball_subset_ball (min_le_right _ _) h1⟩
      have h3 := germN _ h2
      rwa [σw.apply_symm_apply] at h3
    · have := low lE lEsc.le g4 r hr
      rw [hlE] at this
      linarith
  by_cases acc : ∀ η > (0 : ℝ), ∀ r < sc, ∃ r' ∈ Ioo r sc, c r' ∈ a '' Icc (r₁' - η) (r₁' + η)
  · -- contacts accumulate
    obtain ⟨s₀, s₁, t₀, t₁, u₀, u₁, v₀, v₁, T, T₂, s', t', s'', t'', M₁, M₂, hr₁, hr₂, hsc, htc, hT, scT, e₁, hT₂,
      tcT, e₂, sub₁, germ₂, lt₀, lv, w₁, w₂, -, -, sow, win₀, -⟩ := frm 1 one_pos
    have con : ∀ r < sc, ∃ r' ∈ Ioo r sc, c r' ∈ a '' Icc (s₀ : ℝ) s₁ := fun r hr => by
      obtain ⟨r', hr', h⟩ := acc (min (r₁' - s₀) (s₁ - r₁')) (lt_min (by linarith [hr₁.1]) (by linarith [hr₁.2])) r hr
      refine ⟨r', hr', image_mono (Icc_subset_Icc ?_ ?_) h⟩
      · linarith [min_le_left (r₁' - s₀) (s₁ - r₁')]
      · linarith [min_le_right (r₁' - s₀) (s₁ - r₁')]
    have offA : ∀ r < sc, ∃ r' ∈ Ioo r sc, c r' ∉ a '' Icc (s₀ : ℝ) s₁ := fun r hr => by
      obtain ⟨r', hr', h⟩ := off₁ r hr
      exact ⟨r', hr', fun h' => h (image_mono w₁ h')⟩
    have offB : ∀ r < tc, ∃ r' ∈ Ioo r tc, c2 r' ∉ a2 '' Icc (u₀ : ℝ) u₁ := fun r hr => by
      obtain ⟨r', hr', h⟩ := off₂ r hr
      exact ⟨r', hr', fun h' => h (image_mono w₂ h')⟩
    refine beyond_of_accum hk (a := pass a) (a2 := pass a2) (c := pass c) (c2 := pass c2) ac a2c cc c2c L₁ L₂ hW
      σ hσ σw σr germE f d f0 hWc (N₀ := N₀) isOpen_ball (mono.mono N₀N) (fun t ht => real t (N₀N ht)) sideI side
      M₁ M₂ hr₁ hr₂ hsc htc meet hT scT e₁ hT₂ tcT e₂ sub₁ (fun r hr => ⟨(germ₂ r hr).1, (germ₂ r hr).2.1⟩) lt₀ lv
      con offA offB (fun v hv w hw x hx y hy ex ey vw => ?_) norev₁ norev₂ ?_ ?_
    · exact ord₁ v ⟨sow.trans_le hv.1, hv.2⟩ w ⟨sow.trans_le hw.1, hw.2⟩ x (win₀ hx) y (win₀ hy) ex.symm ey.symm vw
    · rcases rule with h | h
      · exact Or.inl h.1
      · exact Or.inr fun s t e => (h.1 s t e).keep
    · rcases rule with h | h
      · exact Or.inl h.2
      · exact Or.inr fun s t e => (h.2.1 s t e).keep
  -- no contacts just before
  push Not at acc
  obtain ⟨η₀, η₀0, l₀, l₀sc, noc⟩ := acc
  obtain ⟨s₀, s₁, t₀, t₁, u₀, u₁, v₀, v₁, T, T₂, s', t', s'', t'', M₁, M₂, hr₁, hr₂, hsc, htc, hT, scT, e₁, hT₂,
    tcT, e₂, sub₁, germ₂, lt₀, lv, w₁, w₂, wE, tE, -, -, vE⟩ :=
    frm (min η₀ (sc - l₀)) (lt_min η₀0 (by linarith))
  have wη : Icc (s₀ : ℝ) s₁ ⊆ Icc (r₁' - η₀) (r₁' + η₀) := fun v hv =>
    ⟨by linarith [(wE hv).1, min_le_left η₀ (sc - l₀)], by linarith [(wE hv).2, min_le_left η₀ (sc - l₀)]⟩
  have t₀l : l₀ ≤ t₀ := by linarith [min_le_right η₀ (sc - l₀)]
  -- so the contact is the first one of both frames
  have ts : t' = sc := by
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · exact M₁.first sc ⟨hsc.1, h⟩ ⟨r₁', Ioo_subset_Icc_self hr₁, meet⟩
    · exact noc t' ⟨t₀l.trans_lt M₁.ht.1, h⟩ ⟨s', wη (Ioo_subset_Icc_self M₁.hs), M₁.meet⟩
  subst ts
  have ss : s' = r₁' := M₁.inj.1 (Ioo_subset_Icc_self M₁.hs) (Ioo_subset_Icc_self hr₁) (M₁.meet.trans meet.symm)
  subst ss
  have ts₂ : t'' = tc := by
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · exact M₂.first tc ⟨htc.1, h⟩ ⟨r₂', Ioo_subset_Icc_self hr₂, meet₂⟩
    · have v₀t : (v₀ : ℝ) < t'' := M₂.ht.1
      have h1 : σg.symm t'' < t' := by
        have := σg.symm.strictMono h
        rwa [σgsi] at this
      have h2 : l₀ < σg.symm t'' := by
        have h3 : (v₀ : ℝ) < σ ⟨σg.symm t'', h1.le⟩ := by
          rw [← σgv _ h1.le, σg.apply_symm_apply]
          exact v₀t
        have h4 : t' - min η₀ (t' - l₀) ≤ σg.symm t'' := vE ⟨_, h1.le⟩ h3.le
        have h5 : t' - min η₀ (t' - l₀) ≤ σg.symm v₀ := by
          have h6 : σg.symm v₀ ≤ t' := σm _ htc.1.le
          exact vE ⟨_, h6⟩ (by rw [← σgv _ h6, σg.apply_symm_apply])
        have h7 : σg.symm v₀ < σg.symm t'' := σg.symm.strictMono v₀t
        linarith [min_le_right η₀ (t' - l₀)]
      have q := germ₂ s'' (Ioo_subset_Icc_self M₂.hs)
      refine noc _ ⟨h2, h1⟩ ⟨σw.symm s'', ?_, ?_⟩
      · have h8 := q.2.2
        rw [mem_ball, Real.dist_eq, abs_lt] at h8
        exact ⟨by linarith [min_le_left η₀ (t' - l₀)], by linarith [min_le_left η₀ (t' - l₀)]⟩
      · rw [← q.1, past' _ h.le]
        exact M₂.meet
  subst ts₂
  have ss₂ : s'' = r₂' := M₂.inj.1 (Ioo_subset_Icc_self M₂.hs) (Ioo_subset_Icc_self hr₂) (M₂.meet.trans meet₂.symm)
  subst ss₂
  have dir₁ : ∃ δ > 0, ∀ D ∈ regions, D ⊆ ball (c t') δ → ∀ N ∈ Kn, ∀ (i : ℚ × ℚ) (e : Side) (χ : ℂ → ℂ),
      Lands D (a '' Ioc (s₀ : ℝ) s₁ ∪ c '' Ioc (t₀ : ℝ) t') (ratC i) N e c t' χ →
      Ahead D (a '' Ioc (s₀ : ℝ) s₁ ∪ c '' Ioc (t₀ : ℝ) t') (ratC i) N e c t' χ a s' := by
    obtain ⟨D₀, hD₀, hb, -, F₁⟩ := M₁.frm
    exact Q₁ D₀ hD₀ hb s₀ s₁ t₀ t₁ F₁ s' M₁.hs t' M₁.ht M₁.meet M₁.first
  by_cases leave₁ : ∃ᶠ v in 𝓝[>] t', c v ∉ a '' Icc (s₀ : ℝ) s₁
  · exact beyond_of_leaves hk (a := pass a) (a2 := pass a2) (c := pass c) (c2 := pass c2) ac a2c cc c2c L₁ L₂ hW
      σ hσ σw σr germE f d hs hWc side M₁ M₂ leave₁ dir₁
  have co₁ : Co c a t' s' := co_of_stays ac cc M₁.inj.1 (lo := t₀) (hi := t₁)
    (M₁.inj.2.mono Ioo_subset_Icc_self) hsc.1 hsc.2 hr₁ meet (norev₁ _ _ meet.symm) leave₁
  have cr : (∀ s t, c2 s = a2 t → CR c2 a2 s t) ∧ CR a2 c2 s'' t'' := by
    rcases rule with h | h
    · exact absurd co₁ (h.1 _ _ meet.symm)
    · exact ⟨h.2.1, h.2.2⟩
  by_cases leave₂ : ∃ᶠ v in 𝓝[>] t'', c2 v ∉ a2 '' Icc (u₀ : ℝ) u₁
  swap
  · have co₂ : Co c2 a2 t'' s'' := co_of_stays a2c c2c M₂.inj.1 (lo := v₀) (hi := v₁)
      (M₂.inj.2.mono Ioo_subset_Icc_self) htc.1 htc.2 hr₂ meet₂ (norev₂ _ _ meet₂.symm) leave₂
    exact beyond_of_follows (a := a) (a2 := a2) σ hσ σw σr εg0 germ co₁ co₂ (lo := v₀) (hi := v₁)
      (M₂.inj.2.mono Ioo_subset_Icc_self) htc.1 htc.2
  -- only the second path leaves: read the side of the second path off the order of the wall and the path
  obtain ⟨e', f', hs₂', side'⟩ := cr.2.side.resolve_left fun h => stays_of_co hr₂ h leave₂
  have hs₂ : f.straight (pass a2) s'' := by
    refine ⟨hPL, ?_, σw '' N₀, ?_, ?_, ?_⟩
    · change f.F (a2 s'') = 0
      rw [hQ, f0]
    · rw [← σr]
      exact σw.toHomeomorph.isOpenMap.image_mem_nhds (ball_mem_nhds _ ρ0)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      change (f.F (a2 (σw x))).re < (f.F (a2 (σw y))).re
      rw [germN x hx, germN y hy]
      exact mono (N₀N hx) (N₀N hy) (σw.lt_iff_lt.1 h)
    · rintro _ ⟨x, hx, rfl⟩
      change (f.F (a2 (σw x))).im = 0
      rw [germN x hx]
      exact real x (N₀N hx)
  have side₂ : ∀ᶠ r in 𝓝 t'', 0 ≤ d.sign * (f.F (c2 r)).im := by
    have dne : d.sign ≠ 0 := by cases d <;> simp [Side.sign]
    have ene : -e'.sign ≠ 0 := by cases e' <;> simp [Side.sign]
    set ew := min (s'' - u₀) (u₁ - s'') with hew
    have ew0 : 0 < ew := lt_min (by linarith [hr₂.1]) (by linarith [hr₂.2])
    have inw : Ioo (s'' - ew) (s'' + ew) ⊆ Icc (u₀ : ℝ) u₁ := fun v hv =>
      ⟨by linarith [hv.1, min_le_left (s'' - u₀) (u₁ - s'')], by linarith [hv.2, min_le_right (s'' - u₀) (u₁ - s'')]⟩
    have l₁ := line_of_straight a2c hs₂ ew0
    have l₂ := line_of_straight a2c hs₂' ew0
    have real₁ : ∀ᶠ t in 𝓝 s'', (f.F (a2 t)).im = 0 := by
      obtain ⟨-, -, M, Mn, -, h⟩ := hs₂
      exact Filter.mem_of_superset Mn h
    have real₂ : ∀ᶠ t in 𝓝 s'', (f'.F (a2 t)).im = 0 := by
      obtain ⟨-, -, M, Mn, -, h⟩ := hs₂'
      exact Filter.mem_of_superset Mn h
    obtain ⟨κ, κ0, hκ⟩ := Metric.eventually_nhds_iff_ball.1 (real₁.and real₂)
    have l₁' := line_of_straight a2c hs₂ κ0
    have l₂' := line_of_straight a2c hs₂' κ0
    have line : ∀ᶠ z in 𝓝 (a2 s''), ((f.F z).im = 0 ↔ (f'.F z).im = 0) := by
      filter_upwards [l₁', l₂'] with z h1 h2
      have inb : Ioo (s'' - κ) (s'' + κ) = ball s'' κ := (Real.ball_eq_Ioo _ _).symm
      constructor
      · intro h
        obtain ⟨t, ht, rfl⟩ := h1 h
        exact (hκ t (inb ▸ ht)).2
      · intro h
        obtain ⟨t, ht, rfl⟩ := h2 h
        exact (hκ t (inb ▸ ht)).1
    have G0 : f'.F (a2 s'') = 0 := hs₂'.2.1
    obtain ⟨ρa, ρa0, agree⟩ := side_agree f.F f'.F G0 line dne ene
    -- points of the second path close to the contact
    have c2n : ∀ᶠ v in 𝓝 t'', c2 v ∈ ball (a2 s'') ρa ∧ ((f.F (c2 v)).im = 0 → c2 v ∈ a2 '' Ioo (s'' - ew) (s'' + ew))
        ∧ ((f'.F (c2 v)).im = 0 → c2 v ∈ a2 '' Ioo (s'' - ew) (s'' + ew))
        ∧ ((f.F (c2 v)).im = 0 ↔ (f'.F (c2 v)).im = 0) := by
      have h1 : Tendsto c2 (𝓝 t'') (𝓝 (a2 s'')) := by
        rw [meet₂]
        exact c2c.continuousAt
      have h2 : ∀ᶠ z in 𝓝 (a2 s''), z ∈ ball (a2 s'') ρa ∧ ((f.F z).im = 0 → z ∈ a2 '' Ioo (s'' - ew) (s'' + ew))
          ∧ ((f'.F z).im = 0 → z ∈ a2 '' Ioo (s'' - ew) (s'' + ew)) ∧ ((f.F z).im = 0 ↔ (f'.F z).im = 0) := by
        filter_upwards [ball_mem_nhds (a2 s'') ρa0, l₁, l₂, line] with z hz z1 z2 z3 using ⟨hz, z1, z2, z3⟩
      exact h1.eventually h2
    have g2 : ∀ᶠ v in 𝓝 t'', 0 ≤ -e'.sign * (f'.F (c2 v)).im := side'
    obtain ⟨κ₂, κ₂0, hκ₂⟩ := Metric.eventually_nhds_iff_ball.1 (c2n.and g2)
    have h1 : ∀ᶠ v in 𝓝 t'', σg l < v := Ioi_mem_nhds σl
    obtain ⟨κ₃, κ₃0, hκ₃⟩ := Metric.eventually_nhds_iff_ball.1 h1
    obtain ⟨v, hv, voff⟩ := off₂ (t'' - min κ₂ κ₃) (by linarith [lt_min κ₂0 κ₃0])
    have vb : ∀ δ, min κ₂ κ₃ ≤ δ → v ∈ ball t'' δ := fun δ h => by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hv.1], by linarith [hv.2, lt_min κ₂0 κ₃0]⟩
    obtain ⟨⟨vn, v1, v2, -⟩, vs⟩ := hκ₂ v (vb _ (min_le_left _ _))
    have voff' : c2 v ∉ a2 '' Ioo (s'' - ew) (s'' + ew) := fun h =>
      voff (image_mono (inw.trans w₂) h)
    have vpos' : 0 < -e'.sign * (f'.F (c2 v)).im :=
      lt_of_le_of_ne vs fun h => voff' (v2 ((mul_eq_zero.1 h.symm).resolve_left ene))
    have vpos : 0 < d.sign * (f.F (c2 v)).im := by
      have vl : l ≤ σg.symm v := by
        have h2 : σg l < v := hκ₃ v (vb _ (min_le_right _ _))
        have h3 := σg.symm.monotone h2.le
        rwa [σg.symm_apply_apply] at h3
      have h4 := sideI _ ⟨vl, σm v hv.2.le⟩
      rw [past' v hv.2.le] at h4
      exact lt_of_le_of_ne h4 fun h => voff' (v1 ((mul_eq_zero.1 h.symm).resolve_left dne))
    filter_upwards [c2n, g2] with w hw ws
    rcases ws.lt_or_eq with h | h
    · exact (agree _ vn _ hw.1 vpos' h vpos).le
    · rw [hw.2.2.2.2 ((mul_eq_zero.1 h.symm).resolve_left ene), mul_zero]
  have dir₂ : ∃ δ > 0, ∀ D ∈ regions, D ⊆ ball (c2 t'') δ → ∀ N ∈ Kn, ∀ (i : ℚ × ℚ) (e : Side) (χ : ℂ → ℂ),
      Lands D (a2 '' Ioc (u₀ : ℝ) u₁ ∪ c2 '' Ioc (v₀ : ℝ) t'') (ratC i) N e c2 t'' χ →
      Ahead D (a2 '' Ioc (u₀ : ℝ) u₁ ∪ c2 '' Ioc (v₀ : ℝ) t'') (ratC i) N e c2 t'' χ a2 s'' := by
    obtain ⟨D₀, hD₀, hb, -, F₂⟩ := M₂.frm
    exact Q₂ D₀ hD₀ hb u₀ u₁ v₀ v₁ F₂ s'' M₂.hs t'' M₂.ht M₂.meet M₂.first
  have hW' : restrictField W h₁ = shift (restrictField W h₂) (-K) := by
    rw [hW, IGBlueprint.Lib.N21_2.shift_shift_window, add_neg_cancel]
    exact (IGBlueprint.Lib.N21_2.shift_zero_window _).symm
  have hσ' : ∀ r : Iic t'', c (σ.symm r) = c2 r := fun r => by
    have := hσ (σ.symm r)
    rw [σ.apply_symm_apply] at this
    exact this.symm
  have germ' : ∀ᶠ r in 𝓝 s'', a (σw.symm r) = a2 r := by
    have h1 : Tendsto σw.symm (𝓝 s'') (𝓝 s') := by
      rw [← σsr]
      exact σw.symm.continuous.tendsto s''
    filter_upwards [h1.eventually germE] with r hr
    rw [σw.apply_symm_apply] at hr
    exact hr.symm
  obtain ⟨x, hx, y, hy, τ, hτ⟩ := beyond_of_leaves hk (a := pass a2) (a2 := pass a) (c := pass c2) (c2 := pass c)
    a2c ac c2c cc L₂ L₁ hW' σ.symm hσ' σw.symm σsr germ' f d hs₂ (by change ∀ᶠ p in 𝓝 (a2 s''), _; rw [hQ]; exact hWc) side₂ M₂ M₁ leave₂ dir₂
  refine ⟨y, hy, x, hx, τ.symm, fun r => ?_⟩
  have := hτ (τ.symm r)
  rw [τ.apply_symm_apply] at this
  exact this.symm

end IGBlueprint.Lib.N34_4
