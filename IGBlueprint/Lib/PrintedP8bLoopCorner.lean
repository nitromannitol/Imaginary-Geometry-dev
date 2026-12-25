import IGBlueprint.Lib.PrintedP8bLoopRay
import IGBlueprint.Lib.PrintedP8bLevelCore

/-!
# Two arcs which touch at a point, seen from each other

The arcs `x` and `y` pass through one point `p`, at the times `s` and `t`. The chart `G` at `p` makes `x`
straight, and `y` lies on the closed side `e` of `x`, before and after the point. The chart `F` at `p` makes `y`
straight.

On the closed side `e` of `x` the difference of the two lifts is a continuous function, so `F` has a continuous
angle there. This angle can be a whole number of turns only on `y` after the point, and half a turn more only on
`y` before the point. So `level_core` applies: the two levels differ by half a turn, and `x` before the point lies
behind the later one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.PrintedP8bLoopTwo

open IGBlueprint
open IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.PrintedP8bLoopGap

variable {x y : ℝ → ℂ} {a b c d s t ρ ρ' : ℝ} {ℓ ℓ' : ℝ × ℝ → ℂ} {G F : ℂ → ℂ} {Λ Θ : ℂ → ℂ → ℝ} {e e' : Side}
  {m n n' k j : ℤ}

/-- The corner without the side of `x`, which comes out. -/
theorem corner_side (hx : Arc x a b ℓ) (hy : Arc y c d ℓ') (hs : s ∈ Ioo a b) (ht : t ∈ Ioo c d) (hp : x s = y t)
    (hG : Chart (x s) ρ G Λ) (hF : Chart (y t) ρ' F Θ) (h1 : XIn x ℓ s G Λ m) (h3 : YIn e y ℓ' t G Λ n)
    (h4 : YOut e y ℓ' t G Λ n') (h5 : XIn y ℓ' t F Θ k) (h6 : XOut y ℓ' t F Θ k) :
    (n' = n ∧ YIn e.opp x ℓ s F Θ (k - (n - m))) ∨
      ((n' : ℝ) = n + e.sign ∧ ∃ i : ℤ, (i : ℝ) = k - (n - m) - e.sign ∧ YIn e x ℓ s F Θ i) := by
  obtain ⟨p, hpx⟩ : ∃ p, p = x s := ⟨_, rfl⟩
  have hpy : p = y t := hpx.trans hp
  rw [← hpx] at hG
  rw [← hpy] at hF
  have pG := mem_ball_self (x := p) hG.pos
  have pF := mem_ball_self (x := p) hF.pos
  have cx : Tendsto x (𝓝 s) (𝓝 p) := by rw [hpx]; exact hx.cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
  have cy : Tendsto y (𝓝 t) (𝓝 p) := by rw [hpy]; exact hy.cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hB : ∀ᶠ w in 𝓝 p, w ∈ ball p ρ ∧ w ∈ ball p ρ' := by
    filter_upwards [ball_mem_nhds p hG.pos, ball_mem_nhds p hF.pos] with w w1 w2 using ⟨w1, w2⟩
  -- `y` on both sides of its time
  obtain ⟨r₂, tr, rd, A⟩ := right_run ht.2 ((h4.and h6).and ((cy.eventually hB).filter_mono nhdsWithin_le_nhds))
  obtain ⟨r₁, cr, rt, B⟩ := left_run ht.1 ((h3.and h5).and ((cy.eventually hB).filter_mono nhdsWithin_le_nhds))
  have yA : ∀ v ∈ Ioc t r₂, p ≠ y v := fun v hv => by
    rw [hpy]; exact hy.ne (q := (t, v)) ⟨ht.1.le, hv.1, hv.2.trans rd.le⟩
  have yB : ∀ v ∈ Ico r₁ t, p ≠ y v := fun v hv => by
    rw [hpy]; exact (hy.ne (q := (v, t)) ⟨cr.le.trans hv.1, hv.2, ht.2.le⟩).symm
  have hne : ∀ {w}, w ∈ ball p ρ → p ≠ w → G w ≠ 0 := fun hw h h' => h (hG.inj pG hw (hG.zero.trans h'.symm))
  -- the levels of `y`
  have vA : ∀ v ∈ Ioc t r₂, hf e (G (y v)) + (Θ p (y v) - Λ p (y v)) = fullTurn * (k - n') := fun v hv => by
    have a1 := (A v hv).1.1.2
    have a2 := (A v hv).1.2.2.2
    rw [← hpy] at a1 a2
    linarith
  have vB : ∀ v ∈ Ico r₁ t, hf e (G (y v)) + (Θ p (y v) - Λ p (y v)) = fullTurn * (k - n) - e.sign * π := fun v hv => by
    have a1 := (B v hv).1.1.2
    have a2 := (B v hv).1.2.2.2
    have a3 := (B v hv).2
    rw [halfArg_neg e ⟨(B v hv).1.1.1, hne a3.1 (yB v hv)⟩, ← hpy, ← hG.symm p pG _ a3.1 (yB v hv)] at a1
    rw [← hpy, ← hF.symm p pF _ a3.2 (yB v hv)] at a2
    linarith
  -- a small disc of the first chart
  have rA := A r₂ ⟨tr, le_rfl⟩
  have rB := B r₁ ⟨le_rfl, rt⟩
  have tF : Tendsto (fun w => (F w).re) (𝓝 p) (𝓝 0) := by
    have := (Complex.continuous_re.tendsto _).comp (hF.cont.continuousAt (isOpen_ball.mem_nhds pF)).tendsto
    rwa [hF.zero, Complex.zero_re] at this
  obtain ⟨r, hr, hD⟩ := Metric.eventually_nhds_iff_ball.1
    (((tF.eventually (gt_mem_nhds rA.1.2.2.1)).and (tF.eventually (lt_mem_nhds rB.1.2.2.1))).and hB)
  have hrρ : r / 2 < ρ := by
    by_contra h
    push Not at h
    have h9 := hG.pos
    obtain ⟨w, hw, hw'⟩ : ∃ w ∈ ball p r, w ∉ ball p ρ := by
      refine ⟨p + (ρ : ℂ), ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg h9.le]; linarith
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg h9.le]
        exact lt_irrefl _
    exact hw' (hD w hw).2.1
  obtain ⟨η, hη, g, gc, hg⟩ := chart_inv hG (half_pos hr) hrρ
  have hKD : closedBall p (r / 2) ⊆ ball p r := closedBall_subset_ball (half_lt_self hr)
  have gD := fun q hq => hD (g q) (hKD (hg q hq).1)
  have g0 : ∀ q ∈ ball (0 : ℂ) η, q ≠ 0 → p ≠ g q := fun q hq h0 h => h0 (by rw [← (hg q hq).2, ← h, hG.zero])
  have gG : ∀ w ∈ closedBall p (r / 2), G w ∈ ball (0 : ℂ) η → g (G w) = w := fun w hw hw' =>
    hG.inj (gD _ hw').2.1 (hD w (hKD hw)).2.1 (hg _ hw').2
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ → ℝ, δ = fun q => Θ p (g q) - Λ p (g q) := ⟨_, rfl⟩
  have δc : ContinuousOn δ (ball 0 η \ {0}) := by
    have q1 : ContinuousOn (fun q => (p, g q)) (ball (0 : ℂ) η \ {0}) :=
      continuousOn_const.prodMk (gc.mono sdiff_subset)
    rw [hδ]
    exact (hF.lift.comp q1 fun q hq => ⟨pF, (gD q hq.1).2.2, g0 q hq.1 hq.2⟩).sub
      (hG.lift.comp q1 fun q hq => ⟨pG, (gD q hq.1).2.1, g0 q hq.1 hq.2⟩)
  have δa : ∀ q ∈ ball (0 : ℂ) η, q ≠ 0 → ∀ ε : Side, ArgOf (hf ε q + δ q) (F (g q)) := fun q hq h0 ε => by
    have h8 := arg_change hG hF (gD q hq).2.1 (gD q hq).2.2 (g0 q hq h0) (φ := hf ε q)
      (by rw [(hg q hq).2]; exact hf_arg ε h0)
    rw [hδ]; exact h8
  -- the levels are taken on `y` only
  have onA : ∀ q ∈ ball (0 : ℂ) η, q ≠ 0 → ∀ (ε : Side) (i : ℤ), hf ε q + δ q = fullTurn * (k - n') + fullTurn * i →
      ∃ v ∈ Ioc t r₂, y v = g q := fun q hq h0 ε i h => by
    have h8 := δa q hq h0 ε
    rw [h, show fullTurn * ((k : ℝ) - n') + fullTurn * i = fullTurn * ((k - n' + i : ℤ) : ℝ) by push_cast; ring] at h8
    obtain ⟨h9, h10⟩ := turn_ray h8
    exact ray_after hF tr (hy.cont.mono (Icc_subset_Icc ht.1.le rd.le)) hpy.symm
      (fun v hv => ⟨(A v hv).2.2, (A v hv).1.2.1, (A v hv).1.2.2.1⟩) (gD q hq).2.2 h9 h10 (gD q hq).1.1.le
  have onB : ∀ q ∈ ball (0 : ℂ) η, q ≠ 0 → ∀ (ε : Side) (i : ℤ),
      hf ε q + δ q = fullTurn * (k - n) - e.sign * π + fullTurn * i → ∃ v ∈ Ico r₁ t, y v = g q :=
    fun q hq h0 ε i h => by
    have h8 := δa q hq h0 ε
    rw [h, show fullTurn * ((k : ℝ) - n) - e.sign * π + fullTurn * i = fullTurn * ((k - n + i : ℤ) : ℝ) - e.sign * π by
      push_cast; ring] at h8
    obtain ⟨h9, h10⟩ := half_ray h8
    exact ray_before hF rt (hy.cont.mono (Icc_subset_Icc cr.le ht.2.le)) hpy.symm
      (fun v hv => ⟨(B v hv).2.2, (B v hv).1.2.1, (B v hv).1.2.2.1⟩) (gD q hq).2.2 h9 h10 (gD q hq).1.2.le
  have i0 : ∀ {K : ℝ} {i : ℤ}, K + fullTurn * i = K → i = 0 := fun {K i} h => by
    have h8 : fullTurn * (i : ℝ) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 h8).resolve_left turn_pos.ne'
  have off0 : ∀ q : ℂ, 0 < e.sign * q.im → q ≠ 0 := fun q h h' => by
    rw [h', Complex.zero_im, mul_zero] at h; exact lt_irrefl _ h
  -- small points of an arc through `p`
  have tG : Tendsto G (𝓝 p) (𝓝 0) := by
    have := (hG.cont.continuousAt (isOpen_ball.mem_nhds pG)).tendsto
    rwa [hG.zero] at this
  have small : ∀ᶠ w in 𝓝 p, w ∈ closedBall p (r / 2) ∧ G w ∈ ball (0 : ℂ) η := by
    filter_upwards [closedBall_mem_nhds p (half_pos hr), tG (ball_mem_nhds _ hη)] with w w1 w2 using ⟨w1, w2⟩
  have key := level_core e hη δc (C := fullTurn * (k - n')) (E := fullTurn * (k - n) - e.sign * π) (by
      cases e
      · exact ⟨n' - n, by simp only [Side.sign]; push_cast; ring⟩
      · exact ⟨n' - n - 1, by simp only [Side.sign]; unfold fullTurn; push_cast; ring⟩)
    (fun q hq hqe i h => by
      obtain ⟨v, hv, h8⟩ := onA q hq hqe.2 e i h
      have h9 := vA v hv
      rw [h8, (hg q hq).2] at h9
      rw [hδ] at h
      exact i0 (h.symm.trans h9))
    (fun q hq hqe i h => by
      obtain ⟨v, hv, h8⟩ := onB q hq hqe.2 e i h
      have h9 := vB v hv
      rw [h8, (hg q hq).2] at h9
      rw [hδ] at h
      exact i0 (h.symm.trans h9))
    (fun q hq hqe i h => by
      obtain ⟨v, hv, h8⟩ := onA q hq (off0 q hqe) _ i h
      have h9 := (A v hv).1.1.1
      rw [h8, (hg q hq).2] at h9
      linarith)
    (fun q hq hqe i h => by
      obtain ⟨v, hv, h8⟩ := onB q hq (off0 q hqe) _ i h
      have h9 := (B v hv).1.1.1
      rw [h8, (hg q hq).2] at h9
      linarith)
    (by
      obtain ⟨v, ⟨h8, h9⟩, hv⟩ :=
        (((cy.eventually small).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT tr)).exists
      refine ⟨G (y v), h9, ⟨(A v hv).1.1.1, hne (A v hv).2.1 (yA v hv)⟩, ?_⟩
      simp only [hδ]
      rw [gG _ h8 h9]; exact vA v hv)
    (by
      obtain ⟨v, ⟨h8, h9⟩, hv⟩ :=
        (((cy.eventually small).filter_mono nhdsWithin_le_nhds).and (Ico_mem_nhdsLT rt)).exists
      refine ⟨G (y v), h9, ⟨(B v hv).1.1.1, hne (B v hv).2.1 (yB v hv)⟩, ?_⟩
      simp only [hδ]
      rw [gG _ h8 h9]; exact vB v hv)
  -- `x` before the point
  have hX : ∀ᶠ u in 𝓝[<] s, G (x u) ∈ ball (0 : ℂ) η ∧ (G (x u)).im = 0 ∧ (G (x u)).re < 0 ∧
      ArgOf (hf e (G (x u)) + δ (G (x u))) (F (x u)) ∧
      (ℓ (u, s)).im + Θ (x u) (x s) = fullTurn * m + (hf e (G (x u)) + δ (G (x u))) + e.sign * π := by
    filter_upwards [h1.and ((cx.eventually small).filter_mono nhdsWithin_le_nhds)] with u ⟨⟨u1, u2, u3⟩, u4, u5⟩
    have u6 : G (x u) ≠ 0 := fun h => by rw [h, Complex.zero_re] at u2; exact lt_irrefl _ u2
    have u7 : p ≠ x u := fun h => u6 (by rw [← h, hG.zero])
    have u8 := hD (x u) (hKD u4)
    have u9 := δa _ u5 u6 e
    rw [gG _ u4 u5] at u9
    refine ⟨u5, u1, u2, u9, ?_⟩
    simp only [hδ]
    rw [gG _ u4 u5, hf_neg e u1 u2, hG.symm p pG _ u8.2.1 u7, hF.symm p pF _ u8.2.2 u7]
    rw [← hpx] at u3 ⊢
    linarith
  have hT : fullTurn = 2 * π := rfl
  rcases key with ⟨hE, hr'⟩ | ⟨hC, hr'⟩
  · left
    have hn : n' = n := by
      have h8 : fullTurn * (n' : ℝ) = fullTurn * n := by linarith
      exact_mod_cast mul_left_cancel₀ turn_pos.ne' h8
    refine ⟨hn, ?_⟩
    unfold YIn
    filter_upwards [hX] with u ⟨u1, u2, u3, u4, u5⟩
    have h8 := hr' _ u1 u2 u3
    have h9 : ArgOf (hf e (G (x u)) + δ (G (x u)) - (fullTurn * (k - n) - e.sign * π)) (-F (x u)) := by
      have h10 := N27_3Fin.argOf_add_turn (arg_flip e u4) (n - k)
      convert h10 using 1
      push_cast; ring
    obtain ⟨h11, h12⟩ := hf_unique e h9 h8.1 h8.2
    have h13 := h11.1
    rw [Complex.neg_im] at h13
    refine ⟨by rw [sign_opp]; linarith, ?_⟩
    change _ = hf e (-F (x u)) + _
    rw [u5, h12]
    push_cast; ring
  · right
    have hn : (n' : ℝ) = n + e.sign := by
      rw [hT] at hC
      have h8 : π * (n' : ℝ) = π * (n + e.sign) := by linarith
      exact mul_left_cancel₀ Real.pi_pos.ne' h8
    refine ⟨hn, k - n' + m, by push_cast; rw [hn]; ring, ?_⟩
    unfold YIn
    filter_upwards [hX] with u ⟨u1, u2, u3, u4, u5⟩
    have h8 := hr' _ u1 u2 u3
    have h9 : ArgOf (hf e (G (x u)) + δ (G (x u)) - fullTurn * (k - n')) (F (x u)) := by
      have h10 := N27_3Fin.argOf_add_turn u4 (n' - k)
      convert h10 using 1
      push_cast; ring
    obtain ⟨h11, h12⟩ := hf_unique e h9 h8.1 h8.2
    refine ⟨h11.1, ?_⟩
    rw [halfArg_neg e h11, u5, h12]
    push_cast; ring

/-- **The corner seen from the other arc.** Forward: `y` keeps its count, and `x` comes from the side `e.opp` of `y`,
with the opposite gap. Backward: the count of `y` changes by one turn, and `x` comes from the side `e` of `y`. -/
theorem corner_swap (hx : Arc x a b ℓ) (hy : Arc y c d ℓ') (hs : s ∈ Ioo a b) (ht : t ∈ Ioo c d)
    (hp : x s = y t) (hG : Chart (x s) ρ G Λ) (hF : Chart (y t) ρ' F Θ) (h1 : XIn x ℓ s G Λ m) (_h2 : XOut x ℓ s G Λ m)
    (h3 : YIn e y ℓ' t G Λ n) (h4 : YOut e y ℓ' t G Λ n') (h5 : XIn y ℓ' t F Θ k) (h6 : XOut y ℓ' t F Θ k)
    (_h7 : YIn e' x ℓ s F Θ j) :
    (n' = n ∧ YIn e.opp x ℓ s F Θ (k - (n - m))) ∨
      ((n' : ℝ) = n + e.sign ∧ ∃ i : ℤ, (i : ℝ) = k - (n - m) - e.sign ∧ YIn e x ℓ s F Θ i) :=
  corner_side hx hy hs ht hp hG hF h1 h3 h4 h5 h6

end IGBlueprint.Lib.PrintedP8bLoopTwo
