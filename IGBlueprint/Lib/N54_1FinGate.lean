import IGBlueprint.Lib.N54_1FinScene
import IGBlueprint.Lib.N54_1FinCarry
import IGBlueprint.Lib.N52_1FinFine

/-!
# Node 54.1: the shores of a gate pair

`gateShore`: step 3. On an exhausting family of windows the gate lines are lines of reference data; their first contact has both
shores by `scene_shore` and `touch`, and `carry` moves these to the passages.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N54_1Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N52_1Fin
  InteractingSLE InteractingSLE.Supp9B

/-- A curve, read with real times. -/
def onReal (Γ : ℝ≥0 → ℂ) (u : ℝ) : ℂ := Γ u.toNNReal

/-- What one window says about one sample. -/
structure Look (k b : ℝ) (e : Side) (Γ Δ : ℝ≥0 → ℂ) (s₀ t₀ : ℝ≥0) : Prop where
  meet : Γ s₀ = Δ t₀
  first : ∀ s t, Γ s = Δ t → s₀ ≤ s ∧ t₀ ≤ t
  shores : (∀ s ∈ Ioc 0 s₀, 0 < (Γ s).im) → (∀ t ∈ Ioc 0 t₀, 0 < (Δ t).im) → TwoShores k b e (onReal Γ) (onReal Δ) s₀ t₀

theorem Look.symm {k b : ℝ} {e : Side} {Γ Δ : ℝ≥0 → ℂ} {s₀ t₀ : ℝ≥0} (h : Look k b e Γ Δ s₀ t₀) :
    Look k b e.opp Δ Γ t₀ s₀ :=
  ⟨h.meet.symm, fun s t h1 => (h.first t s h1.symm).symm, fun h1 h2 => by
    unfold TwoShores
    rw [N1_1.opp_opp]
    exact (h.shores h2 h1).symm⟩

theorem world_look {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {k b : ℝ} (hk : flowing k) (hb : 0 < b)
    {e : Side} {m θ xb : ℝ} (hm : -2 < m) (hmu : m + b / lam k < avoid k) {h : Ω → HField} {Γ Δ : Ω → ℝ≥0 → ℂ} {E : Set Ω}
    {W : Ω → ℂ → ℂ} {α : Ω → ℂ → ℝ} {s₀ t₀ : Ω → ℝ≥0} {a : Ω → Stage} (H : World k e m Q h Γ Δ xb θ E W α s₀ t₀ a) :
    ∀ᵐ ω ∂Q, IsProperCurve (Δ ω) → (∃ s t, Γ ω s = Δ ω t) → ∀ s₁ t₁, Γ ω s₁ = Δ ω t₁ →
      (∀ s t, Γ ω s = Δ ω t → s₁ ≤ s ∧ t₁ ≤ t) →
      (∀ s ∈ Ioc 0 s₁, 0 < (Γ ω s).im) → (∀ t ∈ Ioc 0 t₁, 0 < (Δ ω t).im) → HasShore k b e (onReal (Γ ω)) (onReal (Δ ω)) s₁ t₁ := by
  have hl : (Word.one e.opp 0 m).legal := one_legal hm
  have h1 := ae_of_cond (P := Q) H.mE fun h0 => by
    have h2 := H.law h0
    have h3 := (ae_miss_side hk hl e fun r _ => by
      have := one_cum_opp (s := e.opp) (m := m) (r := r)
      rw [N1_1.opp_opp] at this
      exact this.ge).and (touch hk hb e m hm hmu)
    have h4 := ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hl.1) h3
    rw [← N15_6.coupled_fst hk.1 hl.1, ← h2.2] at h4
    exact ae_of_ae_map h2.1 (ae_of_ae_map measurable_fst.aemeasurable h4)
  filter_upwards [h1, H.hit, H.scene, H.first] with ω h2 h3 h4 h5 hΔ h6 s₁ t₁ h7 h8 h9 h10
  have hE := h3 h6
  have h11 := h5 hE s₁ t₁ h7
  obtain ⟨ρ, hρ⟩ := h4 hE (fun s hs => h9 s ⟨hs.1, hs.2.trans h11.1⟩) fun t ht => h10 t ⟨ht.1, ht.2.trans h11.2⟩
  have h12 := h8 _ _ hρ.meet
  have e1 : s₀ ω = s₁ := le_antisymm h11.1 h12.1
  have e2 : t₀ ω = t₁ := le_antisymm h11.2 h12.2
  rw [e1, e2] at hρ
  obtain ⟨⟨h13, h14⟩, h15⟩ := h2 hE
  exact scene_shore hρ hΔ.2.2.2 h13 h14 h15

theorem ref_looks {k d : ℝ} (hk : flowing k) (hd : 0 < d) {b : Steps} (hb : b.valid) [IsProbabilityMeasure b.law]
    {x₂ x₁ θ₂ θ₁ : ℝ} (hx : x₂ < x₁) (hθ : θ₁ < θ₂) (hc : (θ₂ - θ₁) * chi k / lam k - 2 + d / lam k < avoid k)
    (f2 : FreeAt b k x₂ θ₂) (f1 : FreeAt b k x₁ θ₁) {F₂ F₁ : HField → ℝ≥0 → ℂ} {U₂ U₁ : HField → ℝ≥0∞}
    (hF₂ : IsFlowLine k b.value b.changes x₂ θ₂ b.law id F₂ U₂)
    (hF₁ : IsFlowLine k b.value b.changes x₁ θ₁ b.law id F₁ U₁) :
    ∃ ε > 0, ∀ j : ℕ, ∃ η₂ η₁ : HField → ℝ≥0 → ℂ, ∀ᵐ h ∂b.law, IsProperCurve (η₂ h) ∧ IsProperCurve (η₁ h) ∧
        RLC.StoppedAgree (N27_4Fin.win ε x₂ x₁ j) (F₂ h) (U₂ h) (η₂ h) ⊤ ∧
        RLC.StoppedAgree (N27_4Fin.win ε x₂ x₁ j) (F₁ h) (U₁ h) (η₁ h) ⊤ ∧
        ((∃ s t, η₂ h s = η₁ h t) → ∃ s₀ t₀, Look k d .right (η₂ h) (η₁ h) s₀ t₀) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hm : -2 < (θ₂ - θ₁) * chi k / lam k - 2 := by
    linarith [div_pos (mul_pos (sub_pos.2 hθ) hχ) hl]
  have hc' : (θ₂ - θ₁) * chi k / lam k - 2 < k / 2 - 2 := by
    have := div_pos hd hl
    unfold avoid at hc
    linarith
  obtain ⟨ε, hε, hW⟩ := exists_ref_worlds hk hb hx f2 f1
  refine ⟨ε, hε, fun j => ?_⟩
  obtain ⟨Q, T, hQ, -, hbQ, hT, hgff, hag⟩ := hW j
  have hv : (refSteps b k θ₁ θ₂ x₂ x₁).valid := ref_valid
  have w₂ := ref_left_legal (b := b) hx hk (θ := θ₂) hθ le_rfl (by rw [sub_self, zero_mul]; linarith)
  have w₁ := ref_right_legal (b := b) hx hk (θ := θ₁) le_rfl hθ (by rw [sub_self, zero_mul]; linarith)
  obtain ⟨η₂, ζ₂, h₂⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := x₂) (θ := θ₂) hgff
  obtain ⟨η₁, ζ₁, h₁⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := x₁) (θ := θ₁) hgff
  have hl2 : ∀ y < x₂, (refSteps b k θ₁ θ₂ x₂ x₁).value y = -lam k - θ₂ * chi k := fun y hy => by
    rw [ref_value hy.ne (hy.trans hx).ne, ite_eq_left hy]
  have hl1 : ∀ y > x₁, (refSteps b k θ₁ θ₂ x₂ x₁).value y = lam k - θ₁ * chi k := fun y hy => by
    have hy' : x₁ < y := hy
    rw [ref_value (hx.trans hy').ne' hy'.ne', ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith)]
  obtain ⟨⟨E, W, α, s₀, t₀, a, hw⟩, E', W', α', s₀', t₀', a', hw'⟩ :=
    exists_worlds hk hv hx hθ hl2 hl1 w₂ w₁ hgff h₁ h₂
  refine ⟨η₂, η₁, ?_⟩
  filter_upwards [hbQ.ae_le (ae_full hk hv hgff w₂ h₂), hbQ.ae_le (ae_full hk hv hgff w₁ h₁),
    hag _ _ _ _ _ _ hF₂ h₂, hag _ _ _ _ _ _ hF₁ h₁, hbQ.ae_le (ae_dims hk hv hx hθ hc' hl2 hl1 w₂ w₁ hgff h₁ h₂),
    hbQ.ae_le (world_look hk hd hm hc hw), hbQ.ae_le (world_look hk hd hm hc hw')] with h a2 a1 b2 b1 h3 h4 h5
  rw [a2.1] at b2
  rw [a1.1] at b1
  refine ⟨a2.2.1, a1.2.1, b2, b1, fun h6 => ?_⟩
  have h6' : ∃ s t, η₁ h s = η₂ h t := by obtain ⟨s, t, h7⟩ := h6; exact ⟨t, s, h7.symm⟩
  obtain ⟨t₁, s₁, hD⟩ := h3 h6'
  exact ⟨s₁, t₁, hD.symm.meet, hD.symm.first, fun h7 h8 => ⟨h4 a1.2.1 h6 _ _ hD.symm.meet hD.symm.first h7 h8,
    h5 a2.2.1 h6' _ _ hD.meet hD.first h8 h7⟩⟩

/-- **The windows of a gate pair.** -/
theorem exists_views {k d : ℝ} (hk : flowing k) (hd : 0 < d) {e : Side} {g : GatePair} (hg : g.ordered k e)
    (hc : gateM g k e + d / lam k < avoid k)
    {Γ' Δ' : HField → ℝ≥0 → ℂ} {ζ ξ : HField → ℝ≥0∞} (H : OrderedLines k e g Γ' Δ' ζ ξ) :
    ∃ V : ℕ → Set ℂ, (∀ j, IsOpen (V j)) ∧
      (∀ S : Set ℂ, IsCompact S → S ⊆ IGBlueprint.H ∪ {(g.x : ℂ), (g.y : ℂ)} → ∃ j, S ⊆ V j) ∧
      ∀ j, ∃ Γ Δ : HField → ℝ≥0 → ℂ, ∀ᵐ h ∂g.steps.law, IsProperCurve (Γ h) ∧ IsProperCurve (Δ h) ∧
          RLC.StoppedAgree (V j) (Γ' h) (ζ h) (Γ h) ⊤ ∧ RLC.StoppedAgree (V j) (Δ' h) (ξ h) (Δ h) ⊤ ∧
          ((∃ s t, Γ h s = Δ h t) → ∃ s₀ t₀, Look k d e (Γ h) (Δ h) s₀ t₀) := by
  have := prob_steps hk hg.1.1
  have hs := side_cases hk hg
  obtain ⟨hv, -, fa, fb⟩ := hg.1
  cases e
  · obtain ⟨hx, hθ⟩ := hs.1 rfl
    have hm : gateM g k .left = (g.β - g.α) * chi k / lam k - 2 := by
      unfold gateM GatePair.height
      congr 2
      show -1 * _ = _
      ring
    rw [hm] at hc
    obtain ⟨ε, hε, hW⟩ := ref_looks hk hd hv hx hθ hc fb fa H.second H.first
    refine ⟨N27_4Fin.win ε g.y g.x, win_open _ _ _, fun S hS h1 => win_covers hε _ _ hS (by rwa [pair_comm] at h1), fun j => ?_⟩
    obtain ⟨η₂, η₁, hae⟩ := hW j
    refine ⟨η₁, η₂, ?_⟩
    filter_upwards [hae] with h ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h2, h1, h4, h3, fun ⟨s, t, hst⟩ => ?_⟩
    obtain ⟨s₀, t₀, h6⟩ := h5 ⟨t, s, hst.symm⟩
    exact ⟨t₀, s₀, h6.symm⟩
  · obtain ⟨hx, hθ⟩ := hs.2 rfl
    have hm : gateM g k .right = (g.α - g.β) * chi k / lam k - 2 := by
      unfold gateM GatePair.height
      congr 2
      show 1 * _ = _
      ring
    rw [hm] at hc
    obtain ⟨ε, hε, hW⟩ := ref_looks hk hd hv hx hθ hc fa fb H.first H.second
    refine ⟨N27_4Fin.win ε g.x g.y, win_open _ _ _, fun S hS h1 => win_covers hε _ _ hS h1, fun j => ?_⟩
    obtain ⟨η₂, η₁, hae⟩ := hW j
    exact ⟨η₂, η₁, hae⟩

/-- **Every finite part of the gate lines is seen in a window.** -/
theorem exists_sights {k d : ℝ} (hk : flowing k) (hd : 0 < d) {e : Side} {g : GatePair} (hg : g.ordered k e)
    (hc : gateM g k e + d / lam k < avoid k) : ∃ Γ Δ : ℕ → HField → ℝ≥0 → ℂ, ∀ᵐ h ∂g.steps.law, ∀ s t,
      (g.first k h).gateArc s → (g.second k h).gateArc t →
        ∃ (j : ℕ) (τ σ : ℝ → ℝ≥0), ∃ s₁ > s, ∃ t₁ > t, Ride g.x (g.first k h) (Γ j h) τ s₁ ∧
          Ride g.y (g.second k h) (Δ j h) σ t₁ ∧ ((∃ s t, Γ j h s = Δ j h t) → ∃ s₀ t₀,
            Look k d e (Γ j h) (Δ j h) s₀ t₀) := by
  have hP := prob_steps hk hg.1.1
  obtain ⟨Γ', Δ', ζ, ξ, H⟩ := exists_orderedLines hk hg
  obtain ⟨V, op, hcov, hW⟩ := exists_views hk hd hg hc H
  have n₁ := ae_nice hk hg.1.1 (gff_law hg.1.1) (ready_of_free hk.1 hg.1.1 hg.1.2.2.1) H.first
  have n₂ := ae_nice hk hg.1.1 (gff_law hg.1.1) (ready_of_free hk.1 hg.1.1 hg.1.2.2.2) H.second
  choose Γ Δ hΓ using hW
  refine ⟨Γ, Δ, ?_⟩
  filter_upwards [ae_all_iff.2 hΓ, H.rides, n₁, n₂] with h h3 ⟨⟨τ, h4⟩, σ, h4'⟩ h5 h6 s t ps pt'
  obtain ⟨S, hS1, hS2, hS3⟩ := Rides.arc_up h4 ps
  obtain ⟨S', hS1', hS2', hS3'⟩ := Rides.arc_up h4' pt'
  have c1 : ContinuousOn (Γ' h) (Icc 0 S) := h5.reg.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans hS2.le
  have c2 : ContinuousOn (Δ' h) (Icc 0 S') := h6.reg.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans hS2'.le
  obtain ⟨j, hj⟩ := hcov _ ((isCompact_Icc.image_of_continuousOn c1).union (isCompact_Icc.image_of_continuousOn c2)) (by
    rintro z (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0, h5.zero]; exact Or.inr (Or.inl rfl)
      · exact Or.inl (hS3 u ⟨h0, hu.2⟩)
    · rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0, h6.zero]; exact Or.inr (Or.inr rfl)
      · exact Or.inl (hS3' u ⟨h0, hu.2⟩))
  obtain ⟨g1, g2, g3, g4, g5⟩ := h3 j
  obtain ⟨-, q2⟩ := agree_upto (op j) g3 h5.reg.1 hS2 fun u hu => hj (Or.inl ⟨u, ⟨bot_le, hu⟩, rfl⟩)
  obtain ⟨-, q4⟩ := agree_upto (op j) g4 h6.reg.1 hS2' fun u hu => hj (Or.inr ⟨u, ⟨bot_le, hu⟩, rfl⟩)
  obtain ⟨s₁, k1, k2⟩ := Rides.ride h4 ⟨ps.1, ps.2.1⟩ hS1 hS2 hS3 q2 h5.zero g1
  obtain ⟨t₁, k3, k4⟩ := Rides.ride h4' ⟨pt'.1, pt'.2.1⟩ hS1' hS2' hS3' q4 h6.zero g2
  exact ⟨j, τ, σ, s₁, k1, t₁, k3, k2, k4, g5⟩

/-- A passage which follows a curve is this curve with another time. -/
theorem ride_along {x : ℝ} {f : Passage} {Γ : ℝ≥0 → ℂ} {τ : ℝ → ℝ≥0} {s₁ s : ℝ} (R : Ride x f Γ τ s₁) (h0 : 0 < s) (h1 : s < s₁) :
    Along (onReal Γ) f.pos id univ (fun u => (τ u : ℝ)) (τ s) s := by
  have hr : 0 < min s (s₁ - s) := lt_min h0 (sub_pos.2 h1)
  have hsub : Icc (s - min s (s₁ - s)) (s + min s (s₁ - s)) ⊆ Icc 0 s₁ := fun u hu =>
    ⟨by linarith [hu.1, min_le_left s (s₁ - s)], by linarith [hu.2, min_le_right s (s₁ - s)]⟩
  refine ⟨rfl, _, hr, fun u hu v hv huv => R.mono (hsub hu) (hsub hv) huv,
    NNReal.continuous_coe.comp_continuousOn (R.cont.mono hsub), fun u hu => ⟨mem_univ _, ?_⟩⟩
  show f.pos u = Γ (τ u : ℝ).toNNReal
  rw [Real.toNNReal_coe, R.pos u (hsub hu)]

/-- **Step 3.** -/
theorem gateShore {k b : ℝ} (hk : flowing k) (hb : 0 < b) : GateShore k b := by
  intro e g hg hlt
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  have hc : gateM g k e + b / lam k < avoid k := by
    rw [half_lam hk] at hlt
    unfold gateM avoid
    have : (e.sign * g.height k + b) / lam k < k / 2 := by rwa [div_lt_iff₀ hl]
    rw [add_div] at this
    linarith
  obtain ⟨Γ, Δ, hL⟩ := exists_sights hk hb hg hc
  have hxy : g.x ≠ g.y := hg.1.2.1
  filter_upwards [hL] with h hL p hp hmin
  obtain ⟨j, τ, σ, s₁, hs, t₁, ht, R, R', hD⟩ := hL p.1 p.2 hp.1 hp.2.1
  have i1 : p.1 ∈ Icc 0 s₁ := ⟨hp.1.1.le, hs.le⟩
  have i2 : p.2 ∈ Icc 0 t₁ := ⟨hp.2.1.1.le, ht.le⟩
  have h2 : Γ j h (τ p.1) = Δ j h (σ p.2) := by rw [← R.pos _ i1, ← R'.pos _ i2]; exact hp.2.2
  obtain ⟨s₀, t₀, hP⟩ := hD ⟨_, _, h2⟩
  obtain ⟨h3, h4⟩ := hP.first _ _ h2
  have j1 : s₁ ∈ Icc 0 s₁ := ⟨R.pos₁.le, le_rfl⟩
  have j2 : t₁ ∈ Icc 0 t₁ := ⟨R'.pos₁.le, le_rfl⟩
  obtain ⟨-, -, u, hu, v, hv, eu, ev, huv⟩ := R.contact R' hxy (h3.trans (R.mono.monotoneOn i1 j1 hs.le))
    (h4.trans (R'.mono.monotoneOn i2 j2 ht.le)) hP.meet
  have e1 : u = p.1 := le_antisymm ((R.mono.le_iff_le ⟨hu.1.le, hu.2⟩ i1).1 (eu ▸ h3)) (hmin _ huv)
  subst e1
  have e2 : t₀ = σ p.2 := R'.proper.2.1 (by rw [← hP.meet, ← eu, h2])
  obtain ⟨f1, f2⟩ := hP.shores (fun s hs' => R.upΓ hs'.1 (hs'.2.trans (h3.trans (R.mono.monotoneOn i1 j1 hs.le))))
    fun s hs' => R'.upΓ hs'.1 (hs'.2.trans (h4.trans (R'.mono.monotoneOn i2 j2 ht.le)))
  rw [← eu, e2] at f1 f2
  have A1 := ride_along R hp.1.1 hs
  have A2 := ride_along R' hp.2.1.1 ht
  exact ⟨carry k b e _ _ _ _ _ _ _ _ id univ _ _ isOpen_univ differentiableOn_id (injOn_id _) A1 A2 f1,
    carry k b e.opp _ _ _ _ _ _ _ _ id univ _ _ isOpen_univ differentiableOn_id (injOn_id _) A2 A1 f2⟩

end IGBlueprint.Lib.N54_1Fin
