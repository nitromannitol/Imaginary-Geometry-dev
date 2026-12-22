import IGBlueprint.Lib.N52_1FinDims
import IGBlueprint.Lib.N27_4FinWindow

/-!
# Node 52.1: the windows of a gate pair

`exists_panes`: on an exhausting family of windows the two gate lines are lines of reference data. For these the dimension of the
common points is known, and both pockets behind the first contact have a scene whose strand visits a null set of real points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N27_4Fin InteractingSLE InteractingSLE.Supp9B

/-- The pocket behind the first contact, seen from the first line. -/
def Pocket₁ (e : Side) (m : ℝ) (Γ Δ : ℝ≥0 → ℂ) (xb : ℝ) (s₀ t₀ : ℝ≥0) : Prop :=
  ∃ (W : ℂ → ℂ) (α : ℂ → ℝ) (a : Stage) (ρ : ℝ≥0 → ℝ≥0), Scene e Γ Δ xb W α s₀ t₀ (Word.one e.opp 0 m) a ρ ∧
    volume {x : ℝ | ∃ s : ℝ≥0, a.η s = (x : ℂ)} = 0

/-- What one window says about one sample. -/
structure Pane (e : Side) (m d xa xb : ℝ) (Γ Δ : ℝ≥0 → ℂ) (s₀ t₀ : ℝ≥0) : Prop where
  dims : Dims Γ Δ s₀ t₀ d
  one : (∀ s ∈ Ioc 0 s₀, 0 < (Γ s).im) → (∀ t ∈ Ioc 0 t₀, 0 < (Δ t).im) → Pocket₁ e m Γ Δ xb s₀ t₀
  two : (∀ s ∈ Ioc 0 s₀, 0 < (Γ s).im) → (∀ t ∈ Ioc 0 t₀, 0 < (Δ t).im) → Pocket₁ e.opp m Δ Γ xa t₀ s₀

theorem world_pocket {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {k : ℝ} (hk : flowing k)
    {e : Side} {m θ xb : ℝ} (hm : -2 < m) {h : Ω → HField} {Γ Δ : Ω → ℝ≥0 → ℂ} {E : Set Ω} {W : Ω → ℂ → ℂ}
    {α : Ω → ℂ → ℝ} {s₀ t₀ : Ω → ℝ≥0} {a : Ω → Stage} (H : World k e m Q h Γ Δ xb θ E W α s₀ t₀ a) :
    ∀ᵐ ω ∂Q, (∃ s t, Γ ω s = Δ ω t) → ∀ s₁ t₁, Γ ω s₁ = Δ ω t₁ → (∀ s t, Γ ω s = Δ ω t → s₁ ≤ s ∧ t₁ ≤ t) →
      (∀ s ∈ Ioc 0 s₁, 0 < (Γ ω s).im) → (∀ t ∈ Ioc 0 t₁, 0 < (Δ ω t).im) → Pocket₁ e m (Γ ω) (Δ ω) xb s₁ t₁ := by
  have hl : (Word.one e.opp 0 m).legal := one_legal hm
  have h1 := ae_of_cond (P := Q) H.mE fun h0 => by
    have h2 := H.law h0
    have h3 := ae_strand_null hk hm e.opp
    rw [← N15_6.coupled_fst hk.1 hl.1, ← h2.2] at h3
    exact ae_of_ae_map h2.1 (ae_of_ae_map measurable_fst.aemeasurable h3)
  filter_upwards [h1, H.hit, H.scene, H.first] with ω h2 h3 h4 h5 h6 s₁ t₁ h7 h8 h9 h10
  have hE := h3 h6
  obtain ⟨s, t, hst⟩ := h6
  by_cases hs : 0 < s₁ ∧ 0 < t₁
  · -- the first contact of the scene
    have h11 := h5 hE s₁ t₁ h7
    obtain ⟨ρ, hρ⟩ := h4 hE (fun s hs => h9 s ⟨hs.1, hs.2.trans h11.1⟩) fun t ht => h10 t ⟨ht.1, ht.2.trans h11.2⟩
    have h12 := h8 _ _ hρ.meet
    have e1 : s₀ ω = s₁ := le_antisymm h11.1 h12.1
    have e2 : t₀ ω = t₁ := le_antisymm h11.2 h12.2
    rw [e1, e2] at hρ
    exact ⟨_, _, _, ρ, hρ, h2 hE⟩
  · have h11 := h5 hE s₁ t₁ h7
    obtain ⟨ρ, hρ⟩ := h4 hE (fun s hs => h9 s ⟨hs.1, hs.2.trans h11.1⟩) fun t ht => h10 t ⟨ht.1, ht.2.trans h11.2⟩
    exact absurd ⟨hρ.s0.trans_le h11.1, hρ.t0.trans_le h11.2⟩ hs

theorem ref_panes {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) [IsProbabilityMeasure b.law]
    {x₂ x₁ θ₂ θ₁ : ℝ} (hx : x₂ < x₁) (hθ : θ₁ < θ₂) (hc : (θ₂ - θ₁) * chi k / lam k - 2 < k / 2 - 2)
    (f2 : FreeAt b k x₂ θ₂) (f1 : FreeAt b k x₁ θ₁) {F₂ F₁ : HField → ℝ≥0 → ℂ} {U₂ U₁ : HField → ℝ≥0∞}
    (hF₂ : IsFlowLine k b.value b.changes x₂ θ₂ b.law id F₂ U₂)
    (hF₁ : IsFlowLine k b.value b.changes x₁ θ₁ b.law id F₁ U₁) :
    ∃ ε > 0, ∀ j : ℕ, ∃ η₂ η₁ : HField → ℝ≥0 → ℂ, ∀ᵐ h ∂b.law, IsProperCurve (η₂ h) ∧ IsProperCurve (η₁ h) ∧
        RLC.StoppedAgree (N27_4Fin.win ε x₂ x₁ j) (F₂ h) (U₂ h) (η₂ h) ⊤ ∧
        RLC.StoppedAgree (N27_4Fin.win ε x₂ x₁ j) (F₁ h) (U₁ h) (η₁ h) ⊤ ∧
        ((∃ s t, η₂ h s = η₁ h t) → ∃ s₀ t₀, Pane .right ((θ₂ - θ₁) * chi k / lam k - 2)
          (ExtMillerWu.dI k ((θ₂ - θ₁) * chi k / lam k - 2)) x₂ x₁ (η₂ h) (η₁ h) s₀ t₀) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hm : -2 < (θ₂ - θ₁) * chi k / lam k - 2 := by
    linarith [div_pos (mul_pos (sub_pos.2 hθ) hχ) hl]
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
    hag _ _ _ _ _ _ hF₂ h₂, hag _ _ _ _ _ _ hF₁ h₁, hbQ.ae_le (ae_dims hk hv hx hθ hc hl2 hl1 w₂ w₁ hgff h₁ h₂),
    hbQ.ae_le (world_pocket hk hm hw), hbQ.ae_le (world_pocket hk hm hw')] with h a2 a1 b2 b1 h3 h4 h5
  rw [a2.1] at b2
  rw [a1.1] at b1
  refine ⟨a2.2.1, a1.2.1, b2, b1, fun h6 => ?_⟩
  have h6' : ∃ s t, η₁ h s = η₂ h t := by obtain ⟨s, t, h7⟩ := h6; exact ⟨t, s, h7.symm⟩
  obtain ⟨t₁, s₁, hD⟩ := h3 h6'
  exact ⟨s₁, t₁, hD.symm, h4 h6 _ _ hD.symm.meet hD.symm.first, fun h7 h8 => h5 h6' _ _ hD.meet hD.first h8 h7⟩

theorem Pane.symm {e : Side} {m d xa xb : ℝ} {Γ Δ : ℝ≥0 → ℂ} {s₀ t₀ : ℝ≥0} (h : Pane e m d xa xb Γ Δ s₀ t₀) :
    Pane e.opp m d xb xa Δ Γ t₀ s₀ :=
  ⟨h.dims.symm, fun h1 h2 => h.two h2 h1, fun h1 h2 => by
    have : e.opp.opp = e := by cases e <;> rfl
    rw [this]; exact h.one h2 h1⟩

/-- **The windows of a gate pair.** -/
theorem exists_panes {k : ℝ} (hk : flowing k) {e : Side} {g : GatePair} (hg : g.ordered k e)
    (hc : gateM g k e < k / 2 - 2)
    {Γ' Δ' : HField → ℝ≥0 → ℂ} {ζ ξ : HField → ℝ≥0∞} (H : OrderedLines k e g Γ' Δ' ζ ξ) :
    ∃ V : ℕ → Set ℂ, (∀ j, IsOpen (V j)) ∧
      (∀ S : Set ℂ, IsCompact S → S ⊆ IGBlueprint.H ∪ {(g.x : ℂ), (g.y : ℂ)} → ∃ j, S ⊆ V j) ∧
      ∀ j, ∃ Γ Δ : HField → ℝ≥0 → ℂ, ∀ᵐ h ∂g.steps.law, IsProperCurve (Γ h) ∧ IsProperCurve (Δ h) ∧
          RLC.StoppedAgree (V j) (Γ' h) (ζ h) (Γ h) ⊤ ∧ RLC.StoppedAgree (V j) (Δ' h) (ξ h) (Δ h) ⊤ ∧
          ((∃ s t, Γ h s = Δ h t) → ∃ s₀ t₀, Pane e (gateM g k e) (ExtMillerWu.dI k (gateM g k e)) g.x g.y
            (Γ h) (Δ h) s₀ t₀) := by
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
    rw [hm] at hc ⊢
    obtain ⟨ε, hε, hW⟩ := ref_panes hk hv hx hθ hc fb fa H.second H.first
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
    rw [hm] at hc ⊢
    obtain ⟨ε, hε, hW⟩ := ref_panes hk hv hx hθ hc fa fb H.first H.second
    refine ⟨N27_4Fin.win ε g.x g.y, win_open _ _ _, fun S hS h1 => win_covers hε _ _ hS h1, fun j => ?_⟩
    obtain ⟨η₂, η₁, hae⟩ := hW j
    exact ⟨η₂, η₁, hae⟩

end IGBlueprint.Lib.N52_1Fin
