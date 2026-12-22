import IGBlueprint.Lib.N27_4FinFamily
import IGBlueprint.Lib.N27_4FinClosed

/-!
# Node 27.4: the windows

`exists_window`: on an exhausting family of windows the two lines are the lines of reference data,
whose scenes have the local law. `World.site`: these scenes under the law of the given field.
`window_caps`: the caps of one window for the two gate lines.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin InteractingSLE InteractingSLE.Supp9B
open QuantumZipper (Hbar)

theorem World.site {Ω : Type} [MeasurableSpace Ω] {Q μ : Measure Ω} [IsProbabilityMeasure Q] {k : ℝ} {e : Side}
    {m θ xb : ℝ} {V : Set ℂ} {T : HField} {h : Ω → HField} {f g : Ω → Passage} {Γ Δ Γ' Δ' : Ω → ℝ≥0 → ℂ}
    {τ σ : Ω → ℝ → ℝ≥0} {E : Set Ω} {W : Ω → ℂ → ℂ} {α : Ω → ℂ → ℝ} {s₀ t₀ : Ω → ℝ≥0} {a : Ω → Stage}
    (H : World k e m Q (fun ω => h ω + T) Γ Δ xb θ E W α s₀ t₀ a) (hac : μ ≪ Q) (hE : ∀ᵐ ω ∂μ, ω ∈ E)
    (op : IsOpen V) (van : ∀ φ : HTest, tsupport φ ⊆ V → T φ = 0)
    (cΓ : ∀ᵐ ω ∂μ, Continuous (Γ ω)) (cΔ : ∀ᵐ ω ∂μ, Continuous (Δ ω))
    (farΔ : ∀ᵐ ω ∂μ, Tendsto (fun t => ‖Δ ω t‖) atTop atTop)
    (rideΓ : ∀ᵐ ω ∂μ, ∃ ζ, Rides (f ω) (Γ' ω) ζ (τ ω) ∧ ∀ S : ℝ≥0, (∀ s ≤ S, Γ ω s ∈ V) →
      (S : ℝ≥0∞) < ζ ∧ ∀ s ≤ S, Γ' ω s = Γ ω s)
    (rideΔ : ∀ᵐ ω ∂μ, ∃ ζ, Rides (g ω) (Δ' ω) ζ (σ ω) ∧ ∀ S : ℝ≥0, (∀ s ≤ S, Δ ω s ∈ V) →
      (S : ℝ≥0∞) < ζ ∧ ∀ s ≤ S, Δ' ω s = Δ ω s) :
    ∃ ρ, Site μ k e m θ xb V T h f g Γ Δ Γ' Δ' τ σ W α s₀ t₀ a ρ := by
  classical
  have h0 : Q E = 0 → μ = 0 := fun h1 => by
    have h2 : μ E = 0 := hac h1
    have h3 : ∀ᵐ ω ∂μ, ω ∉ E := measure_eq_zero_iff_ae_notMem.1 h2
    exact ae_eq_bot.1 (eventually_false_iff_eq_bot.1 (hE.and h3 |>.mono fun ω h4 => h4.2 h4.1))
  have hr : μ ≪ Q.restrict E := by
    refine Measure.AbsolutelyContinuous.mk fun S hS h1 => ?_
    rw [Measure.restrict_apply hS] at h1
    have h2 : μ (S ∩ E) = 0 := hac h1
    have h3 : μ Eᶜ = 0 := hE
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null h2 h3)
    by_cases h4 : ω ∈ E
    · exact Or.inl ⟨hω, h4⟩
    · exact Or.inr h4
  have hcond : μ ≪ Q[|E] :=
    hr.trans (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top Q E)))
  have onE : ∀ {p : Ω → Prop}, (∀ᵐ ω ∂Q, ω ∈ E → p ω) → ∀ᵐ ω ∂μ, p ω := fun hp => by
    filter_upwards [hac.ae_le hp, hE] with ω h1 h2 using h1 h2
  let ρ : Ω → ℝ≥0 → ℝ≥0 := fun ω => if hω : ∃ ρ, Scene e (Γ ω) (Δ ω) xb (W ω) (α ω) (s₀ ω) (t₀ ω)
    (Word.one e.opp 0 m) (a ω) ρ then Classical.choose hω else id
  refine ⟨ρ, ?_⟩
  exact
    { op := op, van := van, cΓ := cΓ, cΔ := cΔ, farΔ := farΔ, rideΓ := rideΓ, rideΔ := rideΔ
      mΓ := fun t => (H.mΓ t).mono_ac hac
      mΔ := fun t => (H.mΔ t).mono_ac hac
      ms := H.ms.aemeasurable
      mt := H.mt.aemeasurable
      coord := fun z hz => (H.coord z hz).mono_ac hr
      first := onE H.first
      plate := onE H.plate
      pair := by
        by_cases h1 : Q E = 0
        · rw [h0 h1]; exact aemeasurable_zero_measure
        · exact (H.law h1).1.mono_ac hcond
      full := fun p hp => by
        by_cases h1 : Q E = 0
        · rw [h0 h1]; exact ae_zero ▸ eventually_bot
        · have h2 := H.law h1
          rw [← h2.2] at hp
          exact hcond.ae_le (ae_of_ae_map h2.1 hp)
      scene := by
        filter_upwards [onE H.scene] with ω h1 h2 h3
        have h4 := h1 h2 h3
        have h5 : ρ ω = Classical.choose h4 := dite_eq_left h4
        rw [h5]
        exact Classical.choose_spec h4 }

/-- The height word of the pocket. -/
def gateM (g : GatePair) (k : ℝ) (e : Side) : ℝ := e.sign * g.height k / lam k - 2

theorem gateM_gt {k : ℝ} (hk : flowing k) {e : Side} {g : GatePair} (hg : g.ordered k e) : -2 < gateM g k e := by
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  have hc := side_cases hk hg
  have h1 : 0 < e.sign * g.height k := by
    unfold GatePair.height
    cases e
    · have := mul_pos (sub_pos.2 (hc.1 rfl).2) hχ
      show 0 < -1 * _
      nlinarith
    · have := mul_pos (sub_pos.2 (hc.2 rfl).2) hχ
      show 0 < 1 * _
      nlinarith
  unfold gateM
  linarith [div_pos h1 hl]

theorem agree_symm {V : Set ℂ} {Γ α : ℝ≥0 → ℂ} {U ζ : ℝ≥0∞} (h : RLC.StoppedAgree V Γ U α ζ) :
    RLC.StoppedAgree V α ζ Γ U := ⟨h.1.symm, fun s hs => (h.2 s (h.1 ▸ hs)).symm⟩

/-- The scenes of the reference data, on an exhausting family of windows. -/
theorem ref_worlds {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) [IsProbabilityMeasure b.law]
    {x₂ x₁ θ₂ θ₁ : ℝ} (hx : x₂ < x₁) (hθ : θ₁ < θ₂) (f2 : FreeAt b k x₂ θ₂) (f1 : FreeAt b k x₁ θ₁)
    {F₂ F₁ : HField → ℝ≥0 → ℂ} {U₂ U₁ : HField → ℝ≥0∞}
    (hF₂ : IsFlowLine k b.value b.changes x₂ θ₂ b.law id F₂ U₂)
    (hF₁ : IsFlowLine k b.value b.changes x₁ θ₁ b.law id F₁ U₁) :
    ∃ ε > 0, ∀ j : ℕ, ∃ (Q : Measure HField) (T : HField) (η₂ η₁ : HField → ℝ≥0 → ℂ),
      IsProbabilityMeasure Q ∧ b.law ≪ Q ∧ (∀ φ : HTest, tsupport φ ⊆ win ε x₂ x₁ j → T φ = 0) ∧
      ((∃ (E : Set HField) (W : HField → ℂ → ℂ) (α : HField → ℂ → ℝ) (s₀ t₀ : HField → ℝ≥0) (a : HField → Stage),
        World k .right ((θ₂ - θ₁) * chi k / lam k - 2) Q (fun h => h + T) η₂ η₁ x₁ θ₁ E W α s₀ t₀ a) ∧
      ∃ (E : Set HField) (W : HField → ℂ → ℂ) (α : HField → ℂ → ℝ) (s₀ t₀ : HField → ℝ≥0) (a : HField → Stage),
        World k .left ((θ₂ - θ₁) * chi k / lam k - 2) Q (fun h => h + T) η₁ η₂ x₂ θ₂ E W α s₀ t₀ a) ∧
      ∀ᵐ h ∂b.law, IsProperCurve (η₂ h) ∧ IsProperCurve (η₁ h) ∧
        RLC.StoppedAgree (win ε x₂ x₁ j) (F₂ h) (U₂ h) (η₂ h) ⊤ ∧
        RLC.StoppedAgree (win ε x₂ x₁ j) (F₁ h) (U₁ h) (η₁ h) ⊤ := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  obtain ⟨ε, hε, hW⟩ := exists_ref_worlds hk hb hx f2 f1
  refine ⟨ε, hε, fun j => ?_⟩
  obtain ⟨Q, T, hQ, -, hbQ, hT, hgff, hag⟩ := hW j
  have hv : (refSteps b k θ₁ θ₂ x₂ x₁).valid := ref_valid
  have w₂ := ref_left_legal (b := b) hx hk (θ := θ₂) hθ le_rfl (by rw [sub_self, zero_mul]; linarith)
  have w₁ := ref_right_legal (b := b) hx hk (θ := θ₁) le_rfl hθ (by rw [sub_self, zero_mul]; linarith)
  obtain ⟨η₂, ζ₂, h₂⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := x₂) (θ := θ₂) hgff
  obtain ⟨η₁, ζ₁, h₁⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := x₁) (θ := θ₁) hgff
  refine ⟨Q, T, η₂, η₁, hQ, hbQ, hT, exists_worlds hk hv hx hθ (fun y hy => ?_) (fun y hy => ?_) w₂ w₁ hgff h₁ h₂, ?_⟩
  · rw [ref_value hy.ne (hy.trans hx).ne, ite_eq_left hy]
  · have hy' : x₁ < y := hy
    rw [ref_value (hx.trans hy').ne' hy'.ne', ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith)]
  · filter_upwards [hbQ.ae_le (ae_full hk hv hgff w₂ h₂), hbQ.ae_le (ae_full hk hv hgff w₁ h₁),
      hag _ _ _ _ _ _ hF₂ h₂, hag _ _ _ _ _ _ hF₁ h₁] with h a2 a1 b2 b1
    rw [a2.1] at b2
    rw [a1.1] at b1
    exact ⟨a2.2.1, a1.2.1, b2, b1⟩

theorem exists_window {k : ℝ} (hk : flowing k) {e : Side} {g : GatePair} (hg : g.ordered k e)
    {Γ' Δ' : HField → ℝ≥0 → ℂ} {ζ ξ : HField → ℝ≥0∞} (H : OrderedLines k e g Γ' Δ' ζ ξ) :
    ∃ V : ℕ → Set ℂ, (∀ j, IsOpen (V j)) ∧
      (∀ S : Set ℂ, IsCompact S → S ⊆ IGBlueprint.H ∪ {(g.x : ℂ), (g.y : ℂ)} → ∃ j, S ⊆ V j) ∧
      ∀ j, ∃ (Q : Measure HField) (T : HField) (Γ Δ : HField → ℝ≥0 → ℂ) (E : Set HField) (W : HField → ℂ → ℂ)
        (α : HField → ℂ → ℝ) (s₀ t₀ : HField → ℝ≥0) (a : HField → Stage), IsProbabilityMeasure Q ∧
        g.steps.law ≪ Q ∧ (∀ φ : HTest, tsupport φ ⊆ V j → T φ = 0) ∧
        World k e (gateM g k e) Q (fun h => h + T) Γ Δ g.y g.β E W α s₀ t₀ a ∧
        ∀ᵐ h ∂g.steps.law, IsProperCurve (Γ h) ∧ IsProperCurve (Δ h) ∧
          RLC.StoppedAgree (V j) (Γ' h) (ζ h) (Γ h) ⊤ ∧ RLC.StoppedAgree (V j) (Δ' h) (ξ h) (Δ h) ⊤ := by
  have := prob_steps hk hg.1.1
  have hc := side_cases hk hg
  obtain ⟨hv, -, fa, fb⟩ := hg.1
  cases e
  · obtain ⟨hx, hθ⟩ := hc.1 rfl
    obtain ⟨ε, hε, hW⟩ := ref_worlds hk hv hx hθ fb fa H.second H.first
    refine ⟨win ε g.y g.x, win_open _ _ _, fun S hS h1 => win_covers hε _ _ hS (by rwa [pair_comm] at h1), fun j => ?_⟩
    obtain ⟨Q, T, η₂, η₁, hQ, hac, hT, ⟨-, E, W, α, s₀, t₀, a, hw⟩, hae⟩ := hW j
    have hm : gateM g k .left = (g.β - g.α) * chi k / lam k - 2 := by
      unfold gateM GatePair.height
      congr 2
      show -1 * _ = _
      ring
    refine ⟨Q, T, η₁, η₂, E, W, α, s₀, t₀, a, hQ, hac, hT, by rw [hm]; exact hw, ?_⟩
    filter_upwards [hae] with h h1 using ⟨h1.2.1, h1.1, h1.2.2.2, h1.2.2.1⟩
  · obtain ⟨hx, hθ⟩ := hc.2 rfl
    obtain ⟨ε, hε, hW⟩ := ref_worlds hk hv hx hθ fa fb H.first H.second
    refine ⟨win ε g.x g.y, win_open _ _ _, fun S hS h1 => win_covers hε _ _ hS h1, fun j => ?_⟩
    obtain ⟨Q, T, η₂, η₁, hQ, hac, hT, ⟨⟨E, W, α, s₀, t₀, a, hw⟩, -⟩, hae⟩ := hW j
    have hm : gateM g k .right = (g.α - g.β) * chi k / lam k - 2 := by
      unfold gateM GatePair.height
      congr 2
      show 1 * _ = _
      ring
    refine ⟨Q, T, η₂, η₁, E, W, α, s₀, t₀, a, hQ, hac, hT, by rw [hm]; exact hw, ?_⟩
    filter_upwards [hae] with h h1 using h1

end IGBlueprint.Lib.N27_4Fin
