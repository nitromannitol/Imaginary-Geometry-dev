import IGBlueprint.Lib.N72_4FinVieZer
import IGBlueprint.Lib.N56_3FinGate
import IGBlueprint.Lib.N62_8FinRdCar
import IGBlueprint.Lib.N4_5K

/-!
# Node 72.4, the wall seen as a chord: the windows of a gate pair with the field of the pocket

`exists_chd_looks`: the windows of 56.3 (`exists_rim_looks`), where the pocket behind the first contact also has its field: the strand and the field of the pocket
are a sample of a given full family. The field is the given one plus a distribution `T` which is zero in the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N52_1Fin IGBlueprint.Lib.N56_3Fin InteractingSLE
open InteractingSLE.Supp9B

/-- **The pocket on the right with its field**: the strand and the field are a sample of the family `U`. -/
def Chp (k m : ℝ) (U : TestFamily) (θ xb : ℝ) (V : Set ℂ) (h : HField) (Γ Δ : ℝ≥0 → ℂ) (s₀ t₀ : ℝ≥0) : Prop :=
  ∃ (W : ℂ → ℂ) (α : ℂ → ℝ) (a : Stage) (ρ : ℝ≥0 → ℝ≥0) (T : HField), Scene .right Γ Δ xb W α s₀ t₀ (Word.one .left 0 m) a ρ ∧
    (∀ φ : LQGMetric.TestOn upperHalfPlaneOpens, tsupport φ ⊆ V → T φ = 0) ∧
    (Word.one .left 0 m, a.path, coordField hWin W α (chi k) (shift (h + T) (θ * chi k))) ∈ U

theorem chd_pocket {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {k : ℝ} (hk : flowing k) {m θ xb : ℝ} (hm : -2 < m)
    {U : TestFamily} (hU : Full k U) {h : Ω → HField} {Γ Δ : Ω → ℝ≥0 → ℂ} {E : Set Ω}
    {W : Ω → ℂ → ℂ} {α : Ω → ℂ → ℝ} {s₀ t₀ : Ω → ℝ≥0} {a : Ω → Stage} (H : World k .right m Q h Γ Δ xb θ E W α s₀ t₀ a) :
    ∀ᵐ ω ∂Q, (∃ s t, Γ ω s = Δ ω t) → ∀ s₁ t₁, Γ ω s₁ = Δ ω t₁ → (∀ s t, Γ ω s = Δ ω t → s₁ ≤ s ∧ t₁ ≤ t) →
      (∀ s ∈ Ioc 0 s₁, 0 < (Γ ω s).im) → (∀ t ∈ Ioc 0 t₁, 0 < (Δ ω t).im) →
        ∃ ρ, Scene .right (Γ ω) (Δ ω) xb (W ω) (α ω) s₁ t₁ (Word.one .left 0 m) (a ω) ρ ∧
          (Word.one .left 0 m, (a ω).path, coordField hWin (W ω) (α ω) (chi k) (shift (h ω) (θ * chi k))) ∈ U := by
  have hl : (Word.one .left 0 m).legal := one_legal hm
  have h1 := ae_of_cond (P := Q) H.mE fun h0 => by
    have h2 := H.law h0
    have h3 := hU.2 _ (N5_2.ready_of_legal hl)
    have h4 : ∀ᵐ u ∂coupled k (Word.one .left 0 m), (Word.one .left 0 m, u.1.path, u.2) ∈ U :=
      ae_of_ae_map (N4_5K.aem_pair hk.1 hl.1) h3
    have h5 : ∀ᵐ u ∂((ProbabilityTheory.cond Q E).map fun ω => (a ω, coordField hWin (W ω) (α ω) (chi k) (shift (h ω) (θ * chi k)))),
        (Word.one .left 0 m, u.1.path, u.2) ∈ U := by rw [h2.2]; exact h4
    exact ae_of_ae_map h2.1 h5
  filter_upwards [h1, H.hit, H.scene, H.first] with ω h2 h3 h4 h5 h6 s₁ t₁ h7 h8 h9 h10
  have hE := h3 h6
  have h11 := h5 hE s₁ t₁ h7
  obtain ⟨ρ, hρ⟩ := h4 hE (fun s hs => h9 s ⟨hs.1, hs.2.trans h11.1⟩) fun t ht => h10 t ⟨ht.1, ht.2.trans h11.2⟩
  have h12 := h8 _ _ hρ.meet
  have e1 : s₀ ω = s₁ := le_antisymm h11.1 h12.1
  have e2 : t₀ ω = t₁ := le_antisymm h11.2 h12.2
  rw [e1, e2] at hρ
  exact ⟨ρ, hρ, h2 hE⟩

/-- What one window says about one sample. -/
structure ChdPane (k m : ℝ) (U : TestFamily) (θ xb : ℝ) (V : Set ℂ) (h : HField) (Γ Δ : ℝ≥0 → ℂ) (s₀ t₀ : ℝ≥0) : Prop where
  meet : Γ s₀ = Δ t₀
  first : ∀ s t, Γ s = Δ t → s₀ ≤ s ∧ t₀ ≤ t
  one : (∀ s ∈ Ioc 0 s₀, 0 < (Γ s).im) → (∀ t ∈ Ioc 0 t₀, 0 < (Δ t).im) → Chp k m U θ xb V h Γ Δ s₀ t₀

theorem ref_chd_panes {k : ℝ} (hk : flowing k) {U : TestFamily} (hU : Full k U) {b : Steps} (hb : b.valid) [IsProbabilityMeasure b.law]
    {x₂ x₁ θ₂ θ₁ : ℝ} (hx : x₂ < x₁) (hθ : θ₁ < θ₂) (hc : (θ₂ - θ₁) * chi k / lam k - 2 < k / 2 - 2)
    (f2 : FreeAt b k x₂ θ₂) (f1 : FreeAt b k x₁ θ₁) {F₂ F₁ : HField → ℝ≥0 → ℂ} {U₂ U₁ : HField → ℝ≥0∞}
    (hF₂ : IsFlowLine k b.value b.changes x₂ θ₂ b.law id F₂ U₂)
    (hF₁ : IsFlowLine k b.value b.changes x₁ θ₁ b.law id F₁ U₁) :
    ∃ ε > 0, ∀ j : ℕ, ∃ η₂ η₁ : HField → ℝ≥0 → ℂ, ∀ᵐ h ∂b.law, IsProperCurve (η₂ h) ∧ IsProperCurve (η₁ h) ∧
        RLC.StoppedAgree (N27_4Fin.win ε x₂ x₁ j) (F₂ h) (U₂ h) (η₂ h) ⊤ ∧
        RLC.StoppedAgree (N27_4Fin.win ε x₂ x₁ j) (F₁ h) (U₁ h) (η₁ h) ⊤ ∧
        ((∃ s t, η₂ h s = η₁ h t) → ∃ s₀ t₀, ChdPane k ((θ₂ - θ₁) * chi k / lam k - 2) U θ₁ x₁ (N27_4Fin.win ε x₂ x₁ j) h (η₂ h) (η₁ h) s₀ t₀) := by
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
  obtain ⟨⟨E, W, α, s₀, t₀, a, hw⟩, -⟩ := exists_worlds hk hv hx hθ hl2 hl1 w₂ w₁ hgff h₁ h₂
  refine ⟨η₂, η₁, ?_⟩
  filter_upwards [hbQ.ae_le (ae_full hk hv hgff w₂ h₂), hbQ.ae_le (ae_full hk hv hgff w₁ h₁),
    hag _ _ _ _ _ _ hF₂ h₂, hag _ _ _ _ _ _ hF₁ h₁, hbQ.ae_le (ae_dims hk hv hx hθ hc hl2 hl1 w₂ w₁ hgff h₁ h₂),
    hbQ.ae_le (chd_pocket hk hm hU hw)] with h a2 a1 b2 b1 h3 h4
  rw [a2.1] at b2
  rw [a1.1] at b1
  refine ⟨a2.2.1, a1.2.1, b2, b1, fun h6 => ?_⟩
  have h6' : ∃ s t, η₁ h s = η₂ h t := by obtain ⟨s, t, h7⟩ := h6; exact ⟨t, s, h7.symm⟩
  obtain ⟨t₁, s₁, hD⟩ := h3 h6'
  refine ⟨s₁, t₁, hD.symm.meet, hD.symm.first, fun h7 h8 => ?_⟩
  obtain ⟨ρ, h9, h10⟩ := h4 h6 _ _ hD.symm.meet hD.symm.first h7 h8
  exact ⟨_, _, _, ρ, T, h9, hT, h10⟩

/-- **Every finite part of the gate lines is seen in a window, with the field of the pocket.** -/
theorem exists_chd_looks {k : ℝ} (hk : flowing k) {U : TestFamily} (hU : Full k U) {g : GatePair} (hg : g.ordered k .right)
    (hc : gateM g k .right < k / 2 - 2) : ∃ (V : ℕ → Set ℂ) (Γ Δ : ℕ → HField → ℝ≥0 → ℂ), (∀ j, IsOpen (V j)) ∧ ∀ᵐ h ∂g.steps.law, ∀ s t,
      (g.first k h).gateArc s → (g.second k h).gateArc t →
        ∃ (j : ℕ) (τ σ : ℝ → ℝ≥0), ∃ s₁ > s, ∃ t₁ > t, Ride g.x (g.first k h) (Γ j h) τ s₁ ∧
          Ride g.y (g.second k h) (Δ j h) σ t₁ ∧ (∀ u ∈ Ioc 0 s, (g.first k h).pos u ∈ V j) ∧ (∀ u ∈ Ioc 0 t, (g.second k h).pos u ∈ V j) ∧
          ((∃ s t, Γ j h s = Δ j h t) → ∃ s₀ t₀, ChdPane k (gateM g k .right) U g.β g.y (V j) h (Γ j h) (Δ j h) s₀ t₀) := by
  have hP := prob_steps hk hg.1.1
  obtain ⟨Γ', Δ', ζ, ξ, H⟩ := exists_orderedLines hk hg
  obtain ⟨V, op, hcov, hW⟩ : ∃ V : ℕ → Set ℂ, (∀ j, IsOpen (V j)) ∧
      (∀ S : Set ℂ, IsCompact S → S ⊆ IGBlueprint.H ∪ {(g.x : ℂ), (g.y : ℂ)} → ∃ j, S ⊆ V j) ∧
      ∀ j, ∃ Γ Δ : HField → ℝ≥0 → ℂ, ∀ᵐ h ∂g.steps.law, IsProperCurve (Γ h) ∧ IsProperCurve (Δ h) ∧
          RLC.StoppedAgree (V j) (Γ' h) (ζ h) (Γ h) ⊤ ∧ RLC.StoppedAgree (V j) (Δ' h) (ξ h) (Δ h) ⊤ ∧
          ((∃ s t, Γ h s = Δ h t) → ∃ s₀ t₀, ChdPane k (gateM g k .right) U g.β g.y (V j) h (Γ h) (Δ h) s₀ t₀) := by
    obtain ⟨hx, hθ⟩ := (side_cases hk hg).2 rfl
    have hm : gateM g k .right = (g.α - g.β) * chi k / lam k - 2 := by
      unfold gateM GatePair.height
      congr 2
      show 1 * _ = _
      ring
    rw [hm] at hc ⊢
    obtain ⟨hv, -, fa, fb⟩ := hg.1
    obtain ⟨ε, hε, hW⟩ := ref_chd_panes hk hU hv hx hθ hc fa fb H.first H.second
    exact ⟨N27_4Fin.win ε g.x g.y, win_open _ _ _, fun S hS h1 => win_covers hε _ _ hS h1, hW⟩
  have n₁ := ae_nice hk hg.1.1 (gff_law hg.1.1) (ready_of_free hk.1 hg.1.1 hg.1.2.2.1) H.first
  have n₂ := ae_nice hk hg.1.1 (gff_law hg.1.1) (ready_of_free hk.1 hg.1.1 hg.1.2.2.2) H.second
  choose Γ Δ hΓ using hW
  refine ⟨V, Γ, Δ, op, ?_⟩
  filter_upwards [ae_all_iff.2 hΓ, H.rides, n₁, n₂] with h h3 ⟨⟨τ, h4⟩, σ, h4'⟩ h5 h6
  intro s t ps pt'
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
  obtain ⟨p1, q2⟩ := agree_upto (op j) g3 h5.reg.1 hS2 fun u hu => hj (Or.inl ⟨u, ⟨bot_le, hu⟩, rfl⟩)
  obtain ⟨p3, q4⟩ := agree_upto (op j) g4 h6.reg.1 hS2' fun u hu => hj (Or.inr ⟨u, ⟨bot_le, hu⟩, rfl⟩)
  obtain ⟨s₁, k1, k2⟩ := Rides.ride h4 ⟨ps.1, ps.2.1⟩ hS1 hS2 hS3 q2 h5.zero g1
  obtain ⟨t₁, k3, k4⟩ := Rides.ride h4' ⟨pt'.1, pt'.2.1⟩ hS1' hS2' hS3' q4 h6.zero g2
  refine ⟨j, τ, σ, s₁, k1, t₁, k3, k2, k4, fun u hu => ?_, fun u hu => ?_, g5⟩
  · have h7 : u ∈ Ico (0:ℝ) 1 := ⟨hu.1.le, hu.2.trans_lt ps.2.1⟩
    rw [h4.pos u h7]
    exact hj (Or.inl ⟨_, ⟨bot_le, (h4.mono.monotoneOn h7 ⟨ps.1.le, ps.2.1⟩ hu.2).trans hS1.le⟩, rfl⟩)
  · have h7 : u ∈ Ico (0:ℝ) 1 := ⟨hu.1.le, hu.2.trans_lt pt'.2.1⟩
    rw [h4'.pos u h7]
    exact hj (Or.inr ⟨_, ⟨bot_le, (h4'.mono.monotoneOn h7 ⟨pt'.1.le, pt'.2.1⟩ hu.2).trans hS1'.le⟩, rfl⟩)

end IGBlueprint.Lib.N72_4Fin.Mg
