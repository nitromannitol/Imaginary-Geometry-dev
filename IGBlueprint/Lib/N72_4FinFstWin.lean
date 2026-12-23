import IGBlueprint.Lib.N72_4FinFstRid
import IGBlueprint.Lib.N56_3FinGate
import IGBlueprint.Lib.N62_6FinFlw

/-!
# Node 72.4, part 5: the windows of a gate pair with the pocket of the first line

`exists_fst_looks`: the windows of 56.3 (`exists_rim_looks`), where the pocket of the first line over the root of the second line has its field, a sample of the chord word, and the second line
with the same field is a sample too. The field is the given one plus a distribution `T` which is zero in the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N52_1Fin IGBlueprint.Lib.N56_3Fin InteractingSLE
open InteractingSLE.Supp9B
open IGBlueprint.Lib.N62_6Fin (mvf mvf_move)

variable {k : ℝ}

theorem mvf_turn (k x φ φ' : ℝ) (h : HField) : shift (mvf k x φ h) (-((φ - φ') * chi k)) = mvf k x φ' h := by
  unfold mvf
  have h1 := N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (f := fun w : ℂ => w + ((x:ℝ):ℂ)) (g := fun _ => φ * chi k) (g' := fun _ => φ' * chi k) (by fun_prop)
    (fun _ _ _ _ e => add_right_cancel e) (fun w hw => (N27_3K4.add_mem x).2 hw) continuousOn_const 0 ((φ - φ') * chi k) (fun _ _ => by ring) h
  rw [N25_2Pin.shift_zero, zero_sub] at h1
  exact h1.symm

theorem snf_mvf (k x y φ φ' : ℝ) (h : HField) : snf k y ((φ - φ') * chi k) (mvf k x φ h) = mvf k (x + y) φ' h := by
  rw [← mvf_move k x y φ' h, ← mvf_turn k x φ φ' h]
  unfold snf moveField coordField
  simp only [mul_zero]

/-- What one window says about one sample. -/
structure FstPane (k : ℝ) (U : TestFamily) (θa θb xa xb : ℝ) (V : Set ℂ) (h : HField) (Γ Δ : ℝ≥0 → ℂ) : Prop where
  first : (∃ s t, Γ s = Δ t) → ∃ s₀ t₀, Γ s₀ = Δ t₀ ∧ ∀ s t, Γ s = Δ t → s₀ ≤ s ∧ t₀ ≤ t
  look : ∃ (T : HField) (q : Pocket) (ρ : ℝ) (v : Word) (e : Curve), (∀ φ : LQGMetric.TestOn upperHalfPlaneOpens, tsupport φ ⊆ V → T φ = 0) ∧
    Sees (xb - xa) ((xb - xa) / 2) (completedTrace (fun t => Γ t - xa) ⊤) q ρ ∧
    (one1 ((θa - θb) * chi k / lam k - 2), e, frd k q ρ ((θa - θb) * chi k) (mvf k xa θa (h + T))) ∈ U ∧ e.run 1 = pole ∧
    (v, completedTrace (fun t => Δ t - xb) ⊤, mvf k xb θb (h + T)) ∈ U

/-- The word of the first line of the reference field. -/
theorem ref_dat (hk : flowing k) {b : Steps} {x₂ x₁ θ₂ θ₁ : ℝ} (hx : x₂ < x₁) (hθ : θ₁ < θ₂) :
    Dat k ((θ₂ - θ₁) * chi k) (x₁ - x₂) ((x₁ - x₂) / 2) ((refSteps b k θ₁ θ₂ x₂ x₁).word k x₂ θ₂) := by
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  refine ⟨ref_left_legal hx hk hθ le_rfl (by rw [sub_self, zero_mul]; linarith), by linarith, by linarith, fun z h0 h1 h2 => ?_⟩
  have hv : (refSteps b k θ₁ θ₂ x₂ x₁).valid := ref_valid
  have a1 : z + x₂ ≠ x₂ := by intro h; exact h0.ne' (by linarith)
  have a2 : z + x₂ ≠ x₁ := by intro h; exact h2 (by linarith)
  have a3 : z + x₂ ≠ (x₂ + x₁) / 2 := by intro h; exact h1 (by linarith)
  have hn : z + x₂ ∉ (refSteps b k θ₁ θ₂ x₂ x₁).changes := by
    show z + x₂ ∉ ({x₂, (x₂ + x₁) / 2, x₁} : Finset ℝ)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨a1, a3, a2⟩
  obtain ⟨l1, l2⟩ := lim_eq_of_notMem hv hn
  have hm : z ∉ ((refSteps b k θ₁ θ₂ x₂ x₁).word k x₂ θ₂).marks := by
    rw [word_marks hv]; push Not; exact ⟨h0.ne', l1.trans l2.symm⟩
  rw [word_heights hk.1 hv x₂ θ₂ hm, l2, ref_value a1 a2, ite_eq_right (by linarith)]
  by_cases h3 : z < (x₁ - x₂) / 2
  · rw [ite_eq_left h3, ite_eq_left (by linarith)]; ring
  rw [ite_eq_right h3, ite_eq_right (by linarith)]
  by_cases h4 : z < x₁ - x₂
  · rw [ite_eq_left h4, ite_eq_left (by linarith)]; ring
  · rw [ite_eq_right h4, ite_eq_right (by linarith)]; ring

theorem ref_fst_panes (hk : flowing k) {U : TestFamily} (hU : Full k U) {b : Steps} (hb : b.valid) [IsProbabilityMeasure b.law]
    {x₂ x₁ θ₂ θ₁ : ℝ} (hx : x₂ < x₁) (hθ : θ₁ < θ₂) (hc : (θ₂ - θ₁) * chi k / lam k - 2 < k / 2 - 2)
    (f2 : FreeAt b k x₂ θ₂) (f1 : FreeAt b k x₁ θ₁) {F₂ F₁ : HField → ℝ≥0 → ℂ} {U₂ U₁ : HField → ℝ≥0∞}
    (hF₂ : IsFlowLine k b.value b.changes x₂ θ₂ b.law id F₂ U₂)
    (hF₁ : IsFlowLine k b.value b.changes x₁ θ₁ b.law id F₁ U₁) :
    ∃ ε > 0, ∀ j : ℕ, ∃ η₂ η₁ : HField → ℝ≥0 → ℂ, ∀ᵐ h ∂b.law, IsProperCurve (η₂ h) ∧ IsProperCurve (η₁ h) ∧
        RLC.StoppedAgree (N27_4Fin.win ε x₂ x₁ j) (F₂ h) (U₂ h) (η₂ h) ⊤ ∧
        RLC.StoppedAgree (N27_4Fin.win ε x₂ x₁ j) (F₁ h) (U₁ h) (η₁ h) ⊤ ∧
        FstPane k U θ₂ θ₁ x₂ x₁ (N27_4Fin.win ε x₂ x₁ j) h (η₂ h) (η₁ h) := by
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hbp : 0 < (θ₂ - θ₁) * chi k := mul_pos (sub_pos.2 hθ) hχ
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
  have p₂ := (path_line hk (ready_of_legal w₂) h₂).1
  have p₁ := (path_line hk (ready_of_legal w₁) h₁).1
  have g₂ := frd_ae hk hbp (ref_dat (b := b) hk hx hθ) hU
  rw [← p₂.2] at g₂
  have g₁ := hU.2 _ (ready_of_legal w₁)
  rw [← p₁.2] at g₁
  refine ⟨η₂, η₁, ?_⟩
  filter_upwards [hbQ.ae_le (ae_full hk hv hgff w₂ h₂), hbQ.ae_le (ae_full hk hv hgff w₁ h₁),
    hag _ _ _ _ _ _ hF₂ h₂, hag _ _ _ _ _ _ hF₁ h₁, hbQ.ae_le (ae_dims hk hv hx hθ hc hl2 hl1 w₂ w₁ hgff h₁ h₂),
    hbQ.ae_le (ae_of_ae_map p₂.1 g₂), hbQ.ae_le (ae_of_ae_map p₁.1 g₁)] with h a2 a1 b2 b1 h3 h4 h5
  rw [a2.1] at b2 h4
  rw [a1.1] at b1 h5
  refine ⟨a2.2.1, a1.2.1, b2, b1, ⟨fun h6 => ?_, ?_⟩⟩
  · have h6' : ∃ s t, η₁ h s = η₂ h t := by obtain ⟨s, t, h7⟩ := h6; exact ⟨t, s, h7.symm⟩
    obtain ⟨t₁, s₁, hD⟩ := h3 h6'
    exact ⟨s₁, t₁, hD.symm.meet, hD.symm.first⟩
  · obtain ⟨q, ρ, h6, e, h7, h8⟩ := h4
    exact ⟨T, q, ρ, _, e, hT, h6, h7, h8, h5⟩

/-- **Every finite part of the gate lines is seen in a window, with the pocket of the first line.** -/
theorem exists_fst_looks (hk : flowing k) {U : TestFamily} (hU : Full k U) {g : GatePair} (hg : g.ordered k .right)
    (hc : gateM g k .right < k / 2 - 2) : ∃ (V : ℕ → Set ℂ) (Γ Δ : ℕ → HField → ℝ≥0 → ℂ), (∀ j, IsOpen (V j)) ∧ ∀ᵐ h ∂g.steps.law, ∀ s t,
      (g.first k h).gateArc s → (g.second k h).gateArc t →
        ∃ (j : ℕ) (τ σ : ℝ → ℝ≥0), ∃ s₁ > s, ∃ t₁ > t, Ride g.x (g.first k h) (Γ j h) τ s₁ ∧
          Ride g.y (g.second k h) (Δ j h) σ t₁ ∧ (∀ u ∈ Ioc 0 s, (g.first k h).pos u ∈ V j) ∧ (∀ u ∈ Ioc 0 t, (g.second k h).pos u ∈ V j) ∧
          FstPane k U g.α g.β g.x g.y (V j) h (Γ j h) (Δ j h) := by
  have hP := prob_steps hk hg.1.1
  obtain ⟨Γ', Δ', ζ, ξ, H⟩ := exists_orderedLines hk hg
  obtain ⟨V, op, hcov, hW⟩ : ∃ V : ℕ → Set ℂ, (∀ j, IsOpen (V j)) ∧
      (∀ S : Set ℂ, IsCompact S → S ⊆ IGBlueprint.H ∪ {(g.x : ℂ), (g.y : ℂ)} → ∃ j, S ⊆ V j) ∧
      ∀ j, ∃ Γ Δ : HField → ℝ≥0 → ℂ, ∀ᵐ h ∂g.steps.law, IsProperCurve (Γ h) ∧ IsProperCurve (Δ h) ∧
          RLC.StoppedAgree (V j) (Γ' h) (ζ h) (Γ h) ⊤ ∧ RLC.StoppedAgree (V j) (Δ' h) (ξ h) (Δ h) ⊤ ∧
          FstPane k U g.α g.β g.x g.y (V j) h (Γ h) (Δ h) := by
    obtain ⟨hx, hθ⟩ := (side_cases hk hg).2 rfl
    have hm : gateM g k .right = (g.α - g.β) * chi k / lam k - 2 := by
      unfold gateM GatePair.height
      congr 2
      show 1 * _ = _
      ring
    rw [hm] at hc
    obtain ⟨hv, -, fa, fb⟩ := hg.1
    obtain ⟨ε, hε, hW⟩ := ref_fst_panes hk hU hv hx hθ hc fa fb H.first H.second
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
