import IGBlueprint.Lib.N62_8FinPrHlp

/-!
# Node 62.8: a contact of two rays, seen by the helpers

`shadow_any`: `shadow_long` and `shadow_short` together. `contact`: what two fresh helpers say about a contact of the two rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin

theorem exists_disc2 {U : Set ℂ} (hU : IsOpen U) {x z₀ z₁ : ℂ} (hx : x ∈ U) (h₀ : x ≠ z₀) (h₁ : x ≠ z₁) :
    ∃ (q : ℚ × ℚ) (ρ : ℚ), 0 < (ρ : ℝ) ∧ closedBall (ratC q) ρ ⊆ U ∧ z₀ ∉ ball (ratC q) ρ ∧ z₁ ∉ ball (ratC q) ρ ∧
      x ∈ ball (ratC q) (ρ / 2) := by
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 ((hU.inter (isOpen_compl_singleton (x := z₀))).inter
    (isOpen_compl_singleton (x := z₁))) x ⟨⟨hx, h₀⟩, h₁⟩
  obtain ⟨ρ, hρ0, hρ⟩ := exists_rat_btwn (half_pos hε)
  obtain ⟨q1, h1, h1'⟩ := exists_rat_btwn (show x.re - ρ / 8 < x.re by linarith)
  obtain ⟨q2, h2, h2'⟩ := exists_rat_btwn (show x.im - ρ / 8 < x.im by linarith)
  have hd : dist x (ratC (q1, q2)) < ρ / 2 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : |(x - ratC (q1, q2)).re| < ρ / 8 := by
      rw [abs_lt]; constructor <;> simp only [ratC, Complex.sub_re] <;> linarith
    have e2 : |(x - ratC (q1, q2)).im| < ρ / 8 := by
      rw [abs_lt]; constructor <;> simp only [ratC, Complex.sub_im] <;> linarith
    linarith
  have hsub : closedBall (ratC (q1, q2)) ρ ⊆ (U ∩ {z₀}ᶜ) ∩ {z₁}ᶜ := fun w hw => hεO (by
    rw [mem_closedBall] at hw
    rw [mem_ball]
    have := dist_triangle w (ratC (q1, q2)) x
    rw [dist_comm (ratC (q1, q2)) x] at this
    linarith)
  exact ⟨(q1, q2), ρ, hρ0, fun w hw => (hsub hw).1.1, fun h => (hsub (ball_subset_closedBall h)).1.2 rfl,
    fun h => (hsub (ball_subset_closedBall h)).2 rfl, hd⟩

/-- A ray near a disc has fresh helpers. -/
theorem shadow_any {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} (hk : flowing k) (hP : IsProbabilityMeasure P)
    {b : Background} (hb : b.fits (sd k)) {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hh : HasLawOn P h b.law)
    (hs : RaySample b (sd k) P z θ h γ) {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hqU : closedBall q ρ ⊆ points b.U) (hzq : z ∉ ball q ρ)
    (W : Type) [MeasurableSpace W] : ∃ n : Ω → ℤ, ∀ (n₀ : ℤ) (J₀ : Measure W) [IsProbabilityMeasure J₀]
      (X : W → Ω) (_ : Measurable X) (_ : J₀.map X = P),
      ∃ (W' S : Type) (_ : MeasurableSpace W') (_ : MeasurableSpace S) (J : Measure W') (Z : W' → W) (Y : W' → S)
        (Λ : Measure S) (c : Background) (w : ℕ → ℂ) (g : S → Fld c.U) (δ : S → ℕ → Ray),
        Shadow J₀ X k b z θ h γ (ballWin q (ρ / 2)) {x | n x = n₀} J Z Y Λ c w g δ := by
  rcases lt_or_ge (sd k).ρ (avoid k) with h1 | h1
  · exact shadow_long hk h1 hP hb hh hs hρ hqU hzq
  · refine ⟨fun _ => 0, fun n₀ J₀ _ X hX hJ => shadow_short hk h1 hP hb hh hs (O := ballWin q (ρ / 2)) ?_ _ J₀ X hX hJ⟩
    show points (ballWin q (ρ / 2)) ⊆ points b.U
    rw [points_ball]
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hqU

/-- **What two fresh helpers say about a contact.** -/
theorem contact {k : ℝ} {T : GraphTest} {U O : Window} (hO : O ≤ U) {h : Fld U} {a b A C : Passage} {s t s' t' : ℝ}
    (hT₀ : Twin a A s s') (hT₁ : Twin b C t t') (hst : a.pos s = b.pos t) (hs : a.pos s ∈ points O) (fA : A.fresh s') (fC : C.fresh t')
    {g : Fld O} (hg : g = restrictField O h) (hr : A.rule C k s' t') (hA : ∀ᶠ r in 𝓝 s', Banked k g A r)
    (hC : ∀ᶠ r in 𝓝 t', Banked k g C r) (hL : LandBankE k T g A C s' t') :
    ∃ (A C : Passage) (s' t' : ℝ) (O : Window), O ≤ U ∧ a.pos s ∈ points O ∧
      Twin a A s s' ∧ Twin b C t t' ∧ A.freshAt C s' t' ∧ A.rule C k s' t' ∧
      Banked k h A s' ∧ (∀ᶠ r in 𝓝 t', Banked k h C r) ∧ LandBankE k T (restrictField O h) A C s' t' := by
  subst hg
  have hCO : C.pos t' ∈ points O := by rw [hT₁.pos, ← hst]; exact hs
  refine ⟨A, C, s', t', O, hO, hs, hT₀, hT₁, ⟨fA, fC, ?_⟩, hr, banked_up hO hT₀.pb hT₀.hb (by rw [hT₀.pos]; exact hs)
    hA.self_of_nhds, ?_, hL⟩
  · rw [hT₀.pos, hT₁.pos, hst]
  · obtain ⟨d, hd, h1, h2, -⟩ := hT₁.pb.arc t' hT₁.hb
    have hN : Icc (t' - d) (t' + d) ∈ 𝓝 t' := Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [hC, hN, (h2.continuousAt hN).preimage_mem_nhds (O.isOpen.mem_nhds hCO)] with r r1 r2 r3
    exact banked_up hO hT₁.pb (h1 r2) r3 r1

end IGBlueprint.Lib.N62_8Fin
