import IGBlueprint.Lib.N27_4FinRef

/-!
# Node 27.4: the closed tests

`ref_tests`: for the reference data. `closed_tests`: for the two lines of the experiment, by the
change of data; the last clause of `gateOrder`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin
open InteractingSLE

/-- The closed test for two lines at a contact reached before a return to the real line. -/
def Tested (K : Set ℂ) (Γ₂ Γ₁ : ℝ≥0 → ℂ) (ζ₂ ζ₁ : ℝ≥0∞) : Prop :=
  ∀ s t : ℝ≥0, (s : ℝ≥0∞) < ζ₂ → (t : ℝ≥0∞) < ζ₁ → 0 < s → 0 < t →
    (∀ u ∈ Ioc 0 s, 0 < (Γ₂ u).im) → (∀ u ∈ Ioc 0 t, 0 < (Γ₁ u).im) → Γ₂ s = Γ₁ t →
      ¬ Enters Γ₂ K s ∧ ¬ Enters Γ₁ K t

variable {b : Steps} {k θ₁ θ₂ x₂ x₁ : ℝ}

/-- **The closed tests for the reference data.** -/
theorem ref_tests (hk : flowing k) (hx : x₂ < x₁) (hθ : θ₁ < θ₂) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField}
    (hh : IsGFFWithBoundaryData P h (refSteps b k θ₁ θ₂ x₂ x₁).value (refSteps b k θ₁ θ₂ x₂ x₁).changes)
    {Γ₂ Γ₁ : Ω → ℝ≥0 → ℂ} {ζ₂ ζ₁ : Ω → ℝ≥0∞}
    (hF₂ : IsFlowLine k (refSteps b k θ₁ θ₂ x₂ x₁).value (refSteps b k θ₁ θ₂ x₂ x₁).changes x₂ θ₂ P h Γ₂ ζ₂)
    (hF₁ : IsFlowLine k (refSteps b k θ₁ θ₂ x₂ x₁).value (refSteps b k θ₁ θ₂ x₂ x₁).changes x₁ θ₁ P h Γ₁ ζ₁)
    {K : Set ℂ} (hK : IsClosed K) :
    ∀ᵐ ω ∂P, Tested K (Γ₂ ω) (Γ₁ ω) (ζ₂ ω) (ζ₁ ω) := by
  have hv : (refSteps b k θ₁ θ₂ x₂ x₁).valid := ref_valid
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  set δ : ℝ := min ((θ₂ - θ₁) / 2) (lam k / chi k) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (div_pos hl hχ)
  have hδ1 : δ ≤ (θ₂ - θ₁) / 2 := min_le_left _ _
  have hδ2 : δ * chi k ≤ lam k := by
    calc δ * chi k ≤ lam k / chi k * chi k := mul_le_mul_of_nonneg_right (min_le_right _ _) hχ.le
      _ = lam k := div_mul_cancel₀ _ hχ.ne'
  have wl2 := ref_left_legal (b := b) hx hk (θ := θ₂) hθ le_rfl (by rw [sub_self, zero_mul]; linarith)
  have wlm := ref_left_legal (b := b) hx hk (θ₁ := θ₁) (θ₂ := θ₂) (θ := θ₂ - δ) (by linarith) (by linarith)
    (by rw [sub_sub_cancel]; linarith)
  have wr1 := ref_right_legal (b := b) hx hk (θ := θ₁) le_rfl hθ (by rw [sub_self, zero_mul]; linarith)
  have wrm := ref_right_legal (b := b) hx hk (θ₁ := θ₁) (θ₂ := θ₂) (θ := θ₁ + δ) (by linarith) (by linarith)
    (by rw [add_sub_cancel_left]; linarith)
  obtain ⟨Δ, ξ, hG⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := x₂) (θ := θ₂ - δ) hh
  obtain ⟨Δ', ξ', hG'⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := x₁) (θ := θ₁ + δ) hh
  have n2 := ae_nice hk hv hh (N5_2.ready_of_legal wl2) hF₂
  have n1 := ae_nice hk hv hh (N5_2.ready_of_legal wr1) hF₁
  have nm := ae_nice hk hv hh (N5_2.ready_of_legal wlm) hG
  have nm' := ae_nice hk hv hh (N5_2.ready_of_legal wrm) hG'
  have f2 := ae_full hk hv hh wl2 hF₂
  have f1 := ae_full hk hv hh wr1 hF₁
  have fm := ae_full hk hv hh wlm hG
  have fm' := ae_full hk hv hh wrm hG'
  have c1 := contact_on_left hk hv hh hx.le (show θ₁ < θ₂ - δ by linarith) (show θ₂ - δ < θ₂ by linarith)
    hF₁ hF₂ hG n1 n2 (by filter_upwards [nm, fm] with ω a b using ⟨b.1, b.2.1, a.zero⟩)
  have c2 := contact_on_right hk hv hh hx.le (show θ₁ < θ₁ + δ by linarith) (show θ₁ + δ < θ₂ by linarith)
    hF₁ hF₂ hG' n1 n2 (by filter_upwards [nm', fm'] with ω a b using ⟨b.1, b.2.1, a.zero⟩)
  obtain ⟨d1, p1, -⟩ := pair_law hk hv (show θ₂ - δ < θ₂ by linarith) wl2 wlm hF₂ hG
  obtain ⟨d2, -, p2⟩ := pair_law hk hv (show θ₁ < θ₁ + δ by linarith) wrm wr1 hG' hF₁
  have m1 := enters_miss hk wlm (by have := div_pos d1 hl; linarith)
    (by filter_upwards [n2, f2] with ω a b using ⟨a, b.2.2⟩) nm p1 hK
  have m2 := enters_miss hk wrm (by have := div_pos d2 hl; linarith)
    (by filter_upwards [n1, f1] with ω a b using ⟨a, b.2.2⟩) nm' p2 hK
  filter_upwards [c1, c2, m1, m2, fm, fm'] with ω c1 c2 m1 m2 fm fm' s t hs ht hs0 ht0 is it he
  constructor
  · intro hent
    obtain ⟨r, hr⟩ := c1 s t hs ht he
    exact m1 s hs hs0 is hent r (by rw [fm.1]; exact le_top) hr
  · intro hent
    obtain ⟨r, hr⟩ := c2 s t hs ht he
    exact m2 t ht ht0 it hent r (by rw [fm'.1]; exact le_top) hr

/-- An entry before the exit from an open window is an entry of the agreeing path. -/
theorem agree_upto {V : Set ℂ} (hV : IsOpen V) {Γ α : ℝ≥0 → ℂ} {U ζ : ℝ≥0∞} (h : RLC.StoppedAgree V Γ U α ζ)
    (hc : ContinuousOn Γ {t | (t : ℝ≥0∞) ≤ U}) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < U) (hin : ∀ t ≤ s, Γ t ∈ V) :
    (s : ℝ≥0∞) < ζ ∧ ∀ t ≤ s, Γ t = α t := by
  have h1 := RLC.lt_exitTime_of_mem hV hs hc hin
  refine ⟨?_, fun t ht => h.2 t ((ENNReal.coe_le_coe.2 ht).trans h1.le)⟩
  rw [h.1] at h1
  exact h1.trans_le (min_le_left _ _)

theorem enters_congr {Γ α : ℝ≥0 → ℂ} {s : ℝ≥0} (h : ∀ t ≤ s, Γ t = α t) (K : Set ℂ) :
    Enters Γ K s ↔ Enters α K s := by
  unfold Enters
  rw [h s le_rfl]
  refine and_congr_right fun _ => eventually_congr ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [h r (le_of_lt hr)]

/-- **The closed tests for the given data.** -/
theorem line_tests (hk : flowing k) (hb : b.valid) (hx : x₂ < x₁) (hθ : θ₁ < θ₂) (f2 : FreeAt b k x₂ θ₂)
    (f1 : FreeAt b k x₁ θ₁) [IsProbabilityMeasure b.law] {Γ₂ Γ₁ : HField → ℝ≥0 → ℂ} {ζ₂ ζ₁ : HField → ℝ≥0∞}
    (hF₂ : IsFlowLine k b.value b.changes x₂ θ₂ b.law id Γ₂ ζ₂)
    (hF₁ : IsFlowLine k b.value b.changes x₁ θ₁ b.law id Γ₁ ζ₁) {K : Set ℂ} (hK : IsClosed K) :
    ∀ᵐ h ∂b.law, Tested K (Γ₂ h) (Γ₁ h) (ζ₂ h) (ζ₁ h) := by
  obtain ⟨ε, hε, hW⟩ := exists_ref_worlds hk hb hx f2 f1
  have key : ∀ j : ℕ, ∀ᵐ h ∂b.law, ∃ (α₂ α₁ : ℝ≥0 → ℂ) (U₂ U₁ : ℝ≥0∞), Tested K α₂ α₁ U₂ U₁ ∧
      RLC.StoppedAgree (win ε x₂ x₁ j) (Γ₂ h) (ζ₂ h) α₂ U₂ ∧
      RLC.StoppedAgree (win ε x₂ x₁ j) (Γ₁ h) (ζ₁ h) α₁ U₁ := by
    intro j
    obtain ⟨Q, T, hQ, hQb, hbQ, -, hgff, hag⟩ := hW j
    obtain ⟨α₂, U₂, hα₂⟩ := N7_1L.exists_isFlowLine_pos hk.1 ref_valid (x := x₂) (θ := θ₂) hgff
    obtain ⟨α₁, U₁, hα₁⟩ := N7_1L.exists_isFlowLine_pos hk.1 ref_valid (x := x₁) (θ := θ₁) hgff
    filter_upwards [hbQ.ae_le (ref_tests hk hx hθ hgff hα₂ hα₁ hK), hag _ _ _ _ _ _ hF₂ hα₂,
      hag _ _ _ _ _ _ hF₁ hα₁] with h h1 h2 h3
    exact ⟨_, _, _, _, h1, h2, h3⟩
  have r2 : (b.word k x₂ θ₂).ready := ready_of_free hk.1 hb f2
  have r1 : (b.word k x₁ θ₁).ready := ready_of_free hk.1 hb f1
  filter_upwards [ae_all_iff.2 key, ae_nice hk hb (gff_law hb) r2 hF₂, ae_nice hk hb (gff_law hb) r1 hF₁]
    with h key n2 n1 s t hs ht hs0 ht0 is it he
  have c2 : ContinuousOn (Γ₂ h) (Icc 0 s) := n2.reg.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans hs.le
  have c1 : ContinuousOn (Γ₁ h) (Icc 0 t) := n1.reg.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans ht.le
  obtain ⟨j, hj⟩ := win_covers hε x₂ x₁ ((isCompact_Icc.image_of_continuousOn c2).union
    (isCompact_Icc.image_of_continuousOn c1)) (by
      rintro z (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · rcases eq_or_lt_of_le hu.1 with h0 | h0
        · rw [← h0, n2.zero]; exact Or.inr (Or.inl rfl)
        · exact Or.inl (is u ⟨h0, hu.2⟩)
      · rcases eq_or_lt_of_le hu.1 with h0 | h0
        · rw [← h0, n1.zero]; exact Or.inr (Or.inr rfl)
        · exact Or.inl (it u ⟨h0, hu.2⟩))
  obtain ⟨α₂, α₁, U₂, U₁, hT, a2, a1⟩ := key j
  obtain ⟨s2, e2⟩ := agree_upto (win_open _ _ _ j) a2 n2.reg.1 hs fun u hu =>
    hj (Or.inl ⟨u, ⟨zero_le, hu⟩, rfl⟩)
  obtain ⟨s1, e1⟩ := agree_upto (win_open _ _ _ j) a1 n1.reg.1 ht fun u hu =>
    hj (Or.inr ⟨u, ⟨zero_le, hu⟩, rfl⟩)
  rw [enters_congr e2 K, enters_congr e1 K]
  refine hT s t s2 s1 hs0 ht0 (fun u hu => ?_) (fun u hu => ?_) ?_
  · rw [← e2 u hu.2]; exact is u hu
  · rw [← e1 u hu.2]; exact it u hu
  · rw [← e2 s le_rfl, ← e1 t le_rfl, he]

/-- **The last clause of the order of the openings.** -/
theorem closed_tests (hk : flowing k) {e : Side} {g : GatePair} (hg : g.ordered k e)
    {Γ Δ : HField → ℝ≥0 → ℂ} {ζ ξ : HField → ℝ≥0∞} (H : OrderedLines k e g Γ Δ ζ ξ)
    {K : Set ℂ} (hK : IsClosed K) :
    ∀ᵐ h ∂g.steps.law, ∀ p ∈ (g.first k h).gateContacts (g.second k h),
      ¬ (g.first k h).returning p.1 K ∧ ¬ (g.second k h).returning p.2 K := by
  have := prob_steps hk hg.1.1
  have hc := side_cases hk hg
  have hT : ∀ᵐ h ∂g.steps.law, Tested K (Γ h) (Δ h) (ζ h) (ξ h) ∨ Tested K (Δ h) (Γ h) (ξ h) (ζ h) := by
    cases e
    · obtain ⟨hx, hθ⟩ := hc.1 rfl
      filter_upwards [line_tests hk hg.1.1 hx hθ hg.1.2.2.2 hg.1.2.2.1 H.second H.first hK] with h h1
        using Or.inr h1
    · obtain ⟨hx, hθ⟩ := hc.2 rfl
      filter_upwards [line_tests hk hg.1.1 hx hθ hg.1.2.2.1 hg.1.2.2.2 H.first H.second hK] with h h1
        using Or.inl h1
  filter_upwards [hT, H.rides] with h hT hR p hp
  obtain ⟨⟨τ, hτ⟩, ρ, hρ⟩ := hR
  obtain ⟨hs, ht, he⟩ := hp
  obtain ⟨hs1, hs2⟩ := hτ.gate_lt hs
  obtain ⟨ht1, ht2⟩ := hρ.gate_lt ht
  rw [hτ.enters hs1, hρ.enters ht1]
  have arc : ∀ {a : Passage} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {τ : ℝ → ℝ≥0} (_ : Rides a Γ ζ τ) {s : ℝ}
      (_ : a.gateArc s) (_ : s ∈ Ioo (0 : ℝ) 1), 0 < τ s ∧ ∀ u ∈ Ioc 0 (τ s), 0 < (Γ u).im := by
    intro a Γ ζ τ hτ s hs hs1
    have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs1.1.le, hs1.2⟩
    refine ⟨by rw [← hτ.zero]; exact hτ.mono ⟨le_rfl, one_pos⟩ hs' hs1.1, fun u hu => ?_⟩
    obtain ⟨v, hv, rfl⟩ := hτ.surj u ((ENNReal.coe_le_coe.2 hu.2).trans_lt (hτ.lt s hs'))
    have h1 : 0 < v := by
      refine (hτ.mono.lt_iff_lt ⟨le_rfl, one_pos⟩ hv).1 ?_
      rw [hτ.zero]; exact hu.1
    have h2 : v ≤ s := (hτ.mono.le_iff_le hv hs').1 hu.2
    rw [← hτ.pos v hv]
    exact hs.2.2.2 ⟨h1, h2⟩
  obtain ⟨a0, a1⟩ := arc hτ hs hs1
  obtain ⟨b0, b1⟩ := arc hρ ht ht1
  have he' : Γ h (τ p.1) = Δ h (ρ p.2) := by
    rw [← hτ.pos _ ⟨hs1.1.le, hs1.2⟩, ← hρ.pos _ ⟨ht1.1.le, ht1.2⟩]; exact he
  rcases hT with hT | hT
  · exact hT _ _ hs2 ht2 a0 b0 a1 b1 he'
  · exact (hT _ _ ht2 hs2 b0 a0 b1 a1 he'.symm).symm

/-- **The order of the openings and all closed tests.** -/
theorem gate_order (hk : flowing k) {e : Side} {g : GatePair} (hg : g.ordered k e) (K : ℕ → Set ℂ)
    (hK : ∀ i, IsClosed (K i)) :
    ∀ᵐ h ∂g.steps.law, (g.first k h).gateOrder (g.second k h) k e (g.height k) K := by
  obtain ⟨Γ, Δ, ζ, ξ, H⟩ := exists_orderedLines hk hg
  filter_upwards [open_clauses H, ae_all_iff.2 fun i => closed_tests hk hg H (hK i)] with h h1 h2 p hp
  obtain ⟨a1, a2, a3, a4⟩ := h1 p hp
  exact ⟨a1, a2, a3, a4, fun i => h2 i p hp⟩

end IGBlueprint.Lib.N27_4Fin
