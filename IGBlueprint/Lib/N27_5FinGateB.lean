import IGBlueprint.Lib.N27_5FinGate

/-!
# Node 27.5: the facts about two gate lines, conclusion

`no_later_crossing`: for a crossing pair no contact after the first one is a crossing, for both choices
of the receiver. `ae_gateFacts`: the facts hold almost surely for every valid gate pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_4Fin
open InteractingSLE
open InteractingSLE.Restart (IsPathGood)

variable {a b : Passage} {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} {τ₁ τ₂ : ℝ → ℝ≥0} {x₁ x₂ : ℝ}

theorem no_switch_of_nonneg {f : Flattening} {t : ℝ} {e : Side}
    (h : ∀ᶠ u in 𝓝 t, 0 ≤ (f.F (b.pos u)).im) : ¬ f.switched e b t := by
  rintro ⟨h1, h2⟩
  cases e with
  | left =>
    obtain ⟨u, h3, h4⟩ := (h2.and_eventually (h.filter_mono nhdsWithin_le_nhds)).exists
    have h5 : 0 < Flattening.height f .right b u := h3
    unfold Flattening.height at h5; rw [sign_right] at h5; linarith
  | right =>
    obtain ⟨u, h3, h4⟩ := (h1.and_eventually (h.filter_mono nhdsWithin_le_nhds)).exists
    unfold Flattening.height at h3; rw [sign_right] at h3; linarith

theorem no_switch_of_nonpos {f : Flattening} {t : ℝ} {e : Side}
    (h : ∀ᶠ u in 𝓝 t, (f.F (b.pos u)).im ≤ 0) : ¬ f.switched e b t := by
  rintro ⟨h1, h2⟩
  cases e with
  | left =>
    obtain ⟨u, h3, h4⟩ := (h1.and_eventually (h.filter_mono nhdsWithin_le_nhds)).exists
    unfold Flattening.height at h3; rw [sign_left] at h3; linarith
  | right =>
    obtain ⟨u, h3, h4⟩ := (h2.and_eventually (h.filter_mono nhdsWithin_le_nhds)).exists
    have h5 : 0 < Flattening.height f .left b u := h3
    unfold Flattening.height at h5; rw [sign_left] at h5; linarith

/-- The incoming window for `After.left` and `After.right`. -/
theorem incoming_window {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {τ : ℝ → ℝ≥0} (ha : Rides a Γ ζ τ) {q₀ d₀ : ℝ}
    {r₀ : ℝ≥0} (hd : 0 < d₀) (h : ∀ u ∈ Icc (q₀ - d₀) (q₀ + d₀), u ∈ Ico (0 : ℝ) 1 ∧
      a.pos u = Γ (τ u) ∧ a.pos u ∈ H ∧ r₀ < τ u ∧ (τ u : ℝ≥0∞) < ζ) :
    ∀ᶠ u in 𝓝 q₀, a.pos u = Γ (τ u) ∧ a.pos u ∈ H ∧ r₀ < τ u ∧ τ u ≤ τ (q₀ + d₀) ∧
      (τ (q₀ + d₀) : ℝ≥0∞) < ζ := by
  have hr : q₀ + d₀ ∈ Icc (q₀ - d₀) (q₀ + d₀) := ⟨by linarith, le_rfl⟩
  filter_upwards [Icc_mem_nhds (show q₀ - d₀ < q₀ by linarith) (show q₀ < q₀ + d₀ by linarith)] with u hu
  obtain ⟨h1, h2, h3, h4, -⟩ := h u hu
  exact ⟨h2, h3, h4, (ha.mono.le_iff_le h1 (h _ hr).1).2 hu.2, (h _ hr).2.2.2.2⟩

theorem gate_mem (hs : a.gateArc x₁) : a.pos x₁ ∈ H := hs.2.2.2 ⟨hs.1, le_rfl⟩

/-- The receiver is the line from the left root. -/
theorem no_later_crossing_right (ha : Rides a η₂ ζ₂ τ₂) (hb : Rides b η₁ ζ₁ τ₁)
    (hp₁ : IsPathGood η₁ ζ₁ x₁) (hp₂ : IsPathGood η₂ ζ₂ x₂)
    (hN : ∀ s t : ℝ≥0, IsInteriorAvailableContact η₁ ζ₁ η₂ ζ₂ s t →
      ∃ s₀ t₀ : ℝ≥0, IsFirstContact η₁ ζ₁ η₂ ζ₂ s₀ t₀ ∧ CrossesFromRightAt η₁ ζ₁ s₀ η₂ ζ₂ t₀)
    {p q : ℝ × ℝ} (hp : p ∈ a.gateContacts b) (hq : q ∈ a.gateContacts b) (hpq : p.1 < q.1) :
    p.2 < q.2 ∧ ∀ e, ¬ a.crossesAt b q.1 q.2 e := by
  obtain ⟨hp1, hp1'⟩ := ha.gate_lt hp.1
  obtain ⟨hp2, hp2'⟩ := hb.gate_lt hp.2.1
  obtain ⟨hq1, hq1'⟩ := ha.gate_lt hq.1
  obtain ⟨hq2, hq2'⟩ := hb.gate_lt hq.2.1
  have i1 : p.1 ∈ Ico (0 : ℝ) 1 := ⟨hp1.1.le, hp1.2⟩
  have i2 : q.1 ∈ Ico (0 : ℝ) 1 := ⟨hq1.1.le, hq1.2⟩
  have i3 : p.2 ∈ Ico (0 : ℝ) 1 := ⟨hp2.1.le, hp2.2⟩
  have i4 : q.2 ∈ Ico (0 : ℝ) 1 := ⟨hq2.1.le, hq2.2⟩
  have e1 : η₁ (τ₁ p.2) = η₂ (τ₂ p.1) := by rw [← ha.pos _ i1, ← hb.pos _ i3]; exact hp.2.2.symm
  have e2 : η₁ (τ₁ q.2) = η₂ (τ₂ q.1) := by rw [← ha.pos _ i2, ← hb.pos _ i4]; exact hq.2.2.symm
  have m1 : η₁ (τ₁ p.2) ∈ H := by rw [← hb.pos _ i3]; exact gate_mem hp.2.1
  have m2 : η₁ (τ₁ q.2) ∈ H := by rw [← hb.pos _ i4]; exact gate_mem hq.2.1
  obtain ⟨s₀, t₀, hf, hC⟩ := hN _ _ ⟨hp2', hp1', e1, m1⟩
  have hle := hf.2.2.2 _ _ hp2'.le hp1'.le e1
  obtain ⟨D, φ, γ₁, γ₂, hA⟩ := exists_after hp₁ hp₂ hf ((ENNReal.coe_le_coe.2 hle.1).trans_lt hp2')
    ((ENNReal.coe_le_coe.2 hle.2).trans_lt hp1') hC
  have hlt : p.2 < q.2 := by
    by_contra! h
    have h1 := (hA.order hp₁.1 hp₂.1 hf hq2' hq1' hp2' hp1' m2 m1 e2 e1).1 ((hb.mono.le_iff_le i4 i3).2 h)
    exact absurd ((ha.mono.le_iff_le i2 i1).1 h1) (not_le.2 hpq)
  refine ⟨hlt, fun e hx => ?_⟩
  obtain ⟨hpair, f, hfs, hsw⟩ := hx
  obtain ⟨d₁, hd₁, w1⟩ := ride_window ha hq.1 hp1.1 hpq hle.2 (localArc_continuousAt hpair.1) (gate_mem hq.1)
  obtain ⟨d₂, hd₂, w2⟩ := ride_window hb hq.2.1 hp2.1 hlt hle.1 (localArc_continuousAt hpair.2.1)
    (gate_mem hq.2.1)
  obtain ⟨d₃, hd₃, w3⟩ := straight_of hfs hpair.1
  obtain ⟨-, hS, hc, -⟩ := w3 (min d₁ d₃) (lt_min hd₁ hd₃) (min_le_right _ _)
  have hsub : ∀ u ∈ Icc (q.1 - min d₁ d₃) (q.1 + min d₁ d₃), u ∈ Icc (q.1 - d₁) (q.1 + d₁) := fun u hu =>
    ⟨by linarith [hu.1, min_le_left d₁ d₃], by linarith [hu.2, min_le_left d₁ d₃]⟩
  exact no_switch_of_nonneg (hA.left (σ := τ₂) (τ := τ₁) (lt_min hd₁ hd₃) hc
    (fun u hu => ⟨(w1 u (hsub u hu)).2.1, (w1 u (hsub u hu)).2.2.1, (w1 u (hsub u hu)).2.2.2⟩)
    (fun u hu v hv huv => ha.mono (w1 u (hsub u hu)).1 (w1 v (hsub v hv)).1 huv)
    (localArc_continuousAt hpair.2.1) hpair.2.2 (incoming_window hb hd₂ w2) hfs.1 hS) hsw

/-- The receiver is the line from the right root. -/
theorem no_later_crossing_left (ha : Rides a η₁ ζ₁ τ₁) (hb : Rides b η₂ ζ₂ τ₂)
    (hp₁ : IsPathGood η₁ ζ₁ x₁) (hp₂ : IsPathGood η₂ ζ₂ x₂)
    (hN : ∀ s t : ℝ≥0, IsInteriorAvailableContact η₁ ζ₁ η₂ ζ₂ s t →
      ∃ s₀ t₀ : ℝ≥0, IsFirstContact η₁ ζ₁ η₂ ζ₂ s₀ t₀ ∧ CrossesFromRightAt η₁ ζ₁ s₀ η₂ ζ₂ t₀)
    {p q : ℝ × ℝ} (hp : p ∈ a.gateContacts b) (hq : q ∈ a.gateContacts b) (hpq : p.1 < q.1) :
    p.2 < q.2 ∧ ∀ e, ¬ a.crossesAt b q.1 q.2 e := by
  obtain ⟨hp1, hp1'⟩ := ha.gate_lt hp.1
  obtain ⟨hp2, hp2'⟩ := hb.gate_lt hp.2.1
  obtain ⟨hq1, hq1'⟩ := ha.gate_lt hq.1
  obtain ⟨hq2, hq2'⟩ := hb.gate_lt hq.2.1
  have i1 : p.1 ∈ Ico (0 : ℝ) 1 := ⟨hp1.1.le, hp1.2⟩
  have i2 : q.1 ∈ Ico (0 : ℝ) 1 := ⟨hq1.1.le, hq1.2⟩
  have i3 : p.2 ∈ Ico (0 : ℝ) 1 := ⟨hp2.1.le, hp2.2⟩
  have i4 : q.2 ∈ Ico (0 : ℝ) 1 := ⟨hq2.1.le, hq2.2⟩
  have e1 : η₁ (τ₁ p.1) = η₂ (τ₂ p.2) := by rw [← ha.pos _ i1, ← hb.pos _ i3]; exact hp.2.2
  have e2 : η₁ (τ₁ q.1) = η₂ (τ₂ q.2) := by rw [← ha.pos _ i2, ← hb.pos _ i4]; exact hq.2.2
  have m1 : η₁ (τ₁ p.1) ∈ H := by rw [← ha.pos _ i1]; exact gate_mem hp.1
  have m2 : η₁ (τ₁ q.1) ∈ H := by rw [← ha.pos _ i2]; exact gate_mem hq.1
  obtain ⟨s₀, t₀, hf, hC⟩ := hN _ _ ⟨hp1', hp2', e1, m1⟩
  have hle := hf.2.2.2 _ _ hp1'.le hp2'.le e1
  obtain ⟨D, φ, γ₁, γ₂, hA⟩ := exists_after hp₁ hp₂ hf ((ENNReal.coe_le_coe.2 hle.1).trans_lt hp1')
    ((ENNReal.coe_le_coe.2 hle.2).trans_lt hp2') hC
  have hlt : p.2 < q.2 := by
    by_contra! h
    have h1 := (hA.order hp₁.1 hp₂.1 hf hq1' hq2' hp1' hp2' m2 m1 e2 e1).2 ((hb.mono.le_iff_le i4 i3).2 h)
    exact absurd ((ha.mono.le_iff_le i2 i1).1 h1) (not_le.2 hpq)
  refine ⟨hlt, fun e hx => ?_⟩
  obtain ⟨hpair, f, hfs, hsw⟩ := hx
  obtain ⟨d₁, hd₁, w1⟩ := ride_window ha hq.1 hp1.1 hpq hle.1 (localArc_continuousAt hpair.1) (gate_mem hq.1)
  obtain ⟨d₂, hd₂, w2⟩ := ride_window hb hq.2.1 hp2.1 hlt hle.2 (localArc_continuousAt hpair.2.1)
    (gate_mem hq.2.1)
  obtain ⟨d₃, hd₃, w3⟩ := straight_of hfs hpair.1
  obtain ⟨-, hS, hc, -⟩ := w3 (min d₁ d₃) (lt_min hd₁ hd₃) (min_le_right _ _)
  have hsub : ∀ u ∈ Icc (q.1 - min d₁ d₃) (q.1 + min d₁ d₃), u ∈ Icc (q.1 - d₁) (q.1 + d₁) := fun u hu =>
    ⟨by linarith [hu.1, min_le_left d₁ d₃], by linarith [hu.2, min_le_left d₁ d₃]⟩
  exact no_switch_of_nonpos (hA.right (σ := τ₁) (τ := τ₂) (lt_min hd₁ hd₃) hc
    (fun u hu => ⟨(w1 u (hsub u hu)).2.1, (w1 u (hsub u hu)).2.2.1, (w1 u (hsub u hu)).2.2.2⟩)
    (fun u hu v hv huv => ha.mono (w1 u (hsub u hu)).1 (w1 v (hsub v hv)).1 huv)
    (localArc_continuousAt hpair.2.1) hpair.2.2 (incoming_window hb hd₂ w2) hfs.1 hS) hsw

theorem gate_offset (g : GatePair) (k : ℝ) (h : HField) :
    g.height k = (g.second k h).offset - (g.first k h).offset := by
  show (g.α - g.β) * chi k = -g.β * chi k - -g.α * chi k
  ring

/-- **The facts about two gate lines.** -/
theorem ae_gateFacts {k : ℝ} (hk : flowing k) {g : GatePair} (hg : g.valid k) :
    ∀ᵐ h ∂g.steps.law, GateFacts k g h := by
  obtain ⟨hv, hxy, hfa, hfb⟩ := id hg
  have hP := prob_steps hk hv
  have hgff := gff_law hv
  obtain ⟨-, -, hχ⟩ := critical_gap hk
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := g.x) (θ := g.α) hgff
  obtain ⟨Δ, ξ, hG⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := g.y) (θ := g.β) hgff
  have fF := line_facts hk hv (ready_of_free hk.1 hv hfa) hF
  have fG := line_facts hk hv (ready_of_free hk.1 hv hfb) hG
  have pF := Restart.ae_isPathGood_of_isFlowLine Theorem15.aux25Statement.{0} hk.1 hk.2 hF
  have pG := Restart.ae_isPathGood_of_isFlowLine Theorem15.aux25Statement.{0} hk.1 hk.2 hG
  have hpos : ∀ᵐ h ∂g.steps.law, ∀ e : Side, g.ordered k e →
      (g.first k h).gateOrder (g.second k h) k e (g.height k) (fun _ => ∅) :=
    have : Finite Side := Finite.of_injective (fun e : Side => e = Side.left) fun a b h => by
      cases a <;> cases b <;> simp_all
    ae_all_iff.2 fun e => eventually_imp_distrib_left.2 fun he => gate_order hk he _ fun _ => isClosed_empty
  have hZ : ∀ᵐ h ∂g.steps.law, g.α = g.β → ∀ s t : ℝ≥0,
      IsInteriorAvailableContact (Γ h) (ζ h) (Δ h) (ξ h) s t →
        AgreeAsCurvesAfter (Γ h) (ζ h) s (Δ h) (ξ h) t := by
    refine eventually_imp_distrib_left.2 fun h1 => ?_
    rw [← h1] at hG
    rcases le_total g.y g.x with h2 | h2
    · exact Seal.Final.IsFlowLine_merges hk.1 hk.2 hv h2 hgff hF hG
    · filter_upwards [Seal.Final.IsFlowLine_merges hk.1 hk.2 hv h2 hgff hG hF] with h h3 s t hst
      exact agree_symm (h3 t s ⟨hst.2.1, hst.1, hst.2.2.1.symm, hst.2.2.1 ▸ hst.2.2.2⟩)
  have hR := eventually_imp_distrib_left.2 fun h1 : g.x < g.y ∧ g.α < g.β ∧ g.β < g.α + π =>
    (AuditFix.strongCrossStatement_holds.{0} hk.1 hk.2 _ _ hv h1.1 h1.2.1 h1.2.2 hgff hG hF).1
  have hL := eventually_imp_distrib_left.2 fun h1 : g.y < g.x ∧ g.β < g.α ∧ g.α < g.β + π =>
    (AuditFix.strongCrossStatement_holds.{0} hk.1 hk.2 _ _ hv h1.1 h1.2.1 h1.2.2 hgff hF hG).1
  filter_upwards [fF, fG, pF, pG, hpos, hZ, hR, hL, Restart.RetEnd.ae_flowLine_end_real hG] with h h1 h2 p1 p2 h3 h4 h5 h6 h7
  obtain ⟨⟨τ, ha⟩, a0, aim⟩ := h1
  obtain ⟨⟨ρ, hb⟩, b0, bim⟩ := h2
  have ha' : Rides (g.first k h) (Γ h) (ζ h) τ := ha
  have hb' : Rides (g.second k h) (Δ h) (ξ h) ρ := hb
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hzero : g.height k = 0 → ∀ p ∈ (g.first k h).gateContacts (g.second k h),
      ∀ q ∈ (g.first k h).gateContacts (g.second k h), p.1 < q.1 → p.2 < q.2 ∧
        (g.first k h).sameIn (g.second k h) q.1 q.2 := by
    intro h8 p hp q hq hpq
    have h9 : g.α = g.β := by
      rcases mul_eq_zero.1 h8 with h | h
      · linarith
      · exact absurd h hχ.ne'
    exact merge_later ha' hb' p2.1 h7 (h4 h9) hp hq hpq
  have hneg : ∀ e : Side, 0 < e.sign * (g.y - g.x) → -π * chi k < e.sign * g.height k →
      e.sign * g.height k < 0 → ∀ p ∈ (g.first k h).gateContacts (g.second k h),
        ∀ q ∈ (g.first k h).gateContacts (g.second k h), p.1 < q.1 →
          p.2 < q.2 ∧ ∀ e' : Side, ¬ (g.first k h).crossesAt (g.second k h) q.1 q.2 e' := by
    intro e he hlow hup p hp q hq hpq
    unfold GatePair.height at hlow hup
    cases e with
    | left =>
      rw [sign_left] at he hlow hup
      refine no_later_crossing_left ha' hb' p1 p2 (fun s t hst => ?_) hp hq hpq
      obtain ⟨s₀, t₀, h8, h9, -⟩ := h6 ⟨by linarith, by nlinarith, by nlinarith⟩ s t hst
      exact ⟨s₀, t₀, h8, h9⟩
    | right =>
      rw [sign_right] at he hlow hup
      refine no_later_crossing_right ha' hb' p2 p1 (fun s t hst => ?_) hp hq hpq
      obtain ⟨s₀, t₀, h8, h9, -⟩ := h5 ⟨by linarith, by nlinarith, by nlinarith⟩ s t hst
      exact ⟨s₀, t₀, h8, h9⟩
  refine ⟨⟨⟨_, _, _, ha'⟩, ?_, fun u hu => ?_⟩, ⟨⟨_, _, _, hb'⟩, ?_, fun u hu => ?_⟩, fun e he hlow => ?_,
    fun e he p hp => ?_, fun h8 p hp q hq hpq => (hzero h8 p hp q hq hpq).2,
    fun e he hlow hup p hp q hq hpq => (hneg e he hlow hup p hp q hq hpq).2⟩
  · rw [ha'.pos 0 h0, ha'.zero, a0]
  · rw [ha'.pos u hu]; exact aim _ (ha'.lt u hu).le
  · rw [hb'.pos 0 h0, hb'.zero, b0]
  · rw [hb'.pos u hu]; exact bim _ (hb'.lt u hu).le
  · rcases lt_trichotomy (e.sign * g.height k) 0 with h8 | h8 | h8
    · exact order_of_lt hb' fun p hp q hq hpq => (hneg e he hlow h8 p hp q hq hpq).1
    · have h9 := (mul_eq_zero.1 h8).resolve_left (sign_ne e)
      exact order_of_lt hb' fun p hp q hq hpq => (hzero h9 p hp q hq hpq).1
    · exact fun p hp q hq => (h3 e ⟨hg, he, h8⟩ p hp).2.2.2.1 q hq
  · obtain ⟨h8, h9, h10, -⟩ := h3 e he p hp
    exact ⟨h8, h9, h10⟩

end IGBlueprint.Lib.N27_5Fin
