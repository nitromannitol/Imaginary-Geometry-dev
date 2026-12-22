import IGBlueprint.Lib.N27_3FinPairDef

/-!
# Node 27.3, piece K5: the almost sure facts about the two lines of a gate pair

`RefFacts k g h`: the two passages of the gate pair ride on two paths; at an interior contact which the
second path has not met before (also a little beyond the contact on the first path) either the reference
outcome `Ref` holds, or the second path does not arrive from its own side. `ae_refFacts`: almost surely,
from `ae_ref_right`, `ae_ref_left`, `LateGap` and its mirror image `late_left`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K5

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_4Fin
open IGBlueprint.Lib.N27_5Fin (GateFacts ae_gateFacts)
open InteractingSLE
open InteractingSLE.LP (reflectC)

/-- **No arrival from the left with a gap of at least a half turn**, by reflection. -/
theorem late_left {k : ℝ} (hE : LateGap k) {b : ℝ → ℝ} {J : Finset ℝ}
    (hb : IsPiecewiseConstantBoundaryData b J) {x₁ x₂ θ₁ θ₂ : ℝ} (hx : x₁ < x₂) (hθ : θ₁ + π ≤ θ₂)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens} (hh : IsGFFWithBoundaryData P h b J)
    {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}
    (hη₁ : IsFlowLine k b J x₁ θ₁ P h η₁ ζ₁) (hη₂ : IsFlowLine k b J x₂ θ₂ P h η₂ ζ₂) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, IsInteriorAvailableContact (η₁ ω) (ζ₁ ω) (η₂ ω) (ζ₂ ω) s t →
      (∃ T > t, ∀ s' < s, ∀ t' ≤ T, η₁ ω s' ≠ η₂ ω t') →
      ∀ (f : Flattening) (d : ℝ), PairLift univ f.F f.L → Straight f.F (realTime (η₂ ω)) t d →
        ¬ ∀ᶠ v in 𝓝[<] (s : ℝ), 0 < (f.F (realTime (η₁ ω) v)).im := by
  have key := hE (Sec7.FlowReflect.isPiecewiseConstantBoundaryData_reflData hb)
    (x₁ := -x₁) (x₂ := -x₂) (θ₁ := -θ₁) (θ₂ := -θ₂) (by linarith) (by linarith)
    (Sec7.FlowReflect.IsGFFWithBoundaryData.reflect hh) (Sec7.FlowReflect.IsFlowLine.reflect hb hη₁)
    (Sec7.FlowReflect.IsFlowLine.reflect hb hη₂)
  filter_upwards [key] with ω hω s t hc hm f d hf hS hev
  obtain ⟨T, hT, hm⟩ := hm
  obtain ⟨L', hL⟩ := pairLift_reflH hf
  have he : ∀ z : ℂ, reflH f.F (reflectC z) = star (f.F z) := fun z => by
    rw [reflH_apply, LP.reflectC_reflectC]
  refine hω s t ⟨hc.1, hc.2.1, congrArg reflectC hc.2.2.1, LP.reflectC_mem_H_iff.2 hc.2.2.2⟩
    ⟨T, hT, fun s' hs' t' ht' h1 => hm s' hs' t' ht' (reflectC_inj h1)⟩ ⟨reflH f.F, L'⟩ d hL
    ⟨hS.pos, ?_, fun u hu v hv huv => ?_, fun u hu => ?_⟩ ?_
  · show reflH f.F (reflectC (realTime (η₂ ω) t)) = 0
    rw [he, hS.zero, star_zero]
  · show (reflH f.F (reflectC (realTime (η₂ ω) u))).re < (reflH f.F (reflectC (realTime (η₂ ω) v))).re
    rw [he, he]
    simpa using hS.mono hu hv huv
  · show (reflH f.F (reflectC (realTime (η₂ ω) u))).im = 0
    rw [he]
    simpa using hS.real u hu
  · filter_upwards [hev] with v hv
    show (reflH f.F (reflectC (realTime (η₁ ω) v))).im < 0
    rw [he]
    simpa using hv

/-- The facts about the two lines of a gate pair which decide a first contact. -/
def RefFacts (k : ℝ) (g : GatePair) (h : HField) : Prop :=
  ∃ (Γ Δ : ℝ≥0 → ℂ) (ζ ξ : ℝ≥0∞) (ρ ρ' : ℝ → ℝ≥0), Rides (g.first k h) Γ ζ ρ ∧ Rides (g.second k h) Δ ξ ρ' ∧
    ∀ e : Side, 0 < e.sign * (g.y - g.x) → ∀ s t : ℝ≥0, IsInteriorAvailableContact Δ ξ Γ ζ s t →
      (∃ T > t, ∀ s' < s, ∀ t' ≤ T, Δ s' ≠ Γ t') →
      (∀ t₁ > (t : ℝ), ∀ s₁ > (s : ℝ),
        Ref k (realTime Γ) (realTime Δ) t t₁ s s₁ e (e.sign * g.height k)) ∨
      ∀ (f : Flattening) (d : ℝ), PairLift univ f.F f.L → Straight f.F (realTime Γ) t d →
        ¬ ∀ᶠ v in 𝓝[<] (s : ℝ), 0 < -e.sign * (f.F (realTime Δ v)).im

/-- **The facts hold almost surely.** -/
theorem ae_refFacts {k : ℝ} (hk : flowing k) (hE : LateGap k) {g : GatePair} (hg : g.valid k) :
    ∀ᵐ h ∂g.steps.law, RefFacts k g h := by
  obtain ⟨hv, hxy, hfa, hfb⟩ := id hg
  have hP := prob_steps hk hv
  have hgff := gff_law hv
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := g.x) (θ := g.α) hgff
  obtain ⟨Δ, ξ, hG⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := g.y) (θ := g.β) hgff
  have fF := line_facts hk hv (ready_of_free hk.1 hv hfa) hF
  have fG := line_facts hk hv (ready_of_free hk.1 hv hfb) hG
  have r1 := eventually_imp_distrib_left.2 fun h1 : g.x < g.y ∧ g.β < g.α + π =>
    ae_ref_right hk hv h1.1 h1.2 hgff hG hF
  have r2 := eventually_imp_distrib_left.2 fun h1 : g.x < g.y ∧ g.α + π ≤ g.β =>
    hE hv h1.1 h1.2 hgff hG hF
  have l1 := eventually_imp_distrib_left.2 fun h1 : g.y < g.x ∧ g.α < g.β + π =>
    ae_ref_left hk hv h1.1 h1.2 hgff hG hF
  have l2 := eventually_imp_distrib_left.2 fun h1 : g.y < g.x ∧ g.β + π ≤ g.α =>
    late_left hE hv h1.1 h1.2 hgff hG hF
  filter_upwards [fF, fG, r1, r2, l1, l2] with h h1 h2 r1 r2 l1 l2
  obtain ⟨⟨ρ, ha⟩, -⟩ := h1
  obtain ⟨⟨ρ', hb⟩, -⟩ := h2
  refine ⟨Γ h, Δ h, ζ h, ξ h, ρ, ρ', ha, hb, fun e he s t hc hm => ?_⟩
  have hm' : ∀ s' < s, ∀ t' ≤ t, Δ h s' ≠ Γ h t' := by
    obtain ⟨T, hT, hm⟩ := hm
    exact fun s' hs' t' ht' => hm s' hs' t' (ht'.trans (le_of_lt hT))
  cases e with
  | left =>
    rw [sign_left] at he ⊢
    have hx : g.y < g.x := by linarith
    rcases lt_or_ge g.α (g.β + π) with h3 | h3
    · refine Or.inl fun t₁ ht₁ s₁ hs₁ => ?_
      have h4 := l1 ⟨hx, h3⟩ s t hc hm' t₁ ht₁ s₁ hs₁
      rwa [show (g.β - g.α) * chi k = -1 * g.height k by unfold GatePair.height; ring] at h4
    · refine Or.inr fun f d hf hS hev => l2 ⟨hx, h3⟩ s t hc hm f d hf hS ?_
      filter_upwards [hev] with v hv
      linarith
  | right =>
    rw [sign_right] at he ⊢
    have hx : g.x < g.y := by linarith
    rcases lt_or_ge g.β (g.α + π) with h3 | h3
    · refine Or.inl fun t₁ ht₁ s₁ hs₁ => ?_
      have h4 := r1 ⟨hx, h3⟩ s t hc hm' t₁ ht₁ s₁ hs₁
      rwa [show (g.α - g.β) * chi k = 1 * g.height k by unfold GatePair.height; ring] at h4
    · refine Or.inr fun f d hf hS hev => r2 ⟨hx, h3⟩ s t hc hm f d hf hS ?_
      filter_upwards [hev] with v hv
      linarith

/-- The test set of the gate pair. -/
def tests (k : ℝ) (g : GatePair) : Set HField := {h | GateFacts k g h ∧ RefFacts k g h}

theorem typical_tests {k : ℝ} (hk : flowing k) (hE : LateGap k) : Typical k (tests k) := fun _ hg =>
  (ae_gateFacts hk hg).and (ae_refFacts hk hE hg)

end IGBlueprint.Lib.N27_3K5
