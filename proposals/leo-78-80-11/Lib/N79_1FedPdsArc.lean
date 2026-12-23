import IGBlueprint.Lib.N79_1FedPdsSet
import IGBlueprint.Lib.N79_1FedRwfPts
import IGBlueprint.Lib.N27_4FinOrder

/-!
# `StayRule` of node 79.1: two lines of different angles have no common arc

`ordered_apart`: if the line of the larger angle starts on the left or at the same point, this is Theorem 1.5 (i) of IG I with Lemma W0b.
`WideArc`: the line of the larger angle starts on the right and the difference of the angles is a number of whole turns.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N79_1FedPds

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N79_1FedPsd (flat flatLine)
open IGBlueprint.Lib.N79_1FedRwf (Apart)
open IGBlueprint.Lib.N79_1FedRwl (flat_valid)
open IGBlueprint.Lib.N27_4Fin (Rides gff_law)

variable {q v : ℝ}

/-- **FALSE for `n = 1` and `q > 2` (argument on paper).** The line of the larger angle starts on the right, the gap is `n ≥ 1` whole turns, and the text says that the two
lines have no common arc. For `n = 1` they can merge: after they have turned towards each other their directions differ by `2π`, which is the gap. Do not try to prove this text. -/
def WideArc : Prop := ∀ q : ℝ, flowing q → ∀ (v x₁ x₂ θ : ℝ) (n : ℕ), x₂ < x₁ → 1 ≤ n → ((flat v).word q x₁ (θ + n * (2 * π))).ready → ((flat v).word q x₂ θ).ready →
  ∀ᵐ h ∂(flat v).law, Apart ((flat v).line q x₁ (θ + n * (2 * π)) h) ((flat v).line q x₂ θ h) ∧ Apart ((flat v).line q x₂ θ h) ((flat v).line q x₁ (θ + n * (2 * π)) h)

/-- A common arc of two curves which end at the pole is a common arc of the two paths. -/
theorem apart_of {k θ θ' : ℝ} {L M : Curve} {Γ Δ : ℝ≥0 → ℂ} {ζ ξ : ℝ≥0∞} {τ ρ : ℝ → ℝ≥0} (hL : L.Simple) (hL1 : L.run 1 = pole) (hM1 : M.run 1 = pole)
    (rL : Rides (boundaryPassage k θ L) Γ ζ τ) (rM : Rides (boundaryPassage k θ' M) Δ ξ ρ)
    (H : ∀ a c : ℝ≥0, (a : ℝ≥0∞) < ζ → (c : ℝ≥0∞) < ξ → ¬ Supp9.HasCommonOpenSubarc Γ a Δ c) : Apart L M := by
  intro u w hu huw hw
  by_contra hn
  push Not at hn
  obtain ⟨a, ha, ha'⟩ := exists_between huw
  obtain ⟨b, hb, hb'⟩ := exists_between ha'
  have ia : a ∈ Ico (0:ℝ) 1 := ⟨hu.trans ha.le, ha'.trans_le hw⟩
  have ib : b ∈ Ico (0:ℝ) 1 := ⟨ia.1.trans hb.le, hb'.trans_le hw⟩
  have cL := N17_2Window.continuous_run L
  have cM := N17_2Window.continuous_run M
  have hK : IsClosed (L.run '' Icc a b) := (isCompact_Icc.image cL).isClosed
  have hP : IsCompact (Icc (0:ℝ) 1 ∩ M.run ⁻¹' (L.run '' Icc a b)) := isCompact_Icc.inter_right (hK.preimage cM)
  obtain ⟨s₁, hs₁, e₁⟩ := hn a ⟨ha, ha'⟩
  obtain ⟨s₀, ⟨i0, x, hx, ex⟩, hmax⟩ := hP.exists_isGreatest ⟨s₁, hs₁, a, ⟨le_rfl, hb.le⟩, e₁.symm⟩
  have j0 : s₀ ∈ Ico (0:ℝ) 1 := ⟨i0.1, i0.2.lt_of_ne fun h => by
    rw [h, hM1, ← hL1] at ex
    exact absurd (hL ⟨ia.1.trans hx.1, hx.2.trans ib.2.le⟩ ⟨zero_le_one, le_rfl⟩ ex) (hx.2.trans_lt ib.2).ne⟩
  refine H (τ b) (ρ s₀) (rL.lt b ib) (rM.lt s₀ j0) ⟨τ a, τ b, rL.mono ia ib hb, le_rfl, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨y, hy, rfl⟩ := rL.surj t ((ENNReal.coe_lt_coe.2 ht.2).trans (rL.lt b ib))
  have h1 : a < y := (rL.mono.lt_iff_lt ia hy).1 ht.1
  have h2 : y < b := (rL.mono.lt_iff_lt hy ib).1 ht.2
  obtain ⟨s, hs, es⟩ := hn y ⟨ha.trans h1, h2.trans hb'⟩
  have hs0 : s ≤ s₀ := hmax ⟨hs, y, ⟨h1.le, h2.le⟩, es.symm⟩
  have js : s ∈ Ico (0:ℝ) 1 := ⟨hs.1, hs0.trans_lt j0.2⟩
  refine ⟨ρ s, ⟨zero_le, rM.mono.monotoneOn js j0 hs0⟩, ?_⟩
  rw [← rL.pos y hy, ← rM.pos s js]
  exact congrArg value es

/-- One line of constant data: a simple curve in the closed half-plane, up to the pole. -/
theorem flat_facts (hq : flowing q) {x θ : ℝ} (hr : ((flat v).word q x θ).ready) : |v + θ * chi q| < lam q ∧ ∀ᵐ h ∂(flat v).law,
    ((flat v).line q x θ h).Simple ∧ ((flat v).line q x θ h).run 1 = pole ∧ ((flat v).line q x θ h).start = pt (x : ℂ) ∧ ((flat v).line q x θ h).trace ⊆ closure half := by
  have hv := flat_valid v
  have hθ : |v + θ * chi q| < lam q := by
    obtain ⟨h1, h2⟩ := (N79_1Clo.ready_iff_lims hq.1 hv x θ).1 hr
    rw [show N5_2Fin.limL (flat v).value x = v from N5_2Fin.limL_eq (Eventually.of_forall fun _ => rfl)] at h1
    rw [show N5_2Fin.limR (flat v).value x = v from N5_2Fin.limR_eq (Eventually.of_forall fun _ => rfl)] at h2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨hθ, ?_⟩
  obtain ⟨η, ζ, -, h1⟩ := N79_1Cov.line_facts hq hv hr
  filter_upwards [h1, N79_1Clo.line_geom hq hv hr] with h h1 h2
  refine ⟨h2.1, h1.2.2.2.1.resolve_right ?_, h2.2⟩
  rintro ⟨y, -, hy⟩
  exact hy ⟨v, hθ, Eventually.of_forall fun _ => rfl⟩

/-- **The ordered case.** -/
theorem ordered_apart (hq : flowing q) {x₁ x₂ θ₁ θ₂ : ℝ} (hx : x₂ ≤ x₁) (hθ : θ₁ < θ₂) (h1 : ((flat v).word q x₁ θ₁).ready) (h2 : ((flat v).word q x₂ θ₂).ready) :
    ∀ᵐ h ∂(flat v).law, Apart ((flat v).line q x₁ θ₁ h) ((flat v).line q x₂ θ₂ h) ∧ Apart ((flat v).line q x₂ θ₂ h) ((flat v).line q x₁ θ₁ h) := by
  have hv := flat_valid v
  have := HalfDiscLine.prob_steps hv
  have hg := gff_law hv
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hq.1 hv (x := x₁) (θ := θ₁) hg
  obtain ⟨Δ, ξ, hG⟩ := N7_1L.exists_isFlowLine_pos hq.1 hv (x := x₂) (θ := θ₂) hg
  filter_upwards [(Seal.Final.IsFlowLine_stays_right_of_lt hq.1 hq.2 hv hx hθ hg hF hG).1,
    AuditFix.Cross.w0bStatement_zero_closed q hq.1 hq.2 _ _ hv _ _ _ _ hx hθ _ _ hg _ _ _ _ hF hG,
    N27_4Fin.line_facts hq hv h1 hF, N27_4Fin.line_facts hq hv h2 hG, (flat_facts hq h1).2, (flat_facts hq h2).2] with h a1 a2 a3 a4 a5 a6
  have a7 := AuditFix.Cross.noArcStrict_of_ordered (γ₁ := Δ h) (γ₂ := Γ h) a1 a2
  obtain ⟨⟨τ, b1⟩, -⟩ := a3
  obtain ⟨⟨ρ, b2⟩, -⟩ := a4
  exact ⟨apart_of a5.1 a5.2.1 a6.2.1 b1 b2 fun a c ha hc => (a7 a c ha hc).1, apart_of a6.1 a6.2.1 a5.2.1 b2 b1 fun a c ha hc => (a7 c a hc ha).2⟩

end IGBlueprint.Lib.N79_1FedPds
