import IGBlueprint.Lib.N27_4FinOrder
import IGBlueprint.Lib.N79_1CloChg

/-!
# Step 1b of 79.1, `BaseStep`: the order of two lines of one half-plane field

`ae_order`: Theorem 1.5 (i) of IG I. If `x₂ ≤ x₁` and `θ₁ < θ₂`, the line from `x₂` stays on the closed left side of the line from `x₁`. Both lines are
completed to proper curves, after any time before the end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1RulBas

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Supp9B
open IGBlueprint.Lib.N27_4Fin (gff_law line_facts Rides)

/-- Up to the time `a` the curve `L` runs along the proper curve `γ` from the real point `x`. -/
def Fits (L : Curve) (x a : ℝ) (γ : ℝ≥0 → ℂ) : Prop :=
  IsProperCurve γ ∧ γ 0 = (x : ℂ) ∧ ∃ τ : ℝ → ℝ≥0, StrictMonoOn τ (Ico 0 1) ∧ ∀ t ∈ Icc (0:ℝ) a, value (L.run t) = γ (τ t)

theorem fits_of {k θ x a : ℝ} {L : Curve} {Γ γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {τ : ℝ → ℝ≥0} (hR : Rides (boundaryPassage k θ L) Γ ζ τ) (h0 : Γ 0 = x)
    (ha : a ∈ Ico (0:ℝ) 1) (h : IsProperCompletion Γ (τ a) γ) : Fits L x a γ := by
  refine ⟨isProperCurve_of_isProperCompletion h, by rw [h.2.2.2.2 0 zero_le, h0], τ, hR.mono, fun t ht => ?_⟩
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1, ht.2.trans_lt ha.2⟩
  rw [h.2.2.2.2 _ ((hR.mono.le_iff_le ht' ha).2 ht.2)]
  exact hR.pos t ht'

variable {k : ℝ} {b : Steps} {x₁ x₂ θ₁ θ₂ : ℝ}

/-- **The order of two lines.** -/
theorem ae_order (hk : flowing k) (hb : b.valid) (hx : x₂ ≤ x₁) (hθ : θ₁ < θ₂) (h1 : (b.word k x₁ θ₁).ready) (h2 : (b.word k x₂ θ₂).ready) :
    ∀ᵐ g ∂b.law, ∀ a ∈ Ico (0:ℝ) 1, ∃ γ₁ γ₂, Fits (b.line k x₁ θ₁ g) x₁ a γ₁ ∧ Fits (b.line k x₂ θ₂ g) x₂ a γ₂ ∧ range γ₂ ⊆ closedLeftSide γ₁ := by
  have := HalfDiscLine.prob_steps hb
  obtain ⟨Γ₁, ζ₁, hF₁⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x₁) (θ := θ₁) (gff_law hb)
  obtain ⟨Γ₂, ζ₂, hF₂⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x₂) (θ := θ₂) (gff_law hb)
  have ho := (Seal.Final.IsFlowLine_stays_right_of_lt hk.1 hk.2 hb hx hθ (gff_law hb) hF₁ hF₂).1
  filter_upwards [ho, line_facts hk hb h1 hF₁, line_facts hk hb h2 hF₂] with g g1 g2 g3 a ha
  obtain ⟨⟨τ₁, r1⟩, s1, -⟩ := g2
  obtain ⟨⟨τ₂, r2⟩, s2, -⟩ := g3
  obtain ⟨γ₁, γ₂, c1, c2, c3⟩ := g1 (τ₁ a) (τ₂ a) (r1.lt a ha) (r2.lt a ha)
  exact ⟨γ₁, γ₂, fits_of r1 s1 ha c1, fits_of r2 s2 ha c2, c3⟩

/-- One line alone. -/
theorem ae_single (hk : flowing k) (hb : b.valid) (h1 : (b.word k x₁ θ₁).ready) :
    ∀ᵐ g ∂b.law, ∀ a ∈ Ico (0:ℝ) 1, ∃ γ₁, Fits (b.line k x₁ θ₁ g) x₁ a γ₁ := by
  obtain ⟨c1, c2⟩ := (N79_1Clo.ready_iff_lims hk.1 hb x₁ θ₁).1 h1
  have hχ : 0 < chi k := N43_1Fin.chi_pos hk
  obtain ⟨θ, e1, e2⟩ := exists_between (show θ₁ < (lam k - N5_2Fin.limL b.value x₁) / chi k by rw [lt_div_iff₀ hχ]; linarith)
  rw [lt_div_iff₀ hχ] at e2
  have h2 : (b.word k x₁ θ).ready := (N79_1Clo.ready_iff_lims hk.1 hb x₁ θ).2 ⟨by linarith, by nlinarith⟩
  filter_upwards [ae_order hk hb le_rfl e1 h1 h2] with g hg a ha
  obtain ⟨γ₁, -, h, -⟩ := hg a ha
  exact ⟨γ₁, h⟩

end IGBlueprint.Lib.N79_1RulBas
