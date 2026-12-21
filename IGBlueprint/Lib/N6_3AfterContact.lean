import IGBlueprint.Lib.N5_2G

/-!
# Node 6.3: the second line after a contact with an infinite first line

IG.tex 2401-2403: "IG I, Theorem 1.5(ii) gives merger to infinity since the common suffix misses
`I` and all later landings are legal for `B`."

The merger statement of node 5.2 (`N5_2.ae_agree`) gives, at every contact, an order isomorphism
between the later parts of the two Loewner curves (`AgreeAsCurvesAfter`). When the first line has
infinite lifetime, every later point of the second line, up to its own lifetime, is a later point
of the first line. Whether the second line is killed does not matter.

* **`after_contact`**: after a contact `η₁ s = η₂ t`, every point `η₂ σ` with `t ≤ σ ≤ ζ₂` equals
  `η₁ σ'` for some `σ' ≥ s`.
* `exists_first_time`: a point reached by a regular Loewner curve has a first time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3AfterContact
open IGBlueprint IGBlueprint.Lib

/-- **After a contact the second line runs inside the first.** -/
theorem after_contact {η₁ η₂ : ℝ≥0 → ℂ} {ζ₂ : ℝ≥0∞} {s t : ℝ≥0}
    (hag : InteractingSLE.AgreeAsCurvesAfter η₁ ⊤ s η₂ ζ₂ t) {σ : ℝ≥0}
    (hσ : (σ : ℝ≥0∞) ≤ ζ₂) (htσ : t ≤ σ) :
    ∃ σ' : ℝ≥0, s ≤ σ' ∧ η₂ σ = η₁ σ' := by
  obtain ⟨a, c, -, -, hc₀, -, hac, e, he⟩ := hag
  have hσc : (σ : ℝ≥0∞) ≤ c := by
    rcases hac with ha | hc'
    · rw [N5_2.top_of_iso e ha hc₀]
      exact le_top
    · rw [hc']
      exact hσ
  obtain ⟨⟨σ', hσ'1, hσ'2⟩, hσ'⟩ := e.surjective ⟨σ, htσ, hσc⟩
  refine ⟨σ', hσ'1, ?_⟩
  have h := he ⟨σ', hσ'1, hσ'2⟩
  rw [hσ'] at h
  exact h

/-- **A first time.** A point reached by a regular Loewner curve within its lifetime is reached
at a first time. -/
theorem exists_first_time {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : N5_2.Regular η ζ) {z : ℂ}
    (hz : ∃ τ : ℝ≥0, (τ : ℝ≥0∞) ≤ ζ ∧ η τ = z) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ∧ η t = z ∧ ∀ τ : ℝ≥0, (τ : ℝ≥0∞) ≤ ζ → η τ = z → t ≤ τ := by
  set T : Set ℝ≥0 := {τ | (τ : ℝ≥0∞) ≤ ζ ∧ η τ = z} with hT
  have hne : T.Nonempty := hz
  have hD : IsClosed {τ : ℝ≥0 | (τ : ℝ≥0∞) ≤ ζ} :=
    isClosed_le ENNReal.continuous_coe continuous_const
  have hTc : IsClosed T := hr.1.preimage_isClosed_of_isClosed hD isClosed_singleton
  have hbdd : BddBelow T := ⟨0, fun τ _ => by positivity⟩
  have hmem := hTc.csInf_mem hne hbdd
  exact ⟨sInf T, hmem.1, hmem.2, fun τ hτ hτz => csInf_le hbdd ⟨hτ, hτz⟩⟩

end IGBlueprint.Lib.N6_3AfterContact
