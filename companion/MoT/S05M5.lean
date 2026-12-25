import MoT.S05M5D
import MoT.S05M5F
import MoT.S05M4
import MoT.S04J0C

/-!
# 5.M5: a chain of beads as a record (text 07-charts 138-163)

`record` = 5.M5a, `record_borel` = 5.M5b, `prefix_borel` = 5.M5c, `S05M5.record_borel`, `S05M5.prefix_ae`.

The proof of 5.M5b comes first. Each bead has a Borel normal form which is exactly invariant under dilations (`nf`, part B: average over all charts), and the record of a chain of
surfaces is a formula in normal forms and prefix sums (`recd`, part C), exactly invariant under a change of labels and enumeration; so it is Borel on the quotient, and it is right on a Borel set
`Neat` of chains (part E). Almost every chain is in this set (part D). 5.M5a: this record exists, and any other record satisfies the same formula (`record_eq`).

Statements of other prefixes used: 5.M4b (`S05M4.bead_gauge`), 4.C1b (`S04C1.tails`), 4.C2a (`S04J0.labels_sizes_sums_of`), 4.L5 (`S04L5.two_ends`), 3.A4, 3.S2, 3.A2 (`S08L.good_area`, `good_edge`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M5

theorem ae_fit_all {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {n : ℕ} (μ : Measure (Fin n → Curve)) : ∀ᵐ r ∂rawDecorated γ W μ, Fit γ r :=
  ae_fit @S05M4.bead_gauge @S04C1.tails (S04J0.labels_sizes_sums_of @S03A2M.choice_borel @S04C1.tails) hγ hW μ

/-- **5.M5a, the record** (07-charts 138 to 150): almost every decorated chain has exactly one record. -/
theorem record : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {n : ℕ} (μ : Measure (Fin n → Curve)),
    ∀ᵐ r ∂rawDecorated γ W μ, ∃! s : RawChain (Dec hWin n), beads γ s = beads γ r ∧ MoT.Anc.IsRecord γ (forget s) := by
  intro γ W hγ hW n μ
  filter_upwards [ae_fit_all hγ hW μ] with r hr
  obtain ⟨h1, h2⟩ := psi_spec hr.neat
  exact ⟨_, ⟨h1, h2⟩, fun s hs => (record_eq hr hs.1 hs.2).trans (record_eq hr h1 h2).symm⟩

/-- **5.M5b, the record is a Borel function of the chain** (a quotient). -/
theorem record_borel : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {n : ℕ} (μ : Measure (Fin n → Curve)),
    ∃ Ψ : Chain (DBead γ n) → RawChain (Dec hWin n), Measurable Ψ ∧
      ∀ᵐ c ∂(rawDecorated γ W μ).map (beads γ), beads γ (Ψ c) = c ∧ MoT.Anc.IsRecord γ (forget (Ψ c)) := by
  intro γ W hγ hW n μ
  refine ⟨Psi γ, measurable_psi, ?_⟩
  have h : ∀ᵐ c ∂(rawDecorated γ W μ).map (beads γ), c ∈ Neat γ n :=
    (ae_map_iff (measurable_beads γ n).aemeasurable measurableSet_neat).2 ((ae_fit_all hγ hW μ).mono fun r hr => hr.neat)
  exact h.mono fun c hc => psi_spec hc

/-- **5.M5c, prefix lengths are Borel** (07-charts 150 to 153). -/
theorem prefix_borel : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {n : ℕ} (μ : Measure (Fin n → Curve)) (s : Side) (i : ℕ),
    AEMeasurable (fun r => (MoT.Anc.prefixLen γ (forget r) s i, MoT.Anc.endLen γ (forget r) s i)) (rawDecorated γ W μ) := prefix_ae

end MoT.S05M5
