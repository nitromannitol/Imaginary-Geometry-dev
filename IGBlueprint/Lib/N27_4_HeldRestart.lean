import IGBlueprint.Lib.N23_1HarmonicRestart

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_4

/-- A null set for the law of countably many restarted readings is avoided by the
actual observable. The restarts are chosen separately on each receiver fiber, so no
joint measurability of the parameter spaces or exceptional sets is needed. -/
theorem held_restart_null {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Y] [MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P] {A : Ω → X} {B : Ω → Y}
    {κ : X → Measure Y} (hκ : Given P A B κ)
    {G : Set (X × Y)} (hG : MeasurableSet G)
    {obs : X × Y → Z} (hobs : Measurable obs)
    {L : Measure Z} {S : Set Z} (hS : MeasurableSet S) (h0 : L S = 0)
    (hcuts : ∀ᵐ a ∂P.map A, ∃ (D : ℕ → Set Y) (r : ℕ → Y → Z),
      (∀ n, MeasurableSet (D n) ∧ AEMeasurable (r n) ((κ a).restrict (D n)) ∧
        ((κ a).restrict (D n)).map (r n) ≪ L) ∧
      ∀ᵐ y ∂κ a, (a,y) ∈ G → ∃ n, y ∈ D n ∧ obs (a,y) = r n y) :
    ∀ᵐ ω ∂P, (A ω,B ω) ∈ G → obs (A ω,B ω) ∉ S := by
  set E : Set (X × Y) := {x | x ∈ G → obs x ∉ S} with hEdef
  have hE : MeasurableSet E := by
    have : E = Gᶜ ∪ (obs ⁻¹' S)ᶜ := by
      ext x
      simp only [hEdef, mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage,
        imp_iff_not_or]
    rw [this]
    exact hG.compl.union (hobs hS).compl
  have hfib : ∀ᵐ a ∂P.map A, ∀ᵐ y ∂κ a, (a,y) ∈ E := by
    filter_upwards [hcuts] with a ha
    obtain ⟨D, r, hD, hcov⟩ := ha
    have hn : ∀ n, ∀ᵐ y ∂κ a, y ∈ D n → r n y ∉ S := by
      intro n
      obtain ⟨hDm, hrm, hac⟩ := hD n
      have hz : (κ a).restrict (D n) (r n ⁻¹' S) = 0 := by
        rw [← Measure.map_apply_of_aemeasurable hrm hS]
        exact hac h0
      exact (ae_restrict_iff' hDm).1 (measure_eq_zero_iff_ae_notMem.1 hz)
    filter_upwards [hcov, ae_all_iff.2 hn] with y hy hall
    intro hyG
    obtain ⟨n, hyD, hobs_eq⟩ := hy hyG
    rw [hobs_eq]
    exact hall n hyD
  exact N23_1.ae_of_given_on_samples hκ hE (ae_of_ae_map hκ.1 hfib)

end IGBlueprint.Lib.N27_4
