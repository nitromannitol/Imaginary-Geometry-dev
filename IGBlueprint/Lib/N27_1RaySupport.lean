import IGBlueprint.Lib.N27_1RouteReader
import IGBlueprint.Lib.N22_1DecodedFiberRead

/-! Node 27.1 (board draft, igc-c2): **the ray-side supports `S₀`, `S n` from pointwise fibre
uniqueness.**

`RouteReader.positive_of_corridor_reader` needs measurable fibre-unique supports hit a.s. On the ray
side these come from a recovered coordinate. If `f` is measurable with `f (A ω) = X ω` a.s., then
the graph `{z | f z.1 = z.2}` is measurable, because the state space has measurable equality
(standard Borel). It is fibre-unique and a.s. hit (`support_of_recovers`). Recovery itself is
Lib `N22_1.recovers_of_decoded_conull_fiber_unique`. It needs a law decoded from a standard Borel
sample space, which is exactly the CandidateRep shape (the W1 lane), and pointwise fibre
uniqueness on a conull set, the content of DatumFiber (`step_eq`, `same_of_chainState`,
`step_eq_of_obs`). So `support_of_decoded_fiber` turns DatumFiber into ray-side `h10` / `h1s`
supports, given CandidateRep. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace RaySupport

/-- **A recovered coordinate gives a measurable fibre-unique support.** -/
theorem support_of_recovers {Ω H Z : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace Z] [MeasurableEq Z] {P : Measure Ω} {A : Ω → H} {X : Ω → Z}
    (h : Recovers P A X) :
    ∃ S : Set (H × Z), MeasurableSet S ∧ (∀ z ∈ S, ∀ z' ∈ S, z.1 = z'.1 → z.2 = z'.2) ∧
      ∀ᵐ ω ∂P, (A ω, X ω) ∈ S := by
  obtain ⟨-, f, hf, hfe⟩ := h
  have hfst : Measurable (Prod.fst : H × Z → H) := measurable_fst
  have hsnd : Measurable (Prod.snd : H × Z → Z) := measurable_snd
  refine ⟨{z | f z.1 = z.2}, measurableSet_eq_fun (hf.comp hfst) hsnd,
    fun z hz z' hz' he => ?_, hfe⟩
  have h1 : f z.1 = z.2 := hz
  have h2 : f z'.1 = z'.2 := hz'
  rw [← h1, ← h2, he]

/-- **Supports from pointwise fibre uniqueness on a conull set**, for a law decoded from a
standard Borel sample space (the CandidateRep shape). -/
theorem support_of_decoded_fiber {Ω Ξ H Z : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [StandardBorelSpace Ξ] [Nonempty Ξ] [MeasurableSpace H] [MeasurableEq H]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {d : Ξ → Ω} (hd : Measurable d) (hLaw : Q.map d = P) {A : Ω → H} {X : Ω → Z}
    (hA : Measurable A) (hX : Measurable X) {E : Set Ω} (hE : ∀ᵐ x ∂P, x ∈ E)
    (hU : ∀ x ∈ E, ∀ y ∈ E, A x = A y → X x = X y) :
    ∃ S : Set (H × Z), MeasurableSet S ∧ (∀ z ∈ S, ∀ z' ∈ S, z.1 = z'.1 → z.2 = z'.2) ∧
      ∀ᵐ ω ∂P, (A ω, X ω) ∈ S := by
  haveI : MeasurableEq Z := RouteReader.measurableEq_of_standardBorel Z
  exact support_of_recovers (N22_1.recovers_of_decoded_conull_fiber_unique hd hLaw hA hX hE hU)

end RaySupport

end IGBlueprint.Lib.N27_1
