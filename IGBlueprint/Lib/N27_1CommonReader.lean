import IGBlueprint.Lib.N22_1FiberUniqueRead

/-! Node 27.1 (board draft, igc-c2): **a common Borel reader for two laws.**

`positive_of_corridor` needs one measurable step map `Φ n` serving the ray law (h1s) and the
chordal law (h2s). Per-side readers (`Recovers`) need not glue: the two good sets can have
non-measurable images in the read space. `common_reader` gives the common reader from the honest
cross-side premise. The pairs (read, target) of both laws are a.s. in one **measurable** set `S` on
which the target is a function of the read. The proof applies Lib
`N22_1.recovers_of_conull_fiber_unique` to the sum of the two pushforward laws on the
(standard Borel) product of read space and target space.

This is the precise formal shape of the (G2) common-reader interface (DIGEST, open interface 2). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CommonReader

/-- **The common reader.** -/
theorem common_reader {Ω₁ Ω₂ H Y : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H] [MeasurableEq H]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {A₁ : Ω₁ → H} {X₁ : Ω₁ → Y} {A₂ : Ω₂ → H} {X₂ : Ω₂ → Y}
    (hA₁ : Measurable A₁) (hX₁ : Measurable X₁) (hA₂ : Measurable A₂) (hX₂ : Measurable X₂)
    {S : Set (H × Y)} (hS : MeasurableSet S) (h₁ : ∀ᵐ ω ∂μ₁, (A₁ ω, X₁ ω) ∈ S)
    (h₂ : ∀ᵐ ω ∂μ₂, (A₂ ω, X₂ ω) ∈ S) (hU : ∀ z ∈ S, ∀ z' ∈ S, z.1 = z'.1 → z.2 = z'.2) :
    ∃ g : H → Y, Measurable g ∧ (∀ᵐ ω ∂μ₁, g (A₁ ω) = X₁ ω) ∧ ∀ᵐ ω ∂μ₂, g (A₂ ω) = X₂ ω := by
  have hφ₁ : Measurable fun ω => (A₁ ω, X₁ ω) := hA₁.prodMk hX₁
  have hφ₂ : Measurable fun ω => (A₂ ω, X₂ ω) := hA₂.prodMk hX₂
  letI : StandardBorelSpace (H × Y) := StandardBorelSpace.prod
  let P : Measure (H × Y) := μ₁.map (fun ω => (A₁ ω, X₁ ω)) + μ₂.map (fun ω => (A₂ ω, X₂ ω))
  haveI : IsFiniteMeasure P := inferInstance
  haveI : IsFiniteMeasure (P.map Prod.fst) := inferInstance
  have hE : ∀ᵐ z ∂P, z ∈ S := by
    rw [ae_add_measure_iff]
    exact ⟨(ae_map_iff hφ₁.aemeasurable hS).2 h₁, (ae_map_iff hφ₂.aemeasurable hS).2 h₂⟩
  obtain ⟨-, g, hg, he⟩ := N22_1.recovers_of_conull_fiber_unique (P := P) measurable_fst
    measurable_snd hE hU
  rw [ae_add_measure_iff] at he
  exact ⟨g, hg, ae_of_ae_map hφ₁.aemeasurable he.1, ae_of_ae_map hφ₂.aemeasurable he.2⟩

/-- **The common reader for a graph support.** Both laws are a.s. on the graph of one function
`f` over a measurable domain `D`, and the graph is measurable. -/
theorem common_reader_graph {Ω₁ Ω₂ H Y : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H] [MeasurableEq H]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {A₁ : Ω₁ → H} {X₁ : Ω₁ → Y} {A₂ : Ω₂ → H} {X₂ : Ω₂ → Y}
    (hA₁ : Measurable A₁) (hX₁ : Measurable X₁) (hA₂ : Measurable A₂) (hX₂ : Measurable X₂)
    (f : H → Y) (hG : MeasurableSet {z : H × Y | z.2 = f z.1})
    (h₁ : ∀ᵐ ω ∂μ₁, X₁ ω = f (A₁ ω)) (h₂ : ∀ᵐ ω ∂μ₂, X₂ ω = f (A₂ ω)) :
    ∃ g : H → Y, Measurable g ∧ (∀ᵐ ω ∂μ₁, g (A₁ ω) = X₁ ω) ∧ ∀ᵐ ω ∂μ₂, g (A₂ ω) = X₂ ω := by
  refine common_reader hA₁ hX₁ hA₂ hX₂ hG h₁ h₂ ?_
  intro z hz z' hz' h
  have e1 : z.2 = f z.1 := hz
  have e2 : z'.2 = f z'.1 := hz'
  rw [e1, e2, h]

end CommonReader

end IGBlueprint.Lib.N27_1
