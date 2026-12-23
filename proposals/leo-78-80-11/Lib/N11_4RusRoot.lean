import IGBlueprint.Lib.N11_4RusFar

/-!
# Node 11.4, the departure of the redrawn chord, part R9: the chart of the chord against the alternative one

`UseStepA` is `UseStep` of `N11_4RdgDefs` with one more hypothesis, `Disjoint P (J.box .free).F.box.area`: without it
nothing keeps the later parts of the flanks off the box. `FlankStep` gives this property of `P`, so the assembly has it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Rus

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg

/-- R9 with the box off `P`. -/
def UseStepA : Prop := ∀ J : Junction, J.OK → ∀ (P : Set Sph) (r₀ : ℝ) (K₁ U₀ S : Set Sph),
  Disjoint P (J.box .free).F.box.area →
  FreeDomain J r₀ K₁ U₀ S → S ⊆ J.e.near (-(5 * J.L)) →
  ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : DepChord), x.OK J .redraw r N₀ B₀ → FlankFacts J P x → KeyFits J K₁ x →
  ∀ (ε : ℝ) (U : Set Sph) (Q : Partition 1) (b ℓ : Side → ℝ), RedrawDomain J r₀ K₁ U₀ S (x.key J) U →
    RedrawChart J r r₀ K₁ ε (x.key J) U Q.d b ℓ → (∃ N B δ, 0 < δ ∧ Partition.validW Q N B δ) → Placed J K₁ S ℓ Q →
      (∃ q ∈ fitDom Q, Q.d.f q ∈ (x.zoomed J .redraw).region) ∧
      (∀ q ∈ fitDom Q, Q.d.f q ∉ closure (depCut J .redraw x \ rcut J K₁ (x.key J))) ∧
      (∃ T : Set Sph, IsPreconnected T ∧ T ⊆ closure half ∧ pole ∈ T ∧
        (∃ u ∈ T, (x.zoomed J .redraw).f u = Q.d.f (Q.gate 0 (1 + rCenter))) ∧
        Disjoint ((x.zoomed J .redraw).f '' T) (Q.d.f '' (Q.gate 0 '' transverse))) ∧
      ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
        (J.box .redraw).F.front (c.map (x.zoomed J .redraw).f) →
          (∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
            c'.map Q.d.f = c.map (x.zoomed J .redraw).f ∧
            (x.zoomed J .redraw).f '' c.trace ⊆ Q.d.f '' c'.trace) ∧
          ∀ u ∈ c.trace, ∀ v ∈ closure half,
            (x.zoomed J .redraw).f v = (x.zoomed J .redraw).f u → v = u

/-- **Part R9.** -/
theorem useStepA : UseStepA := by
  intro J hJ P r₀ K₁ U₀ S hPb D hS r N₀ B₀ x ok hf hk ε U Q b ℓ R C hQ hp
  obtain ⟨N, B, δ, -, hQ⟩ := hQ
  exact ⟨meet_region hJ ok hf hPb D hS R C hp, keep_off hJ ok hf hk D hS R C hp,
    far_joined hJ ok hf hk D R C hQ hp (use_regions hJ ok hf hk hPb D hS R C hQ hp),
    fun c hc hc0 hch hfr => front_lift hJ ok hf hk D hS R C c hc hc0 hch hfr⟩

end Lib.N11_4Rus
end IGBlueprint
