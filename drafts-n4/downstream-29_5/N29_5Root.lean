import IGBlueprint.Lib.N29_5Recurrence

/-!
# Node 29.5 (Stage 5): Root Assembly of `IGBlueprint.n29_5`

Assembles the exact frozen statement of `IGBlueprint.n29_5` (in `IGBlueprint/S29Banks.lean`)
with zero open premises and zero non-standard axioms:
- Clauses 1–3 (`packedLine.Simple`): `N29_5Packed.packedLine_simple`
- Clause 4 (`BijOn Complex.exp (a.gapRegion c) a.slitRegion`): `N29_5Packed.bijOn_exp_gapRegion`
- Clause 5a (`IsComp a.slitRegion (Complex.exp '' U)`): `N29_5Packed.isComp_exp_image_of_gapRegion`
- Clause 5b (`∃ l : Lens, l.incident a c ∧ points l.dom = U`): `N29_5LensChart.exists_lens_of_isComp_gapRegion`
- Clause 6 (`l.crosses b.packedLine`): `N29_5Crosscuts.crosses_of_incident`
- Clause 7 (`precedes` transfer): `N29_5Crosscuts.order_of_incident`
- Almost-sure inputs (`ProperLine`, `between`, no run-along, `ContactsEmptyOrUnbounded`):
  `N29_5Recurrence.ae_n29_5_inputs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_5

open IGBlueprint

/-- Exact unconditional theorem proving `IGBlueprint.n29_5`. -/
theorem n29_5_main {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) :
    ∀ᵐ x ∂P,
      let a := sheets p (θ 0) (γ x 0)
      let b := sheets p (θ 1) (γ x 1)
      logPartition (a 0) (b 0) (a 1) := by
  filter_upwards [ae_n29_5_inputs p P θ h γ hp hk hg hd] with x hx
  rcases hx with ⟨ha, hb, hc, hdeck, hbet, hnr0, hnr1, hrec⟩
  refine ⟨packedLine_simple ha, packedLine_simple hb, packedLine_simple hc,
    bijOn_exp_gapRegion ha hb hc hdeck hbet,
    fun U hU => ⟨isComp_exp_image_of_gapRegion ha hb hc hdeck hbet hU,
      exists_lens_of_isComp_gapRegion ha hb hc hbet hrec hU⟩,
    fun l hl => crosses_of_incident ha hb hc hbet (fun r₁ r₂ hr => ⟨hnr0 r₁ r₂ hr, hnr1 r₁ r₂ hr⟩) hl,
    fun l j hl hj hprec => order_of_incident ha hb hc hbet hl hj hprec⟩

end IGBlueprint.Lib.N29_5
