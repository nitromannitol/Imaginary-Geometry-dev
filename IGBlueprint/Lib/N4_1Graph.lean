import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! # Node 4.1, locality: an independent extra coordinate is not used by a graph

IG.tex 1490-1494: "every finite list is independent of the stopped segment and the cap
restriction ... Together with the restriction these coordinates generate the full field. Thus
the graph of IG I, Theorem 1.2 already uses the cap field."

The measure-theoretic core (`exists_graph_of_indepFun`): if `X = F(Y, Z)` almost surely and
`Z` is independent of `(X, Y)`, then `X = G(Y)` almost surely for the measurable
`G = F(·, z₀)`, for a suitable fixed `z₀` (Fubini on the product law). -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter

namespace IGBlueprint.Lib.N4_1

/-- **A graph through an independent coordinate is a graph of the rest.** -/
theorem exists_graph_of_indepFun {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    {F : β × γ → α} (hF : Measurable F) (hXF : ∀ᵐ ω ∂P, X ω = F (Y ω, Z ω))
    (hind : IndepFun (fun ω => (X ω, Y ω)) Z P) :
    ∃ G : β → α, Measurable G ∧ ∀ᵐ ω ∂P, X ω = G (Y ω) := by
  have hXY : Measurable fun ω => (X ω, Y ω) := hX.prodMk hY
  set μ := P.map fun ω => (X ω, Y ω) with hμ
  set ν := P.map Z with hν
  have hmap : P.map (fun ω => ((X ω, Y ω), Z ω)) = μ.prod ν :=
    (indepFun_iff_map_prod_eq_prod_map_map hXY.aemeasurable hZ.aemeasurable).1 hind
  set S : Set ((α × β) × γ) := {p | p.1.1 = F (p.1.2, p.2)} with hSdef
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      (hF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hprod : ∀ᵐ p ∂μ.prod ν, p ∈ S := by
    rw [← hmap]
    exact (ae_map_iff (hXY.prodMk hZ).aemeasurable hS).2 hXF
  have h1 : ∀ᵐ xy ∂μ, ∀ᵐ z ∂ν, xy.1 = F (xy.2, z) := Measure.ae_ae_of_ae_prod hprod
  have h2 : ∀ᵐ z ∂ν, ∀ᵐ xy ∂μ, xy.1 = F (xy.2, z) :=
    (Measure.ae_ae_comm (p := fun (xy : α × β) (z : γ) => xy.1 = F (xy.2, z)) hS).1 h1
  obtain ⟨z₀, hz₀⟩ := h2.exists
  refine ⟨fun y => F (y, z₀), hF.comp (measurable_id.prodMk measurable_const), ?_⟩
  have hT : MeasurableSet {xy : α × β | xy.1 = F (xy.2, z₀)} :=
    measurableSet_eq_fun measurable_fst
      (hF.comp (measurable_snd.prodMk measurable_const))
  exact (ae_map_iff hXY.aemeasurable hT).1 hz₀

end IGBlueprint.Lib.N4_1
