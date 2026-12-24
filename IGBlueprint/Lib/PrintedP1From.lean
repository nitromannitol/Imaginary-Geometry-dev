import IGBlueprint.Lib.PrintedP1BesideDefs
import IGBlueprint.Lib.PrintedP1Exhaust
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N30_2AroundBase

/-!
# The path started at any point of a proper domain

The pair seen from `z` is the pair read in the coordinate centred at `z`. The window seen from `z`
has proper data, and the change of coordinate has a measurable inverse, so existence and uniqueness
are those for the path started at the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N30_2Around (points_around properData_around)
open IGBlueprint.Lib.N25_1 (measurable_moveField moveField_inv)

/-- Existence and uniqueness from any point of a proper domain. -/
theorem printed_from : PrintedFromStmt := by
  intro p hp U m hG hc hU hm z hz W hW
  have hpd : properData (around U z) (fun w => m (w+z)) := by
    simpa using properData_around 0 hG hU hc hm hz
  obtain ⟨⟨K, hK⟩, huniq⟩ := Exhaust.printed_maximal p hp (around U z) _ hpd W hW
  have h1 : MapsTo (fun w : ℂ => w + z) (points (around U z)) (points U) := by
    intro w hw
    rw [points_around hU z] at hw
    exact hw
  have h2 : MapsTo (fun w : ℂ => w + -z) (points U) (points (around U z)) := by
    intro w hw
    rw [points_around hU z]
    simpa using hw
  set Ψ : MaxPair (around U z) → Ray × Fld U :=
    fun y => (y.1, moveField U (-z) (-0) y.2) with hΨdef
  have hΦ : Measurable (fromPoint U z) :=
    measurable_fst.prodMk ((measurable_moveField z 0 h1).comp measurable_snd)
  have hΨ : Measurable Ψ :=
    measurable_fst.prodMk ((measurable_moveField (-z) (-0) h2).comp measurable_snd)
  have hΨΦ : ∀ x : Ray × Fld U, Ψ (fromPoint U z x) = x := by
    intro x
    exact Prod.ext rfl (moveField_inv z 0 h1 h2 x.2)
  have hΦΨ : ∀ y : MaxPair (around U z), fromPoint U z (Ψ y) = y := by
    intro y
    refine Prod.ext rfl ?_
    have h3 : MapsTo (fun w : ℂ => w + - -z) (points (around U z)) (points U) := by
      simpa only [neg_neg] using h1
    have h := moveField_inv (-z) (-0) h2 h3 y.2
    show moveField (around U z) z 0 (moveField U (-z) (-0) y.2) = y.2
    simpa only [neg_neg] using h
  have hmap : (K.map Ψ).map (fromPoint U z) = K := by
    rw [Measure.map_map hΦ hΨ, show fromPoint U z ∘ Ψ = id from funext hΦΨ, Measure.map_id]
  refine ⟨⟨K.map Ψ, hΦ.aemeasurable, by rw [hmap]; exact hK⟩, ?_⟩
  intro J J' hJ hJ'
  obtain ⟨hq, hq', heq⟩ := huniq _ _ hJ.2 hJ'.2
  set q₀ : MaxPair (around U z) → _ :=
    fun y => ((fun i => (y.1 i).noLift ((y.1 i).exitTime (W i))), y.2) with hq₀
  set back : (ℕ → PlaneRay) × Fld (around U z) → (ℕ → PlaneRay) × Fld U :=
    fun a => (a.1, moveField U (-z) (-0) a.2) with hbackdef
  have hback : Measurable back :=
    measurable_fst.prodMk ((measurable_moveField (-z) (-0) h2).comp measurable_snd)
  have key : ∀ L : Measure (Ray × Fld U), AEMeasurable q₀ (L.map (fromPoint U z)) →
      let q := fun x : Ray × Fld U => ((fun i => (x.1 i).noLift ((x.1 i).exitTime (W i))), x.2)
      AEMeasurable q L ∧ L.map q = ((L.map (fromPoint U z)).map q₀).map back := by
    intro L hL q
    have hc0 : AEMeasurable (q₀ ∘ fromPoint U z) L := hL.comp_measurable hΦ
    have e : q = back ∘ (q₀ ∘ fromPoint U z) := by
      funext x
      exact Prod.ext rfl (moveField_inv z 0 h1 h2 x.2).symm
    refine ⟨by rw [e]; exact hback.comp_aemeasurable hc0, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable hL hΦ.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable hback.aemeasurable hc0, ← e]
  obtain ⟨a1, a2⟩ := key J hq
  obtain ⟨b1, b2⟩ := key J' hq'
  refine ⟨a1, b1, ?_⟩
  rw [a2, b2]
  exact congrArg (fun ν => ν.map back) heq

end IGBlueprint.PrintedIV
