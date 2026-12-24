import IGBlueprint.Lib.N78_MucEnd

/-!
# Node 78.1, `means_exist`: `held_version` and `held_aemeasurable` in the words of 8e0a8bb3 (`MeansFlowRoot.lean`)

The graph of the held value over all marked cuts with a held path is analytic (`value_ana`), and each point has one value (`heldUnique_of`). So the held
value, put equal to a constant for other data, is measurable up to a null set for every law (`graph_ae`); no Borel set of good data is needed.
The only hypothesis besides those of the statements is `SideLowerStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N78_Muc

open IGBlueprint IGBlueprint.E3

variable (p : PairParameters)

/-- **`held_version`**, from one value at each point. -/
theorem held_version_of (hU : N78_Mua.HeldUnique p) (second : Bool) (τ : Measure (AnnularCut × Curve)) [SFinite τ] :
    ∃ g : (AnnularCut × Curve) × ℂ → ℝ, Measurable g ∧
      ∀ᵐ w ∂τ, w.1.marked → HeldPath w.1 w.2 second → ∀ᵐ x, g (w, x) = heldValue p w.1 w.2 second x := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have h : AEMeasurable (fun w : (AnnularCut × Curve) × ℂ =>
      if w.1.1.marked ∧ HeldPath w.1.1 w.1.2 second then heldValue p w.1.1 w.1.2 second w.2 else nov) (τ.prod volume) := by
    refine graph_ae τ (P := fun _ => True) (Eventually.of_forall fun _ => trivial) (c := nov) (value_ana (chamberAna p) (pocketAna p) second) ?_ ?_
    · rintro w u y - ⟨a, b, e⟩
      exact (ite_eq_left (show w.1.marked ∧ HeldPath w.1 w.2 second from ⟨a, b⟩)).trans (held_eq (hU _ a _ _ b) e)
    · rintro w u - hn
      by_cases a : w.1.marked ∧ HeldPath w.1 w.2 second
      · exact (ite_eq_left a).trans (held_none fun ⟨y, hy⟩ => hn ⟨y, a.1, a.2, hy⟩)
      · exact ite_eq_right a
  refine ⟨h.mk _, h.measurable_mk, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod h.ae_eq_mk] with w hw a b
  filter_upwards [hw] with x hx
  exact hx.symm.trans (ite_eq_left (show w.1.marked ∧ HeldPath w.1 w.2 second from ⟨a, b⟩))

/-- **`held_version`** in its exact words, from `SideLowerStep`: the held mean has, for every law of cuts and held crossings, a version measurable in them
and the point. -/
theorem held_version (hl : N78_Mua.SideLowerStep) (hp : p.good) (second : Bool) (τ : Measure (AnnularCut × Curve)) [SFinite τ] :
    ∃ g : (AnnularCut × Curve) × ℂ → ℝ, Measurable g ∧
      ∀ᵐ w ∂τ, w.1.marked → HeldPath w.1 w.2 second → ∀ᵐ x, g (w, x) = heldValue p w.1 w.2 second x :=
  held_version_of p (N78_Mua.heldUnique_of hl hp) second τ

/-- **`held_aemeasurable`** in its exact words, from `SideLowerStep`. -/
theorem held_aemeasurable (hl : N78_Mua.SideLowerStep) (hp : p.good) (j : Bool) (M : Measure Held) [SFinite M]
    (h : ∀ᵐ z ∂M, z.2.1.marked ∧ z.2.1.stubMark ∧ z.2.2 ∈ properCurves ∧
      HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2)) :
    AEMeasurable (fun w : Held × ℂ => heldValue p w.1.2.1 (heldCross w.1.2.1 j w.1.2.2) (!j) w.2)
      (M.prod volume) :=
  held_aemeasurable_low hl hp j M (h.mono fun _ hz => ⟨⟨hz.1, hz.2.2.2⟩, hz.2.1, hz.2.2.1⟩)

end IGBlueprint.Lib.N78_Muc
