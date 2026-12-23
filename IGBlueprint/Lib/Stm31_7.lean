import IGBlueprint.S31InverseData

/-! The statement of node 31.7 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 31.7. -/
abbrev n31_7 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {U : Window} (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ) (z w : ℕ → ℂ)
    (a b : TreeSample U Ω) (ha : a.valid P m k θ z w) (hb : b.valid P m k θ z w)
    (hw : range w = dyadicSeeds U) (he : a.observedAt z =ᵐ[P] b.observedAt z)
    (o : ℂ) (s : ℝ) (hs : 0 < s) (ho : insideCompactly (ballWin o (6*s)) U),
    let V := ballWin o (4*s)
    let r := period k
    ∃ K, Given (wpField r) (fun f => f.part V) id K ∧
      ∀ᵐ x ∂P, ∀ e : Side,
        let H₀ := e.select (a.field x) (b.field x)
        let g := reduceField r (restrictField V H₀)
        ∀ᵐ f ∂K g, f.part V = g ∧ a.interfaces b w k θ x o s f.rep

end IGBlueprint.Lib.Stm
