import IGBlueprint.S63EndData
import IGBlueprint.Lib.N63_6Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 63.6. Each original field is tested in its own law. The
matches may be chosen after imposing both sets of tests. -/
theorem n63_6 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (K : ℝ)
    (w v : Word) (p q : ℂ) (θ φ : ℝ) (g h : Ω → HField)
    (hK : narrow K) (hw : w.returnRange K) (hv : v.returnRange K)
    (hp : p ∈ H) (hq : q ∈ H) (ht : θ ∈ Icc (π/2) (3*π/2))
    (hf : φ ∈ Icc (π/2) (3*π/2)) (hg : HasLawOn P g (w.field K))
    (hh : HasLawOn P h (v.field K)) :
    ∀ᵐ x ∂P, ∀ (E F : SharedEnd) (O : Region),
      let a := outwardArrival K w p θ (g x)
      let b := outwardArrival K v q φ (h x)
      E.compatible F O a b → E.agrees F O a b := by
  exact Lib.N63_6Fin.n63_6 P K w v p q θ φ g h hK hw hv hp hq ht hf hg hh

end IGBlueprint
