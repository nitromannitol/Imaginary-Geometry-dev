import IGBlueprint.S10CutsData
import IGBlueprint.Lib.N10_10Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 10.10. Both incident steps are used. Reflection acts at vertices,
so it swaps the two middles of a step and sends step j to step -j-1. -/
theorem n10_10 (T : BandTests) (p : Profile) (k : ℝ) (e : End) (L q : ℝ)
    (hp : p.valid) (hw : p.one = none) (hk : ordinary k) (hm : MeasurableSet T.accept)
    (hs : ∀ v, v ∈ T.accept ↔ v.swap ∈ T.accept) (ht : T.works p k e L q)
    (hL : 0 < L) (hq : 0 < q) (hsmall : 2 * Real.sqrt q < 1/16) :
    Measurable BadMask.cut ∧
    (∀ (b : BadMask) i j, (b.shift i).cut j = b.cut (j+i) ∧ b.reflect.cut j = b.cut (-j)) ∧
    (∀ D v, T.visibleMask e L D (BandTests.reverse v) = (T.visibleMask e L D v).reflect) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ D : ℝ in atTop, ∀ P, StripChain p k P →
      ∀ full, BadMask.reliable P (T.mask p k e L D full) C c) ∧
    ∀ P, StripChain p k P → ∀ J : Finset ℤ,
      Tendsto (fun D => P.real {X | ∃ j ∈ J,
        (T.mask p k e L D true X).cut j ≠ (T.mask p k e L D false X).cut j}) atTop (𝓝 0) := by
  exact Lib.N10_10Fin.n10_10_fix T p k e L q hp hw hk hm hs ht hL hq hsmall

end IGBlueprint
