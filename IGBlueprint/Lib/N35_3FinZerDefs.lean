import IGBlueprint.Lib.N35_3FinDefs

/-!
# Node 35.3: two branches of one field near the start, corrected statement

`Partner35` fixes the sum of the weights at the tip, not its split between the two sides: `harmonic`
reads the raw angles only. With the word `⟨0,[(0,6,0)]⟩` and the word `⟨0,[(0,6,1)]⟩` for `K = 12`, the
identity map and equal constants all its clauses hold, and the two branches are mirror images of each other.
`Partner35Z` adds the clause on the weight at the right side of the tip.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib

/-- `Partner35`, and the merged weights at the right side of the tip are equal. With the harmonic identity
this fixes the weights on both sides of the tip and the multiple of `2π` in `L`. -/
def Partner35Z (K : ℝ) (a : CircleWord) (C : ℝ) (a' : CircleWord) (C' : ℝ) (T : ℂ → ℂ) (L : ℂ → ℝ) :=
  Partner35 K a C a' C' T L ∧ a'.atGap 0 = a.atGap 0

/-- Two radial branches of one field agree near the start. `a` is seen from the target `0`, `a'`
from the target `T 0`. -/
def Zero35Z : Prop :=
  ∀ (K : ℝ) (hK : 4 < K) (a : CircleWord) (C : ℝ) (a' : CircleWord) (C' : ℝ)
    (T : ℂ → ℂ) (L : ℂ → ℝ) (ha : a.legal) (hat : a.total = K-6) (has : a.strength K = 0)
    (hp : Partner35Z K a C a' C' T L) (F : DiskField → Radial) (hF : DiskVersion K 0 C' a' F),
    ∀ᵐ x ∂diskK K 0 C a, let r' := F (coordField dWin T L (chi K) x.2)
      ∀ q' : ℝ≥0, (∀ y ∈ D, y ∉ x.1.dom q' → ‖y - cis a.w‖ < (1 - ‖T 0‖)/100) →
        ∃ s' ∈ unitInterval, (r'.path.map (sphT35 T)).part 0 s' =
          Curve.ofFun fun s => pt (x.1.tip ((q':ℝ)*s).toNNReal)

end IGBlueprint.Lib.N35_3
