import MoT.Sk04Join

/-!
# Section 4, the running text, part 3: the ordered beads of the thin wedge (`06-levels.tex` lines 425 to 462)

`0 < w < k/2`, `c = γ/2 - w/γ = -wedgeDrift γ w`. Positivity, finiteness, density of the labels, finite prefixes and infinite totals are `GEN.ae_thin` in
`SrfOpen.lean`; that the collection is a Poisson process is `GEN.isPoisson_poissonSeq`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **The cumulative processes** "are driftless stable subordinators of indices `c/λ_D`", in the label `s`. -/
theorem anc_4_text_subord {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (g : Gauge) :
    ∃ C : ℝ, 0 < C ∧ Lev.IsStableSub (-wedgeDrift γ w / g.rate γ) C (cumul γ g) (thinRaw γ w) :=
  MoT.Sk04.subord hγ hw hw' g

/-- **The labels are read off from the sizes**: "the label of every bead itself is recovered simultaneously by counting earlier beads with `D > ε` and
dividing by `K_D ε^{-c/λ_D}`, then taking `ε ↓ 0`", locally uniformly in the label. -/
theorem anc_4_text_labels {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (g : Gauge) :
    ∀ᵐ r ∂thinRaw γ w, ∀ S : ℝ, TendstoUniformlyOn
      (fun ε v => ({i | (r i).isSome ∧ lab r i < v ∧ ENNReal.ofReal ε < g.total γ (fieldAt r i)}.ncard : ℝ) /
        ((∫⁻ h, g.total γ h ^ (-wedgeDrift γ w / g.rate γ) ∂maxZero γ (-wedgeDrift γ w)).toReal *
          ε ^ (-(-wedgeDrift γ w / g.rate γ)))) (fun v => v) (𝓝[>] 0) (Icc 0 S) :=
  MoT.Sk04.labels hγ hw hw' g

/-- **The change of labels** `eq:poisaction`: `(s, m) ↦ (e^{cb} s, S_b m)` "preserves the intensity and hence the law" of the labelled collection. -/
theorem anc_4_text_poisaction {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (b : ℝ) :
    HasLawOn (thinRaw γ w)
      (fun r => pointMeasure fun n => (r n).map fun p => (Real.exp (-wedgeDrift γ w * b) * p.1, shift p.2 b))
      ((thinRaw γ w).map pointMeasure) :=
  MoT.Sk04.poisaction hγ hw hw' b

/-- **The pinches**: the complement of the open bead sides in the bank `[0,∞)` "is null and is the closure of the endpoints together with zero ...
Order completion identifies corresponding points on the two complementary sets, including limits which are not endpoints": there is exactly
one order isomorphism of the two sets which carries the two ends of each bead to the two ends of the same bead. -/
theorem anc_4_text_pinch {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ r ∂thinRaw γ w,
      (∀ s, (∀ i, (r i).isSome → endLen γ r s i < ⊤) ∧ volume (pinches γ r s) = 0 ∧
        pinches γ r s = closure ({0} ∪ ⋃ i ∈ {i | (r i).isSome}, {(prefixLen γ r s i).toReal, (endLen γ r s i).toReal})) ∧
      ∃! e : pinches γ r .left ≃o pinches γ r .right, ∀ (x : pinches γ r .left) (i : ℕ), (r i).isSome →
        ((x : ℝ) = (prefixLen γ r .left i).toReal → (e x : ℝ) = (prefixLen γ r .right i).toReal) ∧
        ((x : ℝ) = (endLen γ r .left i).toReal → (e x : ℝ) = (endLen γ r .right i).toReal) :=
  MoT.Sk04.pinch hγ hw hw'

end MoT.Anc
