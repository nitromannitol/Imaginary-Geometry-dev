import MoT.S04C2BC
import MoT.S04C2BF

/-!
# Pieces 4.C2b, 4.C2c, 4.C2d, 4.C2g: the Poisson chain of beads

Text `06-levels.tex` 352-402 C2 (b), (d), (e).
-/

set_option autoImplicit false

namespace MoT.S04C2B

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **4.C2b**: the cumulative sizes are stable subordinators. -/
theorem n4_C2b : ∀ {γ w : ℝ} (hγ : γ ∈ Set.Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (g : MoT.Anc.Gauge),
    ∃ C : ℝ, 0 < C ∧ Lev.IsStableSub (-wedgeDrift γ w / g.rate γ) C (MoT.Anc.cumul γ g) (thinRaw γ w) := @subord

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **4.C2c**: the labels are read off from any size with a power tail. -/
theorem n4_C2c : ∀ {γ : ℝ} {w : ℝ} (hγ : γ ∈ Set.Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {D : IGBlueprint.HField → ℝ≥0∞} (hD : Measurable D) {K β : ℝ} (hK : 0 < K) (hβ : 0 < β)
    (hT : ∀ ε : ℝ, 0 < ε → beadMeasure γ (-wedgeDrift γ w) {h | ENNReal.ofReal ε < D h} = ENNReal.ofReal (K * ε ^ (-β))),
    ∀ᵐ r ∂thinRaw γ w, (∀ ε : ℝ, 0 < ε → ∀ S : ℝ, {i | (r i).isSome ∧ lab r i ≤ S ∧ ENNReal.ofReal ε < D (fieldAt r i)}.Finite) ∧
      ∀ S : ℝ, TendstoUniformlyOn
        (fun ε v => ({i | (r i).isSome ∧ lab r i < v ∧ ENNReal.ofReal ε < D (fieldAt r i)}.ncard : ℝ) / (K * ε ^ (-β)))
        (fun v => v) (𝓝[>] 0) (Set.Icc 0 S) := @labels

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **4.C2d**: the change of labels `eq:poisaction`. -/
theorem n4_C2d : ∀ {γ w : ℝ} (hγ : γ ∈ Set.Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (b : ℝ),
    IGBlueprint.HasLawOn (thinRaw γ w)
      (fun r => pointMeasure fun n => (r n).map fun p => (Real.exp (-wedgeDrift γ w * b) * p.1, IGBlueprint.shift p.2 b))
      ((thinRaw γ w).map pointMeasure) := @poisaction

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **4.C2g**: restriction and concatenation at a label. -/
theorem n4_C2g : ∀ {γ : ℝ} {w : ℝ} (hγ : γ ∈ Set.Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {T : ℝ} (hT : 0 ≤ T),
    ProbabilityTheory.IndepFun (fun r => pointMeasure (MoT.Sk04.upTo T r)) (fun r => pointMeasure (MoT.Sk04.after T r)) (thinRaw γ w) ∧
    IGBlueprint.HasLawOn (thinRaw γ w) (fun r => pointMeasure (MoT.Sk04.after T r)) ((thinRaw γ w).map pointMeasure) ∧
    IGBlueprint.HasLawOn ((thinRaw γ w).prod (thinRaw γ w)) (fun q => pointMeasure (MoT.Sk04.putAfter T q.1 q.2)) ((thinRaw γ w).map pointMeasure) := @cut

end MoT.S04C2B
