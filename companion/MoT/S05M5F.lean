import MoT.S05M5B
import MoT.S05M5C

/-!
# 5.M5c: prefix lengths are Borel (text 07-charts 150 to 153, "A prefix sum in a given order is the supremum of its finite subsums, hence measurable")

`prefix_measurable`: a Borel function of the labelled collection, for every collection.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M5

/-- The position at which a bead begins and the one at which it ends are Borel functions of the labelled collection. No exceptional set. -/
theorem prefix_measurable (γ : ℝ) (s : Side) (i : ℕ) : Measurable fun r : RawChain HField => (Anc.prefixLen γ r s i, Anc.endLen γ r s i) := by
  have hL := measurable_bank γ s
  have h1 : Measurable fun r : RawChain HField => Anc.prefixLen γ r s i := by
    simp only [prefixLen_eq]; exact measurable_pre hL i
  have h2 : Measurable fun r : RawChain HField => fieldAt r i := by
    have h : Measurable fun r : RawChain HField => (r i).elim (0 : HField) Prod.snd :=
      (S04J0.measurable_elim 0 measurable_snd).comp (measurable_pi_apply i)
    convert h using 2 with r
    unfold fieldAt; cases r i <;> rfl
  exact h1.prodMk (h1.add (hL.comp h2))

open scoped ProbabilityTheory Filter Topology in
theorem prefix_ae : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {n : ℕ} (μ : Measure (Fin n → Curve)) (s : Side) (i : ℕ),
    AEMeasurable (fun r => (MoT.Anc.prefixLen γ (forget r) s i, MoT.Anc.endLen γ (forget r) s i)) (rawDecorated γ W μ) := by
  intro γ W _ _ n μ s i
  exact ((prefix_measurable γ s i).comp (RawChain.measurable_map measurable_fst)).aemeasurable

end MoT.S05M5
