import MoT.SRO3B

/-!
# SRO3: the maps which define the laws are measurable; the bead measure is `σ`-finite

The obligations `GEN.aemeasurable_thick`, `GEN.aemeasurable_cone`, `GEN.aemeasurable_bead`, `GEN.aemeasurable_sphere`,
`GEN.sigmaFinite_beadMeasure` of `SrfOpen.lean`, with the same wording (text §4.1 to §4.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.SRO3

/-- The bead measure is `σ`-finite, on the maximum (text §4.2, (4.6)). -/
theorem sigmaFinite_beadMeasure {γ c : ℝ} (hγ : γ ∈ Ioo 0 2) (hc : 0 < c) :
    SigmaFinite (beadMeasure γ c) := sigmaFinite_bead γ hc

/-- The map which defines the thick wedge (text (4.1), `v = 2`) is a.e. measurable. -/
theorem aemeasurable_thick {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) :
    AEMeasurable (fun p : TwoSided × HField => radField γ (firstHit 2 (wedgeDrift γ W) p.1) p.2)
      (fieldSample hWin latH) := aemeasurable_firstHit latH γ (by norm_num) _

/-- The map which defines the cone (text (4.1), `v = 1`) is a.e. measurable. -/
theorem aemeasurable_cone {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    AEMeasurable (fun p : TwoSided × PlaneField => radField γ (firstHit 1 (coneDrift γ W) p.1) p.2)
      (fieldSample ⊤ latC) := aemeasurable_firstHit latC γ (by norm_num) _

/-- The map which defines the bead measure (text §4.2) is a.e. measurable. -/
theorem aemeasurable_bead {γ c : ℝ} (hγ : γ ∈ Ioo 0 2) (hc : 0 < c) :
    AEMeasurable (beadOf γ c (U := hWin) 2) ((fieldSample hWin latH).prod (maxInt 2 c)) :=
  aemeasurable_beadOf latH γ (by norm_num) c

/-- The map which defines the sphere measure (text §4.3) is a.e. measurable. -/
theorem aemeasurable_sphere {γ c : ℝ} (hγ : γ ∈ Ioo 0 2) (hc : 0 < c) :
    AEMeasurable (beadOf γ c (U := ⊤) 1) ((fieldSample ⊤ latC).prod (maxInt 1 c)) :=
  aemeasurable_beadOf latC γ (by norm_num) c

end MoT.SRO3
