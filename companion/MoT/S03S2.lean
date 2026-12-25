import MoT.S03S2E
import MoT.S03S2H

/-!
# 3.S2: the fields of the proof lie in the class of Section 3 (text §3.2; 06-levels 164-169)

* `fields`: word for word `Anc.anc_3_text_fields`: free fields on `ℂ`, `ℍ`, `𝔻`, lateral fields, thick wedges, beads, disks, cones, spheres.
* `closed`: word for word `Anc.anc_3_text_closed`: the class is stable under random continuous additions and under charts, up to the free edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03S2
open MoT.Anc

variable {γ : ℝ}

/-- **The fields of the proof belong to the class.** Pinned free fields on `ℂ`, `ℍ` (any pin with continuous potential) and `𝔻` (smooth pin); the
lateral fields; thick wedges, beads and disks (all in `ℍ`, with the two open rays as free edges); cones and spheres, for which the GFF goes
through the marked point `0`. -/
theorem fields (hγ : γ ∈ Ioo 0 2) :
    (∀ (U : Window) (K : ℂ → ℂ → ℝ) (σ : Measure ℂ), S03F1.Flat U K → S03F1.IsPin U σ →
      LocGFF U (gaussField U (S03F1.pinKer K σ))) ∧
    (∀ σ : Measure ℂ, S03F1.IsPin hWin σ → LocGFFEdge hWin univ (gaussField hWin (S03F1.pinKer S03F1.kerH σ))) ∧
    (∀ (ρ : Test dWin) (μ : Measure (Fld dWin)), ∫ z, ρ z = 1 → IsGaussField dWin (S03F1.pinT S03F1.kerD ρ) μ → LocGFF dWin μ) ∧
    (LocGFF hWin (gaussField hWin latH) ∧ LocGFFEdge hWin {0}ᶜ (gaussField hWin latH)) ∧
    MarkedGFF ![0] (gaussField ⊤ latC) ∧
    (∀ W, γ ^ 2 / 2 ≤ W → LocGFF hWin (thickField γ W) ∧ LocGFFEdge hWin {0}ᶜ (thickField γ W)) ∧
    (∀ c, 0 < c → LocGFF hWin (beadMeasure γ c) ∧ LocGFFEdge hWin {0}ᶜ (beadMeasure γ c)) ∧
    ∀ W, 0 < W → MarkedGFF ![0] (coneField γ W) ∧ MarkedGFF ![0] (sphereField γ W) :=
  ⟨fun _ _ _ hM hσ => loc_pinned hM hσ, fun _ hσ => edge_pinned hσ univ, fun ρ μ hρ hμ => loc_disk ρ μ hρ hμ, ⟨loc_latH, edge_latH⟩,
    marked_latC, fun W _ => thick γ W, fun c _ => bead γ c, fun W _ => ⟨marked_cone γ W, marked_sphere γ W⟩⟩

/-- **The class is stable** under random continuous additions, with any dependence, and under charts (also those which carry a flat edge
into the flat edge). For absolutely continuous changes of the law see `LocGFF.mono`. -/
theorem closed (γ : ℝ) {U V : Window} {μ : Measure (Fld U)} :
    (∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → Fld U) (u : Ω → ℂ → ℝ), SFinite P → AEMeasurable h P →
      (∀ z, Measurable fun ω => u ω z) →
      ((∀ ω, ContinuousOn (u ω) (points U)) → LocGFF U (P.map h) → LocGFF U (P.map fun ω => h ω + regular U (u ω))) ∧
      ∀ J : Set ℝ, FlatEdge U J → (∀ ω, ContinuousOn (u ω) (points U ∪ onLine J)) → LocGFFEdge U J (P.map h) →
        LocGFFEdge U J (P.map fun ω => h ω + regular U (u ω))) ∧
    (∀ ψ : ℂ → ℂ, Conf ψ V U → LocGFF U μ → LocGFF V (μ.map (chg γ V ψ))) ∧
    ∀ (ψ : ℂ → ℂ) (I J : Set ℝ) (g : ℝ → ℝ), FlatEdge U J → EdgeChart ψ V U I J g → LocGFFEdge U J μ →
      LocGFFEdge V I (μ.map (chg γ V ψ)) :=
  closed_aux γ

end MoT.S03S2
