import IGBlueprint.Arrivals
import IGBlueprint.Capacity

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def Passage.freshInterval (a : Passage) (u v : ℝ) :=
  u < v ∧ Icc u v ⊆ a.I ∧ ∀ s ∈ Icc u v, a.fresh s

def Passage.confinedHelper (a b : Passage) (k r u v : ℝ) (O : Set ℂ) :=
  ∃ s ∈ Ioo r u, ∃ t ∈ b.I, ∃ w ∈ b.I, t < w ∧ b.earlier t ⊆ O ∧
    a.agreesOn b k s v t w ∧ b.freshInterval t w ∧
    Disjoint (b.pos '' (b.I ∩ Iio t)) (a.earlier v)

def ShortHelpers (k : ℝ) :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray),
    OrdinaryFamily b k P z (fun _ => θ) h γ → denseList b.U (fun i : ℕ => z (i+1)) →
    ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k θ;
      ∀ r u v, r < u → u < v → (a 0).freshInterval r v →
        ∀ O ∈ 𝓝 ((a 0).pos r), ∃ i : ℕ, i ≠ 0 ∧ (a 0).confinedHelper (a i) k r u v O

end IGBlueprint
