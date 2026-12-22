import IGBlueprint.S24WindowData
import IGBlueprint.Gauges
import IGBlueprint.Lib.N25_5BankComplete

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- A half-disk of genuine prime ends. Compact subsets of the
ambient open set stay away in a collar of each base point. -/
def bankChart (A : Set ℂ) (r : ℝ) (f : ℂ → ℂ) :=
  0 < r ∧ DifferentiableOn ℂ f (halfDisk r) ∧
  InjOn f (halfDisk r) ∧ MapsTo f (halfDisk r) A ∧
  ∀ x ∈ Ioo (-r) r, ∀ L ⊆ A, IsCompact L →
    ∀ᶠ w in 𝓝[halfDisk r] (x : ℂ), f w ∉ L

def oddAcross (r : ℝ) (g : ℂ → ℝ) :=
  ∃ u, Harmonic (Metric.ball (0 : ℂ) r) u ∧ EqOn u g (halfDisk r) ∧
    ∀ w ∈ Metric.ball (0 : ℂ) r, u (star w) = -u w

/-- 25.5. In the two decompositions, A is the open domain after the
first marked observation, B the one after the union. The first chart
is known at the first observation. The later sigma field can be the
labelled germ. The subtraction includes all carried jumps. -/
theorem n25_5 {Ω : Type} (G₁ G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (b : Background) (h M₁ M : Ω → Fld b.U) (A B : Ω → Window)
    (f : Ω → ℂ → ℂ) (r : ℝ)
    (hp : IsProbabilityMeasure P) (hg : G₁ ≤ G) (ha : G ≤ mΩ)
    (hs : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U)
    (hm₁ : SplitMean b P G₁ h A M₁) (hm : SplitMean b P G h B M)
    (hc : Recorded P G₁ f) (hf : ∀ᵐ x ∂P, bankChart (points (A x)) r (f x)) :
    ∀ᵐ x ∂P, MapsTo (f x) (halfDisk r) (points (B x)) →
      ∀ u ∈ Ioo 0 r, oddAcross u (hvalue (M x - M₁ x) ∘ f x) := by
  exact IGBlueprint.Lib.N25_5BankComplete.splitMean_oddAcross G₁ G P b h M₁ M A B f r hp hg ha hs hm₁ hm hc hf

end IGBlueprint
