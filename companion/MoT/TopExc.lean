import MoT.TopDefs

/-!
# Proof map of Lemma 1.2 and Theorem 1.3 (all nodes open)

* `GoodPair T x y`: what the topology needs from the two paths, without probability.
* E1 to E6: the probability (Lemma 1.2). `ae_goodPair_of_nodes` puts them together.
* D1 to D3: the topology of a good pair (Theorem 1.3), with Proposition 1.1 as the only other input.
Proofs in words.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MoT.Top

/-- `t` is a minimum of `f` on a nondegenerate interval of `[0,T]` which begins or ends at `t`. -/
def OneSidedMin (T : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop := ∃ s ∈ Icc 0 T, s ≠ t ∧ ∀ u ∈ uIcc s t, f t ≤ f u

/-- A good pair of paths. -/
structure GoodPair (T : ℝ) (x y : ℝ → ℝ) : Prop where
  pos : 0 < T
  contx : ContinuousOn x (Icc 0 T)
  conty : ContinuousOn y (Icc 0 T)
  x0 : x 0 = 0
  xT : x T = 0
  y0 : y 0 = 0
  yT : y T = 0
  xpos : ∀ t ∈ Ioo 0 T, 0 < x t
  ypos : ∀ t ∈ Ioo 0 T, 0 < y t
  notBoth : ∀ t ∈ Ioo 0 T, ¬ (OneSidedMin T x t ∧ OneSidedMin T y t)
  threex : ∀ a b h, 0 ≤ a → a < b → b ≤ T → (∀ u ∈ Icc a b, h ≤ x u) → {t ∈ Icc a b | x t = h}.encard ≤ 3
  threey : ∀ a b h, 0 ≤ a → a < b → b ≤ T → (∀ u ∈ Icc a b, h ≤ y u) → {t ∈ Icc a b | y t = h}.encard ≤ 3

/-! ## Topology of a good pair -/

section Deterministic

variable {T : ℝ} {x y : ℝ → ℝ} {C : ℝ}

/-- The boundary of the rectangle. -/
def bdryRect (T C : ℝ) : Set (ℝ × ℝ) := {p ∈ Rect T C | p.1 = 0 ∨ p.1 = T ∨ p.2 = 0 ∨ p.2 = C}

end Deterministic

end MoT.Top
