import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Lib.N27_1_BankOrder
import IGBlueprint.Lib.N27_1_ReceiverStrip

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem StripOrder {a : Passage} {T l r : ℝ} {f : Flattening} (h : arcStrip a f T l r)
    {K : Set ℂ} {g : ℂ → ℂ} {e : Side} {J : Set ℝ} {p : ℝ → ℝ}
    (hc : ContinuousOn g K) (hi : InjOn g K) {L : ℂ → ℂ → ℝ} (hl : PairLift K g L)
    (hf : PairLift univ f.F f.L) (hv : Convex ℝ K) (hI : Complex.I ∈ K)
    (hr : ∀ z ∈ K, z.im = 0 → (f.F (g z)).im = 0)
    (hs : ∀ z ∈ K, 0 < z.im → 0 < e.sign * (-f.F (g z)).im)
    (hj : ∀ x ∈ J, (x : ℂ) ∈ K)
    (hp : ∀ x ∈ J, p x ∈ Ioo l r ∧ a.pos (p x) = g x) :
    ∀ x ∈ J, ∀ y ∈ J, p x < p y ↔ 0 < e.sign * (x-y) := by
  intro x hx y hy
  have hmono := h.2.2.2.2.1
  have key : ∀ x ∈ J, ∀ y ∈ J, p x < p y → 0 < e.sign * (x-y) := fun x hx y hy hxy => by
    refine BankOrder hc hi hl hf hv hI hr hs (hj x hx) (hj y hy) ?_
    have h' := hmono (Ioo_subset_Icc_self (hp x hx).1) (Ioo_subset_Icc_self (hp y hy).1) hxy
    simpa only [(hp x hx).2, (hp y hy).2] using h'
  refine ⟨key x hx y hy, fun h0 => ?_⟩
  rcases lt_trichotomy (p x) (p y) with h1 | h1 | h1
  · exact h1
  · have : g x = g y := by rw [← (hp x hx).2, ← (hp y hy).2, h1]
    have hxy : x = y := Complex.ofReal_injective (hi (hj x hx) (hj y hy) this)
    rw [hxy, sub_self, mul_zero] at h0
    exact absurd h0 (lt_irrefl _)
  · have h2 := key y hy x hx h1
    have : e.sign * (y - x) = -(e.sign * (x - y)) := by ring
    linarith

end IGBlueprint.Lib.N27_1
