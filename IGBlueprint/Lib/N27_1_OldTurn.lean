import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Lib.N27_1_ReceiverStrip

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem OldTurn {a : Passage} {T l r : ℝ} {f : Flattening} (h : arcStrip a f T l r)
    {K : Set ℂ} {g : ℂ → ℂ} {e : Side} {J : Set ℝ} {p : ℝ → ℝ} {L : ℂ → ℂ → ℝ}
    (hl : PairLift K g L)
    (hj : ∀ x ∈ J, (x : ℂ) ∈ K)
    (hp : ∀ x ∈ J, p x ∈ Ioo l r ∧ a.pos (p x) = g x)
    (ho : ∀ x ∈ J, ∀ y ∈ J, p x < p y ↔ 0 < e.sign * (x-y))
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (hxy : 0 < e.sign * (x-y)) :
    ∃ n : ℤ, a.arg (p x) (p y) - (e.select 0 π + L x y) = n * fullTurn := by
  have hpxy : p x < p y := (ho x hx y hy).2 hxy
  have hmem : (p x, p y) ∈ secantDomain (Icc l r) :=
    ⟨Ioo_subset_Icc_self (hp x hx).1, Ioo_subset_Icc_self (hp y hy).1, hpxy⟩
  have ha := h.2.2.2.1.2 _ hmem
  simp only [(hp x hx).2, (hp y hy).2] at ha
  have hgap := N27_2.ray_gap e (x := y) (y := x) (by rw [mul_sub] at hxy; linarith)
  have h1 : ArgOf (e.select 0 π) ((y:ℂ) - x) := by
    refine ⟨sub_ne_zero.2 hgap.1, ?_⟩
    rw [← hgap.2]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  have h2 := N27_2.arg_mul h1 (hl.2 x (hj x hx) y (hj y hy) hgap.1.symm).1
  rw [mul_div_cancel₀ _ (sub_ne_zero.2 hgap.1)] at h2
  exact ArcTurn.argOf_sub ha h2

end IGBlueprint.Lib.N27_1
