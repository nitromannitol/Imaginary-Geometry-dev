import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N5_3LiftEdge

/-! 27.1: the principal lift on the right half-plane, and the bound on a past curve. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem PrincipalAngle {x : ℝ} {z : ℂ} (hx : ArgOf x z) (hz : 0 < z.re)
    (hs : |x| < π) :
    x = z.arg := by
  have h := N4_2.argOf_arg hx.1
  have hz' : |z.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
  refine N5_3LiftEdge.eq_of_argOf_of_abs_sub_lt hx h ?_
  rw [abs_lt] at hs hz' ⊢
  constructor <;> linarith [hs.1, hs.2, hz'.1, hz'.2, Real.pi_pos]

theorem PastBound {v : ℝ → ℂ} {s : ℝ} (hp : ContinuousOn v (Iic s))
    (hlo : Tendsto (Complex.re ∘ v) atBot atBot) :
    ∃ M : ℝ, ∀ b ≤ s, (v b).re ≤ M := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (hlo.eventually (eventually_lt_atBot 0))
  set a' := min a (s - 1) with ha'
  have has : a' ≤ s := (min_le_right _ _).trans (by linarith)
  have hcont : ContinuousOn (fun b => (v b).re) (Icc a' s) :=
    Complex.continuous_re.comp_continuousOn (hp.mono Icc_subset_Iic_self)
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  refine ⟨max B 0, fun b hb => ?_⟩
  rcases le_total b a' with h | h
  · exact le_trans (ha b (h.trans (min_le_left _ _))).le (le_max_right _ _)
  · exact le_trans (hB ⟨b, ⟨h, hb⟩, rfl⟩) (le_max_left _ _)

end IGBlueprint.Lib.N27_1
