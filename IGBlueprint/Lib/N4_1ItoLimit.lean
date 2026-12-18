import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A martingale test can have a pathwise error controlled by
a term small in mean plus a uniformly bounded remainder small
path by path. No measurable choice of a modulus of continuity
or of a pathwise mesh size is needed. -/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory Set
namespace IGBlueprint.Lib.N4_1

theorem zero_of_approximate_integrals {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Ω → ℝ} {S C : ℕ → Ω → ℝ} {B : ℝ}
    (hf : Integrable F P) (hs : ∀ n, Integrable (S n) P) (hz : ∀ n, ∫ ω, S n ω ∂P = 0)
    (hc : ∀ n, Integrable (C n) P) (hc' : Tendsto (fun n => ∫ ω, C n ω ∂P) atTop (𝓝 0))
    (hb : 0 ≤ B) (hbound : ∀ n, ∀ᵐ ω ∂P, |F ω - S n ω| ≤ C n ω + B)
    (hsmall : ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |F ω - S n ω| ≤ C n ω + ε) :
    ∫ ω, F ω ∂P = 0 := by
  let R := fun n ω => max (|F ω - S n ω| - C n ω) 0
  have hi (n) : Integrable (R n) P :=
    (((hf.sub (hs n)).abs).sub (hc n)).sup (integrable_const 0)
  have hlim : Tendsto (fun n => ∫ ω, R n ω ∂P) atTop (𝓝 0) := by
    have h : Tendsto (fun n => ∫ ω, R n ω ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => B)
        (fun n => (hi n).aestronglyMeasurable) (integrable_const _) ?_ ?_
      · intro n
        filter_upwards [hbound n] with ω h
        rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith) hb
      · filter_upwards [hsmall] with ω h
        refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun n =>
          hx.trans_le (le_max_right _ _),?_⟩
        intro y hy
        filter_upwards [h (y/2) (by linarith)] with n hn
        exact max_lt (by linarith) hy
    simpa using h
  suffices |∫ ω, F ω ∂P| ≤ 0 from abs_nonpos_iff.mp this
  refine ge_of_tendsto (show Tendsto (fun n => (∫ ω, C n ω ∂P) + ∫ ω, R n ω ∂P)
    atTop (𝓝 0) by simpa only [zero_add] using hc'.add hlim) ?_
  filter_upwards with n
  calc
    |∫ ω, F ω ∂P| = |∫ ω, F ω - S n ω ∂P| := by rw [integral_sub hf (hs n),hz n,sub_zero]
    _ ≤ ∫ ω, |F ω - S n ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, C n ω + R n ω ∂P := by
      refine integral_mono (hf.sub (hs n)).abs ((hc n).add (hi n)) fun ω => ?_
      exact sub_le_iff_le_add'.mp (le_max_left _ _)
    _ = _ := integral_add (hc n) (hi n)

end IGBlueprint.Lib.N4_1
