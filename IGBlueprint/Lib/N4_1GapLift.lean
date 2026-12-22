import IGBlueprint.Lib.N4_1GapStrip

/-! # Node 4.1, fact 6 (f'): lifts of the argument and the logarithm of the derivative

Two short general facts. They are stated here, with the proofs of `N29_1.arg_lifts_sub_const` and
`N6_3Arg.continuousAt_logDerivFwd`, because the files of nodes 6.3 and 29.1 import the statement of
node 4.1, which this file has to stay independent of. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open QuantumZipper (fwdMap fwdHull logDerivFwd)

namespace IGBlueprint.Lib.N4_1Gap

open IGBlueprint

theorem argOf_turns {x y : ℝ} {ζ : ℂ} (hx : ArgOf x ζ) (hy : ArgOf y ζ) :
    ∃ n : ℤ, x - y = n * (2 * Real.pi) := by
  have hn : (‖ζ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx.1
  have hc : Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) :=
    mul_left_cancel₀ hn (hx.2.symm.trans hy.2)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hc
  have him := congrArg Complex.im hn
  simp at him
  exact ⟨n, by rw [him]; ring⟩

/-- Continuous arguments of one function on a connected set have a constant difference. -/
theorem lifts_sub_const {X : Type} [TopologicalSpace X] {U : Set X} (hU : IsPreconnected U)
    {a b : X → ℝ} {v : X → ℂ} (ha : ContinuousOn a U) (hb : ContinuousOn b U)
    (harg : ∀ t ∈ U, ArgOf (a t) (v t) ∧ ArgOf (b t) (v t)) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    a x - b x = a y - b y := by
  have hturn : (0 : ℝ) < 2 * Real.pi := by positivity
  let j := fun z => ⌊(a z - b z) / (2 * Real.pi)⌋
  have hj : ∀ z ∈ U, (j z : ℝ) = (a z - b z) / (2 * Real.pi) := by
    intro z hz
    obtain ⟨n, hn⟩ := argOf_turns (harg z hz).1 (harg z hz).2
    have h : (a z - b z) / (2 * Real.pi) = n := by rw [hn, mul_div_cancel_right₀ _ hturn.ne']
    simp [j, h]
  have hjc : ContinuousOn j U := Int.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff.2
    (((ha.sub hb).div_const _).congr hj)
  have heq := hU.constant hjc hx hy
  have := (hj x hx).symm.trans ((congrArg (fun k : ℤ => (k : ℝ)) heq).trans (hj y hy))
  exact (div_left_inj' hturn.ne').mp this

theorem continuousAt_logDeriv {W : ℝ → ℝ} {T : ℝ} (hW : Continuous W) (hT : 0 ≤ T) {z : ℂ}
    (hz : z ∈ QuantumZipper.H \ fwdHull W T) : ContinuousAt (logDerivFwd W T) z := by
  obtain ⟨ε, hε, K, hK⟩ := InteractingSLE.norm_logDerivFwd_sub_le hW hT hz
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun w => ‖w - z‖ * K) (𝓝 z) (𝓝 0) := by
    have : Tendsto (fun w : ℂ => ‖w - z‖ * K) (𝓝 z) (𝓝 (‖z - z‖ * K)) :=
      ((continuous_id.sub continuous_const).norm.mul continuous_const).tendsto z
    rwa [sub_self, norm_zero, zero_mul] at this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [ball_mem_nhds z hε] with w hw
  exact hK w (by rwa [mem_ball, dist_eq_norm] at hw)

end IGBlueprint.Lib.N4_1Gap
