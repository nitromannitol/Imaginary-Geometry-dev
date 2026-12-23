import IGBlueprint.Lib.N79_1FedRchPkc
import IGBlueprint.Lib.N79_1FedRchPts
import IGBlueprint.Lib.N27_1FinLaunch
import IGBlueprint.Lib.N9_3_BankTurn
import IGBlueprint.Lib.WindSwapBase

/-!
# `PockStep` of node 79.1: the argument of the chart of the pocket

`jou_arg`: `joa e` is an argument of the derivative of `jou e`. `jou_tend`: `jou e` is continuous at the points of the ray of the wall. `cal_lift`, `cal_lim`: the
argument `α ∘ jou e + joa e` is calibrated on the side `e.opp`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedRch

open IGBlueprint IGBlueprint.Lib

variable {e : Side} {Ψ : ℂ → ℂ} {α : ℂ → ℝ} {r x₀ : ℝ} {ζ : ℂ}

theorem sq_ne {z : ℂ} (h : z ∈ halfDisk 1) : 1 - z ^ 2 ≠ 0 := fun h0 => by
  have h1 : ‖z ^ 2‖ = 1 := by rw [← sub_eq_zero.1 h0, norm_one]
  rw [norm_pow] at h1
  have := mem_ball_zero_iff.1 h.2; nlinarith [norm_nonneg z]

/-- The derivative of `jou`. -/
theorem jou_deriv (hζ : ζ ∈ H) : HasDerivAt (jou e) (jou e ζ ^ 2 * (1 - jou e ζ ^ 2)⁻¹) ζ := by
  obtain ⟨h1, -, h3⟩ := jou_conf e
  have hz := h3 hζ
  have h0 : jou e ζ ≠ 0 := (jou_spec (e := e) (le_of_lt hζ)).2.1
  have hd : HasDerivAt (jou e) (deriv (jou e) ζ) ζ := (h1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hζ)).hasDerivAt
  have ht : HasDerivAt (tj e) (-(1 + -(jou e ζ ^ 2)⁻¹)) (jou e ζ) := (((hasDerivAt_id _).add (hasDerivAt_inv h0)).neg).add_const _
  have h4 := ht.comp ζ hd
  have h5 : tj e ∘ jou e =ᶠ[𝓝 ζ] id := by
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hζ] with w hw using (jou_spec (e := e) (le_of_lt hw)).2.2
  have h6 := h4.unique ((hasDerivAt_id ζ).congr_of_eventuallyEq h5)
  have h7 := sq_ne hz
  have h8 : deriv (jou e) ζ = jou e ζ ^ 2 * (1 - jou e ζ ^ 2)⁻¹ := by
    field_simp at h6 ⊢
    linear_combination h6
  rwa [h8] at hd

theorem jou_arg (hζ : ζ ∈ H) : ArgOf (joa e ζ) (jou e ζ ^ 2 * (1 - jou e ζ ^ 2)⁻¹) := by
  have hz := (jou_conf e).2.2 hζ
  have h0 : jou e ζ ≠ 0 := (jou_spec (e := e) (le_of_lt hζ)).2.1
  have a1 : ArgOf (jou e ζ).arg (jou e ζ) := ⟨h0, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have a2 : ArgOf (1 - jou e ζ ^ 2).arg (1 - jou e ζ ^ 2) := ⟨sq_ne hz, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have a3 := N9_3.arg_mul (N9_3.arg_mul a1 a1) (N27_1Fin.argOf_inv' a2)
  rw [← sq] at a3
  have a4 := WindSwap.argOf_add_turn a3 (e.select (-1) 0)
  convert a4 using 1
  unfold joa fullTurn
  cases e <;> simp [Side.select] <;> ring

/-- `jou` is continuous at the ray of the wall. -/
theorem jou_tend {x a : ℝ} (h : jou e x = a) : Tendsto (jou e) (𝓝[H] (x : ℂ)) (𝓝[H] (a : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with ζ hζ using ((jou_conf e).2.2 hζ).1⟩
  have h1 : ContinuousWithinAt (pch e id) (closure half) (pt x) := pch_cont continuousOn_id _ (N9_4.pt_mem_closure_half.2 (show 0 ≤ ((x:ℝ):ℂ).im by simp))
  have h2 : Tendsto (pt : ℂ → Sph) (𝓝[H] (x:ℂ)) (𝓝[closure half] (pt x)) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with ζ hζ using subset_closure ⟨ζ, hζ, rfl⟩⟩
  have h3 := h1.tendsto.comp h2
  have h4 : (pch e id ∘ pt : ℂ → Sph) = fun ζ => ((jou e ζ : ℂ) : Sph) := by funext ζ; exact pch_pt
  rw [h4, pch_pt, h] at h3
  exact OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 h3

theorem joa_wall {x a : ℝ} (ha : a ∈ e.ray) (h1 : |a| < 1) (h : jou e x = a) : Tendsto (joa e) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hl := jou_tend h
  have hl' : Tendsto (jou e) (𝓝[H] (x : ℂ)) (𝓝 (a : ℂ)) := hl.mono_right nhdsWithin_le_nhds
  have k1 : Tendsto (fun ζ => (1 - jou e ζ ^ 2).arg) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    have h6 : (0:ℝ) < 1 - a ^ 2 := by nlinarith [abs_lt.1 h1, sq_abs a, abs_nonneg a]
    have h7 : (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have h8 : Tendsto (fun ζ => 1 - jou e ζ ^ 2) (𝓝[H] (x : ℂ)) (𝓝 ((1 - a ^ 2 : ℝ) : ℂ)) := by
      rw [← h7]; exact tendsto_const_nhds.sub (hl'.pow 2)
    have h9 := (Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 h6)).tendsto.comp h8
    rwa [Complex.arg_ofReal_of_nonneg h6.le] at h9
  have k2 : Tendsto (fun ζ => 2 * (jou e ζ).arg + e.select (-(2 * π)) 0) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    have ha' : 0 < e.sign * a := ha
    cases e
    · have h6 := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := (a : ℂ))
        (by rw [Complex.ofReal_re]; simp only [Side.sign] at ha'; linarith) (Complex.ofReal_im _)
      have := ((h6.comp (hl.mono_right (nhdsWithin_mono _ fun z (hz : 0 < z.im) => hz.le))).const_mul 2).add_const (-(2 * π))
      simpa [Side.select] using this
    · have h7 : 0 < a := by simpa [Side.sign] using ha'
      have h9 := (Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 h7)).tendsto.comp hl'
      rw [Complex.arg_ofReal_of_nonneg h7.le] at h9
      simpa [Side.select] using h9.const_mul 2
  have k3 := k2.sub k1
  rw [sub_zero] at k3
  refine k3.congr fun ζ => ?_
  unfold joa; ring

/-- The argument of the chart. -/
theorem cal_lift (hC : Corn Ψ α r x₀ e) (u : ℝ) : Lift H (fun ζ => Ψ (jou e ζ) - u) fun ζ => α (jou e ζ) + joa e ζ := by
  have hs : halfDisk 1 ⊆ halfDisk r := fun z hz => ⟨hz.1, ball_subset_ball (by linarith [hC.two]) hz.2⟩
  obtain ⟨j1, -, j3⟩ := jou_conf e
  have hm : MapsTo (jou e) H (halfDisk r) := fun ζ hζ => hs (j3 hζ)
  refine ⟨(hC.lift.1.comp j1.continuousOn hm).add (joa_cont e), fun ζ hζ => ?_⟩
  have ho : IsOpen (halfDisk r) := QuantumZipper.isOpen_H.inter isOpen_ball
  have h1 := (hC.diff.differentiableAt (ho.mem_nhds (hm hζ))).hasDerivAt.comp ζ (jou_deriv (e := e) hζ)
  have h2 : deriv (fun ζ => Ψ (jou e ζ) - u) ζ = deriv Ψ (jou e ζ) * (jou e ζ ^ 2 * (1 - jou e ζ ^ 2)⁻¹) := (h1.sub_const (u:ℂ)).deriv
  rw [h2]
  exact N9_3.arg_mul (hC.lift.2 _ (hm hζ)) (jou_arg hζ)

theorem cal_lim (hC : Corn Ψ α r x₀ e) {x : ℝ} (hx : x ∈ e.opp.ray) : Tendsto (fun ζ => α (jou e ζ) + joa e ζ) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨a, h1, h2, h3⟩ := jou_wall hx
  simpa using ((hC.flat a h1 (h2.trans (by linarith [hC.two]))).comp (jou_tend h3)).add (joa_wall h1 h2 h3)

end IGBlueprint.Lib.N79_1FedRch
