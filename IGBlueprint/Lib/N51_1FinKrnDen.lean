import IGBlueprint.Lib.N51_1FinKrnFld
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Node 51.1, `DenStep`

A linear form on the tests of the half-plane which is bounded by a weighted square norm has a locally integrable density (Hahn-Banach and
the theorem of Riesz). Its values on the mollifiers at `q` tend to the density at almost every `q`, so the density is zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical RealInnerProductSpace Convolution ContDiff

namespace IGBlueprint.Lib.N51_1Fin.Krn

open IGBlueprint IGBlueprint.Lib

/-- A bounded form on a linear image in a Hilbert space is a scalar product. -/
theorem exists_riesz {E F : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (e : E →ₗ[ℝ] F) (ℓ : E →ₗ[ℝ] ℝ) {C : ℝ} (h : ∀ x, |ℓ x| ≤ C * ‖e x‖) : ∃ u : F, ∀ x, ℓ x = ⟪u, e x⟫ := by
  have hk : LinearMap.ker e ≤ LinearMap.ker ℓ := fun x hx => by
    have h1 := h x
    rw [LinearMap.mem_ker.1 hx, norm_zero, mul_zero] at h1
    exact LinearMap.mem_ker.2 (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _)))
  let f : LinearMap.range e →ₗ[ℝ] ℝ := ((LinearMap.ker e).liftQ ℓ hk).comp e.quotKerEquivRange.symm.toLinearMap
  have hf : ∀ x (hx : e x ∈ LinearMap.range e), f ⟨e x, hx⟩ = ℓ x := fun x hx => by
    show ((LinearMap.ker e).liftQ ℓ hk) (e.quotKerEquivRange.symm ⟨e x, hx⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    exact Submodule.liftQ_apply _ _ _
  let f' : StrongDual ℝ (LinearMap.range e) := f.mkContinuous C fun ⟨_, ⟨x, rfl⟩⟩ => by
    rw [hf x ⟨x, rfl⟩, Real.norm_eq_abs]; exact h x
  obtain ⟨g, hg, -⟩ := _root_.exists_extension_norm_eq (LinearMap.range e) f'
  refine ⟨(InnerProductSpace.toDual ℝ F).symm g, fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, ← hf x ⟨x, rfl⟩]
  exact (hg ⟨e x, ⟨x, rfl⟩⟩).symm

theorem memLp_wt (φ : HTest) : MemLp (fun w : ℂ => φ w * ‖w‖) 2 volume :=
  (φ.continuous.mul continuous_norm).memLp_of_hasCompactSupport φ.hasCompactSupport.mul_right

/-- The mollifiers. -/
def bmp (n : ℕ) : ContDiffBump (0 : ℂ) := ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩

theorem bmp_supp (n : ℕ) (q : ℂ) : tsupport (fun w => (bmp n).normed volume (q - w)) ⊆ Metric.closedBall q (1 / ((n : ℝ) + 1)) := by
  refine closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall
  have h1 : q - w ∈ Function.support ((bmp n).normed volume) := hw
  rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff] at h1
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact h1.le

theorem bmp_le (n : ℕ) (x : ℂ) : |(bmp n).normed volume x| ≤ 4 / π / (1 / ((n : ℝ) + 1)) ^ 2 := by
  have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rw [abs_of_nonneg ((bmp n).nonneg_normed x)]
  refine ((bmp n).normed_le_div_measure_closedBall_rIn volume x).trans (le_of_eq ?_)
  have h1 : volume.real (Metric.closedBall (0 : ℂ) (bmp n).rIn) = π * (1 / ((n : ℝ) + 1) / 2) ^ 2 := by
    have h2 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) / 2 := by positivity
    show (volume (Metric.closedBall (0 : ℂ) (1 / ((n : ℝ) + 1) / 2))).toReal = _
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal h2, mul_comm]
    rfl
  rw [h1]
  have := Real.pi_pos
  field_simp
  ring

/-- **The step `DenStep`.** -/
theorem denStep : DenStep := by
  rintro ℓ ⟨C, hC⟩ hz
  let e : HTest →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℂ) :=
    { toFun := fun φ => (memLp_wt φ).toLp _
      map_add' := fun φ ψ => by
        refine Eq.trans ?_ (MemLp.toLp_add (memLp_wt φ) (memLp_wt ψ))
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun w => add_mul (φ w) (ψ w) ‖w‖)
      map_smul' := fun c φ => by
        refine Eq.trans ?_ (MemLp.toLp_const_smul c (memLp_wt φ))
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun w => mul_assoc c (φ w) ‖w‖) }
  have hn : ∀ φ, √(∫ w : ℂ, (φ w * ‖w‖) ^ 2) = ‖e φ‖ := fun φ => by
    rw [← Real.sqrt_sq (norm_nonneg (e φ)), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    refine integral_congr_ae ((memLp_wt φ).coeFn_toLp.mono fun x hx => ?_)
    show _ = ⟪(e φ) x, (e φ) x⟫
    rw [show (e φ) x = _ from hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  obtain ⟨u, hu⟩ := exists_riesz e ℓ fun φ => hn φ ▸ hC φ
  set G : ℂ → ℝ := fun w => ‖w‖ * u w with hG
  have hint : ∀ φ : HTest, ℓ φ = ∫ w, φ w * G w := fun φ => by
    rw [hu φ, L2.inner_def]
    refine integral_congr_ae ((memLp_wt φ).coeFn_toLp.mono fun x hx => ?_)
    show ⟪u x, (e φ) x⟫ = _
    rw [show (e φ) x = _ from hx, hG, real_inner_comm]
    show ⟪φ x * ‖x‖, u x⟫ = _
    rw [RCLike.inner_apply, conj_trivial]; ring
  have hGi : LocallyIntegrable G volume := by
    have h1 : LocallyIntegrable (u : ℂ → ℝ) volume := (Lp.memLp u).locallyIntegrable one_le_two
    exact h1.continuous_mul continuous_norm
  have hδ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := bmp) (l := atTop) (K := 2) hδ
    (Eventually.of_forall fun n => by show 1 / ((n:ℝ) + 1) ≤ 2 * (1 / ((n:ℝ) + 1) / 2); linarith) hGi
  have h2 : ∀ᵐ q ∂(volume : Measure ℂ), q ∈ H → G q = 0 := by
    filter_upwards [h1] with q hq hqH
    obtain ⟨ε, hε, hεH⟩ := Metric.isOpen_iff.1 N49_1Fin.Cu.isOpen_H q hqH
    have h3 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε := hδ.eventually (gt_mem_nhds hε)
    let φ : ℕ → HTest := fun n => if h : 1 / ((n : ℝ) + 1) < ε then
      ⟨fun w => (bmp n).normed volume (q - w), (bmp n).contDiff_normed.comp (contDiff_const.sub contDiff_id),
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q (1 / ((n : ℝ) + 1))) (subset_closure.trans (bmp_supp n q)),
        (bmp_supp n q).trans ((Metric.closedBall_subset_ball h).trans hεH)⟩ else 0
    have hφ : ∀ n : ℕ, 1 / ((n : ℝ) + 1) < ε → ∀ w, φ n w = (bmp n).normed volume (q - w) := fun n h w => by
      show (if h : _ then _ else _ : HTest) w = _
      rw [dite_eq_left h]; rfl
    refine tendsto_nhds_unique hq ((hz q hqH φ ⟨4 / π, _, hδ, ?_⟩).congr' ?_)
    · filter_upwards [h3] with n hn
      have e1 : (φ n : ℂ → ℝ) = fun w => (bmp n).normed volume (q - w) := funext (hφ n hn)
      exact ⟨by positivity, by rw [e1]; exact bmp_supp n q, fun w => by rw [hφ n hn]; exact bmp_le n _⟩
    · filter_upwards [h3] with n hn
      rw [hint, convolution_lsmul_swap]
      exact integral_congr_ae (ae_of_all _ fun w => by show φ n w * _ = _ * _; rw [hφ n hn])
  intro φ
  rw [hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h2] with w hw
  by_cases h : w ∈ H
  · show _ * _ = _; rw [hw h, mul_zero]; rfl
  · show _ * _ = _; rw [image_eq_zero_of_notMem_tsupport fun h' => h (φ.tsupport_subset h'), zero_mul]; rfl

end IGBlueprint.Lib.N51_1Fin.Krn
