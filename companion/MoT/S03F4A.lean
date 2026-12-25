import MoT.S03F4Def

/-!
# F4, part A: gradients, energy, functions of finite energy
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F4

open MoT.S03F1 MoT.S03F2

theorem norm_gradient (f : ℂ → ℝ) (z : ℂ) : ‖gradient f z‖ = ‖fderiv ℝ f z‖ := by
  unfold gradient; rw [LinearIsometryEquiv.norm_map]

theorem gradE_gradient (U : Window) (v : ℂ → ℝ) : gradE U (gradient v) = energy (points U) v := by
  unfold gradE energy QuantumZipper.dirichletEnergyOn
  simp only [norm_gradient]

theorem measurable_gradient (v : ℂ → ℝ) : Measurable (gradient v) := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ ℂ).symm.continuous.measurable.comp (measurable_fderiv ℝ v)

theorem measurableSet_points (U : Window) : MeasurableSet (points U) := U.isOpen.measurableSet

/-- A locally integrable function on `U` is a field on `U`. -/
theorem regular_eval {U : Window} {u : ℂ → ℝ} (hu : LocallyIntegrableOn u (points U)) (φ : Test U) :
    regular U u φ = ∫ z, u z * φ z :=
  Lib.N25_2.regular_apply hu φ

theorem integrable_mul_test {U : Window} {u : ℂ → ℝ} (hu : LocallyIntegrableOn u (points U))
    (φ : Test U) : Integrable fun z => u z * φ z := by
  have h1 : IntegrableOn u (tsupport φ) :=
    hu.integrableOn_compact_subset φ.tsupport_subset φ.hasCompactSupport.isCompact
  have h2 : IntegrableOn (fun z => u z * φ z) (tsupport φ) :=
    h1.mul_continuousOn φ.continuous.continuousOn φ.hasCompactSupport.isCompact
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h2
  by_contra h
  exact hz (by simp [image_eq_zero_of_notMem_tsupport h])

theorem FinE.of_mem {V : Set (ℂ → ℝ)} {U : Window} {v : ℂ → ℝ} (hv : v ∈ V)
    (hc : ContinuousOn v (points U)) (hg : MemLp (gradient v) 2 (volume.restrict (points U))) :
    FinE V U v (gradient v) :=
  ⟨hc.locallyIntegrableOn (measurableSet_points U), hg, fun _ => v, fun _ => hv, by simp,
    fun _ => tendsto_const_nhds⟩

theorem gradE_nonneg (U : Window) (G : ℂ → ℂ) : 0 ≤ gradE U G :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

/-- The energy is the square of the `L²` norm. -/
theorem gradE_eq {U : Window} {G : ℂ → ℂ} (hG : MemLp G 2 (volume.restrict (points U))) :
    gradE U G = (2 * π)⁻¹ * (eLpNorm G 2 (volume.restrict (points U))).toReal ^ 2 := by
  unfold gradE
  congr 1
  rw [hG.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofReal
    (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [show ((2 : ℝ)⁻¹) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun _ => by positivity)]

theorem tendsto_gradE {U : Window} {ι : Type} {l : Filter ι} {G : ι → ℂ → ℂ} {G₀ : ℂ → ℂ}
    (hG : ∀ n, MemLp (G n) 2 (volume.restrict (points U)))
    (hG₀ : MemLp G₀ 2 (volume.restrict (points U)))
    (h : Tendsto (fun n => eLpNorm (fun z => G n z - G₀ z) 2 (volume.restrict (points U))) l (𝓝 0)) :
    Tendsto (fun n => gradE U (G n)) l (𝓝 (gradE U G₀)) := by
  simp only [gradE_eq (hG _), gradE_eq hG₀]
  refine Tendsto.const_mul _ (Tendsto.pow ?_ 2)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h)
  have h1 := norm_sub_norm_le ((hG n).toLp _) (hG₀.toLp _)
  have h2 := abs_norm_sub_norm_le ((hG n).toLp _) (hG₀.toLp _)
  rw [← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at h2
  exact h2

end MoT.S03F4
