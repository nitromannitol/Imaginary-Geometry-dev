import IGBlueprint.Lib.N24_4Origin

/-! Split a test against a fixed inner disk and the exterior annulus.
Only the latter requires comparison with a compact approximant. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4
open N4_5P Real Metric

theorem local_pair_bound {S : Set ℂ} {b : ℝ} (hb : 0 < b)
    {f : ℂ → ℝ} (hf : f ∈ zeroSpace univ)
    (he : (∫ z in S, f z ^ 2) ≤ 4 * π ^ 2 * b ^ 2 * (2 * π * ‖gradFeat univ f‖ ^ 2))
    {w : ℂ → ℝ} (hw : MemLp w 2 volume) :
    |∫ z in S, f z * w z| ≤
      (Real.sqrt (4 * π ^ 2 * (2 * π)) * (b * Real.sqrt (∫ z, w z ^ 2))) *
        ‖gradFeat univ f‖ := by
  have h := N2_2Ito.abs_integral_mul_le
    ((compact_mem hf.1.continuous hf.2.1).restrict S) (hw.restrict _)
  refine h.trans ((mul_le_mul (Real.sqrt_le_sqrt he)
    (Real.sqrt_le_sqrt (setIntegral_le_integral hw.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _))) (by positivity) (by positivity)).trans ?_)
  rw [show 4 * π ^ 2 * b ^ 2 * (2 * π * ‖gradFeat univ f‖ ^ 2) =
      4 * π ^ 2 * (2 * π) * (b * ‖gradFeat univ f‖) ^ 2 by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  exact le_of_eq (by ring)

theorem split_local {R b : ℝ} {f g w : ℂ → ℝ}
    (hs : Function.support w ⊆ closedBall 0 b) (hg : ∀ z, R ≤ ‖z‖ → g z = 0)
    (hi : Integrable (fun z => f z * w z)) :
    (∫ z, f z * w z) = (∫ z in ball (0 : ℂ) R, f z * w z) +
      ∫ z in ann 0 R b, (f-g) z * w z := by
  have hd : Disjoint (ball (0 : ℂ) R) (ann 0 R b) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    exact (mem_ball.mp hz).not_ge (by simpa [dist_eq_norm] using hz'.1)
  have hu : ∀ z ∉ ball (0 : ℂ) R ∪ ann 0 R b, f z * w z = 0 := by
    intro z hz
    by_cases h : w z = 0
    · simp [h]
    have hzb := mem_closedBall.mp (hs h)
    have hzr := le_of_not_gt (fun h => hz (Or.inl (mem_ball.mpr h)))
    exact (hz (Or.inr (by simpa [ann,dist_eq_norm] using And.intro hzr hzb))).elim
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hu,
    setIntegral_union hd (isClosed_ann 0 R b).measurableSet hi.integrableOn hi.integrableOn]
  congr 1
  refine setIntegral_congr_fun (isClosed_ann 0 R b).measurableSet fun z hz => ?_
  rw [Pi.sub_apply,hg z (by simpa using hz.1),sub_zero]

end IGBlueprint.Lib.N24_4
