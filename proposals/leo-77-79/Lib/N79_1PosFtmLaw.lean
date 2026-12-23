import IGBlueprint.Lib.N79_2Collar
import IGBlueprint.Lib.N4_1Mk

/-! # `TubeMeanStep`: the law of the field of the half-plane, read in a window

`read_law`: `f` maps the window `A` conformally onto the half-plane. The field with mean `m`, read through `f` in a smaller window `V` with the shift
`g`, is the zero boundary field of `A`, restricted to `V`, plus `m ∘ f + g` (as `N79_2.map_pullAdd_gffLaw`, which is for the disk). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N79_1Pos.Ftm

open IGBlueprint LQGMetric InteractingSLE.GFF IGBlueprint.Lib.N25_2 IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N79_2
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

variable {A V : Window} {f : ℂ → ℂ} {m g : ℂ → ℝ}

theorem img_law (hVA : V ≤ A) (hfd : DifferentiableOn ℂ f (points A)) (hfi : InjOn f (points A))
    (hWa : ZBAdmissible (imgWin A f hfd hfi)) (hmc : ContinuousOn m (f '' points A)) (hgc : ContinuousOn g (points A)) :
    Measurable (pullAdd (U := imgWin A f hfd hfi) V f g) ∧
      (gffLaw (imgWin A f hfd hfi) m).map (pullAdd (U := imgWin A f hfd hfi) V f g) =
        (gffLaw A fun _ => 0).map fun Z => restrictField V Z + regular V fun z => m (f z) + g z := by
  set W := imgWin A f hfd hfi with hW
  have hd0 : ∀ z ∈ points A, deriv f z ≠ 0 := fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn A.isOpen hfd hfi hz
  have hml : LocallyIntegrableOn m (points W) := hmc.locallyIntegrableOn W.isOpen.measurableSet
  have hA : ZBAdmissible A := zbAdmissible_of_conf (bij_imgWin hfd hfi) hWa
  have hmf : ContinuousOn (fun z => m (f z)) (points A) := hmc.comp hfd.continuousOn (mapsTo_image f (points A))
  have hmfl : LocallyIntegrableOn (fun z => m (f z)) (points A) := hmf.locallyIntegrableOn A.isOpen.measurableSet
  have hmfV : LocallyIntegrableOn (fun z => m (f z)) (points V) := (hmf.mono hVA).locallyIntegrableOn V.isOpen.measurableSet
  have hgV : LocallyIntegrableOn g (points V) := (hgc.mono hVA).locallyIntegrableOn V.isOpen.measurableSet
  have hsV : LocallyIntegrableOn (fun z => m (f z) + g z) (points V) :=
    ((hmf.add hgc).mono hVA).locallyIntegrableOn V.isOpen.measurableSet
  set ψ : Fld W → Fld A := distPullback (bij_imgWin hfd hfi) with hψ
  have hψm : Measurable ψ := measurable_distPullback (bij_imgWin hfd hfi)
  have hψlaw : (gffLaw W fun _ => 0).map ψ = gffLaw A fun _ => 0 :=
    map_eq_gffLaw_zero hA (isZeroBoundaryGFF_distPullback (bij_imgWin hfd hfi) (isZeroBoundaryGFF_gffLaw_zero hWa))
  have hrm : Measurable (restrictField (U := A) V) := by
    rw [funext (restrictField_eq hVA)]; exact measurable_restrictDist V
  have hform : pullAdd (U := W) V f g = fun T => restrictField V (ψ T) + regular V g := by
    funext T
    rw [pullAdd_eq_pull hfd hfi le_rfl hVA hd0 hgV, restrictDist_self]
  have hPm : Measurable (pullAdd (U := W) V f g) := by
    rw [hform]; exact (measurable_add_fld (regular V g)).comp (hrm.comp hψm)
  refine ⟨hPm, ?_⟩
  have hpull (S : Fld W) : pullAdd (U := W) V f g (S + regular W m) = restrictField V (ψ S) + regular V fun z => m (f z) + g z := by
    rw [hform]
    show restrictField V (ψ (S + regular W m)) + regular V g = _
    rw [hψ, distPullback_add', pull_rep hfd hfi (fun φ => regular_apply hml φ) hmfl, ← hψ]
    refine fld_ext fun φ => ?_
    rw [restrictField_eq hVA, restrictField_eq hVA]
    show (ψ S) (testIncl V A φ) + (regular A fun z => m (f z)) (testIncl V A φ) + (regular V g) φ =
      (ψ S) (testIncl V A φ) + (regular V fun z => m (f z) + g z) φ
    rw [regular_apply hmfl, regular_apply hgV, regular_apply hsV, coe_testIncl hVA, add_assoc, ← integral_add]
    · congr 1
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only
      ring
    · exact integrable_mul_test_locW hmfV φ
    · exact integrable_mul_test_locW hgV φ
  have hadd : Measurable fun Z : Fld A => restrictField V Z + regular V fun z => m (f z) + g z := (measurable_add_fld _).comp hrm
  rw [← map_add_gffLaw_zero hWa hml, Measure.map_map hPm (measurable_add_fld _), ← hψlaw, Measure.map_map hadd hψm]
  exact congrArg (fun F => (gffLaw W fun _ => 0).map F) (funext hpull)

/-- **The reading of the field of the half-plane.** -/
theorem read_law (hVA : V ≤ A) (hfd : DifferentiableOn ℂ f (points A)) (hfi : InjOn f (points A)) (himg : f '' points A = points hWin)
    (hmc : ContinuousOn m (points hWin)) (hgc : ContinuousOn g (points A)) :
    Measurable (pullAdd (U := hWin) V f g) ∧
      (gffLaw hWin m).map (pullAdd (U := hWin) V f g) =
        (gffLaw A fun _ => 0).map fun Z => restrictField V Z + regular V fun z => m (f z) + g z := by
  have e : imgWin A f hfd hfi = hWin := SetLike.coe_injective himg
  have hWa : ZBAdmissible (imgWin A f hfd hfi) := by rw [e]; exact hWin_adm'
  have h := img_law hVA hfd hfi hWa (by rw [himg]; exact hmc) hgc
  rwa [e] at h

end IGBlueprint.Lib.N79_1Pos.Ftm
