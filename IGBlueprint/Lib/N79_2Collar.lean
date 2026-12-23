import IGBlueprint.Lib.N79_2DiskCorr
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N4_1Corr
import IGBlueprint.Lib.N27_1Fields

/-! A field read on a collar, compared with a field of the disk.

`f` maps the window `A` conformally into the disk, onto a set which contains an annulus at the
circle. The field of `A` with mean `m ∘ f + g` is the pullback through `f` of the field of the image
with mean `m`, plus `g`. Hence, read in a subwindow `V`, it is absolutely continuous with respect to
the field of the disk with mean `M` read through `f` with the shift `g`, if `m - M` is harmonic and
vanishes on the circle. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N79_2

open IGBlueprint LQGMetric InteractingSLE.GFF IGBlueprint.Lib.N25_2 IGBlueprint.Lib.N4_1
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

variable {A V W : Window} {f : ℂ → ℂ} {m g M mphys : ℂ → ℝ}

/-- The law of a field depends on its mean only inside the window. -/
theorem gffLaw_congr {U : Window} {m m' : ℂ → ℝ} (h : EqOn m m' (points U)) :
    gffLaw U m = gffLaw U m' := by
  have e : ∀ φ : Test U, ∫ z, m z * φ z = ∫ z, m' z * φ z := fun φ => by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points U
    · simp only [h hz]
    · have : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun h' => hz (φ.tsupport_subset h'))
      simp only [this, mul_zero]
  unfold gffLaw GFF
  simp only [e]

/-- A change of the mean is a translation of the field. -/
theorem map_add_gffLaw_zero {E : Window} {β : ℂ → ℝ} (hE : ZBAdmissible E)
    (hβ : LocallyIntegrableOn β (points E)) :
    (gffLaw E fun _ => 0).map (fun w => w + regular E β) = gffLaw E β := by
  haveI : IsProbabilityMeasure (gffLaw E fun _ => (0 : ℝ)) :=
    isProbabilityMeasure_gffLaw hE locallyIntegrableOn_zero
  have hadd : Measurable fun w : Fld E => w + regular E β := measurable_add_fld _
  refine IGBlueprint.Lib.N27_1.map_eq_gffLaw_of hE hβ ((gff_iff hβ).2 ⟨inferInstance, hadd, ?_⟩)
  simp only [add_sub_cancel_right]
  exact isZeroBoundaryGFF_gffLaw_zero hE

theorem restrictDist_self {U : Window} (T : Fld U) : restrictDist U T = T :=
  ContinuousLinearMap.ext fun φ => congrArg T (by
    ext z; exact congrFun (coe_testIncl le_rfl φ) z)

/-- **Conformal invariance.** The field of `A` with mean `m ∘ f + g` is the field of the image with
mean `m`, pulled back through `f`, plus `g`. -/
theorem map_pullAdd_gffLaw
    (hfd : DifferentiableOn ℂ f (points A)) (hfi : InjOn f (points A))
    (hfD : MapsTo f (points A) (ball 0 1))
    (hmc : ContinuousOn m (f '' points A)) (hgc : ContinuousOn g (points A)) :
    (gffLaw (imgWin A f hfd hfi) m).map (pullAdd (U := imgWin A f hfd hfi) A f g) =
      gffLaw A (fun z => m (f z) + g z) := by
  set W := imgWin A f hfd hfi with hW
  have hd0 : ∀ z ∈ points A, deriv f z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn A.isOpen hfd hfi hz
  have hWa : ZBAdmissible W := zbAdmissible_of_subset_disk hfD.image_subset
  have hml : LocallyIntegrableOn m (points W) := hmc.locallyIntegrableOn W.isOpen.measurableSet
  have hA : ZBAdmissible A := zbAdmissible_of_conf (bij_imgWin hfd hfi) hWa
  have hmf : ContinuousOn (fun z => m (f z)) (points A) :=
    hmc.comp hfd.continuousOn (mapsTo_image f (points A))
  have hmfl : LocallyIntegrableOn (fun z => m (f z)) (points A) :=
    hmf.locallyIntegrableOn A.isOpen.measurableSet
  have hgl : LocallyIntegrableOn g (points A) := hgc.locallyIntegrableOn A.isOpen.measurableSet
  have hsl : LocallyIntegrableOn (fun z => m (f z) + g z) (points A) :=
    (hmf.add hgc).locallyIntegrableOn A.isOpen.measurableSet
  set ψ : Fld W → Fld A := distPullback (bij_imgWin hfd hfi) with hψ
  have hψm : Measurable ψ := measurable_distPullback (bij_imgWin hfd hfi)
  have hψlaw : (gffLaw W fun _ => 0).map ψ = gffLaw A fun _ => 0 :=
    map_eq_gffLaw_zero hA (isZeroBoundaryGFF_distPullback (bij_imgWin hfd hfi)
      (isZeroBoundaryGFF_gffLaw_zero hWa))
  have hself (x : Fld A) : restrictField (U := A) A x = x := by
    rw [restrictField_eq le_rfl, restrictDist_self]
  have hsum : regular A (fun z => m (f z)) + regular A g = regular A (fun z => m (f z) + g z) := by
    refine fld_ext fun φ => ?_
    show (regular A fun z => m (f z)) φ + (regular A g) φ = _
    rw [regular_apply hmfl, regular_apply hgl, regular_apply hsl, ← integral_add]
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only
      ring
    · exact integrable_mul_test_locW hmfl φ
    · exact integrable_mul_test_locW hgl φ
  have hpull (S : Fld W) : pullAdd (U := W) A f g (S + regular W m) =
      ψ S + regular A (fun z => m (f z) + g z) := by
    rw [pullAdd_eq_pull hfd hfi le_rfl le_rfl hd0 hgl, restrictDist_self, distPullback_add',
      pull_rep hfd hfi (fun φ => regular_apply hml φ) hmfl, hself, ← hψ, add_assoc, hsum]
  have hPm : Measurable (pullAdd (U := W) A f g) := by
    have e : pullAdd (U := W) A f g = fun T => restrictField A (ψ T) + regular A g := by
      funext T
      rw [pullAdd_eq_pull hfd hfi le_rfl le_rfl hd0 hgl, restrictDist_self]
    rw [e]
    simp only [hself]
    exact (measurable_add_fld (regular A g)).comp hψm
  rw [← map_add_gffLaw_zero hWa hml, Measure.map_map hPm (measurable_add_fld _),
    ← map_add_gffLaw_zero hA hsl, ← hψlaw, Measure.map_map (measurable_add_fld _) hψm]
  exact congrArg (fun F => (gffLaw W fun _ => 0).map F) (funext hpull)

/-- **The collar comparison.** -/
theorem collar_ac (hVA : V ≤ A) (hne : (points V).Nonempty)
    (hfd : DifferentiableOn ℂ f (points A)) (hfi : InjOn f (points A))
    (hfD : MapsTo f (points A) (ball 0 1))
    (hclO : closure (f '' points V) ∩ ball 0 1 ⊆ f '' points A) {r0 : ℝ} (hr0 : r0 < 1)
    (hann : ∀ z : ℂ, r0 < ‖z‖ → ‖z‖ < 1 → z ∈ f '' points A)
    (hM : LocallyIntegrableOn M (points dWin)) (hMc : ContinuousOn M (f '' points A))
    (hmc : ContinuousOn m (f '' points A)) (hgc : ContinuousOn g (points A))
    (hmg : ∀ z ∈ points A, m (f z) + g z = mphys z)
    (hd : InnerProductSpace.HarmonicOnNhd (fun z => m z - M z) (f '' points A))
    (hd0 : ∀ ζ : ℂ, ‖ζ‖ = 1 → Tendsto (fun z => m z - M z) (𝓝[ball 0 1] ζ) (𝓝 0)) :
    IsProbabilityMeasure (gffLaw A mphys) ∧
      (gffLaw A mphys).map (restrictField V) ≪
        (gffLaw dWin M).map (pullAdd (U := dWin) V f g) := by
  have hfdV : DifferentiableOn ℂ f (points V) := hfd.mono hVA
  have hfiV : InjOn f (points V) := hfi.mono hVA
  have hd0A : ∀ z ∈ points A, deriv f z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn A.isOpen hfd hfi hz
  have hd0V : ∀ z ∈ points V, deriv f z ≠ 0 := fun z hz => hd0A z (hVA hz)
  have hgl : LocallyIntegrableOn g (points A) := hgc.locallyIntegrableOn A.isOpen.measurableSet
  have hglV : LocallyIntegrableOn g (points V) :=
    (hgc.mono hVA).locallyIntegrableOn V.isOpen.measurableSet
  set W := imgWin A f hfd hfi with hW
  set Ob := imgWin V f hfdV hfiV with hOb
  have hObW : Ob ≤ W := image_mono (f := f) hVA
  have hWd : W ≤ dWin := fun z hz => by
    change z ∈ points dWin
    rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]
    exact hfD.image_subset hz
  have hObd : Ob ≤ dWin := hObW.trans hWd
  have hA : ZBAdmissible A := zbAdmissible_of_conf (bij_imgWin hfd hfi)
    (zbAdmissible_of_subset_disk hfD.image_subset)
  -- the mean
  have hmean : gffLaw A mphys = gffLaw A (fun z => m (f z) + g z) :=
    gffLaw_congr fun z hz => (hmg z hz).symm
  have hlaw : gffLaw A mphys = (gffLaw W m).map (pullAdd (U := W) A f g) := by
    rw [hmean]
    exact (map_pullAdd_gffLaw hfd hfi hfD hmc hgc).symm
  have hmfg : ContinuousOn (fun z => m (f z) + g z) (points A) :=
    (hmc.comp hfd.continuousOn (mapsTo_image f (points A))).add hgc
  have hprob : IsProbabilityMeasure (gffLaw A mphys) := by
    rw [hmean]
    exact isProbabilityMeasure_gffLaw hA (hmfg.locallyIntegrableOn A.isOpen.measurableSet)
  -- reading in `V` factors through `Ob`
  set Φ : Fld Ob → Fld V := fun v =>
    restrictField V (distPullback (bij_imgWin hfdV hfiV) v) + regular V g with hΦ
  have hfac : ∀ (U : Window), Ob ≤ U → pullAdd (U := U) V f g = Φ ∘ restrictField (U := U) Ob := by
    intro U hU
    funext T
    rw [pullAdd_eq_pull hfdV hfiV hU le_rfl hd0V hglV T]
    simp only [Function.comp_apply, hΦ, restrictField_eq hU]
    rfl
  have hrV : (restrictField (U := V) V) = restrictDist V := funext (restrictField_eq le_rfl)
  have hΦm : Measurable Φ := by
    have h1 : Measurable (restrictField (U := V) V) := by
      rw [hrV]; exact measurable_restrictDist V
    exact (measurable_add_fld (regular V g)).comp
      (h1.comp (measurable_distPullback (bij_imgWin hfdV hfiV)))
  have hrOb : ∀ (U : Window), Ob ≤ U → Measurable (restrictField (U := U) Ob) := by
    intro U hU
    rw [funext (restrictField_eq hU)]
    exact measurable_restrictDist Ob
  have hPm : Measurable (pullAdd (U := W) A f g) := by
    have e : pullAdd (U := W) A f g = fun T => restrictField A
        (distPullback (bij_imgWin hfd hfi) T) + regular A g := by
      funext T
      rw [pullAdd_eq_pull hfd hfi le_rfl le_rfl hd0A hgl, restrictDist_self]
    have h1 : Measurable (restrictField (U := A) A) := by
      rw [funext (restrictField_eq le_rfl)]; exact measurable_restrictDist A
    rw [e]
    exact (measurable_add_fld (regular A g)).comp
      (h1.comp (measurable_distPullback (bij_imgWin hfd hfi)))
  have hrVA : Measurable (restrictField (U := A) V) := by
    rw [funext (restrictField_eq hVA)]; exact measurable_restrictDist V
  have hcomp : restrictField V ∘ pullAdd (U := W) A f g = pullAdd (U := W) V f g := by
    funext T
    simp only [Function.comp_apply]
    rw [pullAdd_eq_pull hfd hfi le_rfl le_rfl hd0A hgl T,
      pullAdd_eq_pull hfd hfi le_rfl hVA hd0A hglV T, restrictDist_self]
    refine fld_ext fun φ => ?_
    rw [restrictField_eq hVA, restrictDist_apply]
    show (restrictField A (distPullback (bij_imgWin hfd hfi) T)) (testIncl V A φ) +
        (regular A g) (testIncl V A φ) =
      (restrictField V (distPullback (bij_imgWin hfd hfi) T)) φ + (regular V g) φ
    rw [restrictField_eq le_rfl, restrictDist_self, restrictField_eq hVA, restrictDist_apply,
      regular_apply hgl, regular_apply hglV, coe_testIncl hVA]
  have hread : (gffLaw A mphys).map (restrictField V) =
      ((gffLaw W m).map (restrictField Ob)).map Φ := by
    rw [hlaw, Measure.map_map hrVA hPm, hcomp, hfac W hObW, Measure.map_map hΦm (hrOb W hObW)]
  have hdisk : ((gffLaw dWin M).map (restrictField Ob)).map Φ =
      (gffLaw dWin M).map (pullAdd (U := dWin) V f g) := by
    rw [hfac dWin hObd, Measure.map_map hΦm (hrOb dWin hObd)]
  have heq : Equivalent ((gffLaw W m).map (restrictField Ob))
      ((gffLaw dWin M).map (restrictField Ob)) :=
    equivalent_disk_window hM hfD.image_subset hObW hclO hr0 hann (hne.image f) hMc hmc hd hd0
  refine ⟨hprob, ?_⟩
  rw [hread, ← hdisk]
  exact heq.1.map hΦm

end IGBlueprint.Lib.N79_2

#print axioms IGBlueprint.Lib.N79_2.collar_ac
