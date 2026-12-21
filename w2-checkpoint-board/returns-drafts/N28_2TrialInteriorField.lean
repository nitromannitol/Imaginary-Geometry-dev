import IGBlueprint.Lib.N28_2ConformalFieldLaw
import IGBlueprint.Lib.N21_3Ext
import IGBlueprint.Lib.N22_1CutCore

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory
open LQGMetric InteractingSLE.GFF SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N25_2 N21_2

/-- Restricting a conformally pulled field is the same distribution
as pulling back the exact restriction on the image subwindow. -/
theorem restrict_distPullback {A B V W : Window} {f : ℂ→ℂ}
    (hf : IsConformalBijection f B A) (hf' : IsConformalBijection f W V)
    (hWB : W≤B) (hVA : V≤A) (h : Fld A) :
    restrictField W (distPullback hf h)=distPullback hf' (restrictField V h) := by
  apply DFunLike.ext
  intro φ
  rw [N2_3R.restrictField_apply hWB,distPullback_apply,distPullback_apply,N2_3R.restrictField_apply hVA]
  congr 1
  apply DFunLike.ext
  intro z
  rw [asTest_apply_of_le hVA]
  exact (congrFun (N21_3.coe_confPushTest_restrict hf hf' hWB
    (asTest B φ) φ (funext (asTest_apply_of_le hWB φ))) z).symm

/-- A normalized word reference field, mapped back through an
actual interior chart and its harmonic correction, has the same
null sets on a buffered physical window as any proper physical
background field. The entire cap need not be compactly contained
in the physical ambient domain. -/
theorem trial_interior_field_equiv {U A B V W D : Window}
    {m : ℂ→ℝ} {m' : ℂ→ℝ} {g : ℂ→ℝ}
    (hU : Greenian U) (hm : Harmonic (points U) m)
    (hD : Greenian D) (hm' : Harmonic (points D) m')
    (hAD : A≤D) (hBU : B≤U) (hA : (points A).Nonempty) (hB : (points B).Nonempty)
    (hVA : insideCompactly V A) (hWB : insideCompactly W B)
    {f : ℂ→ℂ} (hf : IsConformalBijection f B A) (hf' : IsConformalBijection f W V)
    (hg : Harmonic (points B) g) :
    Equivalent ((gffLaw D m').map (fun h=>distPullback hf' (restrictField V h)+regular W g))
      ((gffLaw U m).map (restrictField W)) := by
  have hVA' : V≤A := subset_closure.trans hVA.2
  have hWB' : W≤B := subset_closure.trans hWB.2
  have hAadm := zbAdmissible_mono hAD hD.2
  have hBadm := zbAdmissible_mono hBU hU.2
  have hG := (continuousOn_of_harmonic hg).locallyIntegrableOn B.isOpen.measurableSet
  let R := fun t : Fld V=>distPullback hf' t+regular W g
  have hR : Measurable R := (measurable_add_fld _).comp (measurable_distPullback hf')
  have hDref := proper_equiv_ref hD.2 hm' hAD hVA.1 hVA.2 hA
  have hOne := equivalent_map hR hDref
  rw [Measure.map_map hR (measurable_restrictField (hVA'.trans hAD)),
    Measure.map_map hR (measurable_restrictField hVA')] at hOne
  have hLaw : (gffLaw A (fun _=>0)).map (R∘restrictField V)=(gffLaw B g).map (restrictField W) := by
    have h := conformal_field_law hf hBadm hAadm
      (m:=fun _=>0) locallyIntegrableOn_zero locallyIntegrableOn_zero hG
    have he : (fun t : Fld A=>restrictField W (distPullback hf t+regular B g))=R∘restrictField V := by
      funext t
      rw [N4_1.restrictField_add hWB',N4_1.restrictField_regular hWB' hG,
        restrict_distPullback hf hf' hWB' hVA']
      rfl
    rw [←he,←Measure.map_map (measurable_restrictField hWB')
      ((measurable_add_fld _).comp (measurable_distPullback hf)),h]
    simp
  rw [hLaw] at hOne
  have hBzero := proper_equiv_ref hBadm hg le_rfl hWB.1 hWB.2 hB
  have hUzero := proper_equiv_ref hU.2 hm hBU hWB.1 hWB.2 hB
  exact equivalent_trans hOne (equivalent_trans hBzero (equivalent_symm hUzero))

end IGBlueprint.Lib.N28_2
