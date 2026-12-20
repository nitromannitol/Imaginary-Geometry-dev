import IGBlueprint.Lib.N62_4FieldTransition
import IGBlueprint.Lib.N4_6FieldRead

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped NNReal
namespace IGBlueprint.Lib.N62_4
open N4_6FieldCompose N4_6FieldRead
open QuantumZipper (fwdMap fwdMapInv)

/-- The local field after an actual stop has the same pullback as the
original field when the two analytic maps and the continued derivative
arguments compose. This form permits any common window. -/
theorem active_field_read {a : Stage} (hW : Continuous a.W) (h0 : a.W 0=0)
    {t : ℝ≥0} {k : ℝ} {V : Window} {F L : ℂ → ℂ} {θ α : ℂ → ℝ}
    (hLd : DifferentiableOn ℂ L (points V)) (hLi : InjOn L (points V))
    (hLm : MapsTo L (points V) (points hWin)) (hα : ContinuousOn α (points V))
    (hEq : EqOn (a.unzip t ∘ L) F (points V))
    (harg : ∀ z∈points V,α z=θ z+N37_3.logTerm a.toDrive.realDriver t (L z))
    (h : HField) :
    coordField V L α (chi k) (a.active k h t)=coordField V F θ (chi k) h := by
  let W := a.toDrive.realDriver
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W,Drive.realDriver] using h0
  have hud : DifferentiableOn ℂ (a.unzip t) (points hWin) :=
    QuantumZipper.RS.differentiableOn_fwdMapInv hW' hW0 t.coe_nonneg
  have hui : InjOn (a.unzip t) (points hWin) := by
    intro z hz w hw he
    have hh := congrArg (fwdMap W t) he
    change fwdMap W t (fwdMapInv W t z)=fwdMap W t (fwdMapInv W t w) at hh
    rwa [QuantumZipper.RS.fwdMap_fwdMapInv hW' hW0 t.coe_nonneg hz,
      QuantumZipper.RS.fwdMap_fwdMapInv hW' hW0 t.coe_nonneg hw] at hh
  have hum : MapsTo (a.unzip t) (points hWin) (points hWin) := fun z hz=>
    QuantumZipper.RS.fwdMapInv_mem_H hW' hW0 t.coe_nonneg hz
  have hlc := N37_3.continuousOn_logTerm hW' hW0 t.coe_nonneg
  unfold Stage.active coordField
  change pullAdd V L (fun z=>-chi k*α z)
    (pullAdd hWin (a.unzip t) (fun z=>chi k*N37_3.logTerm W t z) h)=_
  rw [pullAdd_comp hud hui hum (hlc.const_mul _) hLd hLi hLm (hα.const_mul _)]
  refine pullAdd_congr_on h hEq fun z hz=>?_
  change chi k*N37_3.logTerm W t (L z)+ -chi k*α z= -chi k*θ z
  rw [harg z hz]
  ring

end IGBlueprint.Lib.N62_4
