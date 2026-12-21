import IGBlueprint.Lib.N4_6FieldRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N4_6FieldCompose N4_6FieldRead N4_1
open QuantumZipper (fwdMap fwdMapInv logDerivFwd)

/-- The same actual receiving field identity works on an arbitrary
open subwindow of a normalized launch, before selecting its edge.
This is the field-algebra part of the strict 4.6 receiving_read. -/
theorem receiving_read_window {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {D : Window} {a : Stage} {t : ℝ≥0} {k : ℝ}
    (hW : Continuous a.W) (h0 : a.W 0=0) {P F : ℂ→ℂ} {θ α : ℂ→ℝ}
    (hPd : DifferentiableOn ℂ P (points D)) (hPi : InjOn P (points D))
    (hPm : MapsTo P (points D) (points C.inside)) (hθ : ContinuousOn θ (points D))
    (hLd : DifferentiableOn ℂ F (points D)) (hLi : InjOn F (points D))
    (hLm : MapsTo F (points D) (points hWin)) (hLarg : ContinuousOn α (points D))
    (hcomp : EqOn (a.unzip t∘F) (localCoord A.f∘P) (points D))
    (harg : ∀ z∈points D,α z=θ z+A.a (P z)+N37_3.logTerm a.toDrive.realDriver t (F z))
    (h : HField) :
    coordField D F α (chi k) (a.active k h t)=coordField D P θ (chi k) (A.read C k h) := by
  let W := a.toDrive.realDriver
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0 = 0 := by simpa [W,Drive.realDriver] using h0
  have hud : DifferentiableOn ℂ (a.unzip t) (points hWin) :=
    QuantumZipper.RS.differentiableOn_fwdMapInv hW' hW0 t.coe_nonneg
  have hui : InjOn (a.unzip t) (points hWin) := by
    intro z hz w hw he
    have hh := congrArg (fwdMap W t) he
    change fwdMap W t (fwdMapInv W t z) = fwdMap W t (fwdMapInv W t w) at hh
    rwa [QuantumZipper.RS.fwdMap_fwdMapInv hW' hW0 t.coe_nonneg hz,
      QuantumZipper.RS.fwdMap_fwdMapInv hW' hW0 t.coe_nonneg hw] at hh
  have hum : MapsTo (a.unzip t) (points hWin) (points hWin) := fun z hz =>
    QuantumZipper.RS.fwdMapInv_mem_H hW' hW0 t.coe_nonneg hz
  have hlc := N37_3.continuousOn_logTerm hW' hW0 t.coe_nonneg
  let f := localCoord A.f
  have hAd := hA.2.2.2.2.2.1
  have hApt (z : ℂ) (hz : z ∈ points C.inside) : pt (f z) = A.f (pt z) :=
    N4_5.pt_value' (fun he => hA.2.2.2.2.1 ⟨pt z,subset_closure ⟨z,hz,rfl⟩,he⟩)
  have hAi : InjOn f (points C.inside) := by
    intro z hz w hw he
    apply OnePoint.coe_injective
    exact hA.2.2.1 (subset_closure ⟨z,hz,rfl⟩) (subset_closure ⟨w,hw,rfl⟩)
      ((hApt z hz).symm.trans (congrArg pt he |>.trans (hApt w hw)))
  have hAm : MapsTo f (points C.inside) (points hWin) := by
    intro z hz
    obtain ⟨w,hw,he⟩ := hA.2.2.2.1 (show pt z ∈ onSphere C.inside from ⟨z,hz,rfl⟩)
    rw [← OnePoint.coe_injective ((hApt z hz).trans he.symm)] at hw
    exact hw
  have hAarg := hA.2.2.2.2.2.2.1.1
  unfold Stage.active BankView.read coordField
  change pullAdd D (F) (fun z => -chi k * α z)
      (pullAdd hWin (a.unzip t) (fun z => chi k * N37_3.logTerm W t z) h) = _
  rw [pullAdd_comp hud hui hum (hlc.const_mul _) hLd hLi hLm (hLarg.const_mul _),
    pullAdd_comp hAd hAi hAm (hAarg.const_mul _) hPd hPi hPm (hθ.const_mul _)]
  refine pullAdd_congr_on h hcomp fun z hz => ?_
  change chi k * N37_3.logTerm W t (F z) + -chi k * α z =
    -chi k * A.a (P z) + -chi k * θ z
  rw [harg z hz]
  ring

end IGBlueprint.Lib.N28_2
