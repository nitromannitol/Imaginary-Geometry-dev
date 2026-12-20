import IGBlueprint.Lib.N4_6FieldRead
import IGBlueprint.Lib.N5_2CenterField
import IGBlueprint.Lib.N4_1Meas

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint N4_1 N4_6FieldRead N4_6FieldCompose N5_2L
open QuantumZipper (H fwdMapInv)

/-- The recentered stopped field and the original field have exactly the
same physical launch reading in every shared finite nest. The Loewner
argument correction cancels the launch derivative argument. -/
theorem chart_field_read {a : Stage} {t : ℝ≥0} {k x p : ℝ}
    (hW : Continuous a.W) (hW0 : a.W 0=0) {N : Nest} (hN : N.valid)
    {A : Launch} (hA : A.valid N) {w : Word}
    (hback : ∀ z∈points N.middle.inside,a.unzip t (localCoord A.embed z+p)+x=z)
    (harg : ∀ z∈points N.middle.inside,A.arg z=N37_3.logTerm a.toDrive.realDriver t (localCoord A.embed z+p))
    (H₀ : HField) :
    A.localField N k (pullAdd hWin (fun z : ℂ=>z+p) (fun _=>0)
      (a.active k (pullAdd hWin (fun z : ℂ=>z+x) (fun _=>0) H₀) t)) =
      (⟨w,id,fun _=>0⟩ : Launch).localField N k H₀ := by
  let W := a.toDrive.realDriver
  let inv := a.unzip t
  let L := localCoord A.embed
  let m := points N.middle.inside
  let X : ℂ→ℂ := fun z=>z+x
  let P : ℂ→ℂ := fun z=>z+p
  let c : ℂ→ℝ := fun z=>chi k*N37_3.logTerm W t z
  let Z : ℂ→ℝ := fun _=>0
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have hW0' : W 0=0 := by simpa [W,Drive.realDriver] using hW0
  have hdX : DifferentiableOn ℂ X H := (differentiable_id.add_const _).differentiableOn
  have hiX : InjOn X H := fun _ _ _ _ e=>add_right_cancel e
  have hmX : MapsTo X H H := fun z hz=>add_real_mem hz x
  have hdP : DifferentiableOn ℂ P H := (differentiable_id.add_const _).differentiableOn
  have hiP : InjOn P H := fun _ _ _ _ e=>add_right_cancel e
  have hmP : MapsTo P H H := fun z hz=>add_real_mem hz p
  have hZ : ContinuousOn Z H := continuousOn_const
  have hdI : DifferentiableOn ℂ inv H := QuantumZipper.RS.differentiableOn_fwdMapInv hW' hW0' t.coe_nonneg
  have hiI : InjOn inv H := by
    intro z hz w hw he
    have h := congrArg (QuantumZipper.fwdMap W t) he
    change QuantumZipper.fwdMap W t (fwdMapInv W t z)=QuantumZipper.fwdMap W t (fwdMapInv W t w) at h
    rwa [QuantumZipper.RS.fwdMap_fwdMapInv hW' hW0' t.coe_nonneg hz,
      QuantumZipper.RS.fwdMap_fwdMapInv hW' hW0' t.coe_nonneg hw] at h
  have hmI : MapsTo inv H H := fun z hz=>QuantumZipper.RS.fwdMapInv_mem_H hW' hW0' t.coe_nonneg hz
  have hc : ContinuousOn c H := (N37_3.continuousOn_logTerm hW' hW0' t.coe_nonneg).const_mul _
  have hsub := middle_subset_outer hN
  have hdL : DifferentiableOn ℂ L m := hA.2.2.2.2.2.2.1.mono hsub
  have hiL : InjOn L m := (injOn_localCoord hA).mono hsub
  have hmL : MapsTo L m H := fun z hz=>(embed_pt hA (hsub hz)).2
  have hArg : ContinuousOn (fun z=>-chi k*A.arg z) m := (hA.2.2.2.2.2.2.2.1.1.mono hsub).const_mul _
  change pullAdd N.middle.inside L (fun z=>-chi k*A.arg z)
    (pullAdd hWin P Z (pullAdd hWin inv c (pullAdd hWin X Z H₀))) = _
  rw [pullAdd_comp (U:=hWin) (V:=hWin) (W:=hWin) (f:=X) (g:=inv) (a:=Z) (b:=c) hdX hiX hmX hZ hdI hiI hmI hc]
  rw [pullAdd_comp (U:=hWin) (V:=hWin) (W:=hWin) (f:=X ∘ inv) (g:=P) (a:=fun z=>Z (inv z)+c z) (b:=Z) (hdX.comp hdI hmI) (hiX.comp hiI hmI) (hmX.comp hmI)
    ((hZ.comp hdI.continuousOn hmI).add hc) hdP hiP hmP hZ]
  rw [pullAdd_comp (U:=hWin) (V:=hWin) (W:=N.middle.inside) (f:=(X ∘ inv) ∘ P) (g:=L) (a:=fun z=>(Z (inv (P z))+c (P z))+Z z) (b:=fun z=>-chi k*A.arg z) ((hdX.comp hdI hmI).comp hdP hmP) ((hiX.comp hiI hmI).comp hiP hmP)
    ((hmX.comp hmI).comp hmP) (((hZ.comp hdI.continuousOn hmI).add hc).comp hdP.continuousOn hmP |>.add hZ)
    hdL hiL hmL hArg]
  unfold Launch.localField
  apply pullAdd_congr_on H₀
  · intro z hz
    change a.unzip t (localCoord A.embed z+p)+x=z
    exact hback z hz
  · intro z hz
    simp only [Z,c,Function.comp_apply,zero_add,add_zero,mul_zero,neg_mul]
    change chi k * N37_3.logTerm W t (L z+p) + -(chi k*A.arg z)=0
    rw [harg z hz]
    ring

end IGBlueprint.Lib.N15_4
