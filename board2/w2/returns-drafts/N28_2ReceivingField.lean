import IGBlueprint.Lib.N28_2ReceivingChart

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Two incoming record observations from the same physical field
have identical bank reads whenever their chart maps and calibrated
derivative lifts agree after passage to a common receiving cap. -/
theorem bank_reads_of_physical_field {O : Window} {h : Fld O} {C : Cap}
    {A B : BankView} {v k : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s)
    {F G : ℂ→ℂ} {α β : ℂ→ℝ}
    (hFd : DifferentiableOn ℂ F (points (hCap 2)))
    (hGd : DifferentiableOn ℂ G (points (hCap 2)))
    (hFi : InjOn F (points (hCap 2))) (hGi : InjOn G (points (hCap 2)))
    (hFm : MapsTo F (points (hCap 2)) (points O))
    (hGm : MapsTo G (points (hCap 2)) (points O))
    (hα : ContinuousOn α (points (hCap 2))) (hβ : ContinuousOn β (points (hCap 2)))
    (hAm : MapsTo (localCoord A.f) (points C.inside) (points (hCap 2)))
    (hBm : MapsTo (localCoord B.f) (points C.inside) (points (hCap 2)))
    (hmap : EqOn (F∘localCoord A.f) (G∘localCoord B.f) (points C.inside))
    (hang : ∀ z∈points C.inside,α (localCoord A.f z)+A.a z=β (localCoord B.f z)+B.a z) :
    coordField C.inside (localCoord A.f) A.a (chi k) (coordField (hCap 2) F α (chi k) h) =
    coordField C.inside (localCoord B.f) B.a (chi k) (coordField (hCap 2) G β (chi k) h) := by
  have hinj {D : BankView} (hD : D.good C v s) :
      InjOn (localCoord D.f) (points C.inside) := by
    intro z hz w hw he
    have hpt (p : ℂ) (hp : p∈points C.inside) : pt (localCoord D.f p)=D.f (pt p) :=
      N4_5.pt_value' (fun h=>hD.2.2.2.2.1 ⟨pt p,subset_closure (mem_image_of_mem pt hp),h⟩)
    exact OnePoint.coe_injective (hD.2.2.1
      (subset_closure (mem_image_of_mem pt hz)) (subset_closure (mem_image_of_mem pt hw))
      ((hpt z hz).symm.trans ((congrArg pt he).trans (hpt w hw))))
  unfold coordField
  rw [N4_6FieldCompose.pullAdd_comp hFd hFi hFm (hα.const_mul (-chi k))
      hA.2.2.2.2.2.1 (hinj hA) hAm (hA.2.2.2.2.2.2.1.1.const_mul (-chi k)),
    N4_6FieldCompose.pullAdd_comp hGd hGi hGm (hβ.const_mul (-chi k))
      hB.2.2.2.2.2.1 (hinj hB) hBm (hB.2.2.2.2.2.2.1.1.const_mul (-chi k))]
  apply N4_6FieldRead.pullAdd_congr_on h hmap
  intro z hz
  change -chi k*α (localCoord A.f z)+ -chi k*A.a z =
    -chi k*β (localCoord B.f z)+ -chi k*B.a z
  rw [←mul_add,←mul_add,hang z hz]

end IGBlueprint.Lib.N28_2
