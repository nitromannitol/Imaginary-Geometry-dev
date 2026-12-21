import IGBlueprint.Lib.N6_3Arg
import IGBlueprint.Lib.N62_4DiskLiftMatch
import IGBlueprint.Lib.N62_4CompositeField

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
namespace IGBlueprint.Lib.N62_4
open N4_6FieldCompose N4_6FieldRead

/-- The actual common active field is transported to the two normalized
buffered disk charts with their matching continued derivative angles. -/
theorem disk_field_match {k : ℝ} {V : Window} (hVH : V≤hWin)
    {G L₁ L₂ : ℂ→ℂ} {μ a b : ℂ→ℝ} {h₁ h₂ : HField}
    (hGd : DifferentiableOn ℂ G (points V)) (hGi : InjOn G (points V))
    (hGm : MapsTo G (points V) (points hWin)) (hμ : ContinuousOn μ (points V))
    (hLd : DifferentiableOn ℂ L₁ (halfDisk 1)) (hLi : InjOn L₁ (halfDisk 1))
    (hLm : MapsTo L₁ (halfDisk 1) (points V))
    (ha : ContinuousOn a (halfDisk 1))
    (hComp : EqOn L₂ (G ∘ L₁) (halfDisk 1))
    (harg : EqOn (fun z=>b z-a z) (μ ∘ L₁) (halfDisk 1))
    (hField : restrictField V h₁=coordField V G μ (chi k) h₂) :
    coordField (hCap 1) L₁ a (chi k) h₁=coordField (hCap 1) L₂ b (chi k) h₂ := by
  have hField' : coordField V id (fun _=>0) (chi k) h₁=coordField V G μ (chi k) h₂ := by
    unfold coordField
    have he : (fun z : ℂ=> -chi k*(0:ℝ))=(fun _=>0) := by funext z; simp
    rw [he,N21_2.pullAdd_id_restrict hVH]
    exact hField
  have hW : points (hCap 1)=halfDisk 1 := N6_3Arg.points_hCap 1
  apply composite_field_read (V:=V) (W:=hCap 1)
    (L₁:=id) (L₂:=G) (R:=L₁) (θ₁:=fun _=>0) (θ₂:=μ) (a:=a)
    differentiableOn_id (injOn_id _) hVH hGd hGi hGm
    (by rwa [hW]) (by rwa [hW]) (by rwa [hW])
    continuousOn_const hμ (by rwa [hW]) hField'
  · intro z hz
    rfl
  · rwa [hW]
  · intro z hz
    simp
  · intro z hz
    have he := harg (show z∈halfDisk 1 by rwa [←hW])
    change b z-a z=μ (L₁ z) at he
    linarith

end IGBlueprint.Lib.N62_4
