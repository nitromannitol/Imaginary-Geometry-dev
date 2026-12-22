import IGBlueprint.Lib.N25_6TerminalCommonField
import IGBlueprint.Lib.N25_6FieldTransport
import IGBlueprint.Lib.N4_6FieldRead
import IGBlueprint.Lib.N21_2PullRestrict

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- Pullback through a genuine smaller domain reads the original
ambient field, by the exact identity-chart restriction rule. -/
theorem pullAdd_restrict_domain {U A W : Window} (hAU : A≤U)
    {f : ℂ→ℂ} {b : ℂ→ℝ} (hf : DifferentiableOn ℂ f (points W))
    (hi : InjOn f (points W)) (hm : MapsTo f (points W) (points A))
    (hb : ContinuousOn b (points W)) (h : Fld U) :
    pullAdd W f b (restrictField A h)=pullAdd W f b h := by
  have hComp := N4_6FieldCompose.pullAdd_comp (U:=U) (V:=A) (W:=W)
    differentiableOn_id (injOn_id _) (show MapsTo id (points A) (points U) from hAU)
    (continuousOn_const : ContinuousOn (fun _ : ℂ=>(0:ℝ)) (points A))
    hf hi hm hb h
  rw [show pullAdd A id (fun _=>0) h=restrictField A h from
    N21_2.pullAdd_id_restrict hAU h] at hComp
  simpa only [Function.id_comp,zero_add] using hComp

/-- The compatible finite-coordinate read on the two-ended observation
transports to any compact proper opening with its exactly calibrated
physical derivative argument. -/
theorem terminal_local_field {U A O W : Window} (hAU : A≤U) (hO : points O⊆H)
    {k : ℝ} {f g P : ℂ→ℂ} {a b c : ℂ→ℝ}
    (hf : DifferentiableOn ℂ f (points O)) (hfi : InjOn f (points O))
    (hfm : MapsTo f (points O) (points A)) (ha : ContinuousOn a (points O))
    (hg : DifferentiableOn ℂ g (points W)) (hgi : InjOn g (points W))
    (hgm : MapsTo g (points W) (points O)) (hb : ContinuousOn b (points W))
    (hP : EqOn P (f∘g) (points W))
    (hc : ∀ z∈points W,c z= -chi k*(a (g z)+b z))
    {h : Fld U} {hRef : HField}
    (hCommon : coordField O f a (chi k) (restrictField A h)=restrictField O hRef) :
    pullAdd W P c h=coordField W g b (chi k) hRef := by
  let α:=fun z=> -chi k*a z
  let β:=fun z=> -chi k*b z
  have hα : ContinuousOn α (points O):=continuousOn_const.mul ha
  have hβ : ContinuousOn β (points W):=continuousOn_const.mul hb
  have he₀ : pullAdd O f α (restrictField A h)=pullAdd O f α h:=
    pullAdd_restrict_domain hAU hf hfi hfm hα h
  have hCommon' : pullAdd O f α h=restrictField O hRef:=he₀.symm.trans hCommon
  have hComp := N4_6FieldCompose.pullAdd_comp (U:=U) (V:=O) (W:=W)
    hf hfi (hfm.mono_right hAU) hα hg hgi hgm hβ h
  have hP' : pullAdd W P c h=pullAdd W (f∘g) (fun z=>α (g z)+β z) h := by
    apply N4_6FieldRead.pullAdd_congr_on h hP
    intro z hz;rw [hc z hz];dsimp [α,β];ring
  rw [hP',←hComp,hCommon']
  exact pullAdd_restrict_domain hO hg hgi hgm hβ hRef

end IGBlueprint.Lib.N25_6
