import IGBlueprint.Lib.N25_6ReceivingCollar
import IGBlueprint.Lib.N25_6ExteriorTail
import IGBlueprint.Lib.N25_6AimedNormalize

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper InteractingSLE N21_3

/-- The image of any receiving chart in the complement of the old
compact front is contained in its true plane exterior. -/
theorem aimed_exterior {e : PlaneRay} {s : ℝ} {z : ℂ} {x : ℝ}
    {F : SphereMap} {c : Sph}
    (hChord : ChordChart F (F '' half) c (realPt x))
    (hUpper : F '' half⊆half\(translate z '' (pt '' e.trace s)))
    (hBank : ∀ᶠ u in 𝓝 (0:ℝ),∃ v:ℝ,F (exchange (realPt u))=realPt v)
    (hK : IsCompact (e.trace s)) (hFront : ∀ w∈e.trace s,-z.im<w.im) :
    DifferentiableOn ℂ (localCoord F) H∧InjOn (localCoord F) H∧
      MapsTo (fun w=>localCoord F w-z) H (e.exterior s) := by
  let f:=localCoord F
  let S:=(fun w=>f w-z) '' H
  have hFin (w:ℂ) (hw:w∈H) : F (pt w)≠pole :=
    fun h=>N17_2Comp.pole_not_mem_half (h ▸ (hUpper ⟨pt w,N1_1.pt_mem_half_iff.2 hw,rfl⟩).1)
  have hfd : DifferentiableOn ℂ f H := fun w hw=>
    (hChord.1.1.2.2.2.2 w (N1_1.pt_mem_half_iff.2 hw) (hFin w hw)).differentiableWithinAt
  have hfi : InjOn f H := by
    intro w hw v hv h
    apply pt_injective
    apply hChord.1.1.2.2.1.injOn (N1_1.pt_mem_half_iff.2 hw) (N1_1.pt_mem_half_iff.2 hv)
    exact ((N4_5.pt_value' (hFin w hw)).symm.trans (congrArg pt h)).trans (N4_5.pt_value' (hFin v hv))
  have hNot (w:ℂ) (hw:w∈H) : f w-z∉e.trace s := by
    intro h
    have hU := (hUpper ⟨pt w,N1_1.pt_mem_half_iff.2 hw,rfl⟩).2
    apply hU
    refine ⟨pt (f w-z),⟨_,h,rfl⟩,?_⟩
    change pt (f w-z+z)=F (pt w)
    rw [sub_add_cancel]
    exact N4_5.pt_value' (hFin w hw)
  have hS : IsPreconnected S := convex_H.isPreconnected.image _ (hfd.continuousOn.sub continuousOn_const)
  have hD : Disjoint S (e.trace s) := Set.disjoint_left.2 (by
    rintro _ ⟨w,hw,rfl⟩ h
    exact hNot w hw h)
  obtain ⟨a,ha,hClear⟩ := exists_front_clearance
    (hK.image (continuous_id.add continuous_const : Continuous (fun w:ℂ=>w+z)))
    (show (fun w:ℂ=>w+z) '' e.trace s⊆H from by
      rintro _ ⟨w,hw,rfl⟩
      change 0<(w+z).im
      rw [add_im]
      linarith [hFront w hw])
  obtain ⟨R,hR,G,hG,hGe,hG0,_,_,_,_⟩ := receiving_reflection hChord (hUpper.trans diff_subset) hBank
  have hNear : ∀ᶠ w in 𝓝 (0:ℂ),(G w).im<a := by
    have h := (continuous_im.tendsto _).comp ((hG.continuousOn.continuousAt (ball_mem_nhds _ hR)).tendsto)
    rw [hG0,ofReal_im] at h
    exact h.eventually (Iio_mem_nhds ha)
  haveI : NeBot (𝓝[H] (0:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1
    (by change (0:ℂ)∈closure QuantumZipper.H;rw [InteractingSLE.closure_H];simp [Hbar])
  have hmH : ∀ᶠ w in 𝓝[H] (0:ℂ),w∈H := self_mem_nhdsWithin
  obtain ⟨w,⟨hw,hB⟩,haG⟩ := ((hmH.and
    (nhdsWithin_le_nhds (ball_mem_nhds _ hR))).and (nhdsWithin_le_nhds hNear)).exists
  have hn : w≠0:=fun h=>by rw [h] at hw;change 0<(0:ℂ).im at hw;simp at hw
  have hv : -w⁻¹∈H := by
    change 0<(-w⁻¹).im
    rw [neg_im,inv_im,neg_div,neg_neg]
    exact div_pos hw (normSq_pos.2 hn)
  have heq : G w=f (-w⁻¹) := by
    rw [hGe ⟨le_of_lt (show 0<w.im from hw),hB⟩]
    change value (F (exchange (pt w)))=_
    rw [N17_2Raw.exchange_pt hn]
    rw [show ((-1:ℝ):ℂ)*w⁻¹=-w⁻¹ by push_cast;ring]
    rfl
  have hLow : (f (-w⁻¹)-z).im≤a-z.im := by
    rw [←heq,sub_im]
    linarith
  have hHigh (v:ℂ) (hv:v∈e.trace s) : a-z.im<v.im := by
    have h := hClear (v+z) ⟨v,hv,rfl⟩
    rw [add_im] at h
    linarith
  have hSext := exterior_of_connected_near_receiver hHigh hS hD
    (show f (-w⁻¹)-z∈S from ⟨_,hv,rfl⟩) hLow
  exact ⟨hfd,hfi,fun w hw=>hSext ⟨f w-z,⟨w,hw,rfl⟩,rfl⟩⟩

end IGBlueprint.Lib.N25_6
