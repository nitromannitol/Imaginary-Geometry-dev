import IGBlueprint.Lib.N23_1SphericalFiber
import IGBlueprint.Lib.N21_3ExtLog

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib.SphereTopology

/-- Nested spherical disk charts admit a holomorphic coordinate
transition from the inner disk into the outer disk. -/
theorem exists_disk_transition {f g : SphereMap} {U V : Region}
    (hf : Extended f disc U) (hg : Extended g disc V) (hVU : V ⊆ U)
    {q : Sph} (hq : q ∉ U) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h D ∧ MapsTo h D D ∧
      ∀ z ∈ D, f (pt (h z)) = g (pt z) := by
  obtain ⟨M,hMq,hMh⟩ := exists_pole_chart q
  let F := value ∘ M ∘ f ∘ pt
  let G := value ∘ M ∘ g ∘ pt
  obtain ⟨hFd,hFi⟩ := finite_chart_holomorphic hf hq hMq hMh
  obtain ⟨hGd,hGi⟩ := finite_chart_holomorphic hg (fun hv => hq (hVU hv)) hMq hMh
  let J := Function.invFunOn F D
  have hleft : LeftInvOn J F D := hFi.leftInvOn_invFunOn
  have hJd : DifferentiableOn ℂ J (F '' D) := fun w hw =>
    (SmallGammaGeodesics.CC.hasDerivAt_leftInv isOpen_ball hFd hFi hleft hw).differentiableAt.differentiableWithinAt
  have hmaps : MapsTo G D (F '' D) := by
    intro z hz
    have hm := hVU (hg.1.2.2.1.mapsTo (mem_image_of_mem pt hz))
    obtain ⟨u,hu,he⟩ := hf.1.2.2.1.surjOn hm
    obtain ⟨w,hw,rfl⟩ := hu
    exact ⟨w,hw,congrArg (value ∘ M) he⟩
  let h := J ∘ G
  refine ⟨h,hJd.comp hGd hmaps,?_,?_⟩
  · intro z hz
    exact Function.invFunOn_mem (hmaps hz)
  · intro z hz
    obtain ⟨w,hw,he⟩ := hmaps hz
    have hh : h z = w := by change J (G z) = w; rw [← he]; exact hleft hw
    have h1 : M (f (pt w)) ≠ pole := fun h =>
      hq (M.injective (h.trans hMq.symm) ▸ hf.1.2.2.1.mapsTo (mem_image_of_mem pt hw))
    have h2 : M (g (pt z)) ≠ pole := fun h =>
      hq (hVU (M.injective (h.trans hMq.symm) ▸ hg.1.2.2.1.mapsTo (mem_image_of_mem pt hz)))
    rw [hh]
    exact M.injective ((SectorSeparation.pt_value_of_ne h1).symm.trans
      ((congrArg pt he).trans (SectorSeparation.pt_value_of_ne h2)))

end IGBlueprint.Lib.N23_1
