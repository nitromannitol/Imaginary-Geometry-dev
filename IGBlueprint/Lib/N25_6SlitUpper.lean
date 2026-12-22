import IGBlueprint.Lib.N25_6SlitStageChart

set_option autoImplicit false
noncomputable section
open Set
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- Removing the initial slit removes exactly its physical image
from the original chart, and so the surviving chart avoids the
entire enlarged physical trace. -/
theorem slit_upper {F F' : SphereMap} {K K' : Region} {A : Set ℂ}
    (hAH : A⊆H) (hFi : InjOn F half)
    (hUpper : F '' half⊆half\K)
    (hImage : F' '' half=F '' (pt '' (H\A)))
    (hTrace : K'=K∪F '' (pt '' A)) :
    F' '' half⊆half\K' := by
  rw [hImage,hTrace]
  rintro y ⟨_,⟨w,hw,rfl⟩,rfl⟩
  have hy := hUpper ⟨pt w,N1_1.pt_mem_half_iff.2 hw.1,rfl⟩
  refine ⟨hy.1,?_⟩
  rintro (hk|⟨_,⟨v,hv,rfl⟩,he⟩)
  · exact hy.2 hk
  · have heq := OnePoint.coe_injective (hFi (N1_1.pt_mem_half_iff.2 (hAH hv))
        (N1_1.pt_mem_half_iff.2 hw.1) he)
    exact hw.2 (heq ▸ hv)

end IGBlueprint.Lib.N25_6
