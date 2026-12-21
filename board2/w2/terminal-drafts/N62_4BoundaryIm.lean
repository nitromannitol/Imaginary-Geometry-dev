import IGBlueprint.Lib.N62_4FieldTransition
import QuantumZipper.Proofs.Thm11.ForwardTamed

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H)

/-- If the physical limit leaves a conformal inverse's interior domain
while its forward coordinate remains bounded, that coordinate has
imaginary part tending to zero. No continuity or selection of its real
boundary value is assumed. -/
theorem tendsto_im_of_inverse_boundary {X : Type} {l : Filter X} {U : Set ℂ}
    {g : ℂ → ℂ} {a f : X → ℂ} {x : ℂ} {M : ℝ}
    (hg : ContinuousOn g H) (hgm : MapsTo g H U) (hx : x∉U)
    (ha : Tendsto a l (𝓝 x)) (hf : ∀ᶠ t in l,f t∈H ∧ g (f t)=a t ∧ ‖f t‖≤M) :
    Tendsto (fun t=>(f t).im) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K := closedBall (0:ℂ) M ∩ {z : ℂ | ε≤z.im}
  have hK : IsCompact K := (isCompact_closedBall (0:ℂ) M).inter_right (isClosed_le continuous_const continuous_im)
  have hKH : K⊆H := fun z hz=>hε.trans_le hz.2
  have hG : IsCompact (g '' K) := hK.image_of_continuousOn (hg.mono hKH)
  have hnot : x∉g '' K := fun ⟨z,hz,he⟩=>hx (he ▸ hgm (hKH hz))
  filter_upwards [hf,ha.eventually (hG.isClosed.isOpen_compl.mem_nhds hnot)] with t ht hta
  rw [Real.dist_eq,sub_zero,abs_of_pos (show 0<(f t).im from ht.1)]
  by_contra! hn
  exact hta ⟨f t,⟨mem_closedBall_zero_iff.mpr ht.2.2,hn⟩,ht.2.1⟩

end IGBlueprint.Lib.N62_4
