import IGBlueprint.Lib.N4_1ActiveImageBuffer

/-! A bounded active chart whose inverse approaches the boundary of its
physical Loewner domain must approach the real axis. Compactness of
positive-height subsets gives this conclusion without any tip injectivity. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open QuantumZipper (H)
namespace IGBlueprint.Lib.N4_1

theorem active_im_limit_of_inverse {ι : Type*} {L : Filter ι} {g : ι → ℂ} {k : ℂ → ℂ} {p : ℂ} {C : ℝ}
    (hg : ∀ᶠ z in L, g z∈H ∧ ‖g z‖≤C)
    (hk : ContinuousOn k H) (hkp : ∀ y∈H, k y≠p)
    (hcon : Tendsto (k ∘ g) L (𝓝 p)) : Tendsto (fun z => (g z).im) L (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro ε hε
    filter_upwards [hg] with z hz
    exact hε.trans (show 0<(g z).im from hz.1)
  · intro ε hε
    let K := closedBall (0:ℂ) C∩{y : ℂ | ε≤y.im}
    have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)
    have hKH : K⊆H := fun y hy => hε.trans_le hy.2
    have hCl : IsClosed (k '' K) := (hKc.image_of_continuousOn (hk.mono hKH)).isClosed
    have hp : p∉k '' K := by rintro ⟨y,hy,he⟩; exact hkp y (hKH hy) he
    have hnot : ∀ᶠ z in L, k (g z)∉k '' K := hcon (hCl.isOpen_compl.mem_nhds hp)
    filter_upwards [hg,hnot] with z hz hn
    by_contra! he
    exact hn ⟨g z,⟨mem_closedBall_zero_iff.2 hz.2,he⟩,rfl⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.active_im_limit_of_inverse
