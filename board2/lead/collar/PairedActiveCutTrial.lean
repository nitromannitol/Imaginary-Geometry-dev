import IGBlueprint.Lib.N4_1LaunchActiveWindows

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open IGBlueprint InteractingSLE QuantumZipper SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

/-- The common active part of the physical observation and its chart in
the first centered post-record coordinate give the cut geometry. -/
theorem paired_active_cut {N : Nest} {A B : Launch} (hn : N.valid)
    (ha : A.valid N) (hb : B.valid N)
    {DA₁ DA₂ S : Window} (hDA₁ : points DA₁⊆H) (hDA₂ : points DA₂⊆H)
    {F G₁ G₂ J : ℂ → ℂ}
    (hG₁ : IsConformalBijection G₁ (points DA₁) H)
    (hG₂ : IsConformalBijection G₂ (points DA₂) H)
    (hF : IsConformalBijection F H (points DA₁))
    (hFG : ∀ y∈points DA₁, F (G₁ y)=y)
    (hS : points S=H∩F ⁻¹' (localCoord A.embed '' points N.middle.inside))
    (hact : ∀ z∈points N.middle.inside, localCoord A.embed z∈points DA₁ ↔
      localCoord B.embed z∈points DA₂)
    (hJ : ∀ z∈points N.middle.inside, localCoord A.embed z∈points DA₁ →
      J (G₁ (localCoord A.embed z))=G₂ (localCoord B.embed z)) :
    let f₁ := localCoord A.embed
    let f₂ := localCoord B.embed
    let g := G₁ ∘ f₁
    ∃ D V₁ V₂ E₁ E₂ : Window,
      IsConformalBijection f₁ N.middle.inside V₁ ∧ IsConformalBijection f₂ N.middle.inside V₂ ∧
      IsConformalBijection f₁ D E₁ ∧ IsConformalBijection f₂ D E₂ ∧
      E₁≤DA₁ ∧ E₂≤DA₂ ∧ IsConformalBijection g D S ∧ D≤N.middle.inside ∧
      (∀ z∈points D, G₁ (f₁ z)=id (g z)) ∧
      (∀ z∈points D, G₂ (f₂ z)=J (g z)) ∧
      (∀ z∈points N.middle.inside, f₁ z∈points DA₁ → z∈points D) ∧
      (∀ z∈points N.middle.inside, f₂ z∈points DA₂ → z∈points D) := by
  intro f₁ f₂ g
  let U := points N.middle.inside
  let D₀ := U∩f₁ ⁻¹' points DA₁
  obtain ⟨hA,_,hV₁o,_,_,_,_,_,_,_,_,_⟩ := launch_coordinate_buffers hn ha
  obtain ⟨hB,_,hV₂o,_,_,_,_,_,_,_,_,_⟩ := launch_coordinate_buffers hn hb
  have hsub := middle_subset_outer hn
  have hd₁ := hA.1.mono hsub
  have hd₂ := hB.1.mono hsub
  have hi₁ := hA.2.injOn.mono hsub
  have hi₂ := hB.2.injOn.mono hsub
  let D : Window := ⟨D₀,hd₁.continuousOn.isOpen_inter_preimage N.middle.inside.isOpen DA₁.isOpen⟩
  let V₁ : Window := ⟨f₁ '' U,hV₁o⟩
  let V₂ : Window := ⟨f₂ '' U,hV₂o⟩
  have hdsub : points D⊆U := inter_subset_left
  let E₁ : Window := ⟨f₁ '' points D,QuantumZipper.CA.isOpen_image_of_injOn' D.isOpen (hd₁.mono hdsub) (hi₁.mono hdsub)⟩
  let E₂ : Window := ⟨f₂ '' points D,QuantumZipper.CA.isOpen_image_of_injOn' D.isOpen (hd₂.mono hdsub) (hi₂.mono hdsub)⟩
  have hE₁ : E₁≤DA₁ := by rintro _ ⟨z,hz,rfl⟩; exact hz.2
  have hE₂ : E₂≤DA₂ := by rintro _ ⟨z,hz,rfl⟩; exact (hact z hz.1).1 hz.2
  have hgd : DifferentiableOn ℂ g (points D) := hG₁.1.comp (hd₁.mono hdsub) fun z hz => hz.2
  have hgi : InjOn g (points D) := fun z hz y hy he => hi₁ hz.1 hy.1 (hG₁.2.injOn hz.2 hy.2 he)
  have hgm : MapsTo g (points D) (points S) := by
    intro z hz
    rw [hS]
    exact ⟨hG₁.2.mapsTo hz.2,by change F (G₁ (f₁ z))∈f₁ '' U; rw [hFG _ hz.2]; exact ⟨z,hz.1,rfl⟩⟩
  have hgs : SurjOn g (points D) (points S) := by
    intro y hy
    rw [hS] at hy
    obtain ⟨z,hz,hzy⟩ := hy.2
    have hzA : f₁ z∈points DA₁ := by change localCoord A.embed z∈points DA₁; rw [hzy]; exact hF.2.mapsTo hy.1
    have he : g z=y := by
      apply hF.2.injOn (hG₁.2.mapsTo hzA) hy.1
      change F (G₁ (f₁ z))=F y
      rw [hFG _ hzA,←hzy]
    exact ⟨z,⟨hz,hzA⟩,he⟩
  refine ⟨D,V₁,V₂,E₁,E₂,
    ⟨hd₁,mapsTo_image _ _,hi₁,surjOn_image _ _⟩,
    ⟨hd₂,mapsTo_image _ _,hi₂,surjOn_image _ _⟩,
    ⟨hd₁.mono hdsub,mapsTo_image _ _,hi₁.mono hdsub,surjOn_image _ _⟩,
    ⟨hd₂.mono hdsub,mapsTo_image _ _,hi₂.mono hdsub,surjOn_image _ _⟩,
    hE₁,hE₂,⟨hgd,hgm,hgi,hgs⟩,hdsub,
    fun z hz => rfl,fun z hz => (hJ z hz.1 hz.2).symm,
    fun z hz h => ⟨hz,h⟩,fun z hz h => ⟨hz,(hact z hz).2 h⟩⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.paired_active_cut
