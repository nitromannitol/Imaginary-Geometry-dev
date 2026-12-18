import IGBlueprint.Lib.N4_6Component
import IGBlueprint.Lib.N4_5ZY

/-! Simple connectivity of the physical components, even when the stopped
trace makes additional excursions outside the chosen receiving window. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N4_6ComponentSC

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6Component
open SupercriticalConformalCovariance

/-- A conformal embedding of a simply connected physical window into the
upper half-plane pulls an open domain with simply connected components back
to a domain with simply connected components. -/
theorem simplyConnected_preimage_component {V R : Set ℂ} {f : ℂ → ℂ}
    (hoV : IsOpen V) (hV : IsSimplyConnected V) (hoR : IsOpen R)
    (hR : ∀ y ∈ R, IsSimplyConnected (connectedComponentIn R y))
    (hfd : DifferentiableOn ℂ f V) (hfi : InjOn f V) (hfH : MapsTo f V H)
    {a : ℂ} (ha : a ∈ V ∩ f ⁻¹' R) : IsSimplyConnected (connectedComponentIn (V ∩ f ⁻¹' R) a) := by
  let Q := f '' V
  let E := connectedComponentIn R (f a)
  let U := V ∩ f ⁻¹' R
  let K := connectedComponentIn U a
  let L := connectedComponentIn (Q ∩ R) (f a)
  have hQ : IsOpen Q := SmallGammaGeodesics.CC.isOpen_image_conf hoV hfd hfi
  have hfQ : IsConformalBijection f V Q := ⟨hfd,hfi.bijOn_image⟩
  have hQsc := isSimplyConnected_of_isConformalBijection hoV hfQ hV
  have hE : IsOpen E := hoR.connectedComponentIn
  have hEsub : E ⊆ R := connectedComponentIn_subset _ _
  have hQa : f a ∈ Q := ⟨a,ha.1,rfl⟩
  have hEa : f a ∈ E := mem_connectedComponentIn ha.2
  have hLsub : L ⊆ Q ∩ E := by
    intro z hz
    exact ⟨(connectedComponentIn_subset _ _ hz).1,
      connectedComponentIn_mono (f a) inter_subset_right hz⟩
  have hLe : L = connectedComponentIn (Q ∩ E) (f a) := by
    apply Subset.antisymm
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn ⟨hQa,ha.2⟩) hLsub
    · exact connectedComponentIn_mono _ (inter_subset_inter_right Q hEsub)
  have hLsc : IsSimplyConnected L := by
    rw [hLe]
    exact simplyConnected_inter_component hQ hE hQsc (hR _ ha.2) (image_subset_iff.2 hfH) ⟨hQa,hEa⟩
  have hUo : IsOpen U := hfd.continuousOn.isOpen_inter_preimage hoV hoR
  have hKsub : K ⊆ V := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hgQ := isConformalBijection_invFunOn hoV hfQ
  let g := invFunOn f V
  have hgL : MapsTo g L U := by
    intro y hy
    have hy' := connectedComponentIn_subset _ _ hy
    have hgV := hgQ.2.mapsTo hy'.1
    have he : f (g y) = y := invFunOn_eq hy'.1
    exact ⟨hgV,by rw [mem_preimage,he]; exact hy'.2⟩
  have hga : g (f a) = a := hfi.leftInvOn_invFunOn ha.1
  have h1 : f '' K ⊆ L := by
    have hfU : MapsTo f U (Q ∩ R) := fun z hz => ⟨⟨z,hz.1,rfl⟩,hz.2⟩
    exact (isPreconnected_connectedComponentIn.image f (hfd.continuousOn.mono hKsub)).subset_connectedComponentIn
      ⟨a,mem_connectedComponentIn ha,rfl⟩ ((image_mono (connectedComponentIn_subset _ _)).trans (image_subset_iff.2 hfU))
  have h2 : g '' L ⊆ K := by
    have hg : ContinuousOn g L := hgQ.1.continuousOn.mono
      ((connectedComponentIn_subset _ _).trans inter_subset_left)
    have hpre := isPreconnected_connectedComponentIn.image g hg
    exact hpre.subset_connectedComponentIn ⟨f a,mem_connectedComponentIn ⟨hQa,ha.2⟩,hga⟩
      (image_subset_iff.2 hgL)
  have hbij : BijOn g L K := by
    refine ⟨image_subset_iff.1 h2,hgQ.2.injOn.mono ((connectedComponentIn_subset _ _).trans inter_subset_left),?_⟩
    intro z hz
    exact ⟨f z,h1 ⟨z,hz,rfl⟩,hfi.leftInvOn_invFunOn (hKsub hz)⟩
  exact isSimplyConnected_of_isConformalBijection (hQ.inter hoR).connectedComponentIn
    ⟨hgQ.1.mono ((connectedComponentIn_subset _ _).trans inter_subset_left),hbij⟩ hLsc

/-- For a rooted finite prefix in the ambient half plane and a simply connected
physical test window, each component of the local complement of the observed
trace is simply connected. This uses only a deterministic chart at the bank,
not a global Jordan assumption on the local component. -/
theorem simplyConnected_localOff {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hC : C.valid) (hA : A.good C v s) {V : Set ℂ} (hV : IsOpen V) (hVs : IsSimplyConnected V)
    (hsub : V ⊆ points C.inside) {c : Curve} (h0 : c.run 0 = pt 0)
    (hfin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole) {a : ℂ} (ha : a ∈ localOff V A c) :
    IsSimplyConnected (connectedComponentIn (localOff V A c) a) := by
  let f := localCoord A.f
  let R := (N4_5K.offTr c : Set ℂ)
  have hfpt (z : ℂ) (hz : z ∈ V) : pt (f z) = A.f (pt z) :=
    N4_5.pt_value' (fun h => hA.2.2.2.2.1 ⟨pt z,subset_closure ⟨z,hsub hz,rfl⟩,h⟩)
  have hfH : MapsTo f V H := by
    intro z hz
    obtain ⟨w,hw,hwe⟩ := hA.2.2.2.1 (show pt z ∈ onSphere C.inside from ⟨z,hsub hz,rfl⟩)
    have he : f z = w := OnePoint.coe_injective ((hfpt z hz).trans hwe.symm)
    rw [he]
    exact hw
  have hfi : InjOn f V := by
    intro z hz w hw he
    apply OnePoint.coe_injective
    apply hA.2.2.1 (subset_closure ⟨z,hsub hz,rfl⟩) (subset_closure ⟨w,hsub hw,rfl⟩)
    rw [← hfpt z hz,← hfpt w hw,he]
  have he : localOff V A c = V ∩ f ⁻¹' R := by
    ext z
    constructor
    · intro hz
      refine ⟨hz.1,hfH hz.1,?_⟩
      change pt (f z) ∉ c.trace
      rw [hfpt z hz.1]
      exact hz.2
    · intro hz
      refine ⟨hz.1,?_⟩
      change A.f (pt z) ∉ c.trace
      rw [← hfpt z hz.1]
      exact hz.2.2
  rw [he] at ha ⊢
  exact simplyConnected_preimage_component hV hVs (N4_5K.offTr c).isOpen
    (fun _ hy => N4_5ZY.simplyConnected_component c h0 hfin hy)
    (hA.2.2.2.2.2.1.mono hsub) hfi hfH ha

end IGBlueprint.Lib.N4_6ComponentSC
