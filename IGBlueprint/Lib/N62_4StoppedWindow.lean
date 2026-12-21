import IGBlueprint.Lib.N62_4ForwardBound
import IGBlueprint.Lib.N62_4WindowInjective
import IGBlueprint.Lib.N62_4BoundaryIm

set_option autoImplicit false
noncomputable section
open Set Topology Filter Complex
open scoped NNReal ENNReal ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull)

/-- Reflect the actual centered forward transition across a whole
buffered window. The input is its physical image, with upper interior
in the active component and real diameter mapped to the actual boundary.
Bounded physical image gives the requisite imaginary boundary limits. -/
theorem stopped_window {a : Stage} (hg : a.generated)
    (hW : Continuous a.W) (h0 : a.W 0=0) {t : ℝ≥0}
    (ht : (t:ℝ≥0∞)<a.life) {U : Set ℂ} (ho : IsOpen U)
    (hs : MapsTo conj U U) (hinterval : Convex ℝ (ofReal ⁻¹' U))
    {F : ℂ → ℂ} (hFc : ContinuousOn F (U∩Hbar))
    (hFd : DifferentiableOn ℂ F (U∩H)) (hFi : InjOn F (U∩H))
    (hFm : MapsTo F (U∩H) (H \ fwdHull a.toDrive.realDriver t))
    (hb : Bornology.IsBounded (F '' (U∩H)))
    (hboundary : ∀ y : ℝ,(y:ℂ)∈U → F y∉H \ fwdHull a.toDrive.realDriver t) :
    ∃ G : ℂ → ℂ,DifferentiableOn ℂ G U ∧ InjOn G U ∧
      MapsTo G (U∩H) H ∧
      EqOn G (fwdMap a.toDrive.realDriver t ∘ F) (U∩H) ∧
      (∀ z∈U,G (conj z)=conj (G z)) ∧
      EqOn (a.unzip t ∘ G) F (U∩H) := by
  let W := a.toDrive.realDriver
  let P := fwdMap W t ∘ F
  let D := H \ fwdHull W t
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have h0' : W 0=0 := by simpa [W,Drive.realDriver] using h0
  have hPd : DifferentiableOn ℂ P (U∩H) :=
    (QuantumZipper.FwdHolo.differentiableOn_fwdMap hW' t.coe_nonneg).comp hFd hFm
  have hPm : MapsTo P (U∩H) H :=
    (QuantumZipper.FwdHolo.mapsTo_fwdMap hW' t.coe_nonneg).comp hFm
  have hInv (z : ℂ) (hz : z∈U∩H) : a.unzip t (P z)=F z :=
    QuantumZipper.RS.fwdMapInv_fwdMap hW' h0' t.coe_nonneg (hFm hz)
  have hPi : InjOn P (U∩H) := by
    intro z hz w hw he
    exact hFi hz hw ((hInv z hz).symm.trans ((congrArg (a.unzip t) he).trans (hInv w hw)))
  obtain ⟨M,hM⟩ := exists_bound_active_forward hg hW h0 ht hb
  have hlim (y : ℝ) (hy : (y:ℂ)∈U) : Tendsto (fun z=>(P z).im) (𝓝[H] (y:ℂ)) (𝓝 0) := by
    have hHsub : H⊆Hbar := fun z hz=>le_of_lt (show 0<z.im from hz)
    have hyb : (y:ℂ)∈U∩Hbar := ⟨hy,by simp [Hbar]⟩
    have hnear : ∀ᶠ z in 𝓝[H] (y:ℂ),z∈U∩H := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hy),self_mem_nhdsWithin] with z hz hz'
      exact ⟨hz,hz'⟩
    have hfilter : 𝓝[H] (y:ℂ)≤𝓝[U∩Hbar] (y:ℂ) := by
      change 𝓝[H] (y:ℂ)≤𝓝 (y:ℂ) ⊓ 𝓟 (U∩Hbar)
      apply le_inf nhdsWithin_le_nhds
      exact Filter.le_principal_iff.2 (hnear.mono fun z hz=>⟨hz.1,hHsub hz.2⟩)
    have hFt : Tendsto F (𝓝[H] (y:ℂ)) (𝓝 (F y)) :=
      (hFc _ hyb).tendsto.mono_left hfilter
    have hgm : MapsTo (a.unzip t) H D := fun z hz=>
      QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW' h0' t.coe_nonneg hz
    apply tendsto_im_of_inverse_boundary
      (QuantumZipper.RS.differentiableOn_fwdMapInv hW' h0' t.coe_nonneg).continuousOn
      hgm (hboundary y hy) hFt
    filter_upwards [hnear] with z hz
    exact ⟨hPm hz,hInv z hz,hM (F z) ⟨z,hz,rfl⟩ (hFm hz)⟩
  obtain ⟨G,hGd,hGE,hReal,hSym⟩ := exists_window_reflection ho hs hPd hlim
  have hGi : InjOn G (U∩H) := fun z hz w hw he=>
    hPi hz hw ((hGE hz).symm.trans (he.trans (hGE hw)))
  have hGm : MapsTo G (U∩H) H := fun z hz=>(hGE hz).symm ▸ hPm hz
  refine ⟨G,hGd,reflected_window_injective ho hs hGd hGi hGm hReal hSym hinterval,
    hGm,hGE,hSym,?_⟩
  intro z hz
  change a.unzip t (G z)=F z
  rw [hGE hz]
  exact hInv z hz

end IGBlueprint.Lib.N62_4
