import IGBlueprint.Lib.N62_4FoldWindow
import IGBlueprint.Lib.N62_4BufferedDomain
import IGBlueprint.Lib.N62_4SymmetricBase
import IGBlueprint.Lib.N62_4StoppedWindow

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped NNReal ENNReal ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open InteractingSLE
open QuantumZipper (H Hbar fwdHull fwdMap)

/-- A matched physical stopped prefix determines one reflected
transition on a symmetric simply connected buffer of the retained piece. -/
theorem buffered_stopped_transition {a b : Stage}
    (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (ha0 : a.W 0=0)
    (hbW : Continuous b.W) (hb0 : b.W 0=0)
    {t u : ℝ≥0} (ht0 : 0<t) (ht : (t:ℝ≥0∞)<a.life)
    (hu : (u:ℝ≥0∞)<b.life)
    {K O : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected K)
    (hK0 : 0∈K) (hKfull : IsPreconnected Kᶜ) (hKs : MapsTo conj K K)
    (hO : IsOpen O) {T : ℂ→ℂ} (hTd : DifferentiableOn ℂ T O)
    (hTi : InjOn T O) (hTH : MapsTo T (O∩H) H)
    (hTR : ∀ z∈O,z.im=0 → (T z).im=0)
    (hTrack : MapsTo T (a.track t) (b.track u))
    (hTrackO : a.track t⊆O)
    (hEqTrack : T '' a.track t=b.track u)
    (hKO : MapsTo (zipComplex a t) (K∩Hbar) O)
    (hAccess : ∀ V : Set ℂ,IsOpen V → 0∈V →
      ∃ z∈V∩H,T (zipComplex a t z)∈H \ fwdHull b.toDrive.realDriver u) :
    ∃ U : Set ℂ,∃ G : ℂ→ℂ,IsOpen U ∧ MapsTo conj U U ∧ K⊆U ∧
      IsPreconnected (U∩H) ∧ MapsTo (zipComplex a t) (U∩Hbar) O ∧
      DifferentiableOn ℂ G U ∧ InjOn G U ∧ MapsTo G (U∩H) H ∧
      EqOn G (fwdMap b.toDrive.realDriver u ∘ T ∘ a.unzip t) (U∩H) ∧
      (∀ z∈U,G (conj z)=conj (G z)) ∧
      EqOn (b.unzip u ∘ G) (T ∘ a.unzip t) (U∩H) := by
  let Z := zipComplex a t
  let F := T ∘ Z
  obtain ⟨hZc,hZpt,hZe,hZd,hZi,hZm,hZ0⟩ := zipComplex_geom ha haW ha0 ht0 ht
  obtain ⟨V,hVo,hVs,hKV,hVO⟩ := exists_symmetric_zip_window hZc hKs hO hKO
  obtain ⟨δ,hδ,hδV⟩ := hK.exists_cthickening_subset_open hVo hKV
  let A := thickening δ K
  have hAV : A⊆V := (thickening_subset_cthickening _ _).trans hδV
  obtain ⟨U,hUo,hUc,hUsc,hUne,hKU,hUA,hUs⟩ :=
    exists_buffered_domain hK hKc hK0 hKfull hKs isOpen_thickening
      (self_subset_thickening hδ K)
  have hUV : U⊆V := hUA.trans hAV
  obtain ⟨L,hLb,hLd,hL0,hLp,hLs⟩ :=
    symmetric_disk hUo hUc.2 hUsc hUne (hKU hK0) hUs
  have hUpper := (symmetric_disk_upper_image hLb hLd hLp hLs).2
  have hInterval := symmetric_disk_real_section hLb hLd.continuousOn hLs
  have hUZ : MapsTo Z (U∩Hbar) O := fun z hz=>hVO ⟨hUV hz.1,hz.2⟩
  have hSub : U∩H⊆U∩Hbar := fun z hz=>⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩
  have hFc : ContinuousOn F (U∩Hbar) :=
    hTd.continuousOn.comp (hZc.mono inter_subset_right) hUZ
  have hFd : DifferentiableOn ℂ F (U∩H) :=
    hTd.comp (hZd.mono inter_subset_right) (hUZ.mono_left hSub)
  have hFi : InjOn F (U∩H) := fun z hz w hw he=>
    hZi hz.2 hw.2 (hTi (hUZ (hSub hz)) (hUZ (hSub hw)) he)
  have hPhysical : MapsTo F (U∩H) (H \ b.track u) := by
    intro z hz
    have h := hZm hz.2
    refine ⟨hTH ⟨hUZ (hSub hz),h.1⟩,?_⟩
    intro he
    rw [←hEqTrack] at he
    obtain ⟨w,hw,he⟩ := he
    have heZ : w=zipComplex a t z := hTi (hTrackO hw) (hUZ (hSub hz)) he
    have hf := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace ha.1 ht
    have hTrackz : zipComplex a t z∈a.track t := by rw [←heZ]; exact hw
    exact h.2 (hf.symm ▸ ⟨h.1,Or.inl (subset_closure hTrackz)⟩)
  obtain ⟨z,hz,hzlive⟩ := hAccess U hUo (hKU hK0)
  have hLive := connected_image_live hb hu hUpper (hFc.mono hSub) hPhysical hz hzlive
  have hBound : Bornology.IsBounded (F '' (U∩H)) := by
    have hD : IsCompact (cthickening δ K∩Hbar) :=
      hK.cthickening.inter_right QuantumZipper.isClosed_Hbar
    have hDm : MapsTo Z (cthickening δ K∩Hbar) O :=
      fun z hz=>hVO ⟨hδV hz.1,hz.2⟩
    have hFc' : ContinuousOn F (cthickening δ K∩Hbar) :=
      hTd.continuousOn.comp (hZc.mono inter_subset_right) hDm
    exact (hD.image_of_continuousOn hFc').isBounded.subset
      (image_mono fun z hz=>⟨thickening_subset_cthickening _ _ (hUA hz.1),QuantumZipper.H_subset_Hbar hz.2⟩)
  have hBoundary (y : ℝ) (hy : (y:ℂ)∈U) : F y∉H \ fwdHull b.toDrive.realDriver u := by
    have hyb : (y:ℂ)∈Hbar := by simp [Hbar]
    rcases zip_boundary_real_or_track ha haW ha0 ht0 ht (hZpt y hyb).symm with he|he
    · intro h
      exact (ne_of_gt h.1) (hTR _ (hUZ ⟨hy,hyb⟩) he)
    · intro h
      have hf := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hb.1 hu
      exact h.2 (hf.symm ▸ ⟨h.1,Or.inl (subset_closure (hTrack he))⟩)
  obtain ⟨G,hGd,hGi,hGm,hGE,hGs,hInv⟩ :=
    stopped_window hb hbW hb0 hu hUo hUs hInterval hFc hFd hFi hLive hBound hBoundary
  have hEq : EqOn F (T ∘ a.unzip t) (U∩H) := fun z hz=>congrArg T (hZe hz.2)
  refine ⟨U,G,hUo,hUs,hKU,hUpper,hUZ,hGd,hGi,hGm,?_,hGs,hInv.trans hEq⟩
  exact hGE.trans (fun z hz=>congrArg (fwdMap b.toDrive.realDriver u) (hEq hz))

end IGBlueprint.Lib.N62_4
