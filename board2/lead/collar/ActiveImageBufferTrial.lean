import IGBlueprint.Lib.N4_1ClosedHull
import InteractingSLE.Spec.RealContact.TermChart
import InteractingSLE.Spec.Supplement.Aux10FullTD

/-! The unzipped observation of a buffered physical set remains
compactly buffered in the original centered Loewner coordinate. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

theorem closed_record_inverse_extension {T : ℝ≥0} (hT : 0<T) {w : ℝ≥0 → ℝ} (hw : Continuous w)
    (hw0 : w 0=0) {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace w T η) :
    let W := fun t : ℝ => w t.toNNReal
    ∃ F : ℂ → ℂ, EqOn F (fwdMapInv W T) H ∧ ContinuousOn F Hbar ∧ MapsTo F Hbar Hbar ∧
      ∀ x : ℂ, x.im=0 → F x∉H\fwdHull W T := by
  intro W
  let γ := fun t : ℝ≥0 => clipH (η t)
  have hηc : ContinuousOn η (Icc 0 T) := hη.2.1.mono (fun _ ht => ENNReal.coe_le_coe.2 ht.2)
  have hγc : ContinuousOn γ (Icc 0 T) := continuous_clipH.comp_continuousOn hηc
  have hγH : MapsTo γ (Icc 0 T) Hbar := fun z hz => clipH_mem_Hbar _
  have hfill : fillH (γ '' Icc 0 T)=fwdHull W T := by
    rw [closed_generating_hull hT hw hw0 hη]
    apply fillH_congr
    have hc1 : IsCompact (γ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hγc
    have hc2 : IsCompact (η '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hηc
    rw [hc1.isClosed.closure_eq,hc2.isClosed.closure_eq,show γ '' Icc 0 T=clipH '' (η '' Icc 0 T) from (image_image _ _ _).symm]
    exact image_clipH_inter_H _
  have hW : Continuous W := hw.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W] using hw0
  have hψ : IsConformalBijection (fwdMapInv W T) H (H\fillH (γ '' Icc 0 T)) := by
    rw [hfill]; exact isConformalBijection_fwdMapInv hW hW0 T.coe_nonneg
  -- The path parametrized by real time has the same compact filling.
  let γ' := fun t : ℝ => γ t.toNNReal
  have hγ' : ContinuousOn γ' (Icc 0 (T:ℝ)) := hγc.comp continuous_real_toNNReal.continuousOn
    (fun t ht => ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩)
  have hIm : γ' '' Icc 0 (T:ℝ)=γ '' Icc 0 T := by
    ext z;constructor
    · rintro ⟨t,ht,rfl⟩; exact ⟨t.toNNReal,⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩; exact ⟨(t:ℝ),⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩,by simp [γ']⟩
  have hψ' : IsConformalBijection (fwdMapInv W T) H (H\fillH (γ' '' Icc 0 (T:ℝ))) := hIm.symm ▸ hψ
  obtain ⟨F,hFe,hFc,hFfr,_⟩ := exists_continuousOn_extension_of_path_of_tendsto hγ'
    (fun z hz => clipH_mem_Hbar _) hψ' (tendsto_fwdMapInv_cobounded hW hW0 T.coe_nonneg)
  have hFH : MapsTo F Hbar Hbar := by
    intro z hz
    have hcon := (hFc z hz).mono QuantumZipper.H_subset_Hbar
    have hzcl : z∈closure H := closure_H.symm ▸ hz
    haveI : NeBot (𝓝[H] z) := mem_closure_iff_nhdsWithin_neBot.1 hzcl
    exact QuantumZipper.isClosed_Hbar.mem_of_tendsto hcon (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [hFe hy]; exact QuantumZipper.H_subset_Hbar (hψ.2.mapsTo hy).1)
  refine ⟨F,hFe,hFc,hFH,?_⟩
  intro x hx hFx
  have hxH : x∈Hbar\H := ⟨mem_Hbar_of_im_eq_zero hx,fun h => by change 0<x.im at h; linarith⟩
  have hfr := hFfr hxH
  rw [hIm,hfill,(isHPHull_fwdHull hW T.coe_nonneg).isOpen.frontier_eq] at hfr
  exact hfr.2 hFx


/-- Pulling a compact buffered observation back by the extended inverse
Loewner map preserves its upper-half-plane buffer. -/
theorem inverse_buffered_observation {O U : Set ℂ} (hO : IsOpen O) (hU : IsOpen U) (hUO : U⊆O)
    (hUc : IsCompact (closure U)) (hclO : closure U∩H⊆O)
    (hreal : ∀ x : ℝ, (x:ℂ)∈closure U → ∃ r>0, ball (x:ℂ) r∩H⊆O)
    {F : ℂ → ℂ} (hFc : ContinuousOn F Hbar) (hFH : MapsTo F H H) (hFB : MapsTo F Hbar Hbar)
    (hbound : ∃ C : ℝ, ∀ z∈H, ‖F z-z‖≤C) :
    let O' := H∩F ⁻¹' O
    let U' := H∩F ⁻¹' U
    IsOpen O' ∧ IsOpen U' ∧ U'⊆O' ∧ IsCompact (closure U') ∧ closure U'∩H⊆O' ∧
      MapsTo F (closure U') (closure U) ∧
      ∀ x : ℝ, (x:ℂ)∈closure U' → ∃ r>0, ball (x:ℂ) r∩H⊆O' := by
  intro O' U'
  have hH : H⊆Hbar := QuantumZipper.H_subset_Hbar
  have hF := hFc.mono hH
  have hO' : IsOpen O' := hF.isOpen_inter_preimage QuantumZipper.isOpen_H hO
  have hU' : IsOpen U' := hF.isOpen_inter_preimage QuantumZipper.isOpen_H hU
  have hsub : U'⊆O' := fun z hz => ⟨hz.1,hUO hz.2⟩
  have hclH : closure U'⊆Hbar := closure_minimal (fun z hz => hH hz.1) QuantumZipper.isClosed_Hbar
  have hmap : MapsTo F (closure U') (closure U) :=
    (show MapsTo F U' U from fun _ hz => hz.2).closure_of_continuousOn (hFc.mono hclH)
  obtain ⟨C,hC⟩ := hbound
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.1 hUc.isBounded
  have hbounded : Bornology.IsBounded U' := isBounded_iff_forall_norm_le.2 ⟨R+C,fun z hz => by
    calc ‖z‖ = ‖F z+(z-F z)‖ := by congr 1; ring
      _ ≤ ‖F z‖+‖z-F z‖ := norm_add_le _ _
      _ ≤ R+C := add_le_add (hR _ (subset_closure hz.2)) (by rw [norm_sub_rev]; exact hC z hz.1)⟩
  have hcompact : IsCompact (closure U') := hbounded.isCompact_closure
  have hclO' : closure U'∩H⊆O' := fun z hz => ⟨hz.2,hclO ⟨hmap hz.1,hFH hz.2⟩⟩
  refine ⟨hO',hU',hsub,hcompact,hclO',hmap,?_⟩
  intro x hx
  have hFx := hmap hx
  have hFxH := hFB (hclH hx)
  have hc := (hFc (x:ℂ) (hclH hx)).mono hH
  have hnear : ∀ᶠ z in 𝓝[H] (x:ℂ), F z∈O := by
    rcases (show 0≤(F (x:ℂ)).im from hFxH).eq_or_lt with he|he
    · have hFreal : ((F (x:ℂ)).re:ℂ)=F (x:ℂ) := Complex.ext (by simp) (by simp [he])
      obtain ⟨r,hr,hball⟩ := hreal (F (x:ℂ)).re (hFreal.symm ▸ hFx)
      have hb : ∀ᶠ z in 𝓝[H] (x:ℂ), F z∈ball ((F (x:ℂ)).re:ℂ) r := by
        rw [hFreal]; exact hc (ball_mem_nhds _ hr)
      filter_upwards [hb,self_mem_nhdsWithin] with z hz hHz
      exact hball ⟨hz,hFH hHz⟩
    · exact hc (hO.mem_nhds (hclO ⟨hFx,he⟩))
  have hnear' : O'∈𝓝[H] (x:ℂ) := by
    filter_upwards [hnear,self_mem_nhdsWithin] with z hz hHz using ⟨hHz,hz⟩
  exact Metric.mem_nhdsWithin_iff.1 hnear'

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.closed_record_inverse_extension

#print axioms IGBlueprint.Lib.N4_1.inverse_buffered_observation
