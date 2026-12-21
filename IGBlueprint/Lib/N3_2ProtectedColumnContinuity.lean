import IGBlueprint.Lib.N3_2ActualEntranceDensity
import InteractingSLE.Spec.ZhanGT4.DualSeedRemoteSource

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper

/-- The genuine density, viewed as a function of one original time
with the opposite height fixed, is continuous all the way to own
time zero, where its value is exactly one. -/
theorem protected_prefix_column_continuous {H₁ H₂ : Set ℂ} {δ p q dd Tm S T k ρ : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {W₁ W₂ V₁ V₂ : ℝ→ℝ} (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
    (h0 : ((0:ℝ):ℂ)∈closure H₁)
    (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
    (hord₁ : ∀ x∈Icc 0 S,W₁ x≤V₁ x) (hord₂ : ∀ y∈Icc 0 T,V₂ y≤W₂ y)
    (hsep₁ : ∀ x∈Ioc 0 S,W₁ x<V₁ x) (hsep₂ : ∀ y∈Ioc 0 T,V₂ y<W₂ y)
    {y : ℝ} (hy : y∈Icc 0 T) :
    ContinuousOn (fun x=>canonicalPrefixDensity k ρ p W₁ W₂ V₁ V₂
      (originalTargetRead W₁ p) (originalTargetRead W₂ 0) x y) (Icc 0 S) := by
  rcases hy.1.eq_or_lt with he|hypos
  · rw [←he]
    exact continuousOn_const.congr (fun x hx=>(canonicalPrefixDensity_axes k ρ p W₁ W₂ V₁ V₂
      (originalTargetRead W₁ p) (originalTargetRead W₂ 0)).2 x)
  have hp := h.pp.prot_pos.trans h.pp.prot_lt
  have h0H := disjoint_ball_of_enclosure_source h.pp.sep_pos
    (fun a ha z hz=>by rw [norm_sub_rev];exact h.pp.sep z hz a ha) h0
  have hpH := disjoint_ball_of_enclosure_source h.pp.sep_pos h.pp.sep h.pp.src
  obtain ⟨l,L,hl,hL,hPar⟩ := exists_original_factor_parameters h.pp.hull₁ h.pp.sep_pos
    (show 0<2*dd by positivity) hpH (h.pp.prot.mono_right subset_union_left) h.pp.prot_lt.ne' Tm
  obtain ⟨u₁,hu₁,hPar₁⟩ := hPar h.cont₁ h.pos₁.le h.le₁
    (by rw [h.zero₁];exact h0) h.K₁ hV₁ (Or.inl ⟨by rw [h.zero₁];exact h.pp.prot_pos,h.pp.prot_lt⟩)
  obtain ⟨u₂,hu₂⟩ := exists_isForwardSol_of_disjoint_ball_gen h.cont₂
    (by rw [h.zero₂];exact hp.ne) h.pos₂.le h.pp.sep_pos (h0H.mono_right h.K₂)
  have hQ₁ : ContinuousOn (originalTargetRead W₁ p) (Icc 0 S) :=
    fun x hx=>(source_gmap_rates h.cont₁ hu₁ hx).1.continuousWithinAt
  have hJ₁ : ContinuousOn (fun x=>(deriv (fwdMap W₁ x) p).re) (Icc 0 S) :=
    fun x hx=>(source_gmap_rates h.cont₁ hu₁ hx).2.continuousWithinAt
  have hVc : ContinuousOn V₁ (Icc 0 S) := hV₁.cont
  let r₁ (x : ℝ) := intermediateOneFactorExt k ρ |W₁ x-originalTargetRead W₁ p x|
    |V₁ x-originalTargetRead W₁ p x| (deriv (fwdMap W₁ x) p).re
  let r₂ := intermediateOneFactorExt k ρ |W₂ y-originalTargetRead W₂ 0 y|
    |V₂ y-originalTargetRead W₂ 0 y| (deriv (fwdMap W₂ y) 0).re
  have hr₁ : ContinuousOn r₁ (Icc 0 S) := by
    have hp1 (x : ℝ) (hx : x∈Icc 0 S) := hPar₁ x hx
    have hpn (x : ℝ) (hx : x∈Icc 0 S) :
        0<|W₁ x-originalTargetRead W₁ p x| ∧ 0<|V₁ x-originalTargetRead W₁ p x| ∧
        0<(deriv (fwdMap W₁ x) p).re := by
      have hh := hp1 x hx
      rw [←fwdMap_eq_of_isForwardSol h.cont₁ hu₁ hx] at hh
      exact ⟨hl.trans_le hh.1.1,hl.trans_le hh.2.1.1,hl.trans_le hh.2.2.1⟩
    unfold r₁ intermediateOneFactorExt
    exact ((((h.cont₁.continuousOn.sub hQ₁).abs.rpow_const
      (fun x hx=>Or.inl (hpn x hx).1.ne')).mul
      ((hVc.sub hQ₁).abs.rpow_const (fun x hx=>Or.inl (hpn x hx).2.1.ne')))).mul
      (hJ₁.rpow_const (fun x hx=>Or.inl (hpn x hx).2.2.ne'))
  let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
  let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
  obtain ⟨hs,v₀,hv₀⟩ := h.sOwn hy
  obtain ⟨r,r',hr,hr',hclear,hclear'⟩ := h.both_seed_clearances hV₁ hV₂
  obtain ⟨v,hv,-⟩ := second_seed_access_value_deriv hs (fun s hs=>(h.tOwn hs).1) hy hr'
    (fun x hx=>hclear' x hx y hy (V₂ y-W₂ 0) right_mem_uIcc)
  obtain ⟨γ,hγ,hGap⟩ := exists_actual_corner_gap (Tm:=Tm) h.pp
  obtain ⟨m,M,hm,hM,hD⟩ := exists_corner_derivative_bounds (Tm:=Tm) h.pp
  let d (x : ℝ) := intermediateCornerAt W₁ U a V₁ (frzChart W₂ y) (V₂ y) (W₂ y) x
  let L₁ (x : ℝ) := dslope (fun z : ℝ=>(ownExt W₁ U a (frzChart W₂ y) x z).re) (W₁ x) (V₁ x)
  let L₂ (x : ℝ) := ((d x).O-(d x).C)/(W₂ y-V₂ y)
  have hpos (x : ℝ) (hx : x∈Icc 0 S) :
      (d x).A≤(d x).B ∧ (d x).B<(d x).C ∧ (d x).C<(d x).O ∧
      0<(d x).A1 ∧ 0<(d x).B1 ∧ 0<(d x).C1 ∧ 0<(d x).O1 ∧ 0<L₁ x := by
    obtain ⟨hAB,hBC,hCO,-,hCO'⟩ := hGap h hV₁ hV₂ hord₁ hord₂ x hx y hy
    obtain ⟨hA,hB,hC,hO,hλ,-⟩ := hD h hV₁ hV₂ x hx y hy
    exact ⟨hAB,by linarith,hCO' (hsep₂ y ⟨hypos,hy.2⟩),
      hm.trans_le hA.1,hm.trans_le hB.1,hm.trans_le hC.1,hm.trans_le hO.1,hm.trans_le hλ.1⟩
  have hext := frozen_extended_corner_continuous hs hVc hr
    (fun x hx=>hclear x hx y hy (W₁ x) left_mem_uIcc)
    (fun x hx=>hclear x hx y hy (V₁ x) right_mem_uIcc) hv hv₀ (hsep₂ y ⟨hypos,hy.2⟩)
    hk hk4 hρ hr₁ hpos
  apply hext.congr
  intro x hx
  rcases hx.1.eq_or_lt with he|hxpos
  · rw [←he,(canonicalPrefixDensity_axes k ρ p W₁ W₂ V₁ V₂
      (originalTargetRead W₁ p) (originalTargetRead W₂ 0)).1]
    have hremote : originalTargetRead W₂ 0 y<V₂ y := by
      have h := hV₂.gmap_lt h.cont₂ (by rw [h.zero₂];exact hp) hu₂ hy
      rw [←fwdMap_eq_of_isForwardSol h.cont₂ hu₂ hy] at h
      exact h
    exact (actual_entrance_extended_density hk hk4 hρ hp hs h.cont₂ hu₂ hy
      (hV₁.zero.trans h.zero₁) (hsep₂ y ⟨hypos,hy.2⟩) hremote
      (deriv_fwdMap_real h.cont₂ hu₂ hy).2 hr
      (hclear 0 ⟨le_rfl,h.pos₁.le⟩ y hy (W₁ 0) left_mem_uIcc)).symm
  have hλ₂ (x : ℝ) (hx : x∈Icc 0 S) :
      let b := tSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x
      let V := tSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x
      let λ := dslope (fun z : ℝ=>(ownExt (fun u=>W₂ u-W₂ 0) V b
        (frzChart (fun u=>W₁ u-W₂ 0) x) y z).re) (W₂ y-W₂ 0) (V₂ y-W₂ 0)
      λ=L₂ x := by
    intro b V λ
    obtain ⟨-,-,-,-,hλ₁,hλ₂⟩ := hD h hV₁ hV₂ x hx y hy
    obtain ⟨-,hslope⟩ := actual_seed_gap_slopes h hV₁ hV₂ hx hy (hord₁ x hx) (hord₂ y hy)
      (hm.trans_le hλ₁.1) (hm.trans_le hλ₂.1)
    have hOO := (hpos x hx).2.2.1
    rw [abs_of_pos (sub_pos.2 hOO),abs_of_pos (sub_pos.2 (hsep₂ y ⟨hypos,hy.2⟩))] at hslope
    exact (eq_div_iff (sub_ne_zero.2 (hsep₂ y ⟨hypos,hy.2⟩).ne')).2 (by linarith only [hslope])
  have hλ₂p : 0<L₂ x := div_pos (sub_pos.2 (hpos x hx).2.2.1) (sub_pos.2 (hsep₂ y ⟨hypos,hy.2⟩))
  obtain ⟨-,-,-,-,hλ₁,hλ₂b⟩ := hD h hV₁ hV₂ x hx y hy
  obtain ⟨hSlope₁,hSlope₂⟩ := actual_seed_gap_slopes h hV₁ hV₂ hx hy (hord₁ x hx) (hord₂ y hy)
    (hm.trans_le hλ₁.1) (hm.trans_le hλ₂b.1)
  rw [hλ₂ x hx] at hSlope₂
  obtain ⟨-,hBC,-,hAB',-⟩ := hGap h hV₁ hV₂ hord₁ hord₂ x hx y hy
  have hAB := hAB' (hsep₁ x ⟨hxpos,hx.2⟩)
  have hg₁ := abs_pos.2 (sub_ne_zero.2 (hsep₁ x ⟨hxpos,hx.2⟩).ne)
  have hg₂ := abs_pos.2 (sub_ne_zero.2 (hsep₂ y ⟨hypos,hy.2⟩).ne')
  have hExtEq := cornerDensity_eq_ext (k:=k) (ρ:=ρ) (s:=p) (r₁:=r₁ x) (r₂:=r₂)
    hAB (by linarith : (d x).B<(d x).C) (hpos x hx).2.2.1 hg₁ hg₂ (hm.trans_le hλ₁.1)
    hλ₂p hSlope₁ hSlope₂
  have he₁ : intermediateOneFactor k ρ |W₁ x-V₁ x| |W₁ x-originalTargetRead W₁ p x|
      |V₁ x-originalTargetRead W₁ p x| (deriv (fwdMap W₁ x) p).re=|W₁ x-V₁ x|^(-ρ/k)*r₁ x := by
    unfold r₁ intermediateOneFactorExt intermediateOneFactor;ring
  have he₂ : intermediateOneFactor k ρ |W₂ y-V₂ y| |W₂ y-originalTargetRead W₂ 0 y|
      |V₂ y-originalTargetRead W₂ 0 y| (deriv (fwdMap W₂ y) 0).re=|W₂ y-V₂ y|^(-ρ/k)*r₂ := by
    unfold r₂ intermediateOneFactorExt intermediateOneFactor;ring
  have hpositive : 0<cornerDensity k ρ p (|W₁ x-V₁ x|^(-ρ/k)*r₁ x)
      (|W₂ y-V₂ y|^(-ρ/k)*r₂) (d x) := by
    rw [←he₁,←he₂]
    apply corner_density_pos hk hk4 hρ hp
    · unfold intermediateOneFactor;positivity
    · unfold intermediateOneFactor;positivity
    · exact hAB
    · exact (hpos x hx).2.1
    · exact (hpos x hx).2.2.1
    · exact (hpos x hx).2.2.2.1
    · exact (hpos x hx).2.2.2.2.1
    · exact (hpos x hx).2.2.2.2.2.1
    · exact (hpos x hx).2.2.2.2.2.2.1
  have hread := canonicalPrefixDensity_eq_corner h ⟨hxpos,hx.2⟩ ⟨hypos,hy.2⟩
    (w₁:=W₁) (w₂:=W₂) (V₁:=V₁) (V₂:=V₂) (P₁:=originalTargetRead W₁ p)
    (P₂:=originalTargetRead W₂ 0) (fun _ _=>rfl) (fun _ _=>rfl)
    (by rw [he₁,he₂];exact hpositive)
  rw [hread,he₁,he₂,hExtEq]

end IGBlueprint.Lib.N3_2
