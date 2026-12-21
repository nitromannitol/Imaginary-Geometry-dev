import IGBlueprint.Lib.N3_2ActualCombinedBoxes
import IGBlueprint.Lib.N3_2ActualExtendedCorrection

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.ZhanGT4

/-- At every positive source capacity the actual corrected driver
and composed target-normalized chart have the precise intermediate
SLE generator, multiplied by the actual new capacity speed. -/
theorem actual_combined_generator {H₁ H₂ : Set ℂ} {δ p q dd Tm S T k ρ : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {W₁ W₂ V₁ V₂ : ℝ→ℝ} (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
    (h0 : ((0:ℝ):ℂ)∈closure H₁)
    (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
    (hord₁ : ∀ x∈Icc 0 S,W₁ x≤V₁ x) (hord₂ : ∀ y∈Icc 0 T,V₂ y≤W₂ y)
    (hsep₁ : ∀ x∈Ioc 0 S,W₁ x<V₁ x) (hsep₂ : ∀ y∈Ioc 0 T,V₂ y<W₂ y)
    {y : ℝ} (hy : y∈Ioc 0 T) :
    let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let c t := intermediateCornerAt W₁ U a V₁ (frzChart W₂ y) (V₂ y) (W₂ y) t
    let A t := (c t).A
    let B t := (c t).B
    let C t := (c t).C
    let O t := (c t).O
    let J t := (c t).A1
    let α := combinedRetargetAlpha A J O
    let β := combinedRetargetBeta A J O
    let α' t := -2*α t*J t^2/(O t-A t)^2
    let β' t := -2*α t*J t^2/(O t-A t)^3
    let O' t := 2*J t^2/(O t-A t)
    let Q := originalTargetRead W₁ p
    let A' t := β t+α t/(O t-A t)
    let B' t := β t+α t/(O t-B t)
    let C' t := β t+α t/(O t-C t)
    let F (j : ℕ) (t x : ℝ) := (deriv^[j] (ownExt W₁ U a (frzChart W₂ y) t) x).re
    let Ft (t x : ℝ) := (dHat (ownExt W₁ U a (frzChart W₂ y) t) (W₁ t) x).re
    let H := combinedRetargetField ⟨F 0,F 1,F 2,F 3,Ft⟩ α β O α' β' O'
    let b t := ρ/(W₁ t-V₁ t)+(k-6-ρ)/(W₁ t-Q t)+frozenExtendedCorrection k ρ W₁ U a V₁ Q
      (frzChart W₂ y) (V₂ y) (W₂ y) t
    ∀ t∈Ioc 0 S,H.dt t (W₁ t)+b t*H.dx t (W₁ t)+k/2*H.dxx t (W₁ t)=
      (H.dx t (W₁ t))^2*intermediateJ k ρ (B' t-A' t) (C' t-A' t) := by
  intro U a c A B C O J α β α' β' O' Q A' B' C' F Ft H b t ht
  have hi := Ioc_subset_Icc_self ht
  obtain ⟨hs,-⟩:=h.sOwn (Ioc_subset_Icc_self hy)
  obtain ⟨r,r',hr,hr',hcl,hcl'⟩:=h.both_seed_clearances hV₁ hV₂
  obtain ⟨γ,hγ,hGap⟩:=exists_actual_corner_gap (Tm:=Tm) h.pp
  obtain ⟨m,M,hm,hM,hD⟩:=exists_corner_derivative_bounds (Tm:=Tm) h.pp
  obtain ⟨R,hR,K,hK,l,hl,L,hL,hCombined⟩:=actual_combined_boxes (Tm:=Tm) h.pp
  obtain ⟨-,hDer,hTime⟩:=hCombined h hV₁ hV₂ hord₁ hord₂ hsep₂ hy (show 0≤(0:ℝ) by norm_num) le_rfl
  obtain ⟨-,hBC,-,hAB,hCO⟩:=hGap h hV₁ hV₂ hord₁ hord₂ t hi y (Ioc_subset_Icc_self hy)
  have hab : A t<B t := hAB (hsep₁ t ht)
  have hbc : B t<C t := sub_pos.1 (hγ.trans_le hBC)
  have hco : C t<O t := hCO (hsep₂ y hy)
  have hJ : 0<J t := hm.trans_le (hD h hV₁ hV₂ t hi y (Ioc_subset_Icc_self hy)).1.1
  have hL₁ : 0<dslope (fun z : ℝ=>(ownExt W₁ U a (frzChart W₂ y) t z).re) (W₁ t) (V₁ t) :=
    hm.trans_le (hD h hV₁ hV₂ t hi y (Ioc_subset_Icc_self hy)).2.2.2.2.1.1
  have hcross : (c t).cross∈Ico (0:ℝ) 1 := by
    have hh := intermediate_crossRatio_bounds hab.le hbc hco.le
    convert hh using 1
    unfold IntermediateCorner.cross intermediateCross
    ring
  have hUpos := intermediateU_pos hk hk4 hρ (Ico_subset_Icc_self hcross)
  have hq := frozenExtendedCorrection_eq (k:=k) (ρ:=ρ) (Q:=Q) hs hi hr
    (hcl t hi y (Ioc_subset_Icc_self hy) _ left_mem_uIcc)
    (hsep₁ t ht).ne hL₁.ne' ((hab.trans hbc).ne) ((hbc.trans hco).ne') hUpos.ne'
  have hβ : b t=ρ/(W₁ t-V₁ t)+(k-6-ρ)/(W₁ t-Q t)+
      intermediateCorrection k ρ (c t).cross (J t) (F 2 t (W₁ t))
        (A t-O t) (A t-B t) (A t-C t) (W₁ t-V₁ t) (W₁ t-Q t) := by
    dsimp [b];rw [hq];rfl
  have hqImage := intermediate_image_drift (k:=k) (ρ:=ρ) (A:=A t) (B:=B t) (C:=C t) (O:=O t)
    (A1:=J t) (A2:=F 2 t (W₁ t)) (X:=W₁ t-V₁ t) (Y:=W₁ t-Q t)
    hJ.ne' hab.ne (hab.trans hbc).ne (hab.trans (hbc.trans hco)).ne
  have hgen : J t*b t+(k/2-3)*F 2 t (W₁ t)=J t^2*((k-6)/(A t-O t)+
      intermediateG k ρ (intermediateCross (A t) (B t) (C t) (O t))*(1/(A t-B t)-1/(A t-C t))) := by
    apply (div_eq_iff (pow_ne_zero 2 hJ.ne')).1
    rw [hβ]
    exact hqImage
  have hαp : 0<α t := by
    dsimp [α,combinedRetargetAlpha]
    obtain ⟨h₀,h₁,h₂,-,-⟩:=hGap h hV₁ hV₂ 0 (show (0:ℝ)∈Icc 0 S from ⟨le_rfl,h.pos₁.le⟩)
      y (Ioc_subset_Icc_self hy)
    apply mul_pos _ (Real.exp_pos _)
    dsimp [A,O];linarith
  have hret := combined_retarget_driver_drift (k:=k) (ρ:=ρ) (l:=b t) hab hbc hco hαp hJ.ne' hgen
  have hder : H.dx t (W₁ t)≠0 := ((hl.trans_le (hDer t hi).1)).ne'
  have hh := (div_eq_iff (pow_ne_zero 2 hder)).1 hret
  have he : H.dt t (W₁ t)+b t*H.dx t (W₁ t)+k/2*H.dxx t (W₁ t)=
      H.dx t (W₁ t)*b t+(k/2-3)*H.dxx t (W₁ t) := by rw [hTime t hi];ring
  rw [he]
  convert hh using 1 <;> dsimp [H,combinedRetargetField,A',B',C'] <;> ring

end IGBlueprint.Lib.N3_2
