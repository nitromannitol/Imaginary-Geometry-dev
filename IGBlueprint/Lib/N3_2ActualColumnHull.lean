import IGBlueprint.Lib.N3_2ActualColumnFlow
import IGBlueprint.Lib.N3_2CombinedHullIdentity

set_option autoImplicit false
noncomputable section
open Set Topology Complex
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.ZhanGT4 InteractingSLE.Zhan.Retarget

/-- The target-normalized column driver generates exactly the
Möbius image of the actual frozen-column hull at every strict prefix.
Its continuous stopped extension is the one used by the stochastic
capacity calculation. -/
theorem actual_column_hull {H₁ H₂ : Set ℂ} {δ p q dd Tm S T : ℝ}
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
    let J t := (c t).A1
    let O t := (c t).O
    let α := combinedRetargetAlpha A J O
    let β := combinedRetargetBeta A J O
    let v t := (α t*J t/(O t-A t)^2)^2
    let D t := β t+α t/(O t-A t)
    let M t (z : ℂ) := (β t:ℂ)+(α t:ℂ)/((O t:ℂ)-z)
    ∃ W : ℝ→ℝ,Continuous W ∧ W 0=0 ∧
      (∀ t∈Icc 0 (clk v S),W t=D (invClk v t)) ∧
      ∀ b∈Ico 0 S, fwdHull W (clk v b)=M 0 '' fwdHull U (a b) := by
  intro U a c A J O α β v D M
  obtain ⟨hs,-⟩ := h.sOwn (Ioc_subset_Icc_self hy)
  obtain ⟨hv,hDc,-⟩ := actual_retarget_mark_rates h h0 hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ hy
  obtain ⟨hD0,-⟩ := actual_retarget_entrance (k:=1) (ρ:=0) (by norm_num) (by norm_num) (by norm_num)
    h h0 hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ hy
  obtain ⟨γ,hγ,hGap⟩ := exists_actual_corner_gap (Tm:=Tm) h.pp
  have hAO (t : ℝ) (ht : t∈Icc 0 S) : A t<O t := by
    obtain ⟨hAB,hBC,-,-,hCO⟩ := hGap h hV₁ hV₂ hord₁ hord₂ t ht y (Ioc_subset_Icc_self hy)
    exact hAB.trans_lt ((sub_pos.1 (hγ.trans_le hBC)).trans (hCO (hsep₂ y hy)))
  have hα (t : ℝ) : 0<α t :=
    mul_pos (sub_pos.2 (hAO 0 ⟨le_rfl,h.pos₁.le⟩)) (Real.exp_pos _)
  have hC := hv.clk_nonneg ⟨h.pos₁.le,le_rfl⟩
  let W := projExt (fun t=>D (invClk v t)) (clk v S) hC
  have hWc : Continuous W := continuous_projExt hC
    (hDc.comp hv.continuousOn_invClk fun _ ht=>hv.invClk_mem ht)
  have hWe (t : ℝ) (ht : t∈Icc 0 (clk v S)) : W t=D (invClk v t) := projExt_eq hC ht
  have hi0 : invClk v 0=0 := by rw [←clk_zero v,hv.invClk_clk ⟨le_rfl,h.pos₁.le⟩]
  have hW0 : W 0=0 := by rw [hWe 0 ⟨le_rfl,hC⟩,hi0];exact hD0
  refine ⟨W,hWc,hW0,hWe,fun b hb=>?_⟩
  have hbi : b∈Icc 0 S := ⟨hb.1,hb.2.le⟩
  have hab := (hs.mapsTo_clock hbi).1
  have hcb := hv.clk_nonneg hbi
  apply combined_hull_of_forward_identity hs.contW' hWc hW0 hab hcb
    (combined_retarget_bijOn (hα 0)) (combined_retarget_bijOn (hα b))
  intro z hz
  obtain ⟨hzi,L,hL,u,hu⟩ := (QuantumZipper.FwdHolo.mem_compl_fwdHull_iff hab).1 hz
  have hba : a b<a S := hs.mono hbi ⟨h.pos₁.le,le_rfl⟩ hb.2
  obtain ⟨l,hl,hl'⟩ := exists_between (lt_min hL hba)
  have him : a '' Icc 0 S=Icc 0 (a S) := by
    rw [hs.contA.image_Icc_of_monotoneOn h.pos₁.le hs.mono.monotoneOn,hs.a0]
  obtain ⟨b',hb',hbe⟩ := show l∈a '' Icc 0 S by
    rw [him];exact ⟨hab.trans hl.le,hl'.le.trans (min_le_right _ _)⟩
  have hbb : b<b' := by
    by_contra hn
    exact hl.not_ge (hbe ▸ hs.mono.monotoneOn hb' hbi (le_of_not_gt hn))
  have hz' : z∈H\fwdHull U (a b') :=
    (QuantumZipper.FwdHolo.mem_compl_fwdHull_iff (hs.mapsTo_clock hb').1).2
      ⟨hzi,L,hbe ▸ hl'.trans_le (min_le_left _ _),u,hu⟩
  let G t := M t (fwdMap U (a t) z+(U (a t):ℂ))
  have hSol := actual_column_forward_flow h h0 hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ hy hb' hz'
  have hZ0 : fwdMap U (a 0) z+(U (a 0):ℂ)=z := by
    rw [hs.a0,fwdMap_eq_of_isForwardSol hu ⟨le_rfl,hab.trans hL.le⟩]
    have he := (hu.2 0 ⟨le_rfl,hab.trans hL.le⟩).2
    simp at he
    rw [he];ring
  have hG0 : G 0=M 0 z := by simp only [G,hZ0]
  change IsForwardSol (fun r=>D (invClk v r)) (G 0) (clk v b')
    (fun r=>G (invClk v r)-(D (invClk v r):ℂ)) at hSol
  rw [hG0] at hSol
  have hS' : clk v b'≤clk v S := (hv.clk_le_clk hb' ⟨h.pos₁.le,le_rfl⟩).2 hb'.2
  have hSol' := isForwardSol_congr_drive
    (fun r hr=>(hWe r ⟨hr.1,hr.2.trans hS'⟩).symm) hSol
  have hlt := hv.clk_lt hbi hb' hbb
  refine ⟨(QuantumZipper.FwdHolo.mem_compl_fwdHull_iff hcb).2
    ⟨combined_retarget_im (hα 0) hzi,_,hlt,_,hSol'⟩,?_⟩
  rw [fwdMap_eq_of_isForwardSol hSol' ⟨hcb,hlt.le⟩,
    hWe _ ⟨hcb,hlt.le.trans hS'⟩,hv.invClk_clk hbi]
  simp only [G]
  ring

end IGBlueprint.Lib.N3_2
