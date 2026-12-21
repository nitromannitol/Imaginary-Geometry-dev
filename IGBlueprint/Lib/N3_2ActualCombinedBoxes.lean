import IGBlueprint.Lib.N3_2CombinedProtectedBox

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.ZhanGT4

/-- Uniform analytic boxes for the actual final target-normalized
chart in the original source capacity. The lower bound for its
first derivative is selected from the physical enclosure before
any stochastic localization. -/
theorem actual_combined_boxes {H₁ H₂ : Set ℂ} {δ p q dd Tm : ℝ}
    (hp : A1SeedField.IsProtectedPair H₁ H₂ δ p q dd) :
    ∃ r>0,∃ C≥0,∃ m>0,∃ L>0,∀ {S T : ℝ} {W₁ W₂ V₁ V₂ : ℝ→ℝ}
      (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
      (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
      (hord₁ : ∀ x∈Icc 0 S,W₁ x≤V₁ x) (hord₂ : ∀ y∈Icc 0 T,V₂ y≤W₂ y)
      (hsep₂ : ∀ y∈Ioc 0 T,V₂ y<W₂ y)
      {y e s₀ : ℝ} (hy : y∈Ioc 0 T) (he : 0≤e) (hs₀ : s₀≤S),
      let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
      let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
      let c t := intermediateCornerAt W₁ U a V₁ (frzChart W₂ y) (V₂ y) (W₂ y) t
      let A t := (c t).A
      let J t := (c t).A1
      let O t := (c t).O
      let α := combinedRetargetAlpha A J O
      let β := combinedRetargetBeta A J O
      let α' t := -2*α t*J t^2/(O t-A t)^2
      let β' t := -2*α t*J t^2/(O t-A t)^3
      let O' t := 2*J t^2/(O t-A t)
      let F (j : ℕ) (t x : ℝ) := (deriv^[j] (ownExt W₁ U a (frzChart W₂ y) t) x).re
      let Ft (t x : ℝ) := (dHat (ownExt W₁ U a (frzChart W₂ y) t) (W₁ t) x).re
      let H := combinedRetargetField ⟨F 0,F 1,F 2,F 3,Ft⟩ α β O α' β' O'
      (∀ t∈Icc e s₀,∃ b c,Icc b c∈𝓝[Icc e s₀] t ∧ t∈Icc b c ∧
        IsLogField H.val H.dx H.dxx H.dxxx H.dt b c (W₁ t) r C) ∧
      (∀ t∈Icc 0 S,m≤H.dx t (W₁ t) ∧ H.dx t (W₁ t)≤L) ∧
      (∀ t∈Icc 0 S,H.dt t (W₁ t)= -3*H.dxx t (W₁ t)) := by
  obtain ⟨R,hR,K,hK,l,hl,hBox⟩:=protected_image_boxes (Tm:=Tm) hp
  obtain ⟨γ,hγ,hGap⟩:=exists_actual_corner_gap (Tm:=Tm) hp
  obtain ⟨M,hM,hSize⟩:=exists_actual_corner_size (Tm:=Tm) hp
  let M₀ := 2*M
  let L₀ := K+1
  let N := |Tm|+1
  let M' := K+M₀+(1+2*N*M₀*L₀^2/γ^3)+M+2*M₀*L₀^2/γ^2+2*M₀*L₀^2/γ^3+2*L₀^2/γ
  have hM₀ : 0<M₀ := by dsimp [M₀];positivity
  have hL₀ : 0<L₀ := by dsimp [L₀];linarith
  have hN : 0<N := by dsimp [N];positivity
  have hM' : K≤M' := by
    dsimp [M'];have h1 : 0≤2*N*M₀*L₀^2/γ^3 := by positivity
    have h2 : 0≤2*M₀*L₀^2/γ^2 := by positivity
    have h3 : 0≤2*M₀*L₀^2/γ^3 := by positivity
    have h4 : 0≤2*L₀^2/γ := by positivity
    linarith
  obtain ⟨r,hr,C,hC,hCombined⟩:=combined_protected_box hR hK hγ hM'
  let m' := γ*Real.exp (-2*N*L₀^2/γ^2)*l/M₀^2
  let L' := M₀*L₀/γ^2
  refine ⟨r,hr,C,hC,m',by dsimp [m'];positivity,L',by dsimp [L'];positivity,?_⟩
  intro S T W₁ W₂ V₁ V₂ h hV₁ hV₂ hord₁ hord₂ hsep₂ y e s₀ hy he hs₀ U a c A J O α β α' β' O' F Ft H
  have hy' := Ioc_subset_Icc_self hy
  obtain ⟨hs,v₀,hv₀⟩ := h.sOwn hy'
  have hI : Icc e s₀⊆Icc 0 S := fun t ht=>⟨he.trans ht.1,ht.2.trans hs₀⟩
  obtain ⟨hBox₀,hDer⟩ := hBox h hV₁ hV₂ hord₁ hord₂ hy (show 0≤(0:ℝ) by norm_num) le_rfl
  obtain ⟨hBoxes,-⟩ := hBox h hV₁ hV₂ hord₁ hord₂ hy he hs₀
  have hA : ContinuousOn A (Icc 0 S) := hs.continuousOn_frzA 0
  have hJ : ContinuousOn J (Icc 0 S) := hs.continuousOn_frzA 1
  have hO : ContinuousOn O (Icc 0 S) := fun t ht=>(hs.hasDerivWithinAt_frzImg hv₀ ht).continuousWithinAt
  have hGap₀ (t : ℝ) (ht : t∈Icc 0 S) : γ≤O t-A t ∧ O t-A t≤M₀ := by
    obtain ⟨hAB,hBC,hCO,-,-⟩:=hGap h hV₁ hV₂ hord₁ hord₂ t ht y hy'
    obtain ⟨ha,-,-,ho,-⟩:=hSize h hV₁ hV₂ hord₁ hord₂ t ht y hy
    exact ⟨by dsimp [A,O];linarith,by dsimp [A,O,M₀];linarith [(abs_le.1 ha).1,(abs_le.1 ho).2]⟩
  have hAO (t : ℝ) (ht : t∈Icc 0 S) : A t<O t := sub_pos.1 (hγ.trans_le (hGap₀ t ht).1)
  have hJb (t : ℝ) (ht : t∈Icc 0 S) : |J t|≤L₀ := by
    obtain ⟨hlo,hhi⟩:=hDer t ht
    rw [show |J t|=J t from abs_of_pos (hl.trans_le hlo)]
    exact hhi.trans (by dsimp [L₀];linarith)
  have hSN : S≤N := h.le₁.trans (by dsimp [N];linarith [le_abs_self Tm])
  obtain ⟨hαp,hαc,hβc,hαc',hβc',hαd,hβd⟩:=combined_retarget_coefficients h.pos₁.le hA hJ hO hAO
  have hAB := combined_retarget_bounds h.pos₁.le hSN hγ hM₀ hL₀ hA hO hJ hGap₀ hJb
  have hOd (t : ℝ) (ht : t∈Icc 0 S) : HasDerivWithinAt O (O' t) (Icc 0 S) t := hs.hasDerivWithinAt_frzImg hv₀ ht
  have hOc' : ContinuousOn O' (Icc 0 S) := (continuousOn_const.mul (hJ.pow 2)).div (hO.sub hA)
    fun t ht=>(sub_pos.2 (hAO t ht)).ne'
  have hRateBounds (t : ℝ) (ht : t∈Icc 0 S) : |α t|≤M' ∧ |β t|≤M' ∧ |O t|≤M' ∧ |α' t|≤M' ∧ |β' t|≤M' ∧ |O' t|≤M' := by
    obtain ⟨ha,ha',hb⟩:=hAB t ht
    have haj : 0<α t := hαp t
    have hja : J t^2≤L₀^2 := by rw [←sq_abs (J t)];exact pow_le_pow_left₀ (abs_nonneg _) (hJb t ht) 2
    have hg := hGap₀ t ht
    have hgpos := hγ.trans_le hg.1
    have hnum : 2*α t*J t^2≤2*M₀*L₀^2 := mul_le_mul (mul_le_mul_of_nonneg_left ha' (by norm_num)) hja (sq_nonneg _) (by positivity)
    have hα'b : |α' t|≤2*M₀*L₀^2/γ^2 := by
      dsimp [α'];rw [abs_div,abs_mul,abs_mul,abs_of_pos haj,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)];norm_num
      exact div_le_div₀ (by positivity) hnum (pow_pos hγ 2) (pow_le_pow_left₀ hγ.le hg.1 2)
    have hβ'b : |β' t|≤2*M₀*L₀^2/γ^3 := by
      dsimp [β'];rw [abs_div,abs_mul,abs_mul,abs_of_pos haj,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (pow_nonneg hgpos.le _)];norm_num
      exact div_le_div₀ (by positivity) hnum (pow_pos hγ 3) (pow_le_pow_left₀ hγ.le hg.1 3)
    have hO'b : |O' t|≤2*L₀^2/γ := by
      dsimp [O'];rw [abs_of_nonneg (by positivity : 0≤2*J t^2/(O t-A t))]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hja (by norm_num)) hγ hg.1
    have hOb : |O t|≤M := (hSize h hV₁ hV₂ hord₁ hord₂ t ht y hy).2.2.2.1
    dsimp [M']
    have h1 : 0≤2*M₀*L₀^2/γ^2 := by positivity
    have h2 : 0≤2*M₀*L₀^2/γ^3 := by positivity
    have h3 : 0≤2*L₀^2/γ := by positivity
    have h4 : 0≤2*N*M₀*L₀^2/γ^3 := by positivity
    exact ⟨(by rw [abs_of_pos haj];linarith),(hb.trans (by linarith)),hOb.trans (by linarith),
      hα'b.trans (by linarith),hβ'b.trans (by linarith),hO'b.trans (by linarith)⟩
  refine ⟨hCombined (h.cont₁.continuousOn.mono hI) (hαc.mono hI) (hβc.mono hI) (hO.mono hI)
    (hαc'.mono hI) (hβc'.mono hI) (hOc'.mono hI) (fun t ht=>(hαd t (hI ht)).mono hI)
    (fun t ht=>(hβd t (hI ht)).mono hI) (fun t ht=>(hOd t (hI ht)).mono hI)
    (fun t ht=>(hGap₀ t (hI ht)).1) (fun t ht=>hRateBounds t (hI ht)) (fun t ht=>(hBoxes t ht).1),?_,?_⟩
  · intro t ht
    obtain ⟨ha,ha',-⟩:=hAB t ht
    obtain ⟨hj,hj'⟩:=hDer t ht
    obtain ⟨hg,hg'⟩:=hGap₀ t ht
    dsimp [H,combinedRetargetField,m',L']
    refine ⟨div_le_div₀ (by positivity) (mul_le_mul ha hj hl.le (hαp t).le)
      (pow_pos (hγ.trans_le hg) 2) (pow_le_pow_left₀ (hγ.trans_le hg).le hg' 2),
      div_le_div₀ (by positivity) (mul_le_mul ha' (hj'.trans (by dsimp [L₀];linarith)) (hl.le.trans hj) hM₀.le)
        (pow_pos hγ 2) (pow_le_pow_left₀ hγ.le hg 2)⟩
  · intro t ht
    exact combined_retarget_time_at_driver (hAO t ht).ne rfl rfl rfl (hBox₀ t ht).2

end IGBlueprint.Lib.N3_2
