import IGBlueprint.Lib.N3_2RetargetEntranceIntegrable

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.ZhanGT4 InteractingSLE.Zhan.Retarget

/-- The actual retargeted force marks admit their full integrated
entrance equations and all three integrable clock rates. The
coincident seed is handled by the true divided difference, with
no artificial positive separation at time zero. -/
theorem actual_retarget_entrance {H₁ H₂ : Set ℂ} {δ p q dd Tm S T k ρ : ℝ}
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
    let A' t := β t+α t/(O t-A t)
    let B' t := β t+α t/(O t-B t)
    let C' t := β t+α t/(O t-C t)
    let J' t := α t*J t/(O t-A t)^2
    let v t := (J' t)^2
    A' 0=0 ∧ B' 0=0 ∧ 0<C' 0 ∧
      IntervalIntegrable (fun s=>v s*intermediateJ k ρ (B' s-A' s) (C' s-A' s)) volume 0 S ∧
      IntervalIntegrable (fun s=>v s*((B' s-A' s)⁻¹)) volume 0 S ∧
      IntervalIntegrable (fun s=>v s*((C' s-A' s)⁻¹)) volume 0 S ∧
      (∀ t∈Icc 0 S,B' t=B' 0+∫ s in (0:ℝ)..t,v s*(2/(B' s-A' s))) ∧
      (∀ t∈Icc 0 S,C' t=C' 0+∫ s in (0:ℝ)..t,v s*(2/(C' s-A' s))) := by
  intro U a c A B C O J α β A' B' C' J' v
  obtain ⟨hv,hAc,hBc,hCc,hSep,hRates⟩ := actual_retarget_mark_rates h h0 hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ hy
  obtain ⟨hs,-⟩ := h.sOwn (Ioc_subset_Icc_self hy)
  obtain ⟨hmc,-⟩ := column_fixed_parameters_regular h h0 hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ hy
  obtain ⟨γ,hγ,hGap⟩ := exists_actual_corner_gap (Tm:=Tm) h.pp
  obtain ⟨m,M,hm,hM,hD⟩ := exists_corner_derivative_bounds (Tm:=Tm) h.pp
  have hOrder (t : ℝ) (ht : t∈Icc 0 S) : A t≤B t ∧ B t<C t ∧ C t<O t := by
    obtain ⟨hAB,hBC,-,-,hCO⟩ := hGap h hV₁ hV₂ hord₁ hord₂ t ht y (Ioc_subset_Icc_self hy)
    exact ⟨hAB,sub_pos.1 (hγ.trans_le hBC),hCO (hsep₂ y hy)⟩
  have hA : ContinuousOn A (Icc 0 S) := hs.continuousOn_frzA 0
  have hJ : ContinuousOn J (Icc 0 S) := hs.continuousOn_frzA 1
  have hB : ContinuousOn B (Icc 0 S) := by simpa [B,c,intermediateCornerAt,intermediateFixedParameter] using (continuousOn_pi.1 hmc (8:Fin 10))
  have hC : ContinuousOn C (Icc 0 S) := by simpa [C,c,intermediateCornerAt,intermediateFixedParameter] using (continuousOn_pi.1 hmc (7:Fin 10))
  have hO : ContinuousOn O (Icc 0 S) := by simpa [O,c,intermediateCornerAt,intermediateFixedParameter] using (continuousOn_pi.1 hmc (5:Fin 10))
  have hAO (t : ℝ) (ht : t∈Icc 0 S) : A t<O t := (hOrder t ht).1.trans_lt ((hOrder t ht).2.1.trans (hOrder t ht).2.2)
  obtain ⟨hαp,hαc,-⟩ := combined_retarget_coefficients h.pos₁.le hA hJ hO hAO
  obtain ⟨r,r',hr,hr',hclear,hclear'⟩ := h.both_seed_clearances hV₁ hV₂
  let l t := dslope (fun z : ℝ=>(ownExt W₁ U a (frzChart W₂ y) t z).re) (W₁ t) (V₁ t)
  have hl : ContinuousOn l (Icc 0 S) := hs.continuousOn_dslope_moving hr h.cont₁.continuousOn hV₁.cont
    (fun t ht=>hclear t ht y (Ioc_subset_Icc_self hy) _ left_mem_uIcc)
    (fun t ht=>hclear t ht y (Ioc_subset_Icc_self hy) _ right_mem_uIcc)
  have hlp (t : ℝ) (ht : t∈Icc 0 S) : 0<l t := hm.trans_le (hD h hV₁ hV₂ t ht y (Ioc_subset_Icc_self hy)).2.2.2.2.1.1
  let L t := α t*l t/((O t-B t)*(O t-A t))
  have hGapA (t : ℝ) (ht : t∈Icc 0 S) : 0<O t-A t := sub_pos.2 (hAO t ht)
  have hGapB (t : ℝ) (ht : t∈Icc 0 S) : 0<O t-B t := sub_pos.2 ((hOrder t ht).2.1.trans (hOrder t ht).2.2)
  have hGapC (t : ℝ) (ht : t∈Icc 0 S) : 0<O t-C t := sub_pos.2 (hOrder t ht).2.2
  have hLc : ContinuousOn L (Icc 0 S) := (hαc.mul hl).div ((hO.sub hB).mul (hO.sub hA))
    fun t ht=>mul_ne_zero (hGapB t ht).ne' (hGapA t ht).ne'
  have hLp (t : ℝ) (ht : t∈Icc 0 S) : 0<L t := div_pos (mul_pos (hαp t) (hlp t ht)) (mul_pos (hGapB t ht) (hGapA t ht))
  have hEq (t : ℝ) (ht : t∈Icc 0 S) : B' t-A' t=(V₁ t-W₁ t)*L t := by
    have hL := sub_smul_dslope (fun z : ℝ=>(ownExt W₁ U a (frzChart W₂ y) t z).re) (W₁ t) (V₁ t)
    change (V₁ t-W₁ t)*l t=B t-A t at hL
    dsimp [B',A',L]
    field_simp [(hGapB t ht).ne',(hGapA t ht).ne']
    linear_combination -α t*hL
  have hA'0 : A' 0=0 := by
    dsimp [A',α,β,combinedRetargetAlpha,combinedRetargetBeta]
    simp [(hGapA 0 ⟨le_rfl,h.pos₁.le⟩).ne']
  have hB'0 : B' 0=0 := by
    have hh := hEq 0 ⟨le_rfl,h.pos₁.le⟩
    rw [hV₁.zero,hA'0,sub_self,zero_mul,sub_zero] at hh
    exact hh
  have hB'C' (t : ℝ) (ht : t∈Icc 0 S) : B' t<C' t := by
    have hbc : O t-C t<O t-B t := by linarith [(hOrder t ht).2.1]
    exact add_lt_add_left (div_lt_div_of_pos_left (hαp t) (hGapC t ht) hbc) _
  have hXY (t : ℝ) (ht : t∈Icc 0 S) : 0≤B' t-A' t ∧ B' t-A' t<C' t-A' t := by
    exact ⟨by rw [hEq t ht];exact mul_nonneg (sub_nonneg.2 (hord₁ t ht)) (hLp t ht).le,
      sub_lt_sub_right (hB'C' t ht) _⟩
  have hd : IntervalIntegrable (fun s=>(V₁ s-W₁ s)⁻¹) volume 0 S := by
    apply ((hV₁.integrable S ⟨h.pos₁.le,le_rfl⟩).const_mul (1/2)).congr
    intro s hs;simp only [div_eq_mul_inv];ring
  obtain ⟨hBi,hCi,hWi⟩ := retarget_entrance_integrable hk hk4 hρ h.pos₁.le hv.cont
    (hBc.sub hAc) (hCc.sub hAc) hLc hLp hXY hEq hd
  have hiB : IntervalIntegrable (fun s=>v s*(2/(B' s-A' s))) volume 0 S := by
    apply (hBi.const_mul 2).congr;intro s hs;simp [div_eq_mul_inv];ring
  have hiC : IntervalIntegrable (fun s=>v s*(2/(C' s-A' s))) volume 0 S := by
    apply (hCi.const_mul 2).congr;intro s hs;simp [div_eq_mul_inv];ring
  refine ⟨hA'0,hB'0,by rw [←hB'0];exact hB'C' 0 ⟨le_rfl,h.pos₁.le⟩,
    hWi,hBi,hCi,integrated_mark_of_positive_derivative hBc hiB (fun t ht=>(hRates t ht).1),
    integrated_mark_of_positive_derivative hCc hiC (fun t ht=>(hRates t ht).2)⟩

end IGBlueprint.Lib.N3_2
