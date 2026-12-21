import IGBlueprint.Lib.N3_2ColumnFixedParameters
import IGBlueprint.Lib.N3_2FrozenGeneratorBox

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper

/-- Uniform analytic boxes and exact generator identities on the
positive portion of each actual protected column. The constants
depend only on the protected region and the two positive seed gap
lower bounds. -/
theorem protected_column_generator_boxes {H₁ H₂ : Set ℂ} {δ p q dd Tm k ρ g₁ g₂ : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hp : A1SeedField.IsProtectedPair H₁ H₂ δ p q dd)
    (h0 : ((0:ℝ):ℂ)∈closure H₁) (hg₁ : 0<g₁) (hg₂ : 0<g₂) :
    ∃ R>0,∃ C≥0,∀ {S T : ℝ} {W₁ W₂ V₁ V₂ : ℝ→ℝ}
      (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
      (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
      (hord₁ : ∀ x∈Icc 0 S,W₁ x≤V₁ x) (hord₂ : ∀ y∈Icc 0 T,V₂ y≤W₂ y)
      (hsep₁ : ∀ x∈Ioc 0 S,W₁ x<V₁ x) (hsep₂ : ∀ y∈Ioc 0 T,V₂ y<W₂ y)
      {y e : ℝ} (hy : y∈Ioc 0 T) (he : 0<e) (heS : e<S)
      (hgap₁ : ∀ x∈Icc e S,g₁≤|W₁ x-V₁ x|) (hgap₂ : g₂≤|W₂ y-V₂ y|),
      let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
      let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
      let Q := originalTargetRead W₁ p
      let J := fun t=>(deriv (fwdMap W₁ t) p).re
      let L := actualFrozenLogField k ρ W₁ U a V₁ Q J (frzChart W₂ y) (V₂ y) (W₂ y)
      ∀ t∈Icc e S,
        (∃ b c,Icc b c⊆Icc e S ∧ Icc b c∈𝓝[Icc e S] t ∧ t∈Icc b c ∧
          IsLogField L.val L.dx L.dxx L.dxxx L.dt b c (W₁ t) R C) ∧
        L.dt t (W₁ t)+(ρ/(W₁ t-V₁ t)+(k-6-ρ)/(W₁ t-Q t))*L.dx t (W₁ t)+
          k/2*(L.dxx t (W₁ t)+(L.dx t (W₁ t))^2)=0 ∧
        k*L.dx t (W₁ t)=frozenExtendedCorrection k ρ W₁ U a V₁ Q (frzChart W₂ y) (V₂ y) (W₂ y) t := by
  obtain ⟨d,hd,M,hraw⟩ := exists_protected_column_raw_band (Tm:=Tm) hp h0 hg₁ hg₂
  obtain ⟨r,r',B,B',hr,hr',-,-,hInt⟩ := OneSeedViewSetup.uniform_both_seed_interval_bounds (Tm:=Tm) hp
  obtain ⟨m,M',hm,-,hD⟩ := exists_corner_derivative_bounds (Tm:=Tm) hp
  obtain ⟨γ,hγ,hG⟩ := exists_actual_corner_gap (Tm:=Tm) hp
  obtain ⟨l,L₀,hl,-,hRemote⟩ := exists_original_factor_parameters hp.hull₁ hp.sep_pos
    (show 0<2*dd by positivity) (disjoint_ball_of_enclosure_source hp.sep_pos hp.sep hp.src)
    (hp.prot.mono_right subset_union_left) hp.prot_lt.ne' Tm
  obtain ⟨R,hR,C,hC,hBoxes⟩ := exists_actual_frozen_log_boxes (M:=M) hk hk4 hρ hd hr hm
  refine ⟨R,hR,C,hC,?_⟩
  intro S T W₁ W₂ V₁ V₂ h hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ y e hy he heS hg hg' U a Q J L t ht
  have hy' := Ioc_subset_Icc_self hy
  have hI : Icc e S⊆Icc 0 S := fun s hs=>⟨he.le.trans hs.1,hs.2⟩
  have hpos : Icc e S⊆Ioc 0 S := fun s hs=>⟨he.trans_le hs.1,hs.2⟩
  obtain ⟨hs,v₀,hv₀⟩ := h.sOwn hy'
  obtain ⟨hInt₁,hInt₂⟩ := hInt h hV₁ hV₂
  obtain ⟨v,hv,-⟩ := second_seed_access_value_deriv hs (fun x hx=>(h.tOwn hx).1)
    hy' hr' (fun x hx=>(hInt₂ x hx y hy' (V₂ y-W₂ 0) right_mem_uIcc).1)
  obtain ⟨u,hu,hPar⟩ := hRemote h.cont₁ h.pos₁.le h.le₁
    (by rw [h.zero₁];exact h0) h.K₁ hV₁ (Or.inl ⟨by rw [h.zero₁];exact hp.prot_pos,hp.prot_lt⟩)
  have hclear (s : ℝ) (hs' : s∈Icc e S) :
      Disjoint (ball (W₁ s:ℂ) r) ((fun z=>fwdMap W₁ s z+W₁ s) '' fwdHull W₂ y) :=
    (hInt₁ s (hI hs') y hy' (W₁ s) left_mem_uIcc).1
  have hm' (s : ℝ) (hs' : s∈Icc e S) :
      m≤(deriv (ownExt W₁ U a (frzChart W₂ y) s) (W₁ s)).re :=
    (hD h hV₁ hV₂ s (hI hs') y hy').1.1
  obtain ⟨hmc,hmd⟩ := column_fixed_parameters_regular h h0 hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ hy
  obtain ⟨b,c,hbc,hbcI,hbcn,htbc,hdisj,hWm,hq,hField⟩ := hBoxes hs heS.le hI hclear hm'
    (fun s hs'=>hraw h hV₁ hV₂ hord₁ hord₂ s (hI hs') y hy (hg s hs') hg')
    (hmc.mono hI) (fun s hs'=>((hmd s (hpos hs')).1).mono hI) t ht
  refine ⟨⟨b,c,hbcI,hbcn,htbc,hField⟩,?_⟩
  obtain ⟨-,hV,hQ,hJ,R₁,η,hR₁,hη,hclearV⟩ := hmd t (hpos ht)
  have hR₂ : 0<min R₁ r := lt_min hR₁ hr
  have hclearV' (s : ℝ) (hs' : s∈Icc (max 0 (t-η)) (min S (t+η))) :=
    (hclearV s hs').mono_left (ball_subset_ball (min_le_left R₁ r))
  have hclearW := (hclear t ht).mono_left (ball_subset_ball (min_le_right R₁ r))
  have hP := hPar t (hI ht)
  rw [←fwdMap_eq_of_isForwardSol h.cont₁ hu (hI ht)] at hP
  have hWQ : W₁ t≠Q t := sub_ne_zero.1 (abs_pos.1 (hl.trans_le hP.1.1))
  have hVQ : V₁ t≠Q t := sub_ne_zero.1 (abs_pos.1 (hl.trans_le hP.2.1.1))
  obtain ⟨-,hBC,-,hAB,hCO⟩ := hG h hV₁ hV₂ hord₁ hord₂ t (hI ht) y hy'
  obtain ⟨hA1,hB1,hC1,hO1,hL1,-⟩ := hD h hV₁ hV₂ t (hI ht) y hy'
  exact actual_frozen_generator_from_box hk hk4 hρ hs (hbc heS) (hbcI.trans hI) htbc
    (by rw [sub_self,abs_zero];positivity)
    (by simpa [show 2*(4*R)=8*R by ring] using hdisj) hWm hq hV hQ hJ
    hR₂ hη hclearV' hv hv₀ (hsep₂ y hy).ne' (hsep₂ y hy)
    (hsep₁ t (hpos ht)).ne hWQ hVQ (hl.trans_le hP.2.2.1)
    ⟨hAB (hsep₁ t (hpos ht)),by linarith,hCO (hsep₂ y hy),hm.trans_le hA1.1,
      hm.trans_le hB1.1,hm.trans_le hC1.1,hm.trans_le hO1.1⟩
    (hm.trans_le hL1.1) hclearW hField

/-- Uniform local analytic log-field boxes on an arbitrary positive
subinterval of the actual protected column, including singleton
intervals and random band cutoffs. -/
theorem protected_column_subinterval_boxes {H₁ H₂ : Set ℂ} {δ p q dd Tm k ρ g₁ g₂ : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hp : A1SeedField.IsProtectedPair H₁ H₂ δ p q dd)
    (h0 : ((0:ℝ):ℂ)∈closure H₁) (hg₁ : 0<g₁) (hg₂ : 0<g₂) :
    ∃ R>0,∃ C≥0,∀ {S T : ℝ} {W₁ W₂ V₁ V₂ : ℝ→ℝ}
      (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
      (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
      (hord₁ : ∀ x∈Icc 0 S,W₁ x≤V₁ x) (hord₂ : ∀ y∈Icc 0 T,V₂ y≤W₂ y)
      (hsep₁ : ∀ x∈Ioc 0 S,W₁ x<V₁ x) (hsep₂ : ∀ y∈Ioc 0 T,V₂ y<W₂ y)
      {y e s₀ : ℝ} (hy : y∈Ioc 0 T) (he : 0<e) (heS : e≤s₀) (hs₀ : s₀≤S)
      (hgap₁ : ∀ x∈Icc e s₀,g₁≤|W₁ x-V₁ x|) (hgap₂ : g₂≤|W₂ y-V₂ y|),
      let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
      let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
      let Q := originalTargetRead W₁ p
      let J := fun t=>(deriv (fwdMap W₁ t) p).re
      let L := actualFrozenLogField k ρ W₁ U a V₁ Q J (frzChart W₂ y) (V₂ y) (W₂ y)
      ∀ t∈Icc e s₀,
        ∃ b c,Icc b c⊆Icc e s₀ ∧ Icc b c∈𝓝[Icc e s₀] t ∧ t∈Icc b c ∧
          IsLogField L.val L.dx L.dxx L.dxxx L.dt b c (W₁ t) R C := by
  obtain ⟨d,hd,M,hraw⟩ := exists_protected_column_raw_band (Tm:=Tm) hp h0 hg₁ hg₂
  obtain ⟨r,r',B,B',hr,hr',-,-,hInt⟩ := OneSeedViewSetup.uniform_both_seed_interval_bounds (Tm:=Tm) hp
  obtain ⟨m,M',hm,-,hD⟩ := exists_corner_derivative_bounds (Tm:=Tm) hp
  obtain ⟨R,hR,C,hC,hBoxes⟩ := exists_actual_frozen_log_boxes (M:=M) hk hk4 hρ hd hr hm
  refine ⟨R,hR,C,hC,?_⟩
  intro S T W₁ W₂ V₁ V₂ h hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ y e s₀ hy he heS hs₀ hg hg' U a Q J L t ht
  have hy' := Ioc_subset_Icc_self hy
  have hI : Icc e s₀⊆Icc 0 S := fun s hs=>⟨he.le.trans hs.1,hs.2.trans hs₀⟩
  have hpos : Icc e s₀⊆Ioc 0 S := fun s hs=>⟨he.trans_le hs.1,hs.2.trans hs₀⟩
  obtain ⟨hs,v₀,hv₀⟩ := h.sOwn hy'
  obtain ⟨hInt₁,hInt₂⟩ := hInt h hV₁ hV₂
  have hclear (s : ℝ) (hs' : s∈Icc e s₀) :
      Disjoint (ball (W₁ s:ℂ) r) ((fun z=>fwdMap W₁ s z+W₁ s) '' fwdHull W₂ y) :=
    (hInt₁ s (hI hs') y hy' (W₁ s) left_mem_uIcc).1
  have hm' (s : ℝ) (hs' : s∈Icc e s₀) :
      m≤(deriv (ownExt W₁ U a (frzChart W₂ y) s) (W₁ s)).re :=
    (hD h hV₁ hV₂ s (hI hs') y hy').1.1
  obtain ⟨hmc,hmd⟩ := column_fixed_parameters_regular h h0 hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ hy
  obtain ⟨b,c,hbc,hbcI,hbcn,htbc,hdisj,hWm,hq,hField⟩ := hBoxes hs heS hI hclear hm'
    (fun s hs'=>hraw h hV₁ hV₂ hord₁ hord₂ s (hI hs') y hy (hg s hs') hg')
    (hmc.mono hI) (fun s hs'=>((hmd s (hpos hs')).1).mono hI) t ht
  exact ⟨b,c,hbcI,hbcn,htbc,hField⟩

/-- No uniform lower bound for the own gap is needed for the
pointwise generator: a compact positive-time interval around the
chosen time supplies the bound, including at the terminal time. -/
theorem protected_column_generator {H₁ H₂ : Set ℂ} {δ p q dd Tm S T k ρ : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {W₁ W₂ V₁ V₂ : ℝ→ℝ} (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
    (h0 : ((0:ℝ):ℂ)∈closure H₁)
    (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
    (hord₁ : ∀ x∈Icc 0 S,W₁ x≤V₁ x) (hord₂ : ∀ y∈Icc 0 T,V₂ y≤W₂ y)
    (hsep₁ : ∀ x∈Ioc 0 S,W₁ x<V₁ x) (hsep₂ : ∀ y∈Ioc 0 T,V₂ y<W₂ y)
    {y t : ℝ} (hy : y∈Ioc 0 T) (ht : t∈Ioc 0 S) :
    let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let Q := originalTargetRead W₁ p
    let J := fun s=>(deriv (fwdMap W₁ s) p).re
    let L := actualFrozenLogField k ρ W₁ U a V₁ Q J (frzChart W₂ y) (V₂ y) (W₂ y)
    L.dt t (W₁ t)+(ρ/(W₁ t-V₁ t)+(k-6-ρ)/(W₁ t-Q t))*L.dx t (W₁ t)+
      k/2*(L.dxx t (W₁ t)+(L.dx t (W₁ t))^2)=0 ∧
    k*L.dx t (W₁ t)=frozenExtendedCorrection k ρ W₁ U a V₁ Q (frzChart W₂ y) (V₂ y) (W₂ y) t := by
  intro U a Q J L
  let e := t/2
  have he : 0<e := half_pos ht.1
  have heS : e<S := by dsimp [e];linarith [ht.1,ht.2]
  have hI : Icc e S⊆Ioc 0 S := fun s hs=>⟨he.trans_le hs.1,hs.2⟩
  have hc : ContinuousOn (fun s=>|W₁ s-V₁ s|) (Icc e S) :=
    (h.cont₁.continuousOn.sub hV₁.cont).abs.mono (hI.trans Ioc_subset_Icc_self)
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc e S).Nonempty from ⟨e,le_rfl,heS.le⟩) hc
  have hg₁ : 0<|W₁ s-V₁ s| := abs_pos.2 (sub_ne_zero.2 (hsep₁ s (hI hs)).ne)
  have hg₂ : 0<|W₂ y-V₂ y| := abs_pos.2 (sub_ne_zero.2 (hsep₂ y hy).ne')
  obtain ⟨R,hR,C,hC,hboxes⟩ := protected_column_generator_boxes hk hk4 hρ h.pp h0 hg₁ hg₂
  exact (hboxes h hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ hy he heS
    (fun u hu=>hmin hu) le_rfl t ⟨by dsimp [e];linarith [ht.1],ht.2⟩).2

end IGBlueprint.Lib.N3_2
