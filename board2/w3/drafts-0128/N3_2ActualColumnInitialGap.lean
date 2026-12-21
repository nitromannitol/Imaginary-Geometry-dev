import IGBlueprint.Lib.N3_2ActualColumnSeedChart
import IGBlueprint.Lib.N3_2ActualRetargetMarks

set_option autoImplicit false
noncomputable section
open Set Topology Complex
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.ZhanGT4 InteractingSLE.Zhan.Retarget

/-- The initial second gap of a tilted column depends only on the
frozen second trace and its marked force read. It is independent of
the random first column and of the protected stopping horizon. -/
theorem actual_column_initial_gap {H₁ H₂ : Set ℂ} {δ p q dd Tm S T : ℝ}
    {W₁ W₂ V₁ V₂ : ℝ→ℝ} (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
    (h0 : ((0:ℝ):ℂ)∈closure H₁)
    (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
    (hord₁ : ∀ x∈Icc 0 S,W₁ x≤V₁ x) (hord₂ : ∀ y∈Icc 0 T,V₂ y≤W₂ y)
    (hsep₂ : ∀ y∈Ioc 0 T,V₂ y<W₂ y)
    {y : ℝ} (hy : y∈Ioc 0 T) :
    let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let c t := intermediateCornerAt W₁ U a V₁ (frzChart W₂ y) (V₂ y) (W₂ y) t
    let A t := (c t).A
    let C t := (c t).C
    let O t := (c t).O
    let J t := (c t).A1
    let α := combinedRetargetAlpha A J O
    let β := combinedRetargetBeta A J O
    let d := (V₂ y-(frzChart W₂ y 0).re)/(W₂ y-V₂ y)
    0<d ∧ β 0+α 0/(O 0-C 0)=d := by
  intro U a c A C O J α β d
  obtain ⟨hs,-⟩ := h.sOwn (Ioc_subset_Icc_self hy)
  obtain ⟨_,hφ0,hO0,-⟩ := actual_column_seed_chart h h0 hy
  obtain ⟨r,r',hr,hr',hcl,hcl'⟩ := h.both_seed_clearances hV₁ hV₂
  obtain ⟨u,hu,-⟩ := second_seed_access_value_deriv hs (fun x hx=>(h.tOwn hx).1)
    (Ioc_subset_Icc_self hy) hr'
    (fun x hx=>hcl' x hx y (Ioc_subset_Icc_self hy) (V₂ y-W₂ 0) right_mem_uIcc)
  have haS := (hs.mapsTo_clock ⟨h.pos₁.le,le_rfl⟩).1
  have hC0 : C 0=V₂ y := by
    change frzImg U a (V₂ y) 0=V₂ y
    unfold frzImg
    rw [hs.a0,fwdMap_eq_of_isForwardSol hu ⟨le_rfl,haS⟩]
    have he := (hu.2 0 ⟨le_rfl,haS⟩).2
    simp at he
    rw [he];simp
  have hA0 : A 0=(frzChart W₂ y 0).re := by
    have he := congrArg Complex.re hφ0
    simpa [A,c,intermediateCornerAt] using he.symm
  obtain ⟨γ,hγ,hGap⟩ := exists_actual_corner_gap (Tm:=Tm) h.pp
  obtain ⟨hAB,hBC,-,-,hCO⟩ := hGap h hV₁ hV₂ hord₁ hord₂ 0 ⟨le_rfl,h.pos₁.le⟩ y (Ioc_subset_Icc_self hy)
  have hAC : A 0<C 0 := hAB.trans_lt (sub_pos.1 (hγ.trans_le hBC))
  have hOV := sub_pos.2 (hsep₂ y hy)
  have hNum : 0<V₂ y-(frzChart W₂ y 0).re := by rw [←hC0,←hA0];exact sub_pos.2 hAC
  refine ⟨div_pos hNum hOV,?_⟩
  dsimp [α,β,combinedRetargetAlpha,combinedRetargetBeta,d]
  simp only [intervalIntegral.integral_same,mul_zero,Real.exp_zero,mul_one,sub_zero]
  rw [hA0,hO0,hC0]
  field_simp [hOV.ne']
  ring

end IGBlueprint.Lib.N3_2
