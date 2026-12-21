import IGBlueprint.Lib.N3_2CornerScalarBounds
import InteractingSLE.Spec.ZhanGT4.DualSeedFieldBound

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- The genuine corner positions and Schwarzian integral have one
finite bound chosen from the protected enclosures before the paths.
On positive corners the two seed marks are between the two tips. -/
theorem exists_actual_corner_size {H₁ H₂ : Set ℂ} {δ p q d Tm : ℝ}
    (hp : A1SeedField.IsProtectedPair H₁ H₂ δ p q d) :
    ∃ M>0,∀ {S T : ℝ} {W₁ W₂ V₁ V₂ : ℝ→ℝ},
      OneSeedViewSetup H₁ H₂ δ p q d Tm W₁ W₂ S T →
      IsSeedCoordinate W₁ V₁ S → IsSeedCoordinate W₂ V₂ T →
      (∀ x∈Icc 0 S,W₁ x≤V₁ x) → (∀ y∈Icc 0 T,V₂ y≤W₂ y) →
      ∀ x∈Icc 0 S,∀ y∈Ioc 0 T,
        let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
        let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
        let c := intermediateCornerAt W₁ U a V₁ (frzChart W₂ y) (V₂ y) (W₂ y) x
        |c.A|≤M ∧ |c.B|≤M ∧ |c.C|≤M ∧ |c.O|≤M ∧ |c.logF|≤M := by
  obtain ⟨r,a₀,γ,Γ,lam,hr,ha₀,hγ,hD9⟩ := exists_twoCurveD9
    hp.hull₁ hp.hull₂ hp.sep_pos hp.sep hp.rad_pos hp.prot_pos hp.prot
    (p:=(Fin.elim0 : Fin 0→ℝ)) (fun i=>i.elim0) (fun i=>i.elim0) Tm
  obtain ⟨γ',hγ',horder⟩ := exists_actual_corner_gap (Tm:=Tm) hp
  let M := 2*|Γ|+|Tm|*|rateBound r a₀|+1
  refine ⟨M,by dsimp [M];positivity,?_⟩
  intro S T W₁ W₂ V₁ V₂ h hV₁ hV₂ hord₁ hord₂ x hx y hy a U c
  obtain ⟨hs,-⟩ := h.sOwn (Ioc_subset_Icc_self hy)
  have hW₂H : ((W₂ 0:ℝ):ℂ)∈closure H₂ := by rw [h.zero₂];exact hp.src
  have hD := hD9 W₁ W₂ y S a U 1 (fun _=>0) hs h.cont₂ hW₂H
    (by rw [h.zero₂];exact hp.prot_lt) hy.1 (hy.2.trans h.le₂) h.le₁ h.K₁
    (((fwdHull_mono).1 hy.2).trans h.K₂)
  let R : FrzData 0 := ⟨W₁,U,a,frzChart W₂ y,1,fun _=>0,W₂ y,Fin.elim0⟩
  have hD' : TwoCurveD9 R (fwdHull W₂ y) S r a₀ γ Γ lam := hD
  have hA : |c.A|≤|Γ| := by
    have hval := hs.ownExt_driver hx
    have he : c.A=U (a x) := by simp [c,intermediateCornerAt,frzA,hval]
    rw [he]
    exact (hD'.drv x hx).trans (le_abs_self Γ)
  have hAO : |c.O-c.A|≤|Γ| := (hD'.d9.E0 x hx).2.trans (le_abs_self Γ)
  have hO : |c.O|≤2*|Γ| := by
    have he : c.O=(c.O-c.A)+c.A := by ring
    calc |c.O|=|(c.O-c.A)+c.A| := congrArg abs he
      _≤|c.O-c.A|+|c.A| := abs_add_le _ _
      _≤2*|Γ| := by linarith
  obtain ⟨hAB,hBC,hCO,-,-⟩ := horder h hV₁ hV₂ hord₁ hord₂ x hx y (Ioc_subset_Icc_self hy)
  have hBC' : c.B≤c.C := by linarith
  have hA' : |c.A|≤2*|Γ| := by linarith [abs_nonneg Γ]
  have hB : |c.B|≤2*|Γ| :=
    abs_le.2 ⟨(abs_le.1 hA').1.trans hAB,(hBC'.trans hCO).trans (abs_le.1 hO).2⟩
  have hC : |c.C|≤2*|Γ| :=
    abs_le.2 ⟨(abs_le.1 hA').1.trans (hAB.trans hBC'),hCO.trans (abs_le.1 hO).2⟩
  have hlog : |c.logF|≤|Tm|*|rateBound r a₀| := by
    have hrate (u : ℝ) (hu : u∈uIcc 0 x) : ‖frzRate W₁ U a (frzChart W₂ y) u‖≤|rateBound r a₀| := by
      rw [uIcc_of_le hx.1] at hu
      rw [Real.norm_eq_abs]
      exact (R.abs_frzRate_le hs hD'.d9 ⟨hu.1,hu.2.trans hx.2⟩).trans (le_abs_self _)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hrate
    change |∫ u in (0:ℝ)..x,frzRate W₁ U a (frzChart W₂ y) u|≤_ 
    rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hx.1] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((hx.2.trans h.le₁).trans (le_abs_self Tm)) (abs_nonneg _))
  dsimp [M]
  have h₀ : 0≤|Tm|*|rateBound r a₀| := by positivity
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith [abs_nonneg Γ]⟩

end IGBlueprint.Lib.N3_2
