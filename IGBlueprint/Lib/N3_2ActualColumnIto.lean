import IGBlueprint.Lib.N3_2ColumnUnitField
import IGBlueprint.Lib.N3_2OwnSeedBand
import IGBlueprint.Lib.N3_2ZhanActualBandIto
import IGBlueprint.Lib.N3_2ZhanMartingale
import InteractingSLE.Spec.ZhanGT4.DualSeedLimitVersions

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper Girsanov

/-- Every positive frozen column of the actual original finite-target
marginal has a bounded change-of-drift coefficient, the complete
entrance-normalized exponential martingale, and the tilted Brownian
motion under the terminal prefix density. -/
theorem actual_protected_column_ito {Ω : Type} {mΩ : MeasurableSpace Ω}
    [Nonempty Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {k ρ p : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {w B : ℝ≥0→Ω→ℝ} {vR : Fin 2→ℝ≥0→Ω→ℝ} {ζ : Ω→ℝ≥0∞}
    (hP : A1Marg.IsRegMarginal k (Fin.elim0 : Fin 0→ℝ) ![0,p]
      Fin.elim0 ![ρ,k-6-ρ] P 𝓕 w Fin.elim0 vR B ζ)
    (hBc : ∀ ω,Continuous (B · ω))
    {S : Ω→ℝ≥0} (hS : IsStoppingTime 𝓕 fun ω=>(S ω:WithTop ℝ≥0))
    (hSζ : ∀ ω,(S ω:ℝ≥0∞)<ζ ω)
    (hremote : ∀ ω t,t≤S ω→vR 1 t ω≠w t ω)
    {N : ℝ≥0} (hSN : ∀ ω,S ω≤N)
    {H₁ H₂ : Set ℂ} {δ q dd Tm T : ℝ} {W₂ V₂ : ℝ→ℝ}
    (h0 : ((0:ℝ):ℂ)∈closure H₁)
    (hV₂ : IsSeedCoordinate W₂ V₂ T)
    (hord₂ : ∀ t∈Icc 0 T,V₂ t≤W₂ t)
    (hsep₂ : ∀ t∈Ioc 0 T,V₂ t<W₂ t)
    {y : ℝ} (hy : y∈Ioc 0 T)
    (hsetup : ∀ ω,OneSeedViewSetup H₁ H₂ δ p q dd Tm
      (A1Ref.stopDrv (Strip.extPath (w · ω)) (S ω)) W₂ (S ω) T)
    (hV₁ : ∀ ω,IsSeedCoordinate (A1Ref.stopDrv (Strip.extPath (w · ω)) (S ω))
      (Strip.extPath (vR 0 · ω)) (S ω))
    (hord₁ : ∀ ω t,t∈Icc (0:ℝ) (S ω)→A1Ref.stopDrv (Strip.extPath (w · ω)) (S ω) t≤vR 0 t.toNNReal ω)
    (hsep₁ : ∀ ω t,t∈Ioc (0:ℝ) (S ω)→A1Ref.stopDrv (Strip.extPath (w · ω)) (S ω) t<vR 0 t.toNNReal ω) :
    let W := fun ω=>A1Ref.stopDrv (Strip.extPath (w · ω)) (S ω)
    let V := fun ω=>Strip.extPath (vR 0 · ω)
    let Q := fun ω=>originalTargetRead (W ω) p
    let J := fun ω t=>(deriv (fwdMap (W ω) t) p).re
    let U := fun ω=>sSelW (W ω) W₂ (fun _ : Unit=>(S ω:ℝ)) (fun _ : Unit=>T) y
    let a := fun ω=>sSelA (W ω) W₂ (fun _ : Unit=>(S ω:ℝ)) (fun _ : Unit=>T) y
    let M := fun ω t=>canonicalPrefixDensity k ρ p (W ω) W₂ (V ω) V₂
      (Q ω) (originalTargetRead W₂ 0) t y
    let θ := positiveStopped (fun t ω=> -frozenExtendedCorrection k ρ (W ω) (U ω) (a ω)
      (V ω) (Q ω) (frzChart W₂ y) (V₂ y) (W₂ y) t/Real.sqrt k) S
    let P' := P.withDensity (fun ω=>ENNReal.ofReal (M ω (S ω)))
    (∃ C≥0,∀ t ω,|θ t ω|≤C) ∧ IsStronglyPredictable 𝓕 θ ∧ IsRiemannRegular P θ ∧
      Martingale (fun t ω=>M ω (min (t:ℝ) (S ω))) 𝓕 P ∧
      IsFilteredBrownianReal 𝓕 (girsanovProcess B θ) P' ∧ MathFin.IsEquivProbMeasure P P' := by
  intro W V Q J U a M θ P'
  let L (ω : Ω) := actualFrozenLogField k ρ (W ω) (U ω) (a ω) (V ω) (Q ω) (J ω)
    (frzChart W₂ y) (V₂ y) (W₂ y)
  let Z := frozenColumnNormalization k ρ p W₂ V₂ y
  let ℓ (ω : Ω) (t : ℝ) := Real.log (M ω t)-Real.log Z
  let c (ω : Ω) := frozenExtendedCorrection k ρ (W ω) (U ω) (a ω)
    (V ω) (Q ω) (frzChart W₂ y) (V₂ y) (W₂ y)
  let D (t : ℝ≥0) (ω : Ω) := W ω t-Real.sqrt k*B t ω
  let β (ω : Ω) (t : ℝ) := ρ/(W ω t-V ω t)+(k-6-ρ)/(W ω t-Q ω t)
  let hp := (hsetup (Classical.choice (inferInstance : Nonempty Ω))).pp
  have hW : ∀ ω,driftDriver (Real.sqrt k) B D ω=W ω :=
    actual_column_driftDriver k w B S
  have hDD (ω : Ω) (t : ℝ) (ht : t∈Ioc (0:ℝ) (S ω)) :
      HasDerivWithinAt (fun s : ℝ=>D s.toNNReal ω) (β ω t) (Ioc 0 (S ω)) t := by
    have hseed (u : ℝ≥0) (hu : 0<u) (hSu : u≤S ω) : vR 0 u ω≠w u ω := by
      have hh := hsep₁ ω u ⟨by exact_mod_cast hu,NNReal.coe_le_coe.2 hSu⟩
      rw [A1Common.stopDrv_extPath_coe,min_eq_left hSu,Real.toNNReal_coe] at hh
      exact hh.ne'
    have hd := actual_column_driver_drift (hP.path ω) (hSζ ω) hseed (hremote ω) t ht
    apply hd.congr
    · intro s hs
      rw [show W ω s=W ω (s.toNNReal:ℝ) by
        rw [Real.coe_toNNReal s hs.1.le]]
      rfl
    · rw [show W ω t=W ω (t.toNNReal:ℝ) by rw [Real.coe_toNNReal t ht.1.le]]
      rfl
  have hLog (ω : Ω) := protected_column_log_read hk hk4 hρ (hsetup ω) h0 (hV₁ ω) hV₂
    (hord₁ ω) hord₂ (hsep₁ ω) hsep₂ hy
  have hℓc (ω : Ω) : ContinuousOn (ℓ ω) (Icc 0 (S ω:ℝ)) := (hLog ω).2.1
  have hRead (ω : Ω) (t : ℝ≥0) (ht : 0<t) (htS : t≤S ω) :
      ℓ ω t=(L ω).val t (driftDriver (Real.sqrt k) B D ω t) := by
    rw [hW]
    exact (hLog ω).2.2.1 t ⟨by exact_mod_cast ht,NNReal.coe_le_coe.2 htS⟩
  have hNormal (ω : Ω) (t : ℝ) : Real.exp (ℓ ω t-ℓ ω 0)=M ω t := (hLog ω).2.2.2 t
  have hAdapt (t : ℝ≥0) (ht : 0<t) :=
    actual_column_adapted hk hk4 hρ hP hS hSζ hremote h0 hV₂ hord₂ hy (hsep₂ y hy)
      hsetup hV₁ hord₁ hsep₁ ht
  have hGen (ω : Ω) (t : ℝ) (ht : t∈Ioc 0 (S ω:ℝ)) :
      k*(L ω).dx t (W ω t)=c ω t :=
    (protected_column_generator hk hk4 hρ (hsetup ω) h0 (hV₁ ω) hV₂
      (hord₁ ω) hord₂ (hsep₁ ω) hsep₂ hy ht).2
  obtain ⟨C,hC,hCorrection⟩ := protected_column_correction_regular (Tm:=Tm) hk hk4 hρ hp h0
  have hcc (ω : Ω) : ContinuousOn (c ω) (Icc 0 (S ω:ℝ)) :=
    (hCorrection (hsetup ω) (hV₁ ω) hV₂ (hord₁ ω) hord₂ y hy).1
  have hcb (ω : Ω) (t : ℝ) (ht : 0<t) (htS : t≤S ω) : |c ω t|≤C :=
    (hCorrection (hsetup ω) (hV₁ ω) hV₂ (hord₁ ω) hord₂ y hy).2 t ⟨ht.le,htS⟩
  have hcm (t : ℝ≥0) (ht : 0<t) :
      Measurable[𝓕 t] ({ω|t≤S ω}.indicator fun ω=>c ω t) := by
    apply (measurable_const.mul (hAdapt t ht).2.1).congr
    intro ω
    by_cases hω : t≤S ω
    · simp [hω,hGen ω t ⟨by exact_mod_cast ht,NNReal.coe_le_coe.2 hω⟩]
    · simp [hω]
  obtain ⟨hpred,hreg,hbound⟩ := actual_noise_from_positive_jets hk hC hcc hcb hcm (P:=P)
  have hθ (t : ℝ≥0) (ω : Ω) :
      θ t ω=if 0<t ∧ t≤S ω then -Real.sqrt k*(L ω).dx t (driftDriver (Real.sqrt k) B D ω t) else 0 := by
    rw [hW]
    by_cases ht : 0<t ∧ t≤S ω
    · have hh := hGen ω t ⟨by exact_mod_cast ht.1,NNReal.coe_le_coe.2 ht.2⟩
      simp only [θ,positiveStopped,ht,if_pos,←hh]
      rw [←Real.sq_sqrt hk.le]
      field_simp [Real.sqrt_ne_zero'.2 hk] <;> ring
    · simp [θ,positiveStopped,ht]
  have hWc (ω : Ω) : ContinuousOn (w · ω) (Icc 0 (S ω)) := by
    exact (hP.path ω).2.2.2.1.mono fun t ht=>(ENNReal.coe_le_coe.2 ht.2).trans_lt (hSζ ω)
  have hVc (ω : Ω) : ContinuousOn (vR 0 · ω) (Icc 0 (S ω)) :=
    ((hP.path ω).2.2.2.2.2.1 0).mono fun t ht=>(ENNReal.coe_le_coe.2 ht.2).trans_lt (hSζ ω)
  have hgap (ω : Ω) (t : ℝ≥0) (ht : 0<t) (htS : t≤S ω) : vR 0 t ω≠w t ω := by
    have hh := hsep₁ ω t ⟨by exact_mod_cast ht,NNReal.coe_le_coe.2 htS⟩
    rw [A1Common.stopDrv_extPath_coe,min_eq_left htS,Real.toNNReal_coe] at hh
    exact hh.ne'
  have hi : IntermediatePositiveLogIto P 𝓕 B θ ℓ S := by
    intro ε t hε hεt
    obtain ⟨E,A,hE,hA,hEA,hGap,hEx⟩ := exists_actual_own_seed_bands hP.progW (hP.progVR 0)
      hS hWc hVc hgap hε (R:=N) (fun ω=>(hSN ω).trans (le_add_of_nonneg_left ε.coe_nonneg))
    have hg₂ : 0<|W₂ y-V₂ y| := abs_pos.2 (sub_ne_zero.2 (hsep₂ y hy).ne')
    have hFields (n : ℕ) := protected_column_unit_fields (Tm:=Tm) hk hk4 hρ hp h0
      (show 0<1/((n:ℝ)+1) by positivity) hg₂
    choose R hR K hK hf using hFields
    have huField (n : ℕ) (ω : Ω) (hω : ω∈E n) :
        IsDriftLogField unitFilt (Real.sqrt k) (3*R n/4) (K n) (atPath B ω) (atPath D ω)
          (fun _=>β ω) ε (fun _=>A n ω) (fun _=>(L ω).val) (fun _=>(L ω).dx)
          (fun _=>(L ω).dxx) (fun _=>(L ω).dxxx) (fun _=>(L ω).dt) := by
      apply hf n (hsetup ω) (hV₁ ω) hV₂ (hord₁ ω) hord₂ (hsep₁ ω) hsep₂ hy le_rfl
        hε (hEA n ω hω).1 (NNReal.coe_le_coe.2 (hEA n ω hω).2) _ (hW ω) (hDD ω)
      intro s hs
      have hsS : s.toNNReal≤S ω := Real.toNNReal_le_iff_le_coe.2
        (hs.2.trans (NNReal.coe_le_coe.2 (hEA n ω hω).2))
      have hEq := A1Ref.stopDrv_eqOn (Strip.extPath (w · ω)) (S ω)
        ⟨(show 0≤(ε:ℝ) from ε.coe_nonneg).trans hs.1,hs.2.trans (NNReal.coe_le_coe.2 (hEA n ω hω).2)⟩
      rw [show W ω s=w s.toNNReal ω from hEq,show V ω s=vR 0 s.toNNReal ω from rfl,abs_sub_comm]
      exact (hGap n ω hω s hs).1
    have hmask (n : ℕ) (u : ℝ≥0) (hu : ε≤u) {f : Ω→ℝ}
        (hm : Measurable[𝓕 u] ({ω|u≤S ω}.indicator f)) :
        Measurable[𝓕 u] ((E n∩{ω|u≤A n ω}).indicator f) := by
      have hEn : MeasurableSet[𝓕 u] (E n) := 𝓕.le _ _ hu (hE n)
      have hAn := A1Common.measurableSet_le_stop (hA n) u
      have hEq : E n∩{ω|u≤A n ω}=E n∩{ω|u≤onEvS (E n) ε (A n) ω} := by
        ext ω
        by_cases hω : ω∈E n <;> simp [hω,onEvS_of_mem]
      have hMeas : MeasurableSet[𝓕 u] (E n∩{ω|u≤A n ω}) := by rw [hEq];exact hEn.inter hAn
      apply (hm.indicator hMeas).congr
      intro ω
      by_cases hω : ω∈E n∩{ω|u≤A n ω}
      · have hle := hω.2.trans (hEA n ω hω.1).2
        simp [hω,hle]
      · simp [hω]
    have hLoc (n : ℕ) : IsDriftLogField 𝓕 (Real.sqrt k) (3*R n/4) (K n) B D
        (onEvB (E n) β) ε (onEvS (E n) ε (A n)) (onEv (E n) fun ω=>(L ω).val)
        (onEv (E n) fun ω=>(L ω).dx) (onEv (E n) fun ω=>(L ω).dxx)
        (onEv (E n) fun ω=>(L ω).dxxx) (onEv (E n) fun ω=>(L ω).dt) := by
      apply isDriftLogField_localize 𝓕 (hK n) (huField n)
      · intro u hu; simp_rw [hW]; exact hmask n u hu (hAdapt u (hε.trans_le hu)).1
      · intro u hu; simp_rw [hW]; exact hmask n u hu (hAdapt u (hε.trans_le hu)).2.1
      · intro u hu; simp_rw [hW]; exact hmask n u hu (hAdapt u (hε.trans_le hu)).2.2
    exact intermediate_actual_bandIto hP.evol.1 hBc (Real.sqrt_pos.2 hk)
      (div_nonneg hC (Real.sqrt_nonneg _)) hpred.isStronglyProgressive hbound hreg
      hS hε hεt hθ hRead (fun n=>by positivity) hA
      (fun n ω hω=>(hEA n ω hω).1) (fun n ω hω=>(hEA n ω hω).1.trans (hEA n ω hω).2)
      hEx hLoc
  have hMm (t : ℝ≥0) : Measurable[𝓕 t] ({ω|t≤S ω}.indicator fun ω=>M ω t) := by
    by_cases ht : 0<t
    · have hG := A1Common.measurableSet_le_stop hS t
      apply ((Real.measurable_exp.comp ((hAdapt t ht).1.add_const (Real.log Z))).indicator hG).congr
      intro ω
      by_cases hω : t≤S ω
      · have hh := hRead ω t ht hω
        rw [hW] at hh
        simp only [indicator_of_mem hω]
        rw [←hh]
        dsimp [ℓ]
        rw [sub_add_cancel,Real.exp_log (canonicalPrefixDensity_pos k ρ p (W ω) W₂ (V ω) V₂ (Q ω) (originalTargetRead W₂ 0) t y)]
      · simp [hω]
    · have ht0 : t=0 := le_antisymm (le_of_not_gt ht) (zero_le _)
      subst t
      have hM0 (ω : Ω) : M ω 0=1 := (canonicalPrefixDensity_axes k ρ p (W ω) W₂ (V ω) V₂
        (Q ω) (originalTargetRead W₂ 0)).1 y
      simp [hM0]
  have hMc (ω : Ω) : ContinuousOn (M ω) (Icc 0 (S ω:ℝ)) :=
    protected_prefix_column_continuous hk hk4 hρ (hsetup ω) h0 (hV₁ ω) hV₂
      (hord₁ ω) hord₂ (hsep₁ ω) hsep₂ (Ioc_subset_Icc_self hy)
  have hMa : StronglyAdapted 𝓕 (fun t ω=>Real.exp (ℓ ω (min (t:ℝ) (S ω))-ℓ ω 0)) := by
    intro t
    simp_rw [hNormal]
    exact (measurable_stopped_of_indicator hS hMm hMc t).stronglyMeasurable
  have hmart := intermediate_martingale_of_positiveIto
    (isFilteredPreBrownian_of_isFilteredBrownianReal hP.evol.1) hpred.isStronglyProgressive hbound hreg hℓc hi hMa
  have htail (t : ℝ≥0) (ω : Ω) (ht : N+1≤t) : θ t ω=0 := by
    have hn : ¬t≤S ω := fun hh=>by linarith [hSN ω,hh,ht]
    simp [θ,positiveStopped,hn]
  have hTilt := intermediate_girsanov_of_positiveIto hP.evol.1 hpred hbound hreg hℓc hi
    (fun ω=>(hSN ω).trans (le_add_of_nonneg_right (zero_le 1))) htail
  simp_rw [hNormal] at hmart hTilt
  exact ⟨⟨C/Real.sqrt k,div_nonneg hC (Real.sqrt_nonneg _),hbound⟩,hpred,hreg,hmart,hTilt⟩

end IGBlueprint.Lib.N3_2
