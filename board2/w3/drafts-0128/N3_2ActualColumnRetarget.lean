import IGBlueprint.Lib.N3_2CombinedUnitField
import IGBlueprint.Lib.N3_2CombinedJetRead
import IGBlueprint.Lib.N3_2ImageCapacityBrownian
import IGBlueprint.Lib.N3_2IntermediateCapacityPath
import InteractingSLE.Spec.ZhanGT4.DualSeedCloseCoords

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper Girsanov InteractingSLE.Zhan.Retarget

/-- The actual tilted frozen column realizes the nonlinear intermediate
SLE gap equation, in its actual target-normalized capacity clock. -/
theorem actual_protected_column_retarget {Ω : Type} {mΩ : MeasurableSpace Ω}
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
    let U := fun ω=>sSelW (W ω) W₂ (fun _ : Unit=>(S ω:ℝ)) (fun _ : Unit=>T) y
    let a := fun ω=>sSelA (W ω) W₂ (fun _ : Unit=>(S ω:ℝ)) (fun _ : Unit=>T) y
    let c ω t := intermediateCornerAt (W ω) (U ω) (a ω) (V ω) (frzChart W₂ y) (V₂ y) (W₂ y) t
    let α ω := combinedRetargetAlpha (fun t=>(c ω t).A) (fun t=>(c ω t).A1) (fun t=>(c ω t).O)
    let β ω := combinedRetargetBeta (fun t=>(c ω t).A) (fun t=>(c ω t).A1) (fun t=>(c ω t).O)
    let A' ω t := β ω t+α ω t/((c ω t).O-(c ω t).A)
    let B' ω t := β ω t+α ω t/((c ω t).O-(c ω t).B)
    let C' ω t := β ω t+α ω t/((c ω t).O-(c ω t).C)
    let v ω t := (α ω t*(c ω t).A1/((c ω t).O-(c ω t).A)^2)^2
    let M ω t := canonicalPrefixDensity k ρ p (W ω) W₂ (V ω) V₂ (Q ω) (originalTargetRead W₂ 0) t y
    let P' := P.withDensity (fun ω=>ENNReal.ofReal (M ω (S ω)))
    ∃ 𝓘 : Filtration ℝ≥0 mΩ,∃ Bh : ℝ≥0→Ω→ℝ,IsFilteredBrownianReal 𝓘 Bh P' ∧
      (∀ ω,Continuous (Bh · ω)) ∧
      ∀ᵐ ω∂P',IntermediateGapOn k ρ (clk (v ω) (S ω)) (fun t=>Bh t.toNNReal ω)
        (fun t=>B' ω (invClk (v ω) t)-A' ω (invClk (v ω) t))
        (fun t=>C' ω (invClk (v ω) t)-B' ω (invClk (v ω) t)) := by
  intro W V Q U a c α β A' B' C' v M P'
  let hp := (hsetup (Classical.choice (inferInstance : Nonempty Ω))).pp
  let q ω t := frozenExtendedCorrection k ρ (W ω) (U ω) (a ω) (V ω) (Q ω)
    (frzChart W₂ y) (V₂ y) (W₂ y) t
  let θ := positiveStopped (fun t ω=> -q ω t/Real.sqrt k) S
  let Btilt := girsanovProcess B θ
  let Dtilt t ω := W ω t-Real.sqrt k*Btilt t ω
  let b ω t := ρ/(W ω t-V ω t)+(k-6-ρ)/(W ω t-Q ω t)+q ω t
  let F ω (j : ℕ) (t x : ℝ) := (deriv^[j] (ownExt (W ω) (U ω) (a ω) (frzChart W₂ y) t) x).re
  let Ft ω t x := (dHat (ownExt (W ω) (U ω) (a ω) (frzChart W₂ y) t) (W ω t) x).re
  let α' ω t := -2*α ω t*(c ω t).A1^2/((c ω t).O-(c ω t).A)^2
  let β' ω t := -2*α ω t*(c ω t).A1^2/((c ω t).O-(c ω t).A)^3
  let O' ω t := 2*(c ω t).A1^2/((c ω t).O-(c ω t).A)
  let H ω := combinedRetargetField ⟨F ω 0,F ω 1,F ω 2,F ω 3,Ft ω⟩
    (α ω) (β ω) (fun t=>(c ω t).O) (α' ω) (β' ω) (O' ω)
  let J ω t := (H ω).dx t (W ω t)
  let g ω t := v ω t*intermediateJ k ρ (B' ω t-A' ω t) (C' ω t-A' ω t)
  have hTilt := actual_protected_column_ito hk hk4 hρ hP hBc hS hSζ hremote hSN h0 hV₂ hord₂ hsep₂ hy hsetup hV₁ hord₁ hsep₁
  obtain ⟨⟨Cθ,hCθ,hbθ⟩,hpred,hreg,hmart,hBtilt,hequiv⟩ := hTilt
  haveI : IsProbabilityMeasure P' := hBtilt.isProbabilityMeasure'
  have hBtiltc (ω : Ω) : Continuous (Btilt · ω) := (hBc ω).add (continuous_drift hpred.isStronglyProgressive hbθ ω)
  have hWext (ω : Ω) (t : ℝ) : W ω t.toNNReal=W ω t := by
    rcases le_or_gt 0 t with ht|ht
    · rw [Real.coe_toNNReal t ht]
    · simp [W,A1Ref.stopDrv,Strip.extPath,Real.toNNReal_of_nonpos ht.le,max_eq_left ht.le,min_eq_left (S ω).coe_nonneg]
  have hSeed (ω : Ω) (t : ℝ≥0) (ht : 0<t) (htS : t≤S ω) : vR 0 t ω≠w t ω := by
    have hh := hsep₁ ω t ⟨by exact_mod_cast ht,NNReal.coe_le_coe.2 htS⟩
    rw [A1Common.stopDrv_extPath_coe,min_eq_left htS,Real.toNNReal_coe] at hh
    exact hh.ne'
  obtain ⟨Cq,hCq,hCorr⟩ := protected_column_correction_regular (Tm:=Tm) hk hk4 hρ hp h0
  have hqc (ω : Ω) : ContinuousOn (q ω) (Icc 0 (S ω)) :=
    (hCorr (hsetup ω) (hV₁ ω) hV₂ (hord₁ ω) hord₂ y hy).1
  have hθq (ω : Ω) (t : ℝ) (ht : t∈Ioc 0 (S ω)) : θ t.toNNReal ω= -q ω t/Real.sqrt k := by
    have ht' : 0<t.toNNReal ∧ t.toNNReal≤S ω :=
      ⟨Real.toNNReal_pos.2 ht.1,Real.toNNReal_le_iff_le_coe.2 ht.2⟩
    simp [θ,positiveStopped,ht',Real.coe_toNNReal _ ht.1.le]
  have hD (ω : Ω) (t : ℝ) (ht : t∈Ioc 0 (S ω)) := actual_column_driver_drift
    (hP.path ω) (hSζ ω) (hSeed ω) (hremote ω) t ht
  obtain ⟨hWtilt,hDD⟩ := tilted_driver_drift hk hpred.isStronglyProgressive hbθ hWext hD
    (fun ω=>(hqc ω).mono Ioc_subset_Icc_self) hθq
  have hCorner (u : ℝ≥0) := actual_corner_adapted hP hS hV₂ hy hsetup hV₁ u
  have hA₀ (u : ℝ≥0) : Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>(c ω u).A) := (hCorner u).1 0
  have hAx (u : ℝ≥0) : Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>(c ω u).A1) := (hCorner u).1 1
  have hAx2 (u : ℝ≥0) : Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>F ω 2 u (W ω u)) := (hCorner u).1 2
  have hO (u : ℝ≥0) : Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>(c ω u).O) := (hCorner u).2.2.2
  have hA₀c (ω : Ω) : ContinuousOn (fun t=>(c ω t).A) (Icc 0 (S ω)) :=
    ((hsetup ω).sOwn (Ioc_subset_Icc_self hy)).1.continuousOn_frzA 0
  have hAxc (ω : Ω) : ContinuousOn (fun t=>(c ω t).A1) (Icc 0 (S ω)) :=
    ((hsetup ω).sOwn (Ioc_subset_Icc_self hy)).1.continuousOn_frzA 1
  have hOc (ω : Ω) : ContinuousOn (fun t=>(c ω t).O) (Icc 0 (S ω)) := by
    obtain ⟨hs,v₀,hv₀⟩ := (hsetup ω).sOwn (Ioc_subset_Icc_self hy)
    exact fun t ht=>(hs.hasDerivWithinAt_frzImg hv₀ ht).continuousWithinAt
  obtain ⟨γ,hγ,hGap⟩:=exists_actual_corner_gap (Tm:=Tm) hp
  have hAO (ω : Ω) (t : ℝ) (ht : t∈Icc 0 (S ω)) : (c ω t).A<(c ω t).O := by
    obtain ⟨hAB,hBC,hCO,-,-⟩:=hGap (hsetup ω) (hV₁ ω) hV₂ (hord₁ ω) hord₂ t ht y (Ioc_subset_Icc_self hy)
    linarith
  have hαβ (u : ℝ≥0) := combined_retarget_adapted hS hA₀c hAxc hOc hA₀ hAx hO hAO u
  have hQ (ω : Ω) : EqOn (Q ω) (Strip.extPath (vR 1 · ω)) (Icc 0 (S ω)) := by
    obtain ⟨-, -, -, hw, -, hv, -, -, -, -, -, -, -, -, hveq, -⟩ := hP.path ω
    exact (original_force_read_before_stop hw (hv 1) (fun t ht=>by simpa using hveq t ht 1)
      (hSζ ω) (hremote ω)).1
  have hbm (u : ℝ≥0) (hu : 0<u) : Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>b ω u) := by
    let G := {ω|u≤S ω}
    have hG := A1Common.measurableSet_le_stop hS u
    have hw := (A1Common.measurable_stopDrv_of_progressive hP.progW hS u).indicator hG
    have hV := A1Common.measurable_mask_of_progressive (hP.progVR 0) hS u
    have hQr := A1Common.measurable_mask_of_progressive (hP.progVR 1) hS u
    have hQm : Measurable[𝓕 u] (G.indicator fun ω=>Q ω u) := A1Common.measurable_mask_congr
      (fun ω hω=>by simpa [Strip.extPath] using hQ ω ⟨u.coe_nonneg,NNReal.coe_le_coe.2 hω⟩) hQr
    have hqm : Measurable[𝓕 u] (G.indicator fun ω=>q ω u) := by
      apply (((hpred.stronglyAdapted u).measurable.const_mul (-Real.sqrt k)).indicator hG).congr
      intro ω
      by_cases hω : u≤S ω
      · rw [indicator_of_mem hω,indicator_of_mem hω,hθq ω u ⟨by exact_mod_cast hu,NNReal.coe_le_coe.2 hω⟩]
        field_simp [Real.sqrt_ne_zero'.2 hk];ring
      · simp [G,hω]
    apply (((measurable_const.div (hw.sub hV)).add (measurable_const.div (hw.sub hQm))).add hqm |>.indicator hG).congr
    intro ω;by_cases hω : u≤S ω <;> simp [G,b,V,Strip.extPath,hω]
  have hJets (u : ℝ≥0) (hu : 0<u) := combined_jet_mask (A1Common.measurableSet_le_stop hS u) k
    (hA₀ u) (hAx u) (hAx2 u) (hO u) (hαβ u).1 (hαβ u).2 (hbm u hu)
  have hJets₀ (u : ℝ≥0) := combined_jet_mask (A1Common.measurableSet_le_stop hS u) k
    (hA₀ u) (hAx u) (hAx2 u) (hO u) (hαβ u).1 (hαβ u).2 (b:=fun _=>0) (by simp)
  have hM₀ (u : ℝ≥0) : Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>A' ω u) := (hJets₀ u).1
  have hM₁ (u : ℝ≥0) : Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>J ω u) := (hJets₀ u).2.1
  have hM₂ (u : ℝ≥0) : Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>(H ω).dxx u (W ω u)) := (hJets₀ u).2.2.1
  obtain ⟨r,hr,Kh,hKh,m,hm,L,hL,hBoxes⟩:=actual_combined_boxes (Tm:=Tm) hp
  have hField (ω : Ω) := hBoxes (hsetup ω) (hV₁ ω) hV₂ (hord₁ ω) hord₂ hsep₂ hy
    (show 0≤(0:ℝ) by norm_num) le_rfl
  have hGen (ω : Ω) (t : ℝ) (ht : t∈Ioc 0 (S ω)) :
      seedDriftGenerator (fun ω=>(H ω).dx) (fun ω=>(H ω).dxx) (fun ω=>(H ω).dt) b
        (Real.sqrt k) Btilt Dtilt ω t=g ω t := by
    rw [seedDriftGenerator,hWtilt,Real.sq_sqrt hk.le]
    exact actual_combined_generator hk hk4 hρ (hsetup ω) h0 (hV₁ ω) hV₂ (hord₁ ω) hord₂ (hsep₁ ω) hsep₂ hy t ht
  have hMg (u : ℝ≥0) (hu : 0<u) : Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>g ω u) := by
    apply A1Common.measurable_mask_congr _ (hJets u hu).2.2.2
    intro ω hω
    rw [←hGen ω u ⟨by exact_mod_cast hu,NNReal.coe_le_coe.2 hω⟩,seedDriftGenerator,hWtilt,Real.sq_sqrt hk.le,
      (hField ω).2.2 u ⟨u.coe_nonneg,NNReal.coe_le_coe.2 hω⟩]
    ring
  have hpath (ω : Ω) := actual_retarget_mark_rates (hsetup ω) h0 (hV₁ ω) hV₂ (hord₁ ω) hord₂ (hsep₁ ω) hsep₂ hy
  have hEntrance (ω : Ω) := actual_retarget_entrance hk hk4 hρ (hsetup ω) h0 (hV₁ ω) hV₂ (hord₁ ω) hord₂ (hsep₁ ω) hsep₂ hy
  have hgc (ω : Ω) : ContinuousOn (fun u : ℝ≥0=>g ω u) (Ioc 0 (S ω)) := by
    have hsep (u : ℝ) (hu : u∈Ioc 0 (S ω)) := (hpath ω).2.2.2.2.1 u hu
    have hXc := ((hpath ω).2.2.1.sub (hpath ω).2.1).mono Ioc_subset_Icc_self
    have hYc := ((hpath ω).2.2.2.1.sub (hpath ω).2.1).mono Ioc_subset_Icc_self
    have hRatio := hXc.div hYc (fun t ht=>sub_ne_zero.2 ((hsep t ht).1.trans (hsep t ht).2).ne')
    have hG := (intermediateG_continuousOn_Ico hk hk4 hρ).comp hRatio (fun t ht=>
      ⟨div_nonneg (sub_pos.2 (hsep t ht).1).le (sub_pos.2 ((hsep t ht).1.trans (hsep t ht).2)).le,
        (div_lt_one (sub_pos.2 ((hsep t ht).1.trans (hsep t ht).2))).2 (sub_lt_sub_right (hsep t ht).2 _)⟩)
    have hi := (((hpath ω).1.cont.mono Ioc_subset_Icc_self).mul
      ((((continuousOn_const.div hXc (fun t ht=>sub_ne_zero.2 (hsep t ht).1.ne')).sub
        (continuousOn_const.div hYc (fun t ht=>sub_ne_zero.2 ((hsep t ht).1.trans (hsep t ht).2).ne'))).neg).mul hG))
    exact hi.comp NNReal.continuous_coe.continuousOn (fun t ht=>⟨by exact_mod_cast ht.1,NNReal.coe_le_coe.2 ht.2⟩)
  have hgm := positive_rate_primitive_adapted hS hgc hMg
  have hJc (ω : Ω) : ContinuousOn (fun u : ℝ≥0=>J ω u) (Ioc 0 (S ω)) := by
    have hown := ((hsetup ω).sOwn (Ioc_subset_Icc_self hy)).1
    have hαc := (combined_retarget_coefficients (S ω).coe_nonneg (hA₀c ω) (hAxc ω) (hOc ω) (hAO ω)).2.1
    have h := (hαc.mul (hAxc ω)).div (((hOc ω).sub (hA₀c ω)).pow 2)
      fun t ht=>pow_ne_zero 2 (sub_pos.2 (hAO ω t ht)).ne'
    exact h.comp NNReal.continuous_coe.continuousOn (fun t ht=>⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩)
  have hJb (ω : Ω) (u : ℝ≥0) (hu : 0<u) (huS : u≤S ω) : m≤J ω u ∧ J ω u≤L :=
    (hField ω).2.1 u ⟨u.coe_nonneg,NNReal.coe_le_coe.2 huS⟩
  have hJabs (u : ℝ≥0) (ω : Ω) (hu : 0<u) (ht : u≤S ω) : |Real.sqrt k*J ω u|≤Real.sqrt k*L := by
    obtain ⟨hl,hh⟩:=hJb ω u hu ht
    rw [abs_mul,abs_of_pos (Real.sqrt_pos.2 hk),abs_of_pos (hm.trans_le hl)]
    exact mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)
  have hWc (ω : Ω) : ContinuousOn (w · ω) (Icc 0 (S ω)) :=
    (hP.path ω).2.2.2.1.mono fun t ht=>(ENNReal.coe_le_coe.2 ht.2).trans_lt (hSζ ω)
  have hVc (ω : Ω) : ContinuousOn (vR 0 · ω) (Icc 0 (S ω)) :=
    ((hP.path ω).2.2.2.2.2.1 0).mono fun t ht=>(ENNReal.coe_le_coe.2 ht.2).trans_lt (hSζ ω)
  have hPositive (ε t : ℝ≥0) (hε : 0<ε) (hεt : ε≤t) :
      (fun ω=>A' ω (min t (S ω))-A' ω (min ε (S ω))-
        ∫ u in (min ε (S ω):ℝ≥0)..(min t (S ω):ℝ≥0),g ω u)=ᵐ[P']
      fun ω=>stochIntegral P' 𝓕 Btilt (positiveStopped (fun u ω=>Real.sqrt k*J ω u) S) t ω-
        stochIntegral P' 𝓕 Btilt (positiveStopped (fun u ω=>Real.sqrt k*J ω u) S) ε ω := by
    obtain ⟨E,Tb,hE,hTb,hEA,hGapb,hEx⟩:=exists_actual_own_seed_bands hP.progW (hP.progVR 0)
      hS hWc hVc hSeed hε (R:=N) (fun ω=>(hSN ω).trans (le_add_of_nonneg_left ε.coe_nonneg))
    have hFields (n : ℕ) := protected_combined_unit_field (Tm:=Tm) hk hk4 hρ hp h0
      (show 0<1/((n:ℝ)+1) by positivity)
    choose R hR K hK hf using hFields
    have huField (n : ℕ) (ω : Ω) (hω : ω∈E n) :
        IsSeedDriftField (Real.sqrt k) (3*R n/4) (K n) (atPath Btilt ω) (atPath Dtilt ω)
          (fun _=>b ω) ε (fun _=>Tb n ω) (fun _=>(H ω).val) (fun _=>(H ω).dx)
          (fun _=>(H ω).dxx) (fun _=>(H ω).dxxx) (fun _=>(H ω).dt) := by
      apply hf n (hsetup ω) (hV₁ ω) hV₂ (hord₁ ω) hord₂ hsep₂ hy hε
        (hEA n ω hω).1 (NNReal.coe_le_coe.2 (hEA n ω hω).2) _ (hWtilt ω)
      · intro s hs
        have hsS : s.toNNReal≤S ω := Real.toNNReal_le_iff_le_coe.2 (hs.2.trans (NNReal.coe_le_coe.2 (hEA n ω hω).2))
        have hEq := A1Ref.stopDrv_eqOn (Strip.extPath (w · ω)) (S ω)
          ⟨ε.coe_nonneg.trans hs.1,hs.2.trans (NNReal.coe_le_coe.2 (hEA n ω hω).2)⟩
        rw [show W ω s=w s.toNNReal ω from hEq,show V ω s=vR 0 s.toNNReal ω from rfl,abs_sub_comm]
        exact (hGapb n ω hω s hs).1
      · intro s hs
        exact (hDD ω s ⟨(NNReal.coe_pos.2 hε).trans_le hs.1,hs.2.trans (NNReal.coe_le_coe.2 (hEA n ω hω).2)⟩).mono
          (fun u hu=>⟨(NNReal.coe_pos.2 hε).trans_le hu.1,hu.2.trans (NNReal.coe_le_coe.2 (hEA n ω hω).2)⟩)
    have hLoc (n : ℕ) := seedDriftField_localize (hK:=hK n) (huField n)
    have hmask (n : ℕ) (u : ℝ≥0) (hu : ε≤u) {f : Ω→ℝ}
        (hm : Measurable[𝓕 u] ({ω|u≤S ω}.indicator f)) :
        Measurable[𝓕 u] ((E n∩{ω|u≤Tb n ω}).indicator f) := by
      have hEn : MeasurableSet[𝓕 u] (E n) := 𝓕.le _ _ hu (hE n)
      have hAn := A1Common.measurableSet_le_stop (hTb n) u
      have hEq : E n∩{ω|u≤Tb n ω}=E n∩{ω|u≤onEvS (E n) ε (Tb n) ω} := by
        ext ω;by_cases hω : ω∈E n <;> simp [hω,onEvS_of_mem]
      have hMeas : MeasurableSet[𝓕 u] (E n∩{ω|u≤Tb n ω}) := by rw [hEq];exact hEn.inter hAn
      apply (hm.indicator hMeas).congr
      intro ω;by_cases hω : ω∈E n∩{ω|u≤Tb n ω}
      · simp [hω,hω.2.trans (hEA n ω hω.1).2]
      · simp [hω]
    have hmask' (n : ℕ) (u : ℝ≥0) (hu : ε≤u) {f : Ω→ℝ} (hm : Measurable[𝓕 u] ({ω|u≤S ω}.indicator f))
        {f' : Ω→ℝ} (heq : ∀ ω∈E n, f' ω=f ω) (hoff : ∀ ω∉E n,f' ω=0) :
        Measurable[𝓕 u] ({ω|u≤onEvS (E n) ε (Tb n) ω}.indicator f') := by
      apply (hmask n u hu hm).congr
      intro ω;by_cases hω : ω∈E n
      · simp [hω,onEvS_of_mem,heq ω hω]
      · simp [hω,hoff ω hω]
    have hm0 n u hu := hmask' n u hu (hM₀ u)
      (f':=fun ω=>onEv (E n) (fun ω=>(H ω).val) ω u (driftDriver (Real.sqrt k) Btilt Dtilt ω u))
      (fun ω hω=>by rw [onEv_of_mem hω,hWtilt];rfl) (fun ω hω=>by simp [onEv_of_notMem hω])
    have hm1 n u hu := hmask' n u hu (hM₁ u)
      (f':=fun ω=>onEv (E n) (fun ω=>(H ω).dx) ω u (driftDriver (Real.sqrt k) Btilt Dtilt ω u))
      (fun ω hω=>by rw [onEv_of_mem hω,hWtilt];rfl) (fun ω hω=>by simp [onEv_of_notMem hω])
    have hm2 n u hu := hmask' n u hu (hM₂ u)
      (f':=fun ω=>onEv (E n) (fun ω=>(H ω).dxx) ω u (driftDriver (Real.sqrt k) Btilt Dtilt ω u))
      (fun ω hω=>by rw [onEv_of_mem hω,hWtilt]) (fun ω hω=>by simp [onEv_of_notMem hω])
    have hmG (n : ℕ) (u : ℝ≥0) (hu : ε≤u) : Measurable[𝓕 u]
      ({ω|u≤onEvS (E n) ε (Tb n) ω}.indicator fun ω=>seedDriftGenerator
        (onEv (E n) (fun ω=>(H ω).dx)) (onEv (E n) (fun ω=>(H ω).dxx))
        (onEv (E n) (fun ω=>(H ω).dt)) (onEvB (E n) b) (Real.sqrt k) Btilt Dtilt ω u) := by
      apply (hmask n u hu (hMg u (hε.trans_le hu))).congr
      intro ω
      by_cases hω : ω∈E n
      · by_cases htu : u≤Tb n ω
        · simp only [hω,htu,mem_inter_iff,mem_setOf_eq,and_self,indicator_of_mem,onEvS_of_mem,onEv_of_mem,onEvB_of_mem]
          exact (hGen ω u ⟨by exact_mod_cast hε.trans_le hu,NNReal.coe_le_coe.2 (htu.trans (hEA n ω hω).2)⟩).symm
        · simp [hω,htu,onEvS_of_mem]
      · simp [hω,onEvS_of_notMem,onEv_of_notMem,onEvB_of_notMem,seedDriftGenerator]
    have h := image_band_ito hBtilt hBtiltc (Real.sqrt_pos.2 hk) hS hε hεt
      (fun n=>by positivity) hTb (fun n ω hω=>(hEA n ω hω).2) hEx hLoc hm0 hm1 hm2 hmG
      (mul_nonneg (Real.sqrt_nonneg _) hL.le)
      (fun u=>by rw [hWtilt];apply ((hM₁ u).const_mul (Real.sqrt k)).congr;intro ω;by_cases hω : u≤S ω <;> simp [hω,J])
      (fun ω=>by simp_rw [hWtilt];exact continuousOn_const.mul (hJc ω)) (by simp_rw [hWtilt];exact hJabs)
    -- Replace the actual field generator by the calculated nonlinear rate
    -- on the positive alive interval. Both integrals use the same endpoints.
    filter_upwards [h] with ω hω
    have he : (∫ u in (min ε (S ω):ℝ≥0)..(min t (S ω):ℝ≥0),seedDriftGenerator
      (fun ω=>(H ω).dx) (fun ω=>(H ω).dxx) (fun ω=>(H ω).dt) b (Real.sqrt k) Btilt Dtilt ω u)=
      ∫ u in (min ε (S ω):ℝ≥0)..(min t (S ω):ℝ≥0),g ω u := by
      by_cases hεS : ε≤S ω
      · apply intervalIntegral.integral_congr_ae
        exact ae_of_all _ fun u hu=>by
          rw [uIoc_of_le (by exact_mod_cast min_le_min hεt le_rfl)] at hu
          exact hGen ω u ⟨(NNReal.coe_pos.2 hε).trans_le (by simpa [min_eq_left hεS] using hu.1.le),hu.2.trans (by exact_mod_cast min_le_right t (S ω))⟩
      · rw [min_eq_right (le_of_not_ge hεS),min_eq_right ((le_of_not_ge hεS).trans hεt)]
        simp
    rw [he] at hω
    simpa [A',J,H,combinedRetargetField,hWtilt,c,intermediateCornerAt,frzA,F] using hω
  let wc := fun u ω=>1+positiveStopped (fun u ω=>J ω u-1) S u ω
  let Y := fun (t : ℝ≥0) ω=>(A' ω (min t (S ω))-A' ω 0-
    ∫ u in (0:ℝ)..(min t (S ω):ℝ≥0),g ω u)/Real.sqrt k+
    (Btilt t ω-Btilt (min t (S ω)) ω)
  let Bh := fun u ω=>Y (invClockT (seedQuadClock wc) u ω) ω
  obtain ⟨𝓘,hBrown,hBrownc⟩ := image_capacity_brownian hBtilt hBtiltc (Real.sqrt_pos.2 hk)
    hS (fun ω=>(hpath ω).2.1) hM₀ hJc hM₁ (fun ω=>(hEntrance ω).2.2.2.1)
    hgm hm hL.le hJb hPositive
  have hwm (u : ℝ≥0) : Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>J ω u-1) := by
    have hOne : Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>(1:ℝ)) :=
      measurable_const.indicator (by simpa only [WithTop.coe_le_coe] using hS.measurableSet_ge u)
    apply ((hM₁ u).sub hOne).congr
    intro ω;by_cases h : u≤S ω <;> simp [h,J]
  have hp' := isStronglyPredictable_positiveStopped 𝓕 hwm (fun ω=>(hJc ω).sub continuousOn_const)
  have hpW : IsStronglyPredictable 𝓕 wc := by
    apply StronglyAdapted.isStronglyPredictable_of_leftContinuous
    · intro u;exact stronglyMeasurable_const.add (hp'.stronglyAdapted u)
    · intro ω u;exact continuousWithinAt_const.add
        (continuousWithinAt_positiveStopped (fun ω=>(hJc ω).sub continuousOn_const) ω u)
  have hwEq (ω : Ω) (u : ℝ≥0) (hu : 0<u) (huS : u≤S ω) : wc u ω=J ω u := by
    simp [wc,positiveStopped,hu,huS]
  have hwB (u : ℝ≥0) (ω : Ω) : |wc u ω|≤max L 1 := by
    by_cases hu : 0<u ∧ u≤S ω
    · rw [hwEq ω u hu.1 hu.2,abs_of_pos (hm.trans_le (hJb ω u hu.1 hu.2).1)]
      exact (hJb ω u hu.1 hu.2).2.trans (le_max_left _ _)
    · simp [wc,positiveStopped,hu,le_max_right]
  have hwL (u : ℝ≥0) (ω : Ω) : min (m^2) 1≤wc u ω^2 := by
    by_cases hu : 0<u ∧ u≤S ω
    · rw [hwEq ω u hu.1 hu.2]
      exact (min_le_left _ _).trans (pow_le_pow_left₀ hm.le (hJb ω u hu.1 hu.2).1 2)
    · simp [wc,positiveStopped,hu,min_le_right]
  have hl : 0<min (m^2) 1 := lt_min (by positivity) zero_lt_one
  have hprog := hpW.isStronglyProgressive
  have hClock (ω : Ω) (r : ℝ≥0) (hr : r≤S ω) : seedQuadClock wc ω r=clk (v ω) r := by
    unfold seedQuadClock quadInt clk
    apply intervalIntegral.integral_congr_ae
    exact ae_of_all _ fun u hu=>by
      rw [uIoc_of_le r.coe_nonneg] at hu
      rw [hwEq ω u.toNNReal (Real.toNNReal_pos.2 hu.1)
        (Real.toNNReal_le_iff_le_coe.2 (hu.2.trans (NNReal.coe_le_coe.2 hr))),Real.coe_toNNReal u hu.1.le]
      rfl
  have hInv (ω : Ω) (r : ℝ≥0) (hr : r≤S ω) :
      invClockT (seedQuadClock wc) (clk (v ω) r).toNNReal ω=r := by
    rw [←hClock ω r hr]
    exact seed_invClockT_clock_eq (continuous_seedQuadClock hprog hwB)
      (strictMono_seedQuadClock hprog hwB hl hwL) (seedQuadClock_zero wc) hl
      (seedQuadClock_ge hprog hwB hwL) ω r
  refine ⟨𝓘,Bh,hBrown,hBrownc,ae_of_all _ ?_⟩
  intro ω
  have hWe (t : ℝ) (ht : t∈Icc 0 (S ω)) :
      A' ω t=Real.sqrt k*Bh (clk (v ω) t).toNNReal ω+∫ u in (0:ℝ)..t,g ω u := by
    have htS : t.toNNReal≤S ω := Real.toNNReal_le_iff_le_coe.2 ht.2
    have hi := hInv ω t.toNNReal htS
    rw [Real.coe_toNNReal t ht.1] at hi
    simp only [Bh,hi,Y,min_eq_left htS,Real.coe_toNNReal t ht.1,sub_self,add_zero]
    rw [(hEntrance ω).1]
    field_simp [(Real.sqrt_pos.2 hk).ne']
    ring
  exact intermediate_gap_of_capacity_clock (hpath ω).1 (hpath ω).2.1 (hpath ω).2.2.1
    (hpath ω).2.2.2.1 (hEntrance ω).1 (hEntrance ω).2.1 (hEntrance ω).2.2.1
    (hpath ω).2.2.2.2.1 (hEntrance ω).2.2.2.1 (hEntrance ω).2.2.2.2.1
    (hEntrance ω).2.2.2.2.2.1 hWe (hEntrance ω).2.2.2.2.2.2.1 (hEntrance ω).2.2.2.2.2.2.2

end IGBlueprint.Lib.N3_2
