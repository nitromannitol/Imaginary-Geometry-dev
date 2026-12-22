import IGBlueprint.Lib.N6_1Path
import IGBlueprint.Lib.N24_1Assembly

/-! Common completed-coupling extension from actual stopped
field characters, projection tests and an announcing Galmarino rule. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N24_1
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.ChartPath
  IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath IGBlueprint.Lib.ChartAC
  InteractingSLE InteractingSLE.Coupling InteractingSLE.LocalSets InteractingSLE.Restart
  InteractingSLE.Restart.FlowStopIdentG InteractingSLE.Restart.StoppedK2
  InteractingSLE.Restart.Aux54 InteractingSLE.Restart.DomainMarkov
  InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
  QuantumZipper.K3 QuantumZipper.Thm11Asm LQGMetric

set_option maxHeartbeats 1600000 in
theorem exists_completed_extension_of_characters {q : ℝ} (hq : 0<q)
    {o : Opening} (hv : o.valid) {Q : Measure DiskPair} [IsProbabilityMeasure Q]
    (h' : DiskPair→HField) (hh'_m : Measurable h') (hLaw : Q.map h'=o.word.field q)
    (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace DiskPair))
    (D : DiskPair→ℝ→ℝ) (cap : DiskPair→ℝ≥0)
    (hDc : ∀ x,Continuous (D x)) (hD0 : ∀ x,D x 0=0)
    (hDfrz : ∀ x {t : ℝ},(cap x:ℝ)≤t→D x t=D x (cap x))
    (hWa : StronglyAdapted 𝓕 (fun s x=>D x s))
    (hVLa : ∀ i : Fin o.word.left.length,StronglyAdapted 𝓕 (fun s x=>IGBlueprint.Lib.N6_1.limg (D x) (o.word.xL i) s))
    (hVRa : ∀ j : Fin o.word.right.length,StronglyAdapted 𝓕 (fun s x=>rightImg (D x) (o.word.xR j) s))
    (hT_st : IsStoppingTime 𝓕 (fun x=>(cap x:WithTop ℝ≥0)))
    (hCharProj : ∀ s : ℝ≥0,
      let W := fun (s:ℝ≥0) x=>D x (s:ℝ)
      let VL := fun i (s:ℝ≥0) x=>IGBlueprint.Lib.N6_1.limg (D x) (o.word.xL i) (s:ℝ)
      let VR := fun j (s:ℝ≥0) x=>rightImg (D x) (o.word.xR j) (s:ℝ)
      let A := fun x=>QuantumZipper.H\QuantumZipper.fwdHull (wpath W x) (min s (cap x))
      ProjectionTest Q (𝓕 s) h' (o.word.mean q) A ∧
      ∀ ψ : HTest,∀ᵐ x∂Q,tsupport (ψ : ℂ→ℝ)⊆A x→
        condExp (𝓕 s) Q (fun y=>cis (h' y ψ)) x=
          charGaussian (∫ z,coupProc q o.word.ρL o.word.ρR W VL VR z (min s (cap x)) x*ψ z)
            (greenCov (A x) ψ ψ))
    (hSafe : ∀ s : ℝ≥0,∀ K : Set ℂ,IsCompact K→K⊆QuantumZipper.H→
      ∃ A : Set DiskPair,MeasurableSet[𝓕 s] A∧
        ∀ᵐ x∂Q,x∈A↔K⊆QuantumZipper.H\QuantumZipper.fwdHull
          (fun t : ℝ=>D x t.toNNReal) (min s (cap x)))
    (R : LawUnique.HistorySpace o.word.left.length o.word.right.length→ℝ≥0∞)
    (Ann : ℕ→LawUnique.HistorySpace o.word.left.length o.word.right.length→ℝ≥0∞)
    (hRm : Measurable R) (hRg : StoppedExtendWF.IsHistGalmarino R)
    (hAnn_m : ∀ k,Measurable (Ann k)) (hAnn_g : ∀ k,StoppedExtendWF.IsHistGalmarino (Ann k))
    (hRule : ∀ᵐ x∂Q,
      let γ := LawUnique.killedHistory
        (fun s x=>D x s) (fun i s x=>IGBlueprint.Lib.N6_1.limg (D x) (o.word.xL i) s)
        (fun j s x=>rightImg (D x) (o.word.xR j) s) (fun x=>(cap x:ℝ≥0∞)) x
      0<(cap x:ℝ≥0∞)∧(cap x:ℝ≥0∞)=R γ∧
        (∀ k,Ann k γ<cap x)∧Tendsto (fun k=>Ann k γ) atTop (𝓝 (cap x:ℝ≥0∞)))
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (𝓦 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀))
    (B : ℝ≥0→DiskPair×Ω₀→ℝ)
    (hEv : Sec2.IsSLEEvolutionUpTo q o.word.xL o.word.xR o.word.ρL o.word.ρR
      (Q.prod P₀) (WholeField.prodFiltration 𝓕 𝓦)
      (fun s p=>D p.1 s)
      (fun j s p=>IGBlueprint.Lib.N6_1.limg (D p.1) (o.word.xL j) s)
      (fun j s p=>rightImg (D p.1) (o.word.xR j) s)
      B (fun p=>(cap p.1:ℝ≥0∞))) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (E : Measure Ω)
      (base : Ω→DiskPair) (X : Ω→Stage),
      Measurable base∧E.map base=Q∧Measurable X∧
      E.map (fun p=>(X p,h' (base p)))=coupled q o.word∧
      ∀ᵐ p∂E,(X p).generated∧Continuous (X p).W∧
        (cap (base p):ℝ≥0∞)≤(X p).life∧
        ∀ t : ℝ≥0,t<cap (base p)→(X p).W t=D (base p) t := by
  have hord := (opening_word_legal hv).1
  haveI : Nonempty Ω₀ := MeasureTheory.nonempty_of_isProbabilityMeasure P₀
  let P : Measure (DiskPair × Ω₀) := Q.prod P₀
  let 𝓖 := WholeField.prodFiltration 𝓕 𝓦
  let W : ℝ≥0 → DiskPair × Ω₀ → ℝ := fun s p => D p.1 s
  let VL : Fin o.word.left.length → ℝ≥0 → DiskPair × Ω₀ → ℝ := fun j s p => IGBlueprint.Lib.N6_1.limg (D p.1) (o.word.xL j) s
  let VR : Fin o.word.right.length → ℝ≥0 → DiskPair × Ω₀ → ℝ := fun j s p => rightImg (D p.1) (o.word.xR j) s
  let V : DiskPair × Ω₀ → ℝ≥0∞ := fun p => (cap p.1 : ℝ≥0∞)
  let hP : DiskPair × Ω₀ → DistOn upperHalfPlaneOpens := fun p => h' p.1
  have hhP_m : Measurable hP := hh'_m.comp measurable_fst
  have hP_fst : P.map Prod.fst = Q := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hX : IsMeasurableKilledDriving W VL VR V := fun r A hA => by
    have hm1 : MeasurableSet[𝓕 r] {x : DiskPair | (r : ℝ≥0∞) < cap x} := by
      have heq : {x : DiskPair | (r : ℝ≥0∞) < cap x} =
          {x : DiskPair | (cap x : WithTop ℝ≥0) ≤ r}ᶜ := by
        ext x; change (r:ℝ≥0∞) < cap x ↔ ¬ cap x ≤ (r:ℝ≥0∞); exact not_le.symm
      rw [heq]; exact (hT_st r).compl
    have hm2 : Measurable[𝓕 r] (fun x : DiskPair => (D x r, fun i => IGBlueprint.Lib.N6_1.limg (D x) (o.word.xL i) r, fun j => rightImg (D x) (o.word.xR j) r)) := by
      letI : MeasurableSpace DiskPair := 𝓕 r
      exact
      (hWa r).measurable.prodMk ((measurable_pi_iff.2 fun i => (hVLa i r).measurable).prodMk
        (measurable_pi_iff.2 fun j => (hVRa j r).measurable))
    exact measurable_fst (𝓕.le r _ (hm1.inter (hm2 hA)))
  have hkd_le_fst : ∀ s : ℝ≥0, killedDrivingFiltration hX s ≤ (𝓕 s).comap Prod.fst := fun s => by
    refine MeasurableSpace.generateFrom_le fun _ ⟨r, hrs, A, hA, hE⟩ => ?_
    subst hE
    have hm1 : MeasurableSet[𝓕 r] {x : DiskPair | (r : ℝ≥0∞) < cap x} := by
      have heq : {x : DiskPair | (r : ℝ≥0∞) < cap x} =
          {x : DiskPair | (cap x : WithTop ℝ≥0) ≤ r}ᶜ := by
        ext x; change (r:ℝ≥0∞) < cap x ↔ ¬ cap x ≤ (r:ℝ≥0∞); exact not_le.symm
      rw [heq]; exact (hT_st r).compl
    have hm2 : Measurable[𝓕 r] (fun x : DiskPair => (D x r, fun i => IGBlueprint.Lib.N6_1.limg (D x) (o.word.xL i) r, fun j => rightImg (D x) (o.word.xR j) r)) := by
      letI : MeasurableSpace DiskPair := 𝓕 r
      exact (hWa r).measurable.prodMk ((measurable_pi_iff.2 fun i => (hVLa i r).measurable).prodMk
        (measurable_pi_iff.2 fun j => (hVRa j r).measurable))
    exact ⟨_, 𝓕.mono hrs _ (hm1.inter (hm2 hA)), rfl⟩
  -- Helper: any set `A` in `nullAugmented (killedDrivingFiltration hX) P s` is `P`-a.e. equal to `Prod.fst ⁻¹' B` for some `B ∈ 𝓕 s`!
  have hNA_fst : ∀ (s : ℝ≥0) (A : Set (DiskPair × Ω₀)),
      MeasurableSet[Ito.nullAugmented (killedDrivingFiltration hX) P s] A →
      ∃ B : Set DiskPair, MeasurableSet[𝓕 s] B ∧ A =ᵐ[P] Prod.fst ⁻¹' B := by
    intro s A hA
    obtain ⟨A₀, hA₀, hEq⟩ := Ito.exists_ae_eq_of_measurableSet_nullAugmented hA
    obtain ⟨B, hB, rfl⟩ := hkd_le_fst s A₀ hA₀
    exact ⟨B, hB, hEq⟩
  -- Step 4: Mean harmonicity & `IsZBGFFProcess` / `IsZeroBoundaryGFF` for `X_P := hP - regular hWin (o.word.mean q)`!
  have hmean_bhe : IsBoundedHarmonicExtension (o.word.heights q) o.word.marks (o.word.mean q) := by
    obtain ⟨u₀, hu₀, -⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData
      q o.word.ρL o.word.ρR o.word.xL o.word.xR
    exact Classical.epsilon_spec (p := IsBoundedHarmonicExtension (o.word.heights q) o.word.marks) ⟨u₀, hu₀⟩
  have hloc_mean : LocallyIntegrableOn (o.word.mean q) (points hWin) :=
    ContinuousOn.locallyIntegrableOn (fun w hw => (hmean_bhe.1 w hw).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have hharm_mean : IsHarmonicDistOn (regular hWin (o.word.mean q)) QuantumZipper.H :=
    ⟨o.word.mean q, hmean_bhe.1, fun φ _ => N25_2.regular_apply hloc_mean φ⟩
  let T₀ : DistOn upperHalfPlaneOpens := regular hWin (o.word.mean q)
  let XP : DiskPair × Ω₀ → DistOn upperHalfPlaneOpens := fun p => hP p - T₀
  have hXP_gff : IsZeroBoundaryGFF upperHalfPlaneOpens XP P := by
    have hlaw_P : P.map hP = o.word.field q := by
      rw [show hP = h' ∘ Prod.fst from rfl, ← Measure.map_map hh'_m measurable_fst, hP_fst, hLaw]
    refine InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq
      (N25_2.isZeroBoundaryGFF_gffLaw (zbAdmissible_of_subset_H subset_rfl) hloc_mean)
      ((N25_2.measurable_sub_fld T₀).comp hhP_m) ?_
    rw [show XP = (fun f : HField => f - T₀) ∘ hP from rfl,
      ← Measure.map_map (N25_2.measurable_sub_fld T₀) hhP_m, hlaw_P]
    rfl
  have hZBGFF_proc : ∀ u₀ : ℂ → ℝ, IsBoundedHarmonicExtension (forceBoundaryData q o.word.ρL o.word.ρR o.word.xL o.word.xR)
      (forceJumpSet o.word.xL o.word.xR) u₀ →
      IsZBGFFProcess upperHalfPlaneOpens (fun φ p => hP p φ - ∫ z, u₀ z * φ z) P := by
    intro u₀ hu₀
    obtain ⟨_, _, huniq⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData
      q o.word.ρL o.word.ρR o.word.xL o.word.xR
    have heq_u : ∀ z ∈ QuantumZipper.H, u₀ z = o.word.mean q z := fun z hzH =>
      (huniq u₀ hu₀ hzH).trans (huniq (o.word.mean q) hmean_bhe hzH).symm
    have hEq_proc : (fun φ p => hP p φ - ∫ z, u₀ z * φ z) = fun φ p => XP p φ := by
      funext φ p
      have hint_eq : ∫ z, u₀ z * φ z = ∫ z, o.word.mean q z * φ z := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases hzH : z ∈ QuantumZipper.H
        · dsimp only; rw [heq_u z hzH]
        · have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hzH (φ.tsupport_subset hm)
          simp [hφ0]
      rw [hint_eq, ← N25_2.regular_apply hloc_mean φ]; rfl
    rw [hEq_proc]
    exact hXP_gff.process
  -- Step 5: `IsForceReg W VL VR (fun _ => ⊤)` everywhere (since `drvM`, `VLm`, `VRm` are globally continuous and ordered)!
  have hForceReg_all : ∀ p : DiskPair × Ω₀, Aux79.IsForceReg W VL VR (fun _ => ⊤) p := fun p =>
    ⟨hD0 p.1,
     ((hDc p.1).comp NNReal.continuous_coe).continuousOn,
     fun i => (N6_1.isForcePath_limg (hDc p.1) (o.word.xL i)).1.continuousOn,
     fun j => (InteractingSLE.MartChar.isForcePath_rightImg (hDc p.1) (o.word.xR j)).1.continuousOn,
     fun s _ => ⟨fun i => by
       dsimp only [VL, W, IGBlueprint.Lib.N6_1.limg]
       have h1 : -D p.1 s ≤ MartChar.RealFlow.rightImg (fun u => -D p.1 u) (-o.word.xL i) s :=
         MartChar.RealFlow.le_rightImg (hDc p.1).neg (-o.word.xL i) s.2
       linarith,
       fun j => MartChar.RealFlow.le_rightImg (hDc p.1) (o.word.xR j) s.2⟩⟩
  -- Step 6: `IsDyadicSampled` for `hP` at dyadic times `q' = dyT n k`!
  have hDyadic : IsDyadicSampled q W (bheProc q o.word.ρL o.word.ρR W VL VR) P hX hP := by
    intro ψ n k A hA hA_sub
    let q' : ℝ≥0 := dyT n k
    obtain ⟨B, hB, hAB⟩ := hNA_fst q' A hA
    have hcond := (hCharProj q').2 ψ
    -- For `Q`-a.e. `x ∈ B`, `q' < cap x` and `tsupport ψ ⊆ A_x = H \ fwdHull (wpath W) q'`!
    have hB_avoid : ∀ᵐ x ∂Q, x ∈ B →
        (q' : ℝ≥0∞) < cap x ∧
        Disjoint (tsupport (ψ : ℂ → ℝ)) (QuantumZipper.fwdHull (fun s : ℝ => D x s.toNNReal) q') := by
      have h1 : ∀ᵐ p ∂P, p.1 ∈ B → p ∈ avoidSet W V ψ q' := by
        filter_upwards [hAB] with p hp hB_mem
        exact hA_sub ((Iff.of_eq hp).2 hB_mem)
      let E : Set DiskPair := {x : DiskPair | ¬ (x ∈ B →
        (q' : ℝ≥0∞) < cap x ∧
        Disjoint (tsupport (ψ : ℂ → ℝ)) (QuantumZipper.fwdHull (fun s : ℝ => D x s.toNNReal) q'))}
      change Q E = 0
      have hprod : P (E ×ˢ (univ : Set Ω₀)) = 0 := by
        rw [MeasureTheory.ae_iff] at h1
        exact measure_mono_null (by
          intro a ha
          change ¬ (a.1 ∈ B → a ∈ avoidSet W V (⇑ψ) q')
          have hE := ha.1; dsimp only [E, avoidSet, V] at hE ⊢
          exact hE) h1
      rw [Measure.prod_prod, measure_univ, mul_one] at hprod
      exact hprod
    have hB_eq : ∀ᵐ x ∂Q, x ∈ B →
        condExp (𝓕 q') Q (fun y => Complex.exp (Complex.I * (h' y ψ : ℂ))) x =
        cfAt q W (bheProc q o.word.ρL o.word.ρR W VL VR) ψ 1 (fun _ => q') (x, Classical.arbitrary Ω₀) := by
      filter_upwards [hcond, hB_avoid] with x hcx hav hxB
      obtain ⟨hq'_lt, hdisj⟩ := hav hxB
      have hmin : min q' (cap x)=q' := min_eq_left (ENNReal.coe_lt_coe.1 hq'_lt).le
      have hts_sub : tsupport (ψ : ℂ → ℝ) ⊆
          QuantumZipper.H \ QuantumZipper.fwdHull (fun s : ℝ => D x s.toNNReal) q' :=
        tsupport_subset_diff_fwdHull ψ hdisj
      have hcis_eq : (fun y : DiskPair => Complex.exp (Complex.I * (h' y ψ : ℂ))) =
          fun y => cis (h' y ψ) := funext fun y => by unfold cis; congr 1; ring
      have hc := hcx (show tsupport (ψ : ℂ → ℝ) ⊆ QuantumZipper.H \
          QuantumZipper.fwdHull (fun s : ℝ => D x s.toNNReal) ((min q' (cap x) : ℝ≥0) : ℝ) by
        rw [hmin]; exact hts_sub)
      have hcov_eq : greenCov (QuantumZipper.H \
          QuantumZipper.fwdHull (fun s : ℝ => D x s.toNNReal) q') ψ ψ =
          loewnerGreenEnergy (fun s : ℝ => D x s.toNNReal) q' ψ := by
        exact (loewnerGreenEnergy_eq_zeroGFFTestCov
          (w := fun s : ℝ => D x (s.toNNReal : ℝ))
          ((hDc x).comp (NNReal.continuous_coe.comp continuous_real_toNNReal))
          (by simp [hD0]) q'.2 ψ hdisj).symm
      rw [hcis_eq]
      refine hc.trans ?_
      change charGaussian _ (greenCov (QuantumZipper.H \ QuantumZipper.fwdHull
        (fun s : ℝ => D x s.toNNReal) ((min q' (cap x) : ℝ≥0) : ℝ)) ψ ψ) = _
      rw [show greenCov (QuantumZipper.H \ QuantumZipper.fwdHull
          (fun s : ℝ => D x s.toNNReal) ((min q' (cap x) : ℝ≥0) : ℝ)) ψ ψ =
          loewnerGreenEnergy (fun s : ℝ => D x s.toNNReal) q' ψ by rw [hmin]; exact hcov_eq]
      have hmean_eq : ∫ z, coupProc q o.word.ρL o.word.ρR
          (fun s x => D x s)
          (fun j s x => IGBlueprint.Lib.N6_1.limg (D x) (o.word.xL j) s)
          (fun j s x => rightImg (D x) (o.word.xR j) s) z (min q' (cap x)) x * ψ z =
          ∫ z, couplingMean q (fun s : ℝ => D x s.toNNReal) q'
            (bheProc q o.word.ρL o.word.ρR W VL VR (x, Classical.arbitrary Ω₀) q') z * ψ z := by
        rw [hmin]
        exact integral_couplingMean_bhe_eq (w := fun t : ℝ≥0 => D x (t : ℝ))
          ((hDc x).comp (NNReal.continuous_coe.comp continuous_real_toNNReal))
          hdisj (isBoundedHarmonicExtension_meanExt q o.word.ρL o.word.ρR _ _ _)
          (isBoundedHarmonicExtension_bheProc (x,Classical.arbitrary Ω₀) q')
      unfold charGaussian cfAt
      rw [hmean_eq]; congr 1; push_cast; ring
    have hcf_indep : ∀ p : DiskPair × Ω₀,
        cfAt q W (bheProc q o.word.ρL o.word.ρR W VL VR) ψ 1 (fun _ => q') p =
        cfAt q W (bheProc q o.word.ρL o.word.ρR W VL VR) ψ 1 (fun _ => q') (p.1, Classical.arbitrary Ω₀) := fun _ => rfl
    rw [setIntegral_congr_set hAB, setIntegral_congr_set hAB]
    have h1 : ∫ p in Prod.fst ⁻¹' B, Complex.exp (Complex.I * (hP p ψ : ℂ)) ∂P =
        ∫ x in B, Complex.exp (Complex.I * (h' x ψ : ℂ)) ∂Q := by
      have hm := setIntegral_map (μ := P) (s := B)
        (f := fun x : DiskPair => Complex.exp (Complex.I * (h' x ψ : ℂ)))
        (g := Prod.fst)
        (𝓕.le q' _ hB)
        (by rw [hP_fst]; exact (GFF.measurable_exp_I_mul ((measurable_distOn_apply ψ).comp hh'_m)).aestronglyMeasurable)
        measurable_fst.aemeasurable
      rw [hP_fst] at hm; exact hm.symm
    have h2 : ∫ p in Prod.fst ⁻¹' B, cfAt q W (bheProc q o.word.ρL o.word.ρR W VL VR) ψ 1 (fun _ => q') p ∂P =
        ∫ x in B, cfAt q W (bheProc q o.word.ρL o.word.ρR W VL VR) ψ 1 (fun _ => q') (x, Classical.arbitrary Ω₀) ∂Q := by
      simp_rw [hcf_indep]
      have hres_map : (P.restrict (Prod.fst ⁻¹' B)).map Prod.fst = Q.restrict B := by
        rw [← Measure.restrict_map measurable_fst (𝓕.le q' _ hB), hP_fst]
      have hcf_asm : AEStronglyMeasurable
          (fun x => cfAt q W (bheProc q o.word.ρL o.word.ρR W VL VR) ψ 1 (fun _ => q') (x, Classical.arbitrary Ω₀))
          (Q.restrict B) := by
        refine ((stronglyMeasurable_condExp (m := 𝓕 q') (μ := Q)
          (f := fun y : DiskPair => Complex.exp (Complex.I * (h' y ψ : ℂ)))).mono (𝓕.le q')).aestronglyMeasurable.restrict.congr ?_
        filter_upwards [ae_restrict_of_ae hB_eq, ae_restrict_mem (𝓕.le q' _ hB)] with x hx hxB
        exact hx hxB
      have hm := integral_map (μ := P.restrict (Prod.fst ⁻¹' B)) measurable_fst.aemeasurable
        (by rw [hres_map]; exact hcf_asm)
      rw [hres_map] at hm; exact hm.symm
    rw [h1, h2, ← setIntegral_condExp (f := fun y : DiskPair => Complex.exp (Complex.I * (h' y ψ : ℂ)))
      (𝓕.le q') (Integrable.of_bound
      (GFF.measurable_exp_I_mul ((measurable_distOn_apply ψ).comp hh'_m)).aestronglyMeasurable 1
      (ae_of_all _ fun _ => (Complex.norm_exp_I_mul_ofReal _).le)) hB]
    exact setIntegral_congr_ae (𝓕.le q' _ hB) hB_eq
  -- Step 7: `HasRatMembers P (killedDrivingFiltration hX) W V XP` from `hQ_proj` + `isProjIndepMeasure_of_projectionTest`!
  have hRatMem : HasRatMembers P (killedDrivingFiltration hX) W V XP := by
    intro r s hrs F hFH
    let sR : ℝ≥0 := (s : ℝ≥0)
    obtain ⟨E_Q,hEQ_mQ,hEQ_aeQ⟩ := hSafe sR (ballsK F) (isCompact_ballsK F) hFH
    let S_Q : Set DiskPair := {x : DiskPair | (sR : ℝ≥0∞) < cap x} ∩ E_Q
    have hSQ_m : MeasurableSet[𝓕 sR] S_Q := by
      have hm1 : MeasurableSet[𝓕 sR] {x : DiskPair | (sR : ℝ≥0∞) < cap x} := by
        have heq : {x : DiskPair | (sR : ℝ≥0∞) < cap x} =
            {x : DiskPair | (cap x : WithTop ℝ≥0) ≤ sR}ᶜ := by
          ext x; change (sR:ℝ≥0∞) < cap x ↔ ¬ (cap x:ℝ≥0∞) ≤ (sR:ℝ≥0∞); exact not_le.symm
        rw [heq]; exact (hT_st sR).compl
      exact hm1.inter hEQ_mQ
    refine ⟨Prod.fst ⁻¹' S_Q, measurable_fst (𝓕.le sR _ hSQ_m), ?_, fun D hD => ?_⟩
    · have hP_ae := ae_of_ae_map measurable_fst.aemeasurable (hP_fst.symm ▸ hEQ_aeQ)
      filter_upwards [hP_ae] with p hpE
      apply propext
      simp only [mem_preimage,S_Q,mem_inter_iff,mem_setOf_eq,safeEv,V,W]
      refine and_congr_right fun hs_lt => ?_
      try rw [hpE]
      rw [min_eq_left (NNReal.coe_le_coe.2 (ENNReal.coe_lt_coe.1 hs_lt).le), Set.disjoint_left]
      exact ⟨fun h z hzK hzHull => (h hzK).2 hzHull,
        fun h z hzK => ⟨hFH hzK,fun hm=>h hzK hm⟩⟩
    · -- `IsProjIndepMeasure (ballsOpen F) ((P.restrict (D ∩ Prod.fst ⁻¹' S_Q)).map XP)`!
      have hrs' : (r : ℝ≥0) < sR := NNRat.cast_lt.2 hrs
      have hDn : MeasurableSet[Ito.nullAugmented (killedDrivingFiltration hX) P sR] D :=
        InteractingSLE.Restart.DomainMarkov.usualAugmentation_le_nullAugmented (killedDrivingFiltration hX) hrs' _ hD
      obtain ⟨D_Q, hDQ_m, hDDQ⟩ := hNA_fst sR D hDn
      have hset_eq : (D ∩ Prod.fst ⁻¹' S_Q : Set (DiskPair × Ω₀)) =ᵐ[P] Prod.fst ⁻¹' (D_Q ∩ S_Q) :=
        (hDDQ.inter EventuallyEq.rfl)
      have hmap_eq : (P.restrict (D ∩ Prod.fst ⁻¹' S_Q)).map XP =
          (Q.restrict (D_Q ∩ S_Q)).map (fun x => h' x - T₀) := by
        have hres_pre : (P.restrict (Prod.fst ⁻¹' (D_Q ∩ S_Q))).map Prod.fst = Q.restrict (D_Q ∩ S_Q) := by
          ext E' hE'
          rw [Measure.map_apply measurable_fst hE', Measure.restrict_apply (measurable_fst hE'),
            Measure.restrict_apply hE', ← Set.preimage_inter, ← Measure.map_apply measurable_fst (hE'.inter (𝓕.le sR _ (hDQ_m.inter hSQ_m))),
            hP_fst]
        have hmm := Measure.map_map (μ := P.restrict (Prod.fst ⁻¹' (D_Q ∩ S_Q)))
          ((N25_2.measurable_sub_fld T₀).comp hh'_m) measurable_fst
        rw [Measure.restrict_congr_set hset_eq]
        change Measure.map (((fun T => T - T₀) ∘ h') ∘ Prod.fst) (P.restrict (Prod.fst ⁻¹' (D_Q ∩ S_Q))) = _
        rw [← hmm, hres_pre]; rfl
      rw [hmap_eq]
      refine isProjIndepMeasure_of_projectionTest (𝓕.le sR) hh'_m hharm_mean (hCharProj sR).1
        ((ballsU_subset_ballsK F).trans hFH) (hDQ_m.inter hSQ_m) ?_
      filter_upwards [hEQ_aeQ] with x hxE hxDS z hzV
      exact hxE.1 hxDS.2.2 (ballsU_subset_ballsK F hzV)
  let σ : ℕ → DiskPair × Ω₀ → WithTop ℝ≥0 := fun k p =>
    (Aux54.ruleStop (Ann k) W VL VR V p : WithTop ℝ≥0)
  have hσ_st : ∀ k, IsStoppingTime (drivingFiltration P hX) (σ k) := fun k =>
    Aux54.isStoppingTime_ruleStop hX (hAnn_m k) (hAnn_g k)
      (ae_of_all _ fun p => ((hDc p.1).comp NNReal.continuous_coe).prodMk
        ((continuous_pi fun i => (N6_1.isForcePath_limg (hDc p.1) (o.word.xL i)).1).prodMk
          (continuous_pi fun j => (InteractingSLE.MartChar.isForcePath_rightImg (hDc p.1) (o.word.xR j)).1)) |>.continuousOn)
  let σ' : ℕ → DiskPair × Ω₀ → WithTop ℝ≥0 := fun k p =>
    (Finset.range (k+1)).sup (fun j=>σ j p)
  have hσ'_st : ∀ k, IsStoppingTime (drivingFiltration P hX) (σ' k) := by
    intro k
    induction k with
    | zero => simpa [σ'] using hσ_st 0
    | succ k ih =>
        have heq : σ' (k+1)=fun p=>max (σ' k p) (σ (k+1) p) := funext fun p=>by
          simp only [σ',Finset.range_add_one,Finset.sup_insert,max_comm]
        rw [heq]
        exact ih.max (hσ_st (k+1))
  have hσ'_mono : ∀ p,Monotone fun k=>σ' k p := fun p i j hij=>
    Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hij 1))
  have hRule_ae : ∀ᵐ p∂P, 0<V p ∧ V p=R (LawUnique.killedHistory W VL VR V p) ∧
      (∀ k,(σ' k p:ℝ≥0∞)<V p) ∧ Tendsto (fun k=>(σ' k p:ℝ≥0∞)) atTop (𝓝 (V p)) := by
    have hae := ae_of_ae_map measurable_fst.aemeasurable (hP_fst.symm ▸ hRule)
    filter_upwards [hae] with p hp
    have hσ : ∀ k,(σ k p:ℝ≥0∞)=Ann k (LawUnique.killedHistory W VL VR V p) :=
      fun k=>min_eq_left (hp.2.2.1 k).le
    have hlt : ∀ k,(σ' k p:ℝ≥0∞)<V p := fun k =>
      (Finset.sup_lt_iff (show (⊥:WithTop ℝ≥0)<V p from hp.1)).2 fun j _ => by
        change (σ j p:ℝ≥0∞)<V p
        rw [hσ]; exact hp.2.2.1 j
    have hle (k : ℕ) : Ann k (LawUnique.killedHistory W VL VR V p)≤(σ' k p:ℝ≥0∞) := by
      rw [←hσ]
      exact Finset.le_sup (f:=fun j=>σ j p) (Finset.mem_range.2 (Nat.lt_succ_self k))
    exact ⟨hp.1,hp.2.1,hlt,tendsto_of_tendsto_of_tendsto_of_le_of_le hp.2.2.2 tendsto_const_nhds
      hle (fun k=>(hlt k).le)⟩
  -- Step 9: Assemble `StoppedExtend.IsStoppedHullCoupling` via `StoppedK2`!
  have hForceReg_V : ∀ p : DiskPair × Ω₀, Aux79.IsForceReg W VL VR V p := fun p =>
    ⟨(hForceReg_all p).1, (hForceReg_all p).2.1.mono fun _ _ => ENNReal.coe_lt_top,
     fun i => ((hForceReg_all p).2.2.1 i).mono fun _ _ => ENNReal.coe_lt_top,
     fun j => ((hForceReg_all p).2.2.2.1 j).mono fun _ _ => ENNReal.coe_lt_top,
     fun s _ => (hForceReg_all p).2.2.2.2 s ENNReal.coe_lt_top⟩
  have hCouplingCharFun : MartMeans.IsCouplingCharFun q o.word.ρL o.word.ρR P (drivingFiltration P hX) W VL VR V hP :=
    isCouplingCharFun_of_dyadic_reg hX hP (fun ψ => (measurable_distOn_apply ψ).comp hhP_m)
      hDyadic (ae_of_all _ hForceReg_V)
  have hSC : StoppedExtend.IsStoppedHullCoupling q o.word.xL o.word.xR o.word.ρL o.word.ρR P 𝓖 W VL VR B V hP := by
    refine ⟨hEv, ae_of_all _ fun p _ _ =>
      ((hDc p.1 |>.comp NNReal.continuous_coe).prodMk
        ((continuous_pi fun i => (N6_1.isForcePath_limg (hDc p.1) (o.word.xL i)).1).prodMk
          (continuous_pi fun j => (InteractingSLE.MartChar.isForcePath_rightImg (hDc p.1) (o.word.xR j)).1))).continuousOn,
      hhP_m, hZBGFF_proc, hX, fun τ hτ hτV => ⟨?_, fun u hu φ => ?_⟩⟩
    · -- Locality of `fwdHull W τ` w.r.t. `hP = XP + T₀`:
      have hWa_top : AdaptedBefore (killedDrivingFiltration hX) (fun _ => ⊤) W := by
        intro s A hA
        have hW_meas : Measurable[killedDrivingFiltration hX s] (W s) := by
          let Ys := LawUnique.killedHistory W VL VR fun p => min (s : ℝ≥0∞) (V p)
          have hYs_m : Measurable[killedDrivingFiltration hX s] Ys :=
            Aux54.measurable_killedHistory_min hX s
          let evalHist : LawUnique.HistorySpace o.word.left.length o.word.right.length → ℝ := fun γ =>
            limUnder atTop fun n => (γ.2 (n, StageLaw.dIdx n γ.1.toNNReal)).1
          have hEq_Ws : W s = fun p => evalHist (Ys p) := by
            funext p
            have h1 : (Ys p).1 = min (s : ℝ≥0∞) (V p) := rfl
            have h2 : (Ys p).1.toNNReal = min s (cap p.1) := by
              rw [h1, show V p = (cap p.1 : ℝ≥0∞) from rfl, ← ENNReal.coe_min, ENNReal.toNNReal_coe]
            have hfrz : W s p = W (min s (cap p.1)) p := by
              rcases le_total s (cap p.1) with hle | hle
              · rw [min_eq_left hle]
              · rw [min_eq_right hle]; exact hDfrz p.1 (NNReal.coe_le_coe.2 hle)
            rw [hfrz]
            dsimp only [evalHist]; rw [h2]
            rcases eq_or_lt_of_le (bot_le : 0 ≤ min s (cap p.1)) with h0 | hpos
            · rw [← h0]; change D p.1 (0 : ℝ) = _
              rw [hD0]
              have he0 : (fun n => ((Ys p).2 (n, StageLaw.dIdx n 0)).1) = fun _ => 0 := funext fun n => by
                have hlt : ¬ (LawUnique.dyadicTime (n, StageLaw.dIdx n 0) : ℝ≥0∞) < min (s : ℝ≥0∞) (V p) := by
                  rw [show min (s : ℝ≥0∞) (V p) = ((min s (cap p.1) : ℝ≥0) : ℝ≥0∞) by simp [V, ENNReal.coe_min], ← h0]
                  exact ENNReal.not_lt_zero
                dsimp only [Ys, LawUnique.killedHistory]
                rw [if_neg hlt]
                rfl
              change 0 = limUnder atTop fun n => ((Ys p).2 (n, StageLaw.dIdx n 0)).1
              rw [he0, tendsto_const_nhds.limUnder_eq]
            · have hlim_W : Tendsto (fun n => ((Ys p).2 (n, StageLaw.dIdx n (min s (cap p.1)))).1)
                  atTop (𝓝 (W (min s (cap p.1)) p)) := by
                have hcW : Continuous (fun t : ℝ≥0 => W t p) := (hDc p.1).comp NNReal.continuous_coe
                refine ((hcW.tendsto _).comp ((StageLaw.tendsto_dB hpos).mono_right nhdsWithin_le_nhds)).congr fun n => ?_
                have hdt_eq : LawUnique.dyadicTime (n, StageLaw.dIdx n (min s (cap p.1))) =
                    StageLaw.dB n (min s (cap p.1)) := rfl
                have hlt : (LawUnique.dyadicTime (n, StageLaw.dIdx n (min s (cap p.1))) : ℝ≥0∞) < min (s : ℝ≥0∞) (V p) := by
                  rw [show min (s : ℝ≥0∞) (V p) = ((min s (cap p.1) : ℝ≥0) : ℝ≥0∞) by simp [V, ENNReal.coe_min], hdt_eq]
                  exact ENNReal.coe_lt_coe.2 (StageLaw.dB_lt hpos n)
                dsimp only [Ys, LawUnique.killedHistory, Function.comp_def]
                rw [if_pos hlt, hdt_eq]
              rw [hlim_W.limUnder_eq]
          rw [hEq_Ws]
          have hm_eval : Measurable evalHist := by
            refine (StronglyMeasurable.limUnder fun n => Measurable.stronglyMeasurable ?_).measurable
            have hG : Measurable fun q : ((ℕ × ℕ → LawUnique.DrivingValue o.word.left.length o.word.right.length) × ℕ) => (q.1 (n, q.2)).1 :=
              measurable_from_prod_countable_left fun k => measurable_fst.comp (measurable_pi_apply (n, k))
            exact hG.comp (measurable_snd.prodMk ((StageLaw.measurable_dIdx n).comp
              (ENNReal.measurable_toNNReal.comp measurable_fst)))
          exact hm_eval.comp hYs_m
        have heq_s : {p : DiskPair × Ω₀ | (s : ℝ≥0∞) < ⊤ ∧ W s p ∈ A} = (W s) ⁻¹' A := by
          ext p; simp [ENNReal.coe_lt_top]
        rw [heq_s]; exact hW_meas hA
      have hloc_XP := isLocalSet_hull_le_stop hX hXP_gff hRatMem
        (ae_of_all _ fun p => ⟨(hForceReg_all p).2.1.mono fun _ _ => ENNReal.coe_lt_top, hD0 p.1⟩)
        (hRule_ae.mono fun _ h => h.1) hWa_top
        (ae_of_all _ fun p => ⟨(hForceReg_all p).2.1, hD0 p.1⟩)
        hσ'_st hσ'_mono (hRule_ae.mono fun _ h => h.2.2.1) (hRule_ae.mono fun _ h => h.2.2.2) hτ hτV
      have hloc_hP := Coupling.IsLocalSet.add_dist hloc_XP (show IsHarmonicDistOn T₀ QuantumZipper.H from hharm_mean)
      have he : (fun p => XP p + T₀) = hP := funext fun p => sub_add_cancel _ _
      rwa [he] at hloc_hP
    · -- Conditional-law clause at `τ ≤ V`:
      exact condExp_cexp_eq_of_le_stop hX (fun ψ => (measurable_distOn_apply ψ).comp hhP_m)
        hCouplingCharFun (ae_of_all _ hForceReg_all) hσ'_st hσ'_mono
        (hRule_ae.mono fun _ h => h.2.2.1) (hRule_ae.mono fun _ h => h.2.2.2) hτ hτV u hu φ
  -- Step 10: Extend `hSC` to a FULL `IsOptionalHullCoupling` via `Aux54.stoppedHullExtendRStatement hq`!
  have hRegStop : Aux54.IsRegularStop o.word.ρL o.word.ρR P W VL VR V :=
    Aux54.isRegularStop_of_frozen hSC (ae_of_all _ fun p T' hT' t ht => by
      have hT'_eq : T' = cap p.1 := ENNReal.coe_injective hT'
      rw [hT'_eq] at ht ⊢
      exact hDfrz p.1 (NNReal.coe_le_coe.2 ht))
  obtain ⟨Cext, mCext, Kext, hKext, 𝓕', W', VL', VR', B', ζ', hC', hAgree⟩ :=
    Aux54.stoppedHullExtendRStatement hq o.word.xL o.word.xR o.word.ρL o.word.ρR hord
      R hRm hRg P 𝓖 W VL VR B V hP hSC (hRule_ae.mono fun _ h => h.2.1) hRegStop
  letI : MeasurableSpace Cext := mCext
  haveI : IsMarkovKernel Kext := hKext
  let E : Measure ((DiskPair × Ω₀) × Cext) := P ⊗ₘ Kext
  have hE_fst : E.map Prod.fst = P := Measure.fst_compProd P Kext
  -- Step 11: Build the completed coupling `(X', h')` on `E` (as in `N2_3Couple.exists_isCoupledLaw`)
  -- and apply `N2_3.isCoupledLaw_unique` to identify `E.map (X', h') = coupled q o.word`!
  have hE_ev := hC'.1
  let D' : (DiskPair × Ω₀) × Cext → Drive := StageLaw.driveOf o.word W' VL' VR' ζ'
  have hD'_m : Measurable D' := StageLaw.measurable_driveOf hE_ev.2.1 hE_ev.2.2.1 hE_ev.2.2.2.1
  obtain ⟨hEv', hfrz'⟩ := StageLaw.evolves_driveOf hq hE_ev
  have hgood' : ∀ᵐ p ∂E, StageLaw.Good q o.word (fun t => B' t p) (ζ' p) (fun t => W' t p)
      (fun i t => VL' i t p) (fun j t => VR' j t p) := by
    filter_upwards [hE_ev.2.2.2.2, InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE_ev hq]
      with p hp hl
    exact StageLaw.mkDrive_good hp fun x hx hT => by
      obtain ⟨a, b', c, hh, -⟩ := hl x hx hT
      exact ⟨a, b', c, hh⟩
  let X' : (DiskPair × Ω₀) × Cext → Stage := fun p => { toDrive := D' p, η := StageLaw.ctrace (D' p) }
  have hη'_m : Measurable fun p => (X' p).η :=
    N2_3.measurable_ctrace_comp (measurable_pi_iff.2 fun t => (N2_3.measurable_drive_W_at t).comp hD'_m)
      (N2_3.measurable_drive_life.comp hD'_m)
  have hX'_m : Measurable X' := by
    refine StageLaw.measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hD'_m.prodMk (hη'_m.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext p
    exact decide_eq_true (StageLaw.continuous_creg _)
  have hE'' : IsIntegratedSLEEvolution q o.word.xL o.word.xR o.word.ρL o.word.ρR E (InteractingSLE.usualAugmentation 𝓕' E)
      (fun t p => (X' p).W t) (fun i t p => (X' p).toDrive.left o.word i t)
      (fun j t p => (X' p).toDrive.right o.word j t) B' (fun p => (X' p).life) := hEv'.2
  have hX'' := N2_3.isMeasurableKilledDriving_of (w := o.word) hD'_m
  have hC'' : IsOptionalHullCoupling q o.word.xL o.word.xR o.word.ρL o.word.ρR E (InteractingSLE.usualAugmentation 𝓕' E)
      (fun t p => (X' p).W t) (fun i t p => (X' p).toDrive.left o.word i t)
      (fun j t p => (X' p).toDrive.right o.word j t) B' (fun p => (X' p).life) (fun p => h' p.1.1) := by
    refine N2_3.isOptionalHullCoupling_congr hC' hE'' hX'' ?_
    filter_upwards [hgood'] with p hp
    exact ⟨rfl, fun t ht => hp.2.2 t ht⟩
  have hgen' : ∀ᵐ p ∂E, (X' p).generated := by
    have h13 := InteractingSLE.IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace
      (hE := hE'') hq hord
    filter_upwards [h13, hfrz', hE''.2.2.2.2] with p h1 h2 h3
    obtain ⟨-, η₀, hη, hinf⟩ := h1
    exact StageLaw.generated_ctrace hη h2.1 h3.1 hinf
  have hCompleted : CompletedCoupling q o.word E X' (fun p => h' p.1.1) :=
    ⟨hX'_m, ⟨InteractingSLE.usualAugmentation 𝓕' E, B', inferInstance, hC'', hgen'.mono fun _ h => h.1⟩,
      by filter_upwards [hfrz', hgen'] with p h1 h2; exact ⟨h1, h2⟩⟩
  have hE_coupled : E.map (fun p => (X' p, h' p.1.1)) = coupled q o.word := by
    have hLaw1 : IsCoupledLaw q o.word (E.map (fun p => (X' p, h' p.1.1))) :=
      ⟨⟨(DiskPair × Ω₀) × Cext, inferInstance, E⟩, X', fun p => h' p.1.1, hCompleted,
        (hX'_m.prodMk (hh'_m.comp (measurable_fst.comp measurable_fst))).aemeasurable, rfl⟩
    exact N2_3.isCoupledLaw_unique hq hord hLaw1 (N4_1.coupled_spec hq hord)
  let base : (DiskPair × Ω₀) × Cext→DiskPair := fun p=>p.1.1
  have hbase : Measurable base := measurable_fst.comp measurable_fst
  have hbaseLaw : E.map base=Q := by
    rw [show base=Prod.fst∘Prod.fst from rfl,←Measure.map_map measurable_fst measurable_fst,hE_fst,hP_fst]
  refine ⟨_,inferInstance,E,base,X',hbase,hbaseLaw,hX'_m,hE_coupled,?_⟩
  filter_upwards [hgood',hAgree,hgen',hfrz'] with p hgp hag hg hfrz
  refine ⟨hg,hfrz.1,hag.1,fun t ht=>?_⟩
  have ht_life : (t:ℝ≥0∞)<ζ' p := (ENNReal.coe_lt_coe.2 ht).trans_le hag.1
  exact ((hgp.2.2 t ht_life).1).trans (hag.2 t (ENNReal.coe_le_coe.2 ht.le) ht_life).1
end IGBlueprint.Lib.N24_1
