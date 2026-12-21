import IGBlueprint.Lib.N3_2RootForceData
import InteractingSLE.Spec.Exist.TransferHull
import InteractingSLE.Spec.Coupling.Assembly11

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open scoped Classical
open IGBlueprint InteractingSLE Coupling Exist

/-- The completed killed-driving observations do not change when both
nonempty force lists consist of coincident copies of their first
coordinate. The maps between the actual two record spaces are Borel. -/
theorem driving_filtration_coincident {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {nL nR : ℕ} {W : ℝ≥0→Ω→ℝ} {ζ : Ω→ℝ≥0∞}
    {VL : Fin (nL+1)→ℝ≥0→Ω→ℝ} {VR : Fin (nR+1)→ℝ≥0→Ω→ℝ}
    (hX : IsMeasurableKilledDriving W VL VR ζ)
    (hX' : IsMeasurableKilledDriving W (fun _ : Fin 1=>VL 0) (fun _ : Fin 1=>VR 0) ζ)
    (hCoin : ∀ᵐ ω∂P,∀ t : ℝ≥0, (t:ℝ≥0∞)<ζ ω→(∀ i,VL i t ω=VL 0 t ω) ∧ (∀ j,VR j t ω=VR 0 t ω)) :
    drivingFiltration P hX=drivingFiltration P hX' := by
  let e : (ℝ×(Fin 1→ℝ)×(Fin 1→ℝ))→(ℝ×(Fin (nL+1)→ℝ)×(Fin (nR+1)→ℝ)) :=
    fun p=>(p.1,fun _=>p.2.1 0,fun _=>p.2.2 0)
  let d : (ℝ×(Fin (nL+1)→ℝ)×(Fin (nR+1)→ℝ))→(ℝ×(Fin 1→ℝ)×(Fin 1→ℝ)) :=
    fun p=>(p.1,fun _=>p.2.1 0,fun _=>p.2.2 0)
  have he : Measurable e := measurable_fst.prodMk
    ((measurable_pi_iff.2 fun _=>(measurable_pi_apply 0).comp measurable_snd.fst).prodMk
      (measurable_pi_iff.2 fun _=>(measurable_pi_apply 0).comp measurable_snd.snd))
  have hd : Measurable d := measurable_fst.prodMk
    ((measurable_pi_iff.2 fun _=>(measurable_pi_apply 0).comp measurable_snd.fst).prodMk
      (measurable_pi_iff.2 fun _=>(measurable_pi_apply 0).comp measurable_snd.snd))
  apply usualAugmentation_eq_of_le_nullAugmented
  · intro t
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨r,hr,A,hA,rfl⟩
    apply measurableSet_nullAugmented_of_ae_eq (hX r A hA)
      (MeasurableSpace.measurableSet_generateFrom ⟨r,hr,e ⁻¹' A,he hA,rfl⟩)
    filter_upwards [hCoin] with ω hω
    change ((r:ℝ≥0∞)<ζ ω ∧ (W r ω,fun i=>VL i r ω,fun j=>VR j r ω)∈A)=
      ((r:ℝ≥0∞)<ζ ω ∧ e (W r ω,fun _ : Fin 1=>VL 0 r ω,fun _ : Fin 1=>VR 0 r ω)∈A)
    by_cases h : (r:ℝ≥0∞)<ζ ω
    · obtain ⟨hL,hR⟩ := hω r h
      simp [h,e,hL,hR]
    · simp [h]
  · intro t
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨r,hr,A,hA,rfl⟩
    exact (Ito.le_nullAugmented (killedDrivingFiltration hX) P t) _
      (MeasurableSpace.measurableSet_generateFrom ⟨r,hr,d ⁻¹' A,hd hA,rfl⟩)

/-- Merger of a duplicate left root preserves the actual optional
hull coupling and its absolute field, including all stopped
characteristics in the unchanged completed driving filtration. -/
theorem merge_left_root_coupling {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ a b c : ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    {W B : ℝ≥0→Ω→ℝ} {ζ : Ω→ℝ≥0∞}
    {VL : Fin 2→ℝ≥0→Ω→ℝ} {VR : Fin 1→ℝ≥0→Ω→ℝ} {F : Ω→HField}
    (hC : IsOptionalHullCoupling κ (fun _ : Fin 2=>0) (fun _ : Fin 1=>0)
      (![a,b] : Fin 2→ℝ) (fun _ : Fin 1=>c) P 𝓕 W VL VR B ζ F)
    (hTop : ∀ᵐ ω∂P,ζ ω=⊤) :
    IsOptionalHullCoupling κ (fun _ : Fin 1=>0) (fun _ : Fin 1=>0)
      (fun _ : Fin 1=>a+b) (fun _ : Fin 1=>c) P 𝓕 W (fun _ : Fin 1=>VL 0) VR B ζ F := by
  have hE := Zhan.IsIntegratedSLEEvolution.mergeAdjL (0 : Fin 1) rfl hC.1 hTop
  have hE' : IsIntegratedSLEEvolution κ (fun _ : Fin 1=>0) (fun _ : Fin 1=>0)
      (fun _ : Fin 1=>a+b) (fun _ : Fin 1=>c) P 𝓕 W (fun _ : Fin 1=>VL 0) VR B ζ := by
    convert hE using 1
    · funext i
      fin_cases i
      simp [Zhan.mergeAdj]
    · funext i
      fin_cases i
      rfl
  have hCoin : ∀ᵐ ω∂P,∀ t : ℝ≥0,(t:ℝ≥0∞)<ζ ω→(∀ i,VL i t ω=VL 0 t ω) ∧ (∀ j,VR j t ω=VR 0 t ω) := by
    filter_upwards [hC.1.ae_isIntegratedSLEPath] with ω hω t ht
    exact ⟨fun i=>hω.vL_eq_of_xL_eq ht rfl,fun j=>hω.vR_eq_of_xR_eq ht rfl⟩
  refine ⟨hE',hC.2.1,?_ ,?_⟩
  · intro u hu
    apply hC.2.2.1 u
    rwa [coincident_left_force_data,coincident_left_jump_set]
  · obtain ⟨hX,hLaw⟩ := hC.2.2.2
    have hX' := hE'.isMeasurableKilledDriving
    have hVR : (fun _ : Fin 1=>VR 0)=VR := by
      funext i
      rw [Subsingleton.elim i 0]
    have hX'' : IsMeasurableKilledDriving W (fun _ : Fin 1=>VL 0) (fun _ : Fin 1=>VR 0) ζ :=
      hVR.symm ▸ hX'
    have hEq := driving_filtration_coincident hX hX'' hCoin
    have hEq' : drivingFiltration P hX=drivingFiltration P hX' := by
      convert hEq using 1
    refine ⟨hX',fun τ hτ hτζ=>?_⟩
    let hτ' : IsStoppingTime (drivingFiltration P hX) τ := hEq'.symm ▸ hτ
    obtain ⟨hloc,hChar⟩ := hLaw τ hτ' hτζ
    refine ⟨hloc,fun u hu φ=>?_⟩
    let t (ω : Ω) := (τ ω).untopD 0
    let E := {ω|VL 0 (t ω) ω=VL 1 (t ω) ω}
    have hGood : ∀ᵐ ω∂P,ω∈E := by
      filter_upwards [hCoin,hτζ] with ω hc ht
      have ht' : ((t ω:ℝ≥0):ℝ≥0∞)<ζ ω := by
        obtain ⟨q,hq⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt ht)
        simpa [t,←hq] using ht
      exact (hc (t ω) ht').1 1 |>.symm
    let u₀ (ω : Ω) := if ω∈E then u ω else MartChar.meanExt κ (![a,b] : Fin 2→ℝ) (fun _ : Fin 1=>c)
      (W (t ω) ω) (fun i=>VL i (t ω) ω) (fun j=>VR j (t ω) ω)
    have hU (ω : Ω) : IsBoundedHarmonicExtension
        (forceBoundaryData κ (![a,b] : Fin 2→ℝ) (fun _ : Fin 1=>c)
          (fun i=>VL i (t ω) ω-W (t ω) ω) (fun j=>VR j (t ω) ω-W (t ω) ω))
        (forceJumpSet (fun i=>VL i (t ω) ω-W (t ω) ω) (fun j=>VR j (t ω) ω-W (t ω) ω)) (u₀ ω) := by
      by_cases he : ω∈E
      · have hvl : (fun i : Fin 2=>VL i (t ω) ω-W (t ω) ω)=fun _=>VL 0 (t ω) ω-W (t ω) ω := by
          funext i
          fin_cases i
          · rfl
          · rw [show VL 0 (t ω) ω=VL 1 (t ω) ω from he]
        have hvr : (fun i : Fin 1=>VR i (t ω) ω-W (t ω) ω)=fun _=>VR 0 (t ω) ω-W (t ω) ω := by
          funext i
          fin_cases i
          rfl
        rw [hvl,hvr,coincident_left_force_data,coincident_left_jump_set,u₀,if_pos he]
        simpa only [t,hvr] using hu ω
      · rw [u₀,if_neg he]
        exact MartChar.isBoundedHarmonicExtension_meanExt κ _ _ _ _ _
    have heq : hτ'.measurableSpace=hτ.measurableSpace :=
      Exist.measurableSpace_congr hEq' hτ' hτ
    filter_upwards [hChar u₀ hU φ,hGood] with ω hω he hs
    rw [←heq]
    simpa only [u₀,if_pos he] using hω hs

end IGBlueprint.Lib.N3_2
