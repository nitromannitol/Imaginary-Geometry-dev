import IGBlueprint.Lib.N3_2ActualColumnAdapted
import IGBlueprint.Lib.N3_2RetargetAdapted

set_option autoImplicit false
noncomputable section
open Complex Set Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- The actual finite-target corner reads are adapted at every
alive time, including the zero seed. Each physical fixed mark
uses the native frozen-map forward solution, and the own mark
uses the actual reflected map at the progressively known force. -/
theorem actual_corner_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {k ρ p : ℝ}
    {w B : ℝ≥0→Ω→ℝ} {vR : Fin 2→ℝ≥0→Ω→ℝ} {ζ : Ω→ℝ≥0∞}
    (hP : A1Marg.IsRegMarginal k (Fin.elim0 : Fin 0→ℝ) ![0,p]
      Fin.elim0 ![ρ,k-6-ρ] P 𝓕 w Fin.elim0 vR B ζ)
    {S : Ω→ℝ≥0} (hS : IsStoppingTime 𝓕 fun ω=>(S ω:WithTop ℝ≥0))
    {H₁ H₂ : Set ℂ} {δ q dd Tm T : ℝ} {W₂ V₂ : ℝ→ℝ}
    (hV₂ : IsSeedCoordinate W₂ V₂ T) {y : ℝ} (hy : y∈Ioc 0 T)
    (hsetup : ∀ ω,OneSeedViewSetup H₁ H₂ δ p q dd Tm
      (A1Ref.stopDrv (Strip.extPath (w · ω)) (S ω)) W₂ (S ω) T)
    (hV₁ : ∀ ω,IsSeedCoordinate (A1Ref.stopDrv (Strip.extPath (w · ω)) (S ω))
      (Strip.extPath (vR 0 · ω)) (S ω)) :
    let W := fun ω=>A1Ref.stopDrv (Strip.extPath (w · ω)) (S ω)
    let V := fun ω=>Strip.extPath (vR 0 · ω)
    let U := fun ω=>sSelW (W ω) W₂ (fun _ : Unit=>(S ω:ℝ)) (fun _ : Unit=>T) y
    let a := fun ω=>sSelA (W ω) W₂ (fun _ : Unit=>(S ω:ℝ)) (fun _ : Unit=>T) y
    let c ω t := intermediateCornerAt (W ω) (U ω) (a ω) (V ω) (frzChart W₂ y) (V₂ y) (W₂ y) t
    ∀ u : ℝ≥0,(∀ j,Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>frzA (W ω) (U ω) (a ω) (frzChart W₂ y) j u)) ∧
      Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>(c ω u).B) ∧
      Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>(c ω u).C) ∧
      Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>(c ω u).O) := by
  intro W V U a c u
  let G := {ω|u≤S ω}
  let X (t : ℝ≥0) (ω : Ω) := W ω t
  have hXm (t : ℝ≥0) : Measurable[𝓕 t] (X t) := A1Common.measurable_stopDrv_of_progressive hP.progW hS t
  have hXc (ω : Ω) : Continuous (X · ω) := (hsetup ω).cont₁.comp NNReal.continuous_coe
  have hW (ω : Ω) : W ω=Ito.rpath (X · ω) := by
    funext t
    rcases le_or_gt 0 t with ht|ht
    · simp [X,Ito.rpath,Real.coe_toNNReal t ht]
    · simp [W,X,Ito.rpath,A1Ref.stopDrv,Strip.extPath,Real.toNNReal_of_nonpos ht.le,
        max_eq_left ht.le,min_eq_left (S ω).coe_nonneg]
  have hG := A1Common.measurableSet_le_stop hS u
  have hown (ω : Ω) (_ : ω∈G) : OwnData (W ω) (fwdHull W₂ y) (frzChart W₂ y) (S ω) (a ω) (U ω) :=
    ((hsetup ω).sOwn (Ioc_subset_Icc_self hy)).1
  have hsol (ω : Ω) (hω : ω∈G) :
      (∃ v,IsForwardSol (U ω) (V₂ y:ℂ) (a ω (S ω)) v) ∧
      (∃ v,IsForwardSol (U ω) (W₂ y:ℂ) (a ω (S ω)) v) := by
    obtain ⟨hs,v₀,hv₀⟩ := (hsetup ω).sOwn (Ioc_subset_Icc_self hy)
    obtain ⟨r,r',hr,hr',hcl,hcl'⟩ := (hsetup ω).both_seed_clearances (hV₁ ω) hV₂
    obtain ⟨v,hv,-⟩ := second_seed_access_value_deriv hs (fun t ht=>((hsetup ω).tOwn ht).1)
      (Ioc_subset_Icc_self hy) hr'
      (fun t ht=>hcl' t ht y (Ioc_subset_Icc_self hy) (V₂ y-W₂ 0) right_mem_uIcc)
    exact ⟨⟨v,hv⟩,⟨v₀,hv₀⟩⟩
  have hVm : Measurable[𝓕 u] (G.indicator fun ω=>V ω u) := by
    simpa [G,V,Strip.extPath] using A1Common.measurable_mask_of_progressive (hP.progVR 0) hS u
  have hclear (ω : Ω) (hω : ω∈G) : ∃ r>0,Disjoint (ball (V ω u:ℂ) r) (imgHull (W ω) (fwdHull W₂ y) u) := by
    obtain ⟨r,r',hr,hr',hcl,hcl'⟩ := (hsetup ω).both_seed_clearances (hV₁ ω) hV₂
    exact ⟨r,hr,hcl u ⟨u.coe_nonneg,NNReal.coe_le_coe.2 hω⟩ y (Ioc_subset_Icc_self hy) (V ω u) right_mem_uIcc⟩
  letI : MeasurableSpace Ω := 𝓕 u
  have hM := frzMeas_of_adaptedX hXm hXc hW hG hown
    (show (u:ℝ)∈Icc 0 (u:ℝ) from ⟨u.coe_nonneg,le_rfl⟩)
    (fun ω hω=>⟨u.coe_nonneg,NNReal.coe_le_coe.2 hω⟩)
  refine ⟨fun j=>hM.measurable_frzA j,?_,hM.measurable_frzImg (fun ω hω=>(hsol ω hω).1),
    hM.measurable_frzImg (fun ω hω=>(hsol ω hω).2)⟩
  have h' := hM.measurable_iterDeriv_ownExt_at 0 hVm hclear
  apply (Complex.continuous_re.measurable.comp h').congr
  intro ω
  by_cases hω : ω∈G <;> simp [c,intermediateCornerAt,hω]

end IGBlueprint.Lib.N3_2
