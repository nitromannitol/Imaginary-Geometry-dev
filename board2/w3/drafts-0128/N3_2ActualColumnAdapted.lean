import IGBlueprint.Lib.N3_2ActualColumnDrift
import IGBlueprint.Lib.N3_2OriginalForceRead

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- Actual finite-target right marginal log-field jets, masked at
any strictly positive protected time. All force and derivative
inputs come from the original progressively measurable marginal. -/
theorem actual_column_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {k ρ p : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {w B : ℝ≥0→Ω→ℝ} {vR : Fin 2→ℝ≥0→Ω→ℝ} {ζ : Ω→ℝ≥0∞}
    (hP : A1Marg.IsRegMarginal k (Fin.elim0 : Fin 0→ℝ) ![0,p]
      Fin.elim0 ![ρ,k-6-ρ] P 𝓕 w Fin.elim0 vR B ζ)
    {S : Ω→ℝ≥0} (hS : IsStoppingTime 𝓕 fun ω=>(S ω:WithTop ℝ≥0))
    (hSζ : ∀ ω,(S ω:ℝ≥0∞)<ζ ω)
    (hremote : ∀ ω t,t≤S ω→vR 1 t ω≠w t ω)
    {H₁ H₂ : Set ℂ} {δ q dd Tm T : ℝ} {W₂ V₂ : ℝ→ℝ}
    (h0 : ((0:ℝ):ℂ)∈closure H₁)
    (hV₂ : IsSeedCoordinate W₂ V₂ T)
    (hord₂ : ∀ t∈Icc 0 T,V₂ t≤W₂ t)
    {y : ℝ} (hy : y∈Ioc 0 T) (hgap₂ : V₂ y<W₂ y)
    (hsetup : ∀ ω,OneSeedViewSetup H₁ H₂ δ p q dd Tm
      (A1Ref.stopDrv (Strip.extPath (w · ω)) (S ω)) W₂ (S ω) T)
    (hV₁ : ∀ ω,IsSeedCoordinate (A1Ref.stopDrv (Strip.extPath (w · ω)) (S ω))
      (Strip.extPath (vR 0 · ω)) (S ω))
    (hord₁ : ∀ ω t,t∈Icc (0:ℝ) (S ω)→A1Ref.stopDrv (Strip.extPath (w · ω)) (S ω) t≤vR 0 t.toNNReal ω)
    (hsep₁ : ∀ ω t,t∈Ioc (0:ℝ) (S ω)→A1Ref.stopDrv (Strip.extPath (w · ω)) (S ω) t<vR 0 t.toNNReal ω)
    {u : ℝ≥0} (hu : 0<u) :
    let W := fun ω=>A1Ref.stopDrv (Strip.extPath (w · ω)) (S ω)
    let V := fun ω=>Strip.extPath (vR 0 · ω)
    let Q := fun ω=>originalTargetRead (W ω) p
    let J := fun ω t=>(deriv (fwdMap (W ω) t) p).re
    let U := fun ω=>sSelW (W ω) W₂ (fun _ : Unit=>(S ω:ℝ)) (fun _ : Unit=>T) y
    let a := fun ω=>sSelA (W ω) W₂ (fun _ : Unit=>(S ω:ℝ)) (fun _ : Unit=>T) y
    let L := fun ω=>actualFrozenLogField k ρ (W ω) (U ω) (a ω) (V ω) (Q ω) (J ω)
      (frzChart W₂ y) (V₂ y) (W₂ y)
    Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>(L ω).val u (W ω u)) ∧
    Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>(L ω).dx u (W ω u)) ∧
    Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>(L ω).dxx u (W ω u)) := by
  intro W V Q J U a L
  let G := {ω|u≤S ω}
  let X (t : ℝ≥0) (ω : Ω) := W ω t
  have hXm (t : ℝ≥0) : Measurable[𝓕 t] (X t) :=
    A1Common.measurable_stopDrv_of_progressive hP.progW hS t
  have hXc (ω : Ω) : Continuous (X · ω) :=
    (hsetup ω).cont₁.comp NNReal.continuous_coe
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
  have hRead (ω : Ω) :
      (∀ t∈Icc (0:ℝ) (S ω),Q ω t=Strip.extPath (vR 1 · ω) t) ∧
      ∀ t∈Icc (0:ℝ) (S ω),J ω t=Real.exp (-∫ s in (0:ℝ)..t,
        2/(vR 1 s.toNNReal ω-w s.toNNReal ω)^2) := by
    obtain ⟨-, -, -, hw, -, hv, -, -, -, -, -, -, -, -, hveq, -⟩ := hP.path ω
    exact original_force_read_before_stop hw (hv 1)
      (fun t ht=>by simpa using hveq t ht 1) (hSζ ω) (hremote ω)
  have hVm : Measurable[𝓕 u] (G.indicator fun ω=>V ω u) := by
    simpa [G,V,Strip.extPath] using A1Common.measurable_mask_of_progressive (hP.progVR 0) hS u
  have hQm : Measurable[𝓕 u] (G.indicator fun ω=>Q ω u) :=
    A1Common.measurable_mask_congr
      (fun ω hω=>by simpa [Strip.extPath] using (hRead ω).1 u ⟨u.coe_nonneg,NNReal.coe_le_coe.2 hω⟩)
      (A1Common.measurable_mask_of_progressive (hP.progVR 1) hS u)
  have hJm : Measurable[𝓕 u] (G.indicator fun ω=>J ω u) :=
    A1Asm.measurable_mask_of_exp_integral (hP.progVR 1) hP.progW hS
      (fun ω hω=>(hRead ω).2 u ⟨u.coe_nonneg,NNReal.coe_le_coe.2 hω⟩)
  have hclear (ω : Ω) (hω : ω∈G) :
      ∃ r>0,Disjoint (ball (V ω u:ℂ) r) (imgHull (W ω) (fwdHull W₂ y) u) := by
    obtain ⟨r,r',hr,hr',hcl,hcl'⟩ := (hsetup ω).both_seed_clearances (hV₁ ω) hV₂
    exact ⟨r,hr,hcl u ⟨u.coe_nonneg,NNReal.coe_le_coe.2 hω⟩ y (Ioc_subset_Icc_self hy) (V ω u) right_mem_uIcc⟩
  have hSafe (ω : Ω) (hω : ω∈G) :
      Fin.append (intermediateFixedParameter (W ω) (U ω) (a ω) (V ω) (Q ω) (J ω)
        (frzChart W₂ y) (V₂ y) (W₂ y) u)
        ![frzA (W ω) (U ω) (a ω) (frzChart W₂ y) 0 u,
          frzA (W ω) (U ω) (a ω) (frzChart W₂ y) 1 u,W ω u]∈safeRawLog := by
    have hsu : (u:ℝ)∈Ioc (0:ℝ) (S ω) := ⟨by exact_mod_cast hu,NNReal.coe_le_coe.2 hω⟩
    have hg₁ : 0<|W ω u-V ω u| := abs_pos.2 (sub_ne_zero.2 (hsep₁ ω u hsu).ne)
    have hg₂ : 0<|W₂ y-V₂ y| := abs_pos.2 (sub_ne_zero.2 hgap₂.ne')
    obtain ⟨d,hd,M,hraw⟩ := exists_protected_column_raw_band (Tm:=Tm) (hsetup ω).pp h0 hg₁ hg₂
    exact rawSafeBand_subset hd (hraw (hsetup ω) (hV₁ ω) hV₂ (hord₁ ω) hord₂ u
      (Ioc_subset_Icc_self hsu) y hy le_rfl le_rfl)
  exact actual_frozen_log_adapted hXm hXc hW hG hown
    (fun ω hω=>NNReal.coe_le_coe.2 hω) (fun ω hω=>(hsol ω hω).1)
    (fun ω hω=>(hsol ω hω).2) hVm hQm hJm hclear hk hk4 hρ hSafe

end IGBlueprint.Lib.N3_2
