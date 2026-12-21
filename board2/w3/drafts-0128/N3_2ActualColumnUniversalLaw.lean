import IGBlueprint.Lib.N3_2ActualColumnRetarget
import IGBlueprint.Lib.N3_2ActualColumnInitialGap
import IGBlueprint.Lib.N3_2ActualCapacityForce
import IGBlueprint.Lib.N3_2IntermediateDriverRead

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper Girsanov InteractingSLE.Zhan.Retarget

/-- The actual tilted finite-target column driver agrees with the
universal intermediate Brownian-driven path on its literal stopped
physical capacity interval, with deterministic frozen second gap. -/
theorem actual_column_universal_driver {Ω : Type} {mΩ : MeasurableSpace Ω}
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
    let d := (V₂ y-(frzChart W₂ y 0).re)/(W₂ y-V₂ y)
    0<d ∧ ∃ 𝓘 : Filtration ℝ≥0 mΩ,∃ Bh : ℝ≥0→Ω→ℝ,∃ hBc' : ∀ ω,Continuous (Bh · ω),
      IsFilteredBrownianReal 𝓘 Bh P' ∧
      ∀ᵐ ω∂P',
        let z := gapSolve k ρ d (BesselHit.toC Bh hBc' ω)
        GapGlobalRelation k ρ d z ∧
          ∀ t∈Icc 0 (clk (v ω) (S ω)),
            A' ω (invClk (v ω) t)=gapDriver z t.toNNReal := by
  intro W V Q U a c α β A' B' C' v M P' d
  have hInitial (ω : Ω) := actual_column_initial_gap (hsetup ω) h0 (hV₁ ω) hV₂ (hord₁ ω) hord₂ hsep₂ hy
  have hd : 0<d := (hInitial (Classical.choice (inferInstance : Nonempty Ω))).1
  obtain ⟨𝓘,Bh,hBh,hBhc,hGap⟩ := actual_protected_column_retarget hk hk4 hρ hP hBc
    hS hSζ hremote hSN h0 hV₂ hord₂ hsep₂ hy hsetup hV₁ hord₁ hsep₁
  refine ⟨hd,𝓘,Bh,hBhc,hBh,?_⟩
  filter_upwards [hGap,ae_gapSolve_of_brownian hBh hBhc hk hk4 hρ hd] with ω hGapω ⟨hBmatch,hRel⟩
  let z := gapSolve k ρ d (BesselHit.toC Bh hBhc ω)
  change z.1=BesselHit.toC Bh hBhc ω at hBmatch
  have hpath := actual_retarget_mark_rates (hsetup ω) h0 (hV₁ ω) hV₂ (hord₁ ω) hord₂ (hsep₁ ω) hsep₂ hy
  have hEntrance := actual_retarget_entrance hk hk4 hρ (hsetup ω) h0 (hV₁ ω) hV₂ (hord₁ ω) hord₂ (hsep₁ ω) hsep₂ hy
  have hv : IsRate (v ω) (S ω) := hpath.1
  have hT := hv.clk_nonneg ⟨(S ω).coe_nonneg,le_rfl⟩
  have hi0 : invClk (v ω) 0=0 := by rw [←clk_zero (v ω),hv.invClk_clk ⟨le_rfl,(S ω).coe_nonneg⟩]
  have hGap' : IntermediateGapOn k ρ (clk (v ω) (S ω)) (fun t=>z.1 t.toNNReal)
      (fun t=>B' ω (invClk (v ω) t)-A' ω (invClk (v ω) t))
      (fun t=>C' ω (invClk (v ω) t)-B' ω (invClk (v ω) t)) := by
    rw [hBmatch]
    exact hGapω
  have hForces := force_integral_in_capacity hv hEntrance.2.2.2.2.2.2.1
  have hA0 : A' ω 0=0 := hEntrance.1
  have hB0 : B' ω 0=0 := hEntrance.2.1
  have hC0 : C' ω 0=d := (hInitial ω).2
  refine ⟨hRel,gapDriver_eq_actual_prefix hk hk4 hρ hT hRel hGap' ?_ ?_ ?_ (fun t _=>rfl) hForces⟩
  · rw [hi0,hA0,hB0,sub_self]
  · rw [hi0,hB0,hC0,sub_zero]
  · rw [hi0,hB0]

end IGBlueprint.Lib.N3_2
