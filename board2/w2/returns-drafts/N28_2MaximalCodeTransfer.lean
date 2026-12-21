import IGBlueprint.Lib.N28_2LocalCodeConsistency
import IGBlueprint.Lib.N28_2ProjectiveTransfer

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N22_1 N25_2 N20_0 N21_2

/-- The full conditional exit-code kernel, fixed in a reference
proper domain, is the same kernel in any other proper domain with
an absolutely continuous retained field law in the common window.
This is the countable prelanding form of local absolute uniqueness. -/
theorem maximal_trial_code_transfer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField}
    (hh : IsNormalizedWPGFF h P) {p : Seed} (hp : p.good) (hq : p.q<4)
    {C U V : Window} (hC : Exhausts C (exhauster C)) (hCU : C≤U) (hCV : C≤V)
    {m m' : ℂ→ℝ} (hU : properData U m) (hV : properData V m')
    (hUnique : ∀ n,∀ S S' : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p (exhauster C n) S →
      AbsoluteExitLaw p (exhauster C n) S' → S.map Prod.snd=(P.prod volume).map (model 1 h) →
      S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S')
    (hAC : (gffLaw V m').map (restrictDist C)≪(gffLaw U m).map (restrictDist C)) :
    let μ := maximal p U m
    let ν := maximal p V m'
    let F := fun x : MaxPair U=>localTrialCode U C x.1
    let G := fun x : MaxPair V=>localTrialCode V C x.1
    let L := condDistrib F (fun x=>restrictDist C x.2) μ
    Given ν Prod.snd G (L.comap (restrictDist C) (measurable_restrictDist C)) := by
  intro μ ν F G L
  have hMax := maximal_reference_law hp hU
  have hMax' := maximal_reference_law hp hV
  letI : IsProbabilityMeasure μ := hMax.1.1
  letI : IsProbabilityMeasure ν := hMax'.1.1
  have hE := Classical.epsilon_spec (n22_1 p U m hp hU).2.1
  have hE' := Classical.epsilon_spec (n22_1 p V m' hp hV).2.1
  let A := fun x : MaxPair U=>restrictDist C x.2
  let B := fun x : MaxPair V=>restrictDist C x.2
  have hA : Measurable A := (measurable_restrictDist C).comp measurable_snd
  have hB : Measurable B := (measurable_restrictDist C).comp measurable_snd
  have hF : Measurable F := (measurable_localTrialCode U C).comp measurable_fst
  have hG : Measurable G := (measurable_localTrialCode V C).comp measurable_fst
  have hAC' : ν.map B≪μ.map A := by
    change ν.map (restrictDist C∘Prod.snd)≪μ.map (restrictDist C∘Prod.snd)
    rw [←Measure.map_map (measurable_restrictDist C) measurable_snd,
      ←Measure.map_map (measurable_restrictDist C) measurable_snd,hMax'.2.1,hMax.2.1]
    exact hAC
  have hVU (n : ℕ) : exitWindow (exhauster C n) U := ⟨(hC.1 n).1.1,(hC.1 n).1.2.1,
    (hC.1 n).1.2.2.1,(hC.1 n).1.2.2.2.trans hCU⟩
  have hVV (n : ℕ) : exitWindow (exhauster C n) V := ⟨(hC.1 n).1.1,(hC.1 n).1.2.1,
    (hC.1 n).1.2.2.1,(hC.1 n).1.2.2.2.trans hCV⟩
  have hK (n : ℕ) : ∃ K : Kernel (Fld C) PlaneCode,∃ _ : IsMarkovKernel K,
      Given μ A (fun x=>F x n) K ∧ Given ν B (fun x=>G x n) K := by
    obtain ⟨K,hK,hRead⟩ := maximal_local_exit_read hh hp (hC.1 n).1 (hUnique n)
    letI := hK
    refine ⟨K,hK,?_ ,?_⟩
    · exact RMk.given_congr (hRead U m hU hCU (hVU n)).1 EventuallyEq.rfl
        (hMax.2.2.mono fun x hx=>(congrFun (localTrialCode_eq hx) n).symm)
    · exact RMk.given_congr (hRead V m' hV hCV (hVV n)).1 EventuallyEq.rfl
        (hMax'.2.2.mono fun x hx=>(congrFun (localTrialCode_eq hx) n).symm)
  choose K hK hReads using hK
  letI (n : ℕ) : IsMarkovKernel (K n) := hK n
  have hCons (i j : ℕ) (hij : i≤j) : ∀ᵐ x∂μ,F x i=trialClip C i j (F x j) := by
    filter_upwards [ae_maximal_geometry hp hq hU,hMax.2.2] with x hx hy
    exact localTrialCode_consistent hE hC hCU hx.1 (fun n=>(hx.2 n).1) hy hij
  have hCons' (i j : ℕ) (hij : i≤j) : ∀ᵐ x∂ν,G x i=trialClip C i j (G x j) := by
    filter_upwards [ae_maximal_geometry hp hq hV,hMax'.2.2] with x hx hy
    exact localTrialCode_consistent hE' hC hCV hx.1 (fun n=>(hx.2 n).1) hy hij
  have hL : Given ν B G L := projective_conditional_transfer hA hB hF hG hAC'
    (trialClip C) (measurable_trialClip C) hCons hCons' K (fun n=>(hReads n).1) (fun n=>(hReads n).2)
  let M := condDistrib G B ν
  have hM : Given ν B G M := given_condDistrib hB.aemeasurable hG.aemeasurable
  have hEq := given_kernel_unique hM hL
  have hFull := maximal_trial_code_locality hh hp hq hC hCV hV hUnique
  refine ⟨measurable_snd.aemeasurable,hG.aemeasurable,(L.comap (restrictDist C) (measurable_restrictDist C)).measurable.aemeasurable,
    ae_of_all _ fun _=>inferInstance,?_⟩
  intro S D hS hD
  rw [hFull.2.2.2.2 S D hS hD]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hEq] with x hx
  change M (B x) D=L (B x) D
  rw [hx]

end IGBlueprint.Lib.N28_2
