import IGBlueprint.Lib.ExtYuLife
import IGBlueprint.Lib.FlowLineLaw
import IGBlueprint.Lib.StageLaw

/-!
# The law of a random driven curve with the coupling clause of a word

`law_of_charFun`: a random driven curve whose driver and geometric force coordinates satisfy the
conditional-law clause of a force word (deterministic marks, all side partial sums above `-2`) has
infinite capacity lifetime almost surely, and the path of its driver has the chordal law of the word.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (H)
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE InteractingSLE.Sec7 InteractingSLE.Sec7.PocketMartLife
open MartChar PocketTraversal PhaseSel Lemma71C PocketWordLife Coupling
open IGBlueprint.Lib.StageLaw IGBlueprint.Lib.N61_1

/-- The conditional law on a set of full measure pushes to the measure itself. -/
theorem map_condSub {Ω X : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Set Ω} (hG : MeasurableSet G) (h1 : P G = 1) {F : Ω → X}
    (hF : AEMeasurable (fun ω : G => F ω) (condSub P G)) :
    AEMeasurable F P ∧ (condSub P G).map (fun ω : G => F ω) = P.map F := by
  have e : condSub P G = P.comap Subtype.val := by rw [condSub, h1, inv_one, one_smul]
  have hm : (P.comap (Subtype.val : G → Ω)).map Subtype.val = P := by
    rw [map_comap_subtype_coe hG]
    exact Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff_prob_eq_one hG).2 h1)
  rw [e] at hF ⊢
  have hF' : AEMeasurable F P := by
    rw [← hm]
    exact (MeasurableEmbedding.subtype_coe hG).aemeasurable_map_iff.2 hF
  refine ⟨hF', ?_⟩
  conv_rhs => rw [← hm]
  rw [AEMeasurable.map_map_of_aemeasurable (by rw [hm]; exact hF') measurable_subtype_coe.aemeasurable]
  rfl

/-- The path of the driver of an evolution is almost everywhere measurable. -/
theorem aemeasurable_drvPath {q : ℝ} (hq : 0 < q) {w : Word} {Ω : Type}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : InteractingSLE.IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ) :
    AEMeasurable (fun ω => FlowLineLaw.drvPath (fun t => W t ω) (ζ ω)) P := by
  obtain ⟨hev, -⟩ := evolves_driveOf (w := w) hq hE
  have hk := measurable_pathOf.comp_aemeasurable (N2_1.aemeasurable_killed hq hev)
  exact hk

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {nL nR : ℕ}

/-- **The law of a random driven curve with the coupling clause of a word.** -/
theorem law_of_charFun [IsProbabilityMeasure P] [𝓕.IsRightContinuous] {k : ℝ} (hk : 0 < k)
    {ρL : Fin (nL + 1) → ℝ} {ρR : Fin (nR + 1) → ℝ}
    (hsL : ∀ m : Fin (nL + 1), -2 < ∑ i ∈ Finset.univ.filter (fun i => i ≤ m), ρL i)
    (hsR : ∀ m : Fin (nR + 1), -2 < ∑ i ∈ Finset.univ.filter (fun i => i ≤ m), ρR i)
    {xL : Fin (nL + 1) → ℝ} {xR : Fin (nR + 1) → ℝ} (hL0 : xL 0 = 0) (hR0 : xR 0 = 0)
    (hxL : Antitone xL) (hxR : Monotone xR)
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[𝓕 0] s)
    {γ : Ω → ℝ → ℂ} (hγ : ∀ ω, IsDrivenCurve (γ ω))
    (hunb : ∀ ω (M : ℝ), ∃ u, 0 ≤ u ∧ γ ω u ∈ H ∧ M < ‖γ ω u‖) (hpre : IsPrefixAdapted 𝓕 γ)
    {X : Ω → DistOn upperHalfPlaneOpens}
    (hint : ∀ φ : TestOn upperHalfPlaneOpens, Integrable (fun ω => X ω φ) P)
    (hcf : MartMeans.IsCouplingCharFun k ρL ρR P 𝓕 (fun t ω => segDriver (γ ω) t)
      (geomLW (fun t ω => segDriver (γ ω) t) fun _ => xL)
      (geomRW (fun t ω => segDriver (γ ω) t) fun _ => xR) (fun ω => capLife (γ ω)) X) :
    (∀ᵐ ω ∂P, capLife (γ ω) = ⊤) ∧
      AEMeasurable (fun ω => FlowLineLaw.drvPath (segDriver (γ ω)) ⊤) P ∧
      chordal k (FlowLineLaw.wordOf xL xR ρL ρR) =
        P.map fun ω => FlowLineLaw.drvPath (segDriver (γ ω)) ⊤ := by
  classical
  have hxLm : Measurable[𝓕 0] fun _ : Ω => xL := @measurable_const _ _ _ (𝓕 0) _
  have hxRm : Measurable[𝓕 0] fun _ : Ω => xR := @measurable_const _ _ _ (𝓕 0) _
  set W : ℝ≥0 → Ω → ℝ := fun t ω => segDriver (γ ω) t with hWdef
  have hM := PocketPhaseMeans.hasPhaseMeansBefore_zero_of_charFun hnull
    (fun ω => (hγ ω).segDriver_spec.1) (fun ω => PocketPhaseMeans.capLife_pos (hγ ω))
    (fun ω => (hγ ω).segDriver_spec.2.1) (adaptedBefore_segDriver_of_isDrivenCurve hγ hpre)
    (Eventually.of_forall fun ω hfin C => PocketLife.exists_lt_abs_segDriver (hγ ω) (hunb ω) hfin C)
    hxLm hxRm hint hcf
  have hae := ae_capLife_eq_top_of_hasPhaseMeans_pos hk hsL hsR hγ hunb hpre hxLm hxRm
    (fun _ => hL0) (fun _ => hR0) (fun _ => hxL) (fun _ => hxR) hM
  refine ⟨hae, ?_⟩
  set G : Set Ω := {ω | capLife (γ ω) = ⊤} with hGdef
  have hGm : MeasurableSet G := by
    have e : G = ⋂ n : ℕ, {ω | ((n : ℝ≥0) : ℝ≥0∞) < capLife (γ ω)} := by
      ext ω
      simp only [hGdef, mem_ofPred_eq, mem_iInter]
      constructor
      · intro h n; rw [h]; exact ENNReal.coe_lt_top
      · intro h
        by_contra hne
        obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
        exact absurd (h n) (not_lt.2 (by exact_mod_cast hn.le))
    rw [e]
    exact MeasurableSet.iInter fun n => 𝓕.le _ _ (measurableSet_lt_capLife hpre (fun ω => (hγ ω).zero) n)
  have hGc : P Gᶜ = 0 := by
    rw [ae_iff] at hae
    exact hae
  have hG0 : MeasurableSet[𝓕 0] G := by
    have h := (hnull Gᶜ hGm.compl hGc).compl
    rwa [compl_compl] at h
  have hG1 : P G = 1 := (prob_compl_eq_zero_iff hGm).1 hGc
  have hPG : P G ≠ 0 := by rw [hG1]; exact one_ne_zero
  have hQ : IsProbabilityMeasure (condSub P G) := isProbabilityMeasure_condSub hGm hPG
  have hWc : ∀ ω, ContinuousOn (W · ω) {t | (t : WithTop ℝ≥0) < capLife (γ ω)} := fun ω =>
    (hγ ω).segDriver_spec.2.1
  have hlife : ∀ ω : G, capLife (γ ω) = ⊤ := fun ω => ω.2
  set W₂ : ℝ≥0 → G → ℝ := fun t ω => W t ω with hW₂def
  have hW0₂ : ∀ ω, W₂ 0 ω = 0 := fun ω => (hγ ω).segDriver_spec.1
  have hWc₂ : ∀ ω, Continuous fun t => W₂ t ω := fun ω =>
    (hγ ω).continuous_segDriver_of_capLife_eq_top (hlife ω)
  have hWa₂ : StronglyAdapted (subFilt 𝓕 G) W₂ :=
    stronglyAdapted_segDriver_of_capLife_eq_top (fun ω : G => hγ ω) hlife (isPrefixAdapted_sub hpre G)
  have hx : IsOrderedForceWord xL xR :=
    ⟨hxL, fun i => (hxL (Fin.zero_le i)).trans_eq hL0, hxR, fun j => hR0.symm.trans_le (hxR (Fin.zero_le j))⟩
  have hE := isIntegratedSLEEvolution_geom_of_couplingMean (P := condSub P G) (𝓕 := subFilt 𝓕 G) hk
    (ρL := ρL) (ρR := ρR) hx hW0₂ hWc₂ hWa₂ (fun U' hU' z hz => by
      set U : Ω → ℝ≥0 → ℂ → ℝ := fun ω t => if h : ω ∈ G then U' ⟨ω, h⟩ t else
        meanExt k ρL ρR (W t ω) (fun i => geomLW W (fun _ => xL) i t ω)
          (fun j => geomRW W (fun _ => xR) j t ω) with hUdef
      have hU : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) < capLife (γ ω) → IsBoundedHarmonicExtension
          (phaseData k ρL ρR (fun i => geomLW W (fun _ => xL) i t ω - W t ω)
            (fun j => geomRW W (fun _ => xR) j t ω - W t ω) 0)
          (forceJumpSet (fun i => geomLW W (fun _ => xL) i t ω - W t ω)
            (fun j => geomRW W (fun _ => xR) j t ω - W t ω)) (U ω t) := fun ω t ht => by
        rw [PocketPhaseMeans.phaseData_zero]
        by_cases h : ω ∈ G
        · simp only [hUdef, h, ↓reduceDIte]; exact hU' ⟨ω, h⟩ t
        · simp only [hUdef, h, ↓reduceDIte]; exact isBoundedHarmonicExtension_meanExt k ρL ρR _ _ _
      have h1 := isLocalMartingaleBefore_sub hG0 hPG ((hM U hU).1 z hz)
      have h2 := PhaseSelAdapt.isLocalMartingaleBefore_congr_life
        (ζ' := fun ω : G => (QuantumZipper.swallowTime (wpath W ω) z : WithTop ℝ≥0))
        (fun ω => by simp only [hlife ω]; exact min_top_right _) h1
      have e : (fun (t : ℝ≥0) (ω : G) => couplingMean k (wpath W ω) t (U ω t) z) =
          fun (t : ℝ≥0) (ω : G) => couplingMean k (wpath W ω) t (U' ω t) z := by
        funext t ω
        simp only [hUdef, ω.2, ↓reduceDIte]
      rw [e] at h2
      exact h2)
  have htop : ∀ ω : G, thresholdTime ρL ρR (fun t => W₂ t ω) (fun i t => geomL W₂ xL i t ω)
      (fun j t => geomR W₂ xR j t ω) = ⊤ := fun ω =>
    Lemma725RefSafe.thresholdTime_eq_top_of_partialSums hsL hsR
      (fun t i => geomLW_le hWc₂ (fun _ => xL) ω t i)
      (fun t => antitone_index_geomLW (xL := fun _ => xL) hWc₂ (ω := ω) hxL t) (fun t j => le_geomRW hWc₂ (fun _ => xR) ω t j)
      (fun t => monotone_index_geomRW (xR := fun _ => xR) hWc₂ (ω := ω) hxR t)
  obtain ⟨VL', VR', hE'⟩ := FlowLineLaw.evolution_wordOf hE
  have hw := FlowLineLaw.ordered_wordOf (ρL := ρL) (ρR := ρR) hx
  have hlaw := FlowLineLaw.chordal_eq_map_drvPath hk hw hE'
  have hfun : (fun ω : G => FlowLineLaw.drvPath (fun t => W₂ t ω) (thresholdTime ρL ρR (fun t => W₂ t ω)
      (fun i t => geomL W₂ xL i t ω) (fun j t => geomR W₂ xR j t ω))) =
      fun ω : G => FlowLineLaw.drvPath (segDriver (γ ω)) ⊤ := funext fun ω => by rw [htop ω]
  have hm := aemeasurable_drvPath hk hE'
  rw [hfun] at hm
  obtain ⟨h1, h2⟩ := map_condSub hGm hG1 (F := fun ω => FlowLineLaw.drvPath (segDriver (γ ω)) ⊤) hm
  rw [hfun] at hlaw
  exact ⟨h1, hlaw.trans h2⟩

end IGBlueprint.Lib.ExtYu
