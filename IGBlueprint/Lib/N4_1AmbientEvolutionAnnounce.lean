import IGBlueprint.Lib.N4_1AmbientEvolutionMeanRead

/-! The protection exhaustion for an integrated evolution is independent
of a coupled field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand N2_2Green

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {W B : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞}

set_option maxHeartbeats 1000000 in
theorem ambient_evolution_point_announcing_stops (hE : IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F W VL VR B ζ)
    {z : ℂ} (hz : z ∈ H)
    {τ : ℕ → Ω → ℝ≥0} {σ : Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime (usualAugmentation F P) (fun ω => (τ n ω:WithTop ℝ≥0)))
    (hτm : ∀ ω, Monotone (fun n => τ n ω))
    (hτζ : ∀ n, ∀ᵐ ω ∂P, (τ n ω:ℝ≥0∞) < ζ ω)
    (hle : ∀ n, ∀ᵐ ω ∂P, (τ n ω:ℝ≥0∞) ≤ σ ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => (τ n ω:ℝ≥0∞)) atTop (𝓝 (σ ω)))
    (hW : ∀ᵐ ω ∂P, Continuous (W · ω)) :
    ∃ (ρ : ℕ → Ω → ℝ≥0) (G : ℕ → Set Ω) (δ R N : ℕ → ℝ),
      (∀ n, IsStoppingTime (usualAugmentation F P) (stopE (ρ n))) ∧
      (∀ n, 0 < δ n) ∧ (∀ ω, Monotone (fun n => ρ n ω)) ∧
      (∀ n ω, ρ n ω ≤ τ n ω) ∧
      (∀ n, MeasurableSet[usualAugmentation F P 0] (G n) ∧ (∀ᵐ ω ∂P, ω ∈ G n) ∧
        ∀ ω ∈ G n, IsGoodTest q w.xL w.xR w.ρL w.ρR W VL VR B
          ζ (({z}:Set ℂ).indicator (fun _ => (1:ℝ))) (ρ n) (δ n) (R n) (N n) ω) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => (ρ n ω:ℝ≥0∞)) atTop
        (𝓝 (min (σ ω) (swallowTime (Ito.rpath (W · ω)) z))) := by
  have hz' : 0 < z.im := hz
  obtain ⟨ρ,hρ,hρle,hρm,hρprot,hρex⟩ := exists_localizingSeq_of_seq hE
    (zs := fun _ : Fin 1 => z) (fun _ => hz') (m := z.im) hz' (fun _ => le_rfl) one_pos
    (fun i j hij => absurd (Subsingleton.elim i j) hij) hτ hτm hτζ
  let δ (n : ℕ) := z.im/((n:ℝ)+1)
  let R (n : ℕ) := (n:ℝ)+initBound w.xL w.xR
  let N (n : ℕ) := (n:ℝ)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hpr (n : ℕ) : ∀ᵐ ω ∂P, IsTestProtected W VL VR B
      ζ (({z}:Set ℂ).indicator (fun _ => (1:ℝ))) (ρ n) (δ n) (R n) (N n) ω := by
    filter_upwards [hρprot n] with ω hω
    obtain ⟨h1,h2,h3,h4,h5⟩ := protection_of_isProtectedAt (hδ n) hω 0
    refine ⟨h1,h4,h5,fun y hy => ?_⟩
    rw [singleton_point_tsupport,mem_singleton_iff] at hy
    subst y
    exact ⟨h2,h3⟩
  have hgood (n : ℕ) : ∃ G : Set Ω, MeasurableSet[usualAugmentation F P 0] G ∧
      (∀ᵐ ω ∂P, ω ∈ G) ∧ ∀ ω ∈ G, IsGoodTest q w.xL w.xR w.ρL w.ρR W VL VR B ζ
        (({z}:Set ℂ).indicator (fun _ => (1:ℝ))) (ρ n) (δ n) (R n) (N n) ω := by
    obtain ⟨G, -, hGc, hGm, hGg⟩ := exists_goodSet (isIntegratedSLEEvolution_usualAugmentation hE) (hpr n)
    rw [nullAugmented_usualAugmentation] at hGm
    exact ⟨G, hGm, ae_iff.2 hGc, hGg⟩
  choose G hG using hgood
  refine ⟨ρ,G,δ,R,N,hρ,hδ,hρm,hρle,hG,?_⟩
  filter_upwards [hlim,hW,hρex,ae_all_iff.2 hρprot,ae_all_iff.2 hle] with ω hσ hWω hEx hPr hLe
  let L := min (σ ω) (swallowTime (rpath (W · ω)) z)
  have hρm' : Monotone (fun n => (ρ n ω:ℝ≥0∞)) := fun n m hnm =>
    ENNReal.coe_le_coe.2 (hρm ω hnm)
  have hs : (⨆ n, (ρ n ω:ℝ≥0∞)) = L := by
    apply le_antisymm
    · apply iSup_le
      intro n
      have h1 := (ENNReal.coe_le_coe.2 (hρle n ω)).trans (hLe n)
      have h2 := (protection_of_isProtectedAt (hδ n) (hPr n) 0).2.1
      have h3 := Thm11Asm.ofReal_lt_swallowTime_of_sol (hWω.comp continuous_real_toNNReal) hz'
        (ρ n ω).coe_nonneg h2
      rw [ENNReal.ofReal_coe_nnreal] at h3
      exact le_min h1 h3.le
    · apply ENNReal.le_of_forall_nnreal_lt
      intro t ht
      obtain ⟨h1,h2⟩ := lt_min_iff.1 ht
      obtain ⟨j,hj⟩ := (hσ.eventually (lt_mem_nhds h1)).exists
      have htj : t ≤ τ j ω := (ENNReal.coe_lt_coe.1 hj).le
      have halive : ∃ u, IsForwardSol (rpath (W · ω)) z t u :=
        Ito.exists_isForwardSol_of_mem t.coe_nonneg (mem_compl_hull hz (by rwa [ENNReal.ofReal_coe_nnreal]))
      obtain ⟨n,hn⟩ := (hEx j t htj (fun _ => halive)).exists
      exact (ENNReal.coe_le_coe.2 hn).trans (le_iSup (fun n => (ρ n ω:ℝ≥0∞)) n)
  change Tendsto (fun n => (ρ n ω:ℝ≥0∞)) atTop (𝓝 L)
  rw [← hs]
  exact tendsto_atTop_iSup hρm'

end IGBlueprint.Lib.N4_1
