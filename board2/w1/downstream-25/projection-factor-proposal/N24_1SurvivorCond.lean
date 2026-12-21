import IGBlueprint.Lib.N24_1SurvivorMean
import IGBlueprint.Lib.N24_1ProjApprox
import IGBlueprint.Lib.N24_1Tilt
import IGBlueprint.Lib.N21_1PairWindowRestart
import IGBlueprint.Lib.N4_1NoiseTransport
import InteractingSLE.WangWu.UnboundedComponent
import QuantumZipper.Proofs.GFF.K3.DualExistence
import QuantumZipper.Proofs.Thm11.AddendumAssemblyLin

/-! # Node 24.1: Full `Q`-conditional survivor characteristic function on `D_τ`

1. `ae_radial_solves_all`: `radial q μ a`-a.e. pathwise regularity (`r.valid`, continuity,
   initial values, and `GapOn` for every mark on `[0, r.life]`) for every legal `CircleWord`.
2. `exists_testFamH_greenCov_lt`: density of `{dirTest (testFamH j) | tsupport (testFamH j) ⊆ D}`
   in `greenCov D`-norm for every open `D ⊆ H` and `ψ : HTest`.
3. `tendsto_openingShift_dirTest_of_greenCov_zero`: convergence of `energy H (η n) → greenCov D_s ψ ψ`
   and `∫ openingShift * dirTest (η n) → ∫ (openingShift + diffExt) * ψ` whenever
   `greenCov D_s (ψ - dirTest (η n))² → 0`.
4. `condExp_tiltedField_eq_couplingMean`: for the tilted measure `Q ~ J` from `exists_tilted_measure`,
   at every `RecordStop τ ≤ o.time r` and for every `ψ : HTest`, `Q`-a.e. on `tsupport ψ ⊆ D_τ`:
   `Q[cis (tiltedField y ψ) | readSigma Q recd] x = charGaussian (∫ couplingMean * ψ) (greenCov (D_τ x) ψ ψ)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N24_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.ChartPath
  IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath IGBlueprint.Lib.ChartAC
  InteractingSLE InteractingSLE.MartChar.RealFlow
  QuantumZipper.K3 QuantumZipper.Thm11Asm SupercriticalConformalCovariance

/-! ### Named opening chordal abbreviations -/

/-- The chordal driver of `r` in the chart of `o` on `[0, o.time r]`. -/
def openingChordalDriver (o : Opening) (r : Radial) : ℝ → ℝ :=
  let ε := openingEps o
  let w : ℝ → ℝ := fun s => r.W s.toNNReal
  chordDriver (Ap o.z.im ε o.pivot w) (Cp o.z.im ε o.pivot w)
    (θp (o.a.w + o.pivot) ε o.pivot w) r.W (up o.z.im ε o.pivot w) (o.time r : ℝ)

/-- The chordal capacity clock of `r` in the chart of `o`. -/
def openingClock (o : Opening) (r : Radial) : ℝ → ℝ :=
  up o.z.im (openingEps o) o.pivot (fun s => r.W s.toNNReal)

/-- The shifted left force-point coordinates `VL_j(u t) - Wc(u t)`. -/
def openingShiftVL (o : Opening) (r : Radial) (t : ℝ≥0) (j : Fin o.word.left.length) : ℝ :=
  limg (openingChordalDriver o r) (o.word.xL j) (openingClock o r t) -
    openingChordalDriver o r (openingClock o r t)

/-- The shifted right force-point coordinates `VR_j(u t) - Wc(u t)`. -/
def openingShiftVR (o : Opening) (r : Radial) (t : ℝ≥0) (j : Fin o.word.right.length) : ℝ :=
  rightImg (openingChordalDriver o r) (o.word.xR j) (openingClock o r t) -
    openingChordalDriver o r (openingClock o r t)

/-- Canonical bounded harmonic extension of the shifted force-word boundary data at radial time `t`. -/
def openingChordalHarm (o : Opening) (q : ℝ) (r : Radial) (t : ℝ≥0) : ℂ → ℝ :=
  Classical.epsilon (IsBoundedHarmonicExtension
    (forceBoundaryData q o.word.ρL o.word.ρR (openingShiftVL o r t) (openingShiftVR o r t))
    (forceJumpSet (openingShiftVL o r t) (openingShiftVR o r t)))

theorem openingChordalHarm_spec (o : Opening) (q : ℝ) (r : Radial) (t : ℝ≥0) :
    IsBoundedHarmonicExtension
      (forceBoundaryData q o.word.ρL o.word.ρR (openingShiftVL o r t) (openingShiftVR o r t))
      (forceJumpSet (openingShiftVL o r t) (openingShiftVR o r t))
      (openingChordalHarm o q r t) := by
  obtain ⟨u₀, hu₀, -⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData
    q o.word.ρL o.word.ρR (openingShiftVL o r t) (openingShiftVR o r t)
  exact Classical.epsilon_spec (p := IsBoundedHarmonicExtension
    (forceBoundaryData q o.word.ρL o.word.ρR (openingShiftVL o r t) (openingShiftVR o r t))
    (forceJumpSet (openingShiftVL o r t) (openingShiftVR o r t))) ⟨u₀, hu₀⟩

/-! ### Pathwise radial regularity for legal circle words -/

theorem not_killed_of_legal {a : CircleWord} (ha : a.legal) : ¬ a.killed := by
  rintro (h0 | h2π)
  · have h1 := (ha.2 0 ⟨le_rfl, by positivity⟩).1
    have heq : a.atGap 0 = ∑ i : a.Idx, if a.gap i ≤ 0 then a.ρ i else 0 := by
      unfold CircleWord.atGap
      refine Finset.sum_congr rfl fun i _ => ?_
      have hge := (ha.1.2 i).1
      by_cases hc : a.gap i = 0
      · rw [if_pos hc, if_pos hc.le]
      · rw [if_neg hc, if_neg (fun hle => hc (le_antisymm hle hge))]
    linarith
  · have h1 := (ha.2 (2 * π) ⟨by positivity, le_rfl⟩).2
    have heq : a.atGap (2 * π) = ∑ i : a.Idx, if 2 * π ≤ a.gap i then a.ρ i else 0 := by
      unfold CircleWord.atGap
      refine Finset.sum_congr rfl fun i _ => ?_
      have hle := (ha.1.2 i).2
      by_cases hc : a.gap i = 2 * π
      · rw [if_pos hc, if_pos hc.ge]
      · rw [if_neg hc, if_neg (fun hge => hc (le_antisymm hle hge))]
    linarith

theorem ae_radial_solves_all {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.legal) :
    ∀ᵐ r ∂radial q μ a,
      r.valid ∧ Continuous r.W ∧ (∀ i, Continuous (r.V i)) ∧ r.W 0 = a.w ∧
      (∀ i : a.Idx, r.V i.val 0 = a.v i) ∧
      ∀ (i : a.Idx) (T : ℝ≥0), (T : ℝ≥0∞) ≤ r.life →
        GapOn (fun s => r.W s.toNNReal) (fun s => r.gap a i s.toNNReal) T := by
  have hk : ¬ a.killed := not_killed_of_legal ha
  have hval := N21_1Pair.ae_radial_valid_all (μ := μ) hq ha.1
  have hsol : ∀ᵐ r ∂radial q μ a,
      Continuous r.W ∧ (∀ i, Continuous (r.V i)) ∧ r.W 0 = a.w ∧
      (∀ i : a.Idx, r.V i.val 0 = a.v i) ∧
      ∀ (i : a.Idx) (T : ℝ≥0), (T : ℝ≥0∞) ≤ r.life →
        GapOn (fun s => r.W s.toNNReal) (fun s => r.gap a i s.toNNReal) T := by
    obtain ⟨P, hP, F, X, hX, hXc, hL⟩ := N21_1Pair.exists_radialCode_experiment (μ := μ) hq ha.1 hk
    letI : IsProbabilityMeasure P := hP
    rw [← hL]
    apply N21_1Pair.ae_radial_of_experiment hX.2.1 hXc
    filter_upwards [hX.2.2.2.2] with ω hω
    have h0le : ((0 : ℝ≥0) : ℝ≥0∞) ≤ (X ω).life := bot_le
    have hB0 : N21_1Pair.codeNoise ω 0 = 0 := N21_1Pair.codeNoise_zero ω
    have hW0 : (X ω).W 0 = a.w := by
      have h := (hω.2 0 h0le).2.2.2
      simp [cotInt, hB0] at h
      exact h
    have hV0 : ∀ i : a.Idx, (X ω).V i.val 0 = a.v i := fun i => by
      have h := ((hω.2 0 h0le).2.2.1 i).2
      simpa [cotInt] using h
    refine ⟨(hXc ω).1, (hXc ω).2, hW0, hV0, fun i T hT => ?_⟩
    exact N21_1Pair.radial_solves_gapOn hω i hT fun _ _ => rfl
  filter_upwards [hval, hsol] with r hr1 hr2
  exact ⟨hr1.1, hr2⟩

/-! ### Countable dense Dirichlet test family in `GradSpace D` -/

/-- The Dirichlet pairing limit follows from any supported energy approximants of the shift projection. -/
theorem tendsto_shift_dirTest_of_greenCov_zero {D_s : Set ℂ} (hD_open : IsOpen D_s)
    (hDH : D_s⊆QuantumZipper.H) {uShift diffExt : ℂ→ℝ}
    (hProj : let Pφ : ℂ→ℝ := fun z=>uShift z+diffExt z
      ∃ u : ℕ→HTest,(∀ n,tsupport (u n : ℂ→ℝ)⊆D_s) ∧
        Tendsto (fun n=>energy D_s (fun z=>Pφ z-u n z)) atTop (𝓝 0) ∧
        (∃ C : ℝ,∀ n,energy QuantumZipper.H (u n)≤C) ∧
        (∀ ψ : HTest,tsupport (ψ : ℂ→ℝ)⊆D_s→Tendsto (fun n=>∫ z,u n z*ψ z) atTop (𝓝 (∫ z,Pφ z*ψ z))) ∧
        (∀ (n : ℕ) (η : HTest),tsupport (η : ℂ→ℝ)⊆D_s→
          |∫ z,uShift z*dirTest η z - ∫ z,u n z*dirTest η z|≤
            Real.sqrt (energy D_s (fun z=>Pφ z-u n z))*Real.sqrt (energy QuantumZipper.H η)))
    {ψ : HTest} (hψ : tsupport (ψ : ℂ→ℝ)⊆D_s)
    {η : ℕ→HTest} (hη_supp : ∀ n,tsupport (η n : ℂ→ℝ)⊆D_s)
    (hη_lim : Tendsto (fun n=>greenCov D_s (ψ-dirTest (η n)) (ψ-dirTest (η n))) atTop (𝓝 0)) :
    Tendsto (fun n=>energy QuantumZipper.H (η n)) atTop (𝓝 (greenCov D_s ψ ψ)) ∧
    Tendsto (fun n=>∫ z,uShift z*dirTest (η n) z) atTop (𝓝 (∫ z,(uShift z+diffExt z)*ψ z)) := by
  have hnorm_lim : Tendsto (fun n => ‖covVec D_s ψ - covVec D_s (dirTest (η n))‖) atTop (𝓝 0) := by
    have heq : ∀ n, ‖covVec D_s ψ - covVec D_s (dirTest (η n))‖ =
        Real.sqrt (greenCov D_s (ψ - dirTest (η n)) (ψ - dirTest (η n))) := fun n => by
      rw [N2_2Integrand.greenCov_eq_inner hD_open hDH, real_inner_self_eq_norm_sq, map_sub,
        N2_2Integrand.covL_apply, N2_2Integrand.covL_apply, Real.sqrt_sq (norm_nonneg _)]
    simpa only [heq, Real.sqrt_zero] using hη_lim.sqrt
  have hE_eq : ∀ n, energy QuantumZipper.H (η n) = ‖covVec D_s (dirTest (η n))‖ ^ 2 := fun n => by
    rw [N2_2Integrand.covVec_dirTest hD_open hDH (η n) (hη_supp n)]
    have hmem : (η n : ℂ → ℝ) ∈ zeroSpace D_s := ⟨(η n).contDiff, (η n).hasCompactSupport, hη_supp n⟩
    rw [norm_gradFeat_sq ((isDNSpace_zeroSpace D_s).smooth _ hmem) ((isDNSpace_zeroSpace D_s).energy _ hmem),
      N2_2Integrand.energy_eq (hη_supp n) hDH]
    rfl
  have hE_lim : Tendsto (fun n => energy QuantumZipper.H (η n)) atTop (𝓝 (greenCov D_s ψ ψ)) := by
    have hcov_lim : Tendsto (fun n => covVec D_s (dirTest (η n))) atTop (𝓝 (covVec D_s ψ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact hnorm_lim.congr fun n => norm_sub_rev _ _
    have hsq := (hcov_lim.norm.pow 2)
    rw [← real_inner_self_eq_norm_sq, ← N2_2Integrand.covL_apply hD_open hDH,
      ← N2_2Integrand.greenCov_eq_inner hD_open hDH] at hsq
    simpa only [hE_eq] using hsq
  refine ⟨hE_lim, ?_⟩
  obtain ⟨u, hu_supp, hu_lim, ⟨Cu, hCu⟩, hu_pair, hu_cs⟩ :=
    hProj
  let Pφ : ℂ → ℝ := fun z => uShift z + diffExt z
  -- Uniform bound `M_η` on `√(energy H (η n))`!
  obtain ⟨N0, hN0⟩ := (hE_lim.eventually (gt_mem_nhds (lt_add_one (greenCov D_s ψ ψ)))).exists_forall_of_atTop
  let E_max : ℝ := max (greenCov D_s ψ ψ + 1)
    ((Finset.range (N0 + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N0)⟩ (fun n => energy QuantumZipper.H (η n)))
  have hE_le : ∀ n, energy QuantumZipper.H (η n) ≤ E_max := fun n => by
    by_cases hn : n < N0 + 1
    · exact (Finset.le_sup' (fun m => energy QuantumZipper.H (η m)) (Finset.mem_range.2 hn)).trans (le_max_right _ _)
    · exact (hN0 n (by omega)).le.trans (le_max_left _ _)
  let M_η : ℝ := Real.sqrt (max E_max 1)
  have hM_η_pos : 0 < M_η := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hsqrt_η_le : ∀ n, Real.sqrt (energy QuantumZipper.H (η n)) ≤ M_η := fun n =>
    Real.sqrt_le_sqrt ((hE_le n).trans (le_max_left _ _))
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hδ3 : 0 < δ / 3 := by positivity
  -- Pick `k` large so that `√(energy D_s (Pφ - u k)) * M_η < δ / 3` and `|∫ u k * ψ - ∫ Pφ * ψ| < δ / 3`!
  have hlim_k : Tendsto (fun k => Real.sqrt (energy D_s (fun z => Pφ z - u k z)) * M_η) atTop (𝓝 0) := by
    simpa using (hu_lim.sqrt.mul_const M_η)
  obtain ⟨k, hk1, hk2⟩ := ((hlim_k.eventually (gt_mem_nhds hδ3)).and
    ((hu_pair ψ hψ).eventually (Metric.ball_mem_nhds _ hδ3))).exists
  -- For this fixed `k`, pick `N` so that `√(energy H (u k)) * ‖covVec D_s ψ - covVec D_s (dirTest (η n))‖ < δ / 3`!
  have hlim_n : Tendsto (fun n => Real.sqrt (max Cu 1) * ‖covVec D_s ψ - covVec D_s (dirTest (η n))‖) atTop (𝓝 0) := by
    simpa using (hnorm_lim.const_mul (Real.sqrt (max Cu 1)))
  obtain ⟨N, hN⟩ := (hlim_n.eventually (gt_mem_nhds hδ3)).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  -- Three-term triangle inequality:
  -- 1. `|∫ openingShift * dirTest (η n) - ∫ u k * dirTest (η n)| ≤ √(energy D_s (Pφ - u k)) * M_η < δ / 3`
  have ht1 : |∫ z, uShift z * dirTest (η n) z - ∫ z, u k z * dirTest (η n) z| < δ / 3 := by
    have h1 := hu_cs k (η n) (hη_supp n)
    have h2 : Real.sqrt (energy D_s (fun z => Pφ z - u k z)) * Real.sqrt (energy QuantumZipper.H (η n)) ≤
        Real.sqrt (energy D_s (fun z => Pφ z - u k z)) * M_η :=
      mul_le_mul_of_nonneg_left (hsqrt_η_le n) (Real.sqrt_nonneg _)
    exact (h1.trans h2).trans_lt hk1
  -- 2. `|∫ u k * dirTest (η n) - ∫ u k * ψ| = |⟪covVec D_s (dirTest (u k)), covVec D_s (dirTest (η n) - ψ)⟫| < δ / 3`
  have ht2 : |∫ z, u k z * dirTest (η n) z - ∫ z, u k z * ψ z| < δ / 3 := by
    have hpair : ∫ z, u k z * dirTest (η n) z - ∫ z, u k z * ψ z =
        ⟪covVec D_s (dirTest (u k)), covVec D_s (dirTest (η n)) - covVec D_s ψ⟫ := by
      rw [inner_sub_right, N2_2Integrand.inner_covVec_dirTest_left hD_open hDH (hu_supp k),
        N2_2Integrand.inner_covVec_dirTest_left hD_open hDH (hu_supp k)]
    rw [hpair]
    have hcs := abs_real_inner_le_norm (covVec D_s (dirTest (u k))) (covVec D_s (dirTest (η n)) - covVec D_s ψ)
    have huk_norm : ‖covVec D_s (dirTest (u k))‖ = Real.sqrt (energy QuantumZipper.H (u k)) := by
      have hsq : ‖covVec D_s (dirTest (u k))‖ ^ 2 = energy QuantumZipper.H (u k) := by
        rw [N2_2Integrand.covVec_dirTest hD_open hDH (u k) (hu_supp k)]
        have hmem : (u k : ℂ → ℝ) ∈ zeroSpace D_s := ⟨(u k).contDiff, (u k).hasCompactSupport, hu_supp k⟩
        rw [norm_gradFeat_sq ((isDNSpace_zeroSpace D_s).smooth _ hmem) ((isDNSpace_zeroSpace D_s).energy _ hmem),
          N2_2Integrand.energy_eq (hu_supp k) hDH]
        rfl
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [huk_norm, norm_sub_rev] at hcs
    have hle : Real.sqrt (energy QuantumZipper.H (u k)) * ‖covVec D_s ψ - covVec D_s (dirTest (η n))‖ ≤
        Real.sqrt (max Cu 1) * ‖covVec D_s ψ - covVec D_s (dirTest (η n))‖ :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ((hCu k).trans (le_max_left _ _))) (norm_nonneg _)
    exact (hcs.trans hle).trans_lt (hN n hn)
  -- 3. `|∫ u k * ψ - ∫ Pφ * ψ| < δ / 3`
  have ht3 : |∫ z, u k z * ψ z - ∫ z, Pφ z * ψ z| < δ / 3 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hk2
  have htri : |∫ z, uShift z * dirTest (η n) z - ∫ z, Pφ z * ψ z| ≤
      |∫ z, uShift z * dirTest (η n) z - ∫ z, u k z * dirTest (η n) z| +
      |∫ z, u k z * dirTest (η n) z - ∫ z, u k z * ψ z| +
      |∫ z, u k z * ψ z - ∫ z, Pφ z * ψ z| := by
    have h1 := abs_add_le ((∫ z, uShift z * dirTest (η n) z - ∫ z, u k z * dirTest (η n) z) +
      (∫ z, u k z * dirTest (η n) z - ∫ z, u k z * ψ z)) (∫ z, u k z * ψ z - ∫ z, Pφ z * ψ z)
    have h2 := abs_add_le (∫ z, uShift z * dirTest (η n) z - ∫ z, u k z * dirTest (η n) z)
      (∫ z, u k z * dirTest (η n) z - ∫ z, u k z * ψ z)
    have heq : (∫ z, uShift z * dirTest (η n) z - ∫ z, u k z * dirTest (η n) z) +
        (∫ z, u k z * dirTest (η n) z - ∫ z, u k z * ψ z) +
        (∫ z, u k z * ψ z - ∫ z, Pφ z * ψ z) =
        ∫ z, uShift z * dirTest (η n) z - ∫ z, Pφ z * ψ z := by ring
    rw [heq] at h1; linarith
  linarith

/-! ### Main `Q`-conditional survivor characteristic function on `D_τ` -/

/-- The `j`-th member of QuantumZipper's countable dense test family on `H`, packaged as an `HTest`. -/
def testFamH (j : ℕ) : HTest :=
  ⟨QuantumZipper.K3.testFamily j, (testFamily_mem j).1, (testFamily_mem j).2.1, (testFamily_mem j).2.2⟩

theorem exists_testFamH_greenCov_lt {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H)
    (ψ : HTest) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, tsupport (testFamH j : ℂ → ℝ) ⊆ D ∧
      greenCov D (ψ - dirTest (testFamH j)) (ψ - dirTest (testFamH j)) < ε := by
  have hDN := isDNSpace_zeroSpace D
  have hmem : covVec D ψ ∈ gradClosure D (zeroSpace D) := covVec_mem D ψ
  -- Every element of `Submodule.span ℝ (gradFeat D '' zeroSpace D)` has the form `gradFeat D f` with `f ∈ zeroSpace D`!
  have hspan_img : ∀ v ∈ Submodule.span ℝ (gradFeat D '' zeroSpace D), ∃ f ∈ zeroSpace D, v = gradFeat D f := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩
    · exact ⟨0, hDN.zero_mem, (gradFeat_zero D).symm⟩
    · rintro _ _ _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
      exact ⟨f + g, hDN.add_mem f hf g hg, (gradFeat_add hDN hf hg).symm⟩
    · rintro c _ _ ⟨f, hf, rfl⟩
      exact ⟨c • f, hDN.smul_mem c f hf, (gradFeat_smul hDN c hf).symm⟩
  have hsqrt_pos : 0 < Real.sqrt ε / 2 := div_pos (Real.sqrt_pos.2 hε) two_pos
  have hcl : covVec D ψ ∈ closure (Submodule.span ℝ (gradFeat D '' zeroSpace D) : Set (GradSpace D)) := hmem
  obtain ⟨v, hv_span, hv_dist⟩ := Metric.mem_closure_iff.1 hcl (Real.sqrt ε / 2) hsqrt_pos
  obtain ⟨f, hfD, rfl⟩ := hspan_img v hv_span
  obtain ⟨j, hjD, hjE, -⟩ := testFamily_approx hD hDH hfD (by positivity : 0 < ε / 4)
  refine ⟨j, hjD, ?_⟩
  have hfj : (testFamH j : ℂ → ℝ) ∈ zeroSpace D := ⟨(testFamH j).contDiff, (testFamH j).hasCompactSupport, hjD⟩
  have hdiff_mem : (testFamH j : ℂ → ℝ) - f ∈ zeroSpace D := by
    have e : (testFamH j : ℂ → ℝ) - f = (testFamH j : ℂ → ℝ) + (-1 : ℝ) • f := by funext z; simp [sub_eq_add_neg]
    rw [e]; exact hDN.add_mem _ hfj _ (hDN.smul_mem _ f hfD)
  have hgf_sub : gradFeat D (testFamH j : ℂ → ℝ) - gradFeat D f = gradFeat D ((testFamH j : ℂ → ℝ) - f) := by
    have e : (testFamH j : ℂ → ℝ) - f = (testFamH j : ℂ → ℝ) + (-1 : ℝ) • f := by funext z; simp [sub_eq_add_neg]
    rw [e, gradFeat_add hDN hfj (hDN.smul_mem _ f hfD), gradFeat_smul hDN (-1) hfD]
    simp [sub_eq_add_neg]
  have hdist2 : ‖gradFeat D (testFamH j : ℂ → ℝ) - gradFeat D f‖ < Real.sqrt ε / 2 := by
    have hsq : ‖gradFeat D (testFamH j : ℂ → ℝ) - gradFeat D f‖ ^ 2 < (Real.sqrt ε / 2) ^ 2 := by
      rw [hgf_sub, norm_gradFeat_sq (hDN.smooth _ hdiff_mem) (hDN.energy _ hdiff_mem),
        N2_2Integrand.energy_eq hdiff_mem.2.2 hDH, div_pow, Real.sq_sqrt hε.le]
      norm_num; exact hjE
    exact lt_of_pow_lt_pow_left₀ 2 hsqrt_pos.le hsq
  have hdist_tot : ‖covVec D ψ - gradFeat D (testFamH j : ℂ → ℝ)‖ < Real.sqrt ε := by
    have h1 : ‖covVec D ψ - gradFeat D f‖ < Real.sqrt ε / 2 := by rwa [← dist_eq_norm]
    have htri : ‖covVec D ψ - gradFeat D (testFamH j : ℂ → ℝ)‖ ≤
        ‖covVec D ψ - gradFeat D f‖ + ‖gradFeat D f - gradFeat D (testFamH j : ℂ → ℝ)‖ := by
      calc ‖covVec D ψ - gradFeat D (testFamH j : ℂ → ℝ)‖
          = ‖(covVec D ψ - gradFeat D f) + (gradFeat D f - gradFeat D (testFamH j : ℂ → ℝ))‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev (gradFeat D f)] at htri
    linarith
  have hgc : greenCov D (ψ - dirTest (testFamH j)) (ψ - dirTest (testFamH j)) =
      ‖covVec D ψ - gradFeat D (testFamH j : ℂ → ℝ)‖ ^ 2 := by
    rw [N2_2Integrand.greenCov_eq_inner hD hDH, real_inner_self_eq_norm_sq, map_sub,
      N2_2Integrand.covL_apply, N2_2Integrand.covL_apply, N2_2Integrand.covVec_dirTest hD hDH (testFamH j) hjD]
  rw [hgc]
  calc ‖covVec D ψ - gradFeat D (testFamH j : ℂ → ℝ)‖ ^ 2
      < (Real.sqrt ε) ^ 2 := pow_lt_pow_left₀ hdist_tot (norm_nonneg _) two_ne_zero
    _ = ε := Real.sq_sqrt hε.le

/-! ### Dirichlet-projection pairing limit along `greenCov`-approximating sequences -/

theorem tendsto_openingShift_dirTest_of_greenCov_zero {q b : ℝ} {o : Opening}
    (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) {Wc : ℝ → ℝ} (hWc : Continuous Wc) (hW0 : Wc 0 = 0)
    {s : ℝ} (hs : 0 ≤ s) (hK : QuantumZipper.fwdHull Wc s ⊆ Metric.closedBall (0 : ℂ) o.R)
    {diffExt : ℂ → ℝ} {R_inf C_inf : ℝ} (hR_inf : 4 * o.R < R_inf) (hC_inf : 0 < C_inf)
    (hHarm : Harmonic (QuantumZipper.H \ QuantumZipper.fwdHull Wc s) diffExt)
    (hEq : EqOn diffExt (fun z => targetDiff (o.a.strength q) b (QuantumZipper.fwdMap Wc s o.z + Wc s)
        (QuantumZipper.fwdMap Wc s z + Wc s) - targetDiff (o.a.strength q) b o.z z)
      ((QuantumZipper.H \ QuantumZipper.fwdHull Wc s) ∩ {z : ℂ | z.im < 6 * o.R}))
    (hRefl : ∀ z, R_inf < ‖z‖ →
      InnerProductSpace.HarmonicAt diffExt z ∧ diffExt (star z) = -diffExt z ∧ |diffExt z| ≤ C_inf / ‖z‖)
    (hGrad : ∀ z, 2 * R_inf < ‖z‖ → ‖fderiv ℝ diffExt z‖ ≤ C_inf / ‖z‖ ^ 2)
    {ψ : HTest} (hψ : tsupport (ψ : ℂ → ℝ) ⊆ QuantumZipper.H \ QuantumZipper.fwdHull Wc s)
    {η : ℕ → HTest} (hη_supp : ∀ n, tsupport (η n : ℂ → ℝ) ⊆ QuantumZipper.H \ QuantumZipper.fwdHull Wc s)
    (hη_lim : Tendsto (fun n => greenCov (QuantumZipper.H \ QuantumZipper.fwdHull Wc s)
      (ψ - dirTest (η n)) (ψ - dirTest (η n))) atTop (𝓝 0)) :
    let D_s := QuantumZipper.H \ QuantumZipper.fwdHull Wc s
    Tendsto (fun n => energy QuantumZipper.H (η n)) atTop (𝓝 (greenCov D_s ψ ψ)) ∧
    Tendsto (fun n => ∫ z, openingShift o q b z * dirTest (η n) z) atTop
      (𝓝 (∫ z, (openingShift o q b z + diffExt z) * ψ z)) := by
  intro D_s
  exact tendsto_shift_dirTest_of_greenCov_zero (isHPHull_fwdHull hWc hs).isOpen diff_subset
    (exists_proj_approx hR hz hWc hW0 hs hK hR_inf hC_inf hHarm hEq hRefl hGrad) hψ hη_supp hη_lim

/-- Conditional characteristic identity from arbitrary shift projection and actual pathwise mean data. -/
theorem condExp_tiltedField_of_projection {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    {J Q : Measure DiskPair} (hDS : DiskSurvival q b C o.a J)
    [IsProbabilityMeasure Q] (hEquiv : Equivalent Q J)
    {τ : Radial → ℝ≥0} (hτ : RecordStop (J.map Prod.fst) Radial.past τ)
    (tEnd : Radial→ℝ≥0) (hτ_le : ∀ᵐ x ∂Q, τ x.1 ≤ tEnd x.1)
    (uShift : ℂ→ℝ) (hShiftLoc : LocallyIntegrableOn uShift (points hWin))
    (targetMean : DiskPair→ℂ→ℝ)
    (hData : ∀ᵐ x∂Q,
      let A := QuantumZipper.H∩o.f ⁻¹' (x.1.dom (τ x.1))
      ∃ diffExt : ℂ→ℝ,Harmonic A diffExt ∧ ContinuousOn (targetMean x) A ∧
        (∀ z∈A,x.1.survivorMean o.a q b C (τ x.1) (o.f z)-o.a.harmonic q C (o.f z)-diffExt z+
          o.word.mean q z=targetMean x z) ∧
        ∀ (ψ : HTest),tsupport (ψ : ℂ→ℝ)⊆A→∀ η : ℕ→HTest,
          (∀ n,tsupport (η n : ℂ→ℝ)⊆A)→
          Tendsto (fun n=>greenCov A (ψ-dirTest (η n)) (ψ-dirTest (η n))) atTop (𝓝 0)→
          Tendsto (fun n=>energy QuantumZipper.H (η n)) atTop (𝓝 (greenCov A ψ ψ)) ∧
          Tendsto (fun n=>∫ z,uShift z*dirTest (η n) z) atTop (𝓝 (∫ z,(uShift z+diffExt z)*ψ z)))
    (hQ_dir :
      let hz_pos : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
      let recd := fun x : DiskPair => x.1.record o.a (τ x.1)
      let A := fun x : DiskPair => QuantumZipper.H ∩ o.f ⁻¹' (x.1.dom (τ x.1))
      ∀ η : HTest, ∀ᵐ x ∂Q, tsupport (η : ℂ → ℝ) ⊆ A x →
        condExp (readSigma Q recd) Q (fun y => cis (pulledCentered o q C hz_pos y (dirTest η))) x =
          charGaussian (-∫ z, uShift z * dirTest η z) (energy QuantumZipper.H η))
    (ψ : HTest) :
    let hz_pos : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
    let recd := fun x : DiskPair => x.1.record o.a (τ x.1)
    let A := fun x : DiskPair => QuantumZipper.H ∩ o.f ⁻¹' (x.1.dom (τ x.1))
    ∀ᵐ x ∂Q, tsupport (ψ : ℂ → ℝ) ⊆ A x →
      condExp (readSigma Q recd) Q (fun y => cis (tiltedFieldOfShift o q C uShift hz_pos y ψ)) x =
        charGaussian
          (∫ z, targetMean x z * ψ z)
          (greenCov (A x) ψ ψ) := by
  intro hz_pos recd A
  haveI : IsProbabilityMeasure J := hDS.1
  have ho := opening_full_disk o hz_pos
  let H_ℍ := pulledCentered o q C hz_pos
  let h' := tiltedFieldOfShift o q C uShift hz_pos
  -- Equality of `readSigma Q recd` and `readSigma J recd` since `Q ~ J`!
  have hread_eq : readSigma Q recd = readSigma J recd := by
    unfold readSigma
    congr 1; ext S; simp only [mem_setOf_eq, Known]
    constructor <;> rintro ⟨hSm, B, hBm, hBae⟩ <;> refine ⟨hSm, B, hBm, ?_⟩
    · exact hEquiv.2.ae_eq hBae
    · exact hEquiv.1.ae_eq hBae
  have hread_le : readSigma J recd ≤ inferInstance :=
    MeasurableSpace.generateFrom_le fun _ h => h.1
  have hreadQ_le : readSigma Q recd ≤ inferInstance := hread_eq ▸ hread_le
  -- `J`-a.e. and `Q`-a.e. pathwise regularity from `ae_radial_solves_all` + `DiskSurvival`!
  have hPath_J : ∀ᵐ x ∂J,
      x.1.life = ⊤ ∧ x.1.valid ∧ Continuous x.1.W ∧ (∀ i, Continuous (x.1.V i)) ∧
      x.1.W 0 = o.a.w ∧ (∀ i : o.a.Idx, x.1.V i.val 0 = o.a.v i) ∧
      (∀ (i : o.a.Idx) (T : ℝ≥0), (T : ℝ≥0∞) ≤ x.1.life →
        GapOn (fun s => x.1.W s.toNNReal) (fun s => x.1.gap o.a i s.toNNReal) T) ∧
      τ x.1 ≤ tEnd x.1 := by
    have hrad := ae_of_ae_map measurable_fst.aemeasurable
      (hDS.2.1.2.1.symm ▸ ae_radial_solves_all (μ := b / Real.sqrt q) hq hv.1)
    filter_upwards [hDS.2.2.1, hrad, hEquiv.2.ae_eq (by
      simpa using hτ_le : (fun x : DiskPair => τ x.1 ≤ tEnd x.1) =ᵐ[Q] fun _ => True)] with x hlife hrad' hle
    exact ⟨hlife, hrad'.1, hrad'.2.1, hrad'.2.2.1, hrad'.2.2.2.1, hrad'.2.2.2.2.1, hrad'.2.2.2.2.2, of_eq_true hle⟩
  have hPath_Q := hEquiv.1.ae_eq (by
    filter_upwards [hPath_J] with x hx; exact eq_true hx)
  -- Push-forward helper: for every `φ : HTest`, `φ_D := confPushTest ho φ` satisfies
  -- `H_ℍ y φ = y.2 φ_D - ∫ o.a.harmonic (o.f z) * φ z` and `greenCov (x.1.dom (τ x.1)) φ_D φ_D = greenCov (A x) φ φ`!
  have hloc_ha : LocallyIntegrableOn (o.a.harmonic q C) (points dWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hzD => (N21_1.harmonic_harmonic o.a q C z hzD).1.continuousAt.continuousWithinAt)
      dWin.isOpen.measurableSet
  let pushT : HTest → DiskTest := fun φ => confPushTest ho φ
  have hH_eq_push : ∀ (φ : HTest) (y : DiskPair),
      H_ℍ y φ = y.2 (pushT φ) - ∫ z, o.a.harmonic q C (o.f z) * φ z := fun φ y => by
    dsimp only [H_ℍ, pulledCentered, pushT]
    rw [distPullback_apply, ContinuousLinearMap.sub_apply, N25_2.regular_apply hloc_ha,
      SupercriticalConformalCovariance.integral_mul_confPushTest ho φ (o.a.harmonic q C)]
  have hpush_supp : ∀ (φ : HTest) (x : DiskPair),
      tsupport (φ : ℂ → ℝ) ⊆ A x → tsupport (pushT φ : ℂ → ℝ) ⊆ x.1.dom (τ x.1) := fun φ x hsub =>
    (InteractingSLE.WangWu.tsupport_confPushTest_subset ho φ).trans fun _ ⟨z, hz, rfl⟩ => (hsub hz).2
  have hpush_gc : ∀ (φ : HTest) (x : DiskPair), Continuous x.1.W →
      greenCov (x.1.dom (τ x.1)) (pushT φ) (pushT φ) = greenCov (A x) φ φ := fun φ x hWc => by
    have hdom_open : IsOpen (x.1.dom (τ x.1)) :=
      RadGen.isOpen_radialDomain (hWc.comp continuous_real_toNNReal).continuousOn
    have hA_open : IsOpen (A x) :=
      QuantumZipper.isOpen_H.inter (hdom_open.preimage (by
        -- `o.f` is continuous on `H`
        have hopen_inter : IsOpen (QuantumZipper.H ∩ o.f ⁻¹' x.1.dom (τ x.1)) :=
          ho.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hdom_open
        exact hopen_inter))
    -- Wait: cleanly use `ho.1.continuousOn.isOpen_inter_preimage` directly!
    have hA_open' : IsOpen (A x) :=
      ho.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hdom_open
    have hdom_sub : x.1.dom (τ x.1) ⊆ D := fun z ⟨y, hy⟩ => by
      have := hy.2.1 (left_mem_Icc.2 (τ x.1).2); rwa [hy.1] at this
    have himg : o.f '' A x = x.1.dom (τ x.1) := by
      ext v; constructor
      · rintro ⟨z, ⟨_, hzv⟩, rfl⟩; exact hzv
      · intro hv
        have hvD : v ∈ points dWin := by simpa [points, dWin, isOpen_ball.interior_eq] using hdom_sub hv
        obtain ⟨z, hzH, hzv⟩ := ho.2.surjOn hvD
        exact ⟨z, ⟨hzH, by rwa [hzv]⟩, hzv⟩
    exact N4_1.greenCov_subdomain_transport ho (by simpa [points, hWin, QuantumZipper.isOpen_H.interior_eq] using inter_subset_left)
      hA_open' hdom_open himg φ φ
  -- `J`-conditional char function of `H_ℍ y φ` for every `φ : HTest`!
  have hJ_cond_H : ∀ φ : HTest, ∀ᵐ x ∂J, tsupport (φ : ℂ → ℝ) ⊆ A x →
      condExp (readSigma J recd) J (fun y => cis (H_ℍ y φ)) x =
        charGaussian (against (x.1.survivorMean o.a q b C (τ x.1)) (pushT φ) -
          ∫ z, o.a.harmonic q C (o.f z) * φ z) (greenCov (A x) φ φ) := by
    intro φ
    let c₀ : ℝ := ∫ z, o.a.harmonic q C (o.f z) * φ z
    have hfac : condExp (readSigma J recd) J (fun y => cis (H_ℍ y φ)) =ᵐ[J]
        fun x => cis (-c₀) * condExp (readSigma J recd) J (fun y => cis (y.2 (pushT φ))) x := by
      have heq : (fun y => cis (H_ℍ y φ)) = fun y => cis (-c₀) * cis (y.2 (pushT φ)) := funext fun y => by
        rw [hH_eq_push φ y, ← N21_2.cis_add]; congr 1; ring
      rw [heq]; exact condExp_const_mul (cis (-c₀)) _
    have hDS_φ := (hDS.2.2.2 τ hτ).2 (pushT φ)
    filter_upwards [hfac, hDS_φ, hPath_J] with x hfx hds hpx hsub
    rw [hfx, hds (hpush_supp φ x hsub), hpush_gc φ x hpx.2.2.1]
    unfold cis charGaussian
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  -- `readSigma J recd`-measurable set `E_sub φ` =ᵐ[J] `{x | tsupport φ ⊆ A x}` for EVERY `φ : HTest`!
  have hE_ex : ∀ φ : HTest, ∃ E : Set DiskPair, MeasurableSet[readSigma J recd] E ∧
      E =ᵐ[J] {x : DiskPair | tsupport (φ : ℂ → ℝ) ⊆ A x} := fun φ => by
    let Kφ : Set ℂ := o.f '' tsupport (φ : ℂ → ℝ)
    have hK_comp : IsCompact Kφ :=
      φ.hasCompactSupport.image_of_continuousOn (ho.1.continuousOn.mono φ.tsupport_subset)
    have hK_D : Kφ ⊆ D := by
      rintro _ ⟨z, hz, rfl⟩
      simpa [points, dWin, isOpen_ball.interior_eq] using ho.2.mapsTo (φ.tsupport_subset hz)
    obtain ⟨E, hEm, hEae⟩ := exists_readSigma_subset_dom hq hv.1.1 hDS hτ hK_comp hK_D
    refine ⟨E, hEm, hEae.trans (ae_of_all _ fun x => ?_)⟩
    simp only [eq_iff_iff, mem_setOf_eq, Kφ, A]
    exact ⟨fun h z hz => ⟨φ.tsupport_subset hz, h ⟨z, hz, rfl⟩⟩, fun h _ ⟨z, hz, rfl⟩ => (h hz).2⟩
  choose E_sub hE_sub_m hE_sub_ae using hE_ex
  -- `readSigma J recd`-measurable variance `v_m φ` =ᵐ[J] `greenCov (A x) φ φ` on `{tsupport φ ⊆ A x}`!
  let v_m : HTest → DiskPair → ℝ := fun φ x =>
    -2 * Real.log ‖condExp (readSigma J recd) J (fun y => cis (H_ℍ y φ)) x‖
  have hv_m_meas : ∀ φ : HTest, Measurable[readSigma J recd] (v_m φ) := fun φ =>
    measurable_const.mul (Real.measurable_log.comp (stronglyMeasurable_condExp.measurable.norm))
  have hv_m_ae : ∀ φ : HTest, ∀ᵐ x ∂J, tsupport (φ : ℂ → ℝ) ⊆ A x → v_m φ x = greenCov (A x) φ φ := by
    intro φ
    filter_upwards [hJ_cond_H φ] with x hx hsub
    rw [show v_m φ x = -2 * Real.log ‖condExp (readSigma J recd) J (fun y => cis (H_ℍ y φ)) x‖ from rfl, hx hsub]
    unfold charGaussian
    rw [Complex.norm_exp]
    have hre : (Complex.I * ↑(against (x.1.survivorMean o.a q b C (τ x.1)) (pushT φ) -
        ∫ z, o.a.harmonic q C (o.f z) * φ z) - ↑(greenCov (A x) φ φ) / 2).re = -greenCov (A x) φ φ / 2 := by
      simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre, Real.log_exp]; ring
  -- `readSigma J recd`-measurable phase `phase_m x` =ᵐ[J] `cis (μ_Δ x)` on `{tsupport ψ ⊆ A x}`!
  let phase_m : DiskPair → ℂ := fun x =>
    (Real.exp (v_m ψ x / 2) : ℂ) * condExp (readSigma J recd) J (fun y => cis (H_ℍ y ψ)) x
  have hphase_meas : Measurable[readSigma J recd] phase_m :=
    (Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp ((hv_m_meas ψ).div_const 2))).mul
      stronglyMeasurable_condExp.measurable
  have hphase_ae : ∀ᵐ x ∂J, tsupport (ψ : ℂ → ℝ) ⊆ A x →
      phase_m x = cis (against (x.1.survivorMean o.a q b C (τ x.1)) (pushT ψ) -
        ∫ z, o.a.harmonic q C (o.f z) * ψ z) := by
    filter_upwards [hJ_cond_H ψ, hv_m_ae ψ] with x hx hvx hsub
    dsimp only [phase_m]
    rw [hx hsub, hvx hsub]
    unfold charGaussian cis
    rw [← Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  -- `readSigma J recd`-measurable index `k_n x : ℕ` with `tsupport (testFamH (k_n x)) ⊆ A x` and
  -- `greenCov (A x) (ψ - dirTest (testFamH (k_n x)))² < 1 / (n + 1)^2`!
  let goodJ : ℕ → ℕ → Set DiskPair := fun n j =>
    E_sub (testFamH j) ∩ {x | v_m (ψ - dirTest (testFamH j)) x < 1 / ((n : ℝ) + 1) ^ 2}
  have hgoodJ_m : ∀ n j, MeasurableSet[readSigma J recd] (goodJ n j) := fun n j =>
    (hE_sub_m (testFamH j)).inter (measurableSet_lt (hv_m_meas _) measurable_const)
  let k_n : ℕ → DiskPair → ℕ := fun n x =>
    if h : ∃ j : ℕ, x ∈ goodJ n j then Nat.find h else 0
  let slice : ℕ → ℕ → Set DiskPair := fun n j =>
    E_sub ψ ∩ goodJ n j ∩ ⋂ (m : ℕ) (_ : m < j), (goodJ n m)ᶜ
  have hslice_m : ∀ n j, MeasurableSet[readSigma J recd] (slice n j) := fun n j =>
    ((hE_sub_m ψ).inter (hgoodJ_m n j)).inter
      (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (hgoodJ_m n m).compl)
  have hslice_disj : ∀ n, Pairwise (Disjoint on slice n) := by
    intro n i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (mem_iInter.1 (mem_iInter.1 hxj.2 i) hlt) hxi.1.2
    · exact (mem_iInter.1 (mem_iInter.1 hxi.2 j) hgt) hxj.1.2
  have hslice_eq : ∀ n j x, x ∈ slice n j → k_n n x = j := by
    intro n j x hx
    have hex : ∃ m, x ∈ goodJ n m := ⟨j, hx.1.2⟩
    dsimp only [k_n]; rw [dif_pos hex, Nat.find_eq_iff]
    exact ⟨hx.1.2, fun m hm => mem_iInter.1 (mem_iInter.1 hx.2 m) hm⟩
  -- `J`-a.e. on `E_sub ψ`, `∃ j, x ∈ goodJ n j` (so `⋃ j, slice n j =ᵐ[J] E_sub ψ`)!
  have hcov_ae : ∀ n, ∀ᵐ x ∂J, x ∈ E_sub ψ → ∃ j : ℕ, x ∈ slice n j := by
    intro n
    have hall_E : ∀ᵐ x ∂J, ∀ j : ℕ, (x ∈ E_sub (testFamH j) ↔ tsupport (testFamH j : ℂ → ℝ) ⊆ A x) :=
      ae_all_iff.2 fun j => by
        filter_upwards [hE_sub_ae (testFamH j)] with x hx; simpa using hx
    have hall_v : ∀ᵐ x ∂J, ∀ j : ℕ, tsupport ((ψ - dirTest (testFamH j) : HTest) : ℂ → ℝ) ⊆ A x →
        v_m (ψ - dirTest (testFamH j)) x = greenCov (A x) (ψ - dirTest (testFamH j)) (ψ - dirTest (testFamH j)) :=
      ae_all_iff.2 fun j => hv_m_ae (ψ - dirTest (testFamH j))
    filter_upwards [hPath_J, hE_sub_ae ψ, hall_E, hall_v] with x hpx hEψ hEj hvj hxE
    have hψA : tsupport (ψ : ℂ → ℝ) ⊆ A x := by simpa using hEψ.1 hxE
    have hA_open : IsOpen (A x) :=
      ho.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H
        (RadGen.isOpen_radialDomain (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn)
    obtain ⟨j₀, hj₀A, hj₀v⟩ := exists_testFamH_greenCov_lt hA_open inter_subset_left ψ
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2)
    have hsub_diff : tsupport ((ψ - dirTest (testFamH j₀) : HTest) : ℂ → ℝ) ⊆ A x := by
      have hdt_sub : tsupport (dirTest (testFamH j₀) : ℂ → ℝ) ⊆ tsupport (testFamH j₀ : ℂ → ℝ) := by
        refine closure_minimal (fun w hw => ?_) isClosed_closure
        rw [Function.mem_support] at hw; by_contra hnot
        exact hw (by rw [N2_2Integrand.dirTest_apply, N2_2Integrand.negLap_eq ((testFamH j₀).contDiff.of_le (by norm_cast)),
          (InnerProductSpace.laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 hnot)).self_of_nhds]; simp [InnerProductSpace.laplacian])
      exact (tsupport_sub (ψ : ℂ → ℝ) (dirTest (testFamH j₀) : ℂ → ℝ)).trans
        (union_subset hψA (hdt_sub.trans hj₀A))
    have hex : ∃ j, x ∈ goodJ n j := ⟨j₀, (hEj j₀).2 hj₀A, by rw [hvj j₀ hsub_diff]; exact hj₀v⟩
    let j := Nat.find hex
    refine ⟨j, ⟨hxE, Nat.find_spec hex⟩, mem_iInter.2 fun m => mem_iInter.2 fun hm => Nat.find_min hex hm⟩
  have hkn_meas : ∀ n, Measurable[readSigma J recd] (k_n n) := fun n => by
    refine measurable_to_countable' fun j => ?_
    by_cases hj : j = 0
    · subst hj
      have heq : k_n n ⁻¹' {0} = goodJ n 0 ∪ (⋃ m, goodJ n m)ᶜ := by
        ext x; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion]
        dsimp only [k_n]
        by_cases h : ∃ m, x ∈ goodJ n m
        · rw [dif_pos h, Nat.find_eq_zero]; simp [h]
        · rw [dif_neg h]; simp [h]
      rw [heq]; exact (hgoodJ_m n 0).union (MeasurableSet.iUnion (hgoodJ_m n)).compl
    · have heq : k_n n ⁻¹' {j} = goodJ n j ∩ ⋂ (m : ℕ) (_ : m < j), (goodJ n m)ᶜ := by
        ext x; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff]
        dsimp only [k_n]
        by_cases h : ∃ m, x ∈ goodJ n m
        · rw [dif_pos h, Nat.find_eq_iff]
        · rw [dif_neg h]
          constructor
          · intro h0; exact absurd h0.symm hj
          · rintro ⟨hxj, -⟩; exact absurd ⟨j, hxj⟩ h
      rw [heq]; exact (hgoodJ_m n j).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (hgoodJ_m n m).compl)
  -- Define `f_n x := (⋃ j, slice n j).indicator (fun y => phase_m y * cis (H_ℍ y (dirTest (testFamH (k_n n y))))) x`
  -- and `f_lim x := (E_sub ψ).indicator (fun y => cis (H_ℍ y ψ)) x`!
  let f_n : ℕ → DiskPair → ℂ := fun n x =>
    (⋃ j, slice n j).indicator (fun y => phase_m y * cis (H_ℍ y (dirTest (testFamH (k_n n y))))) x
  let f_lim : DiskPair → ℂ := (E_sub ψ).indicator (fun y => cis (H_ℍ y ψ))
  have hH_meas : Measurable H_ℍ := measurable_pulledCentered o q C hz_pos
  have hf_n_meas : ∀ n, Measurable (f_n n) := fun n => by
    have hunion_m : MeasurableSet (⋃ j, slice n j) := MeasurableSet.iUnion fun j => hread_le _ (hslice_m n j)
    refine Measurable.indicator ?_ hunion_m
    have hH_kn : Measurable (fun y : DiskPair => H_ℍ y (dirTest (testFamH (k_n n y)))) := by
      intro s hs
      have heq : (fun y : DiskPair => H_ℍ y (dirTest (testFamH (k_n n y)))) ⁻¹' s =
          ⋃ j : ℕ, (k_n n ⁻¹' {j}) ∩ ((fun y => H_ℍ y (dirTest (testFamH j))) ⁻¹' s) := by
        ext y; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
        exact ⟨fun hy => ⟨k_n n y, rfl, hy⟩, fun ⟨j, hj, hy⟩ => hj ▸ hy⟩
      rw [heq]
      refine MeasurableSet.iUnion fun j => (hread_le _ ((hkn_meas n) (measurableSet_singleton j))).inter ?_
      exact ((N25_2.measurable_eval (dirTest (testFamH j))).comp hH_meas) hs
    exact (hphase_meas.mono hread_le le_rfl).mul ((Continuous.measurable (by unfold cis; fun_prop)).comp hH_kn)
  have hf_lim_meas : Measurable f_lim :=
    ((Continuous.measurable (by unfold cis; fun_prop)).comp
      ((N25_2.measurable_eval ψ).comp hH_meas)).indicator (hread_le _ (hE_sub_m ψ))
  -- Pointwise norm bound `‖f_n n x‖ ≤ 1` `J`-a.e. (and `Q`-a.e.)!
  have hphase_norm_ae : ∀ᵐ x ∂J, x ∈ E_sub ψ → ‖phase_m x‖ = 1 := by
    filter_upwards [hphase_ae, hE_sub_ae ψ] with x hpx hEψ hxE
    rw [hpx (by simpa using hEψ.1 hxE)]; simp [cis]
  -- **Step 2e**: `L²(J)` convergence `∫ ‖f_lim - f_n n‖^2 ∂J ≤ 1 / (n + 1)^2`!
  -- First, for each `j`, `against (r.survivorMean o.a q b C t) (pushT (dirTest (testFamH j))) - ∫ o.a.harmonic (o.f z) * dirTest (testFamH j) z = 0`
  -- on `tsupport (testFamH j) ⊆ A x` because `r.survivorMean ∘ o.f - o.a.harmonic ∘ o.f` is harmonic on `A x`!
  have hharm_kill : ∀ (j : ℕ) (x : DiskPair),
      x.1.life = ⊤ → x.1.valid → Continuous x.1.W →
      tsupport (testFamH j : ℂ → ℝ) ⊆ A x →
      against (x.1.survivorMean o.a q b C (τ x.1)) (pushT (dirTest (testFamH j))) -
        ∫ z, o.a.harmonic q C (o.f z) * dirTest (testFamH j) z = 0 := by
    intro j x hlife hval hWc hjA
    have hWct := (hWc.comp continuous_real_toNNReal).continuousOn
    have hdom_open : IsOpen (x.1.dom (τ x.1)) := RadGen.isOpen_radialDomain hWct
    have hA_open : IsOpen (A x) := ho.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hdom_open
    have hsurv_dom : Harmonic (x.1.dom (τ x.1)) (x.1.survivorMean o.a q b C (τ x.1)) := by
      have hrg_d : DifferentiableOn ℂ (x.1.g (τ x.1)) (x.1.dom (τ x.1)) := fun z hz =>
        (N21_1Pair.radialMap_deriv_inverse hWct hz).differentiableAt.differentiableWithinAt
      have hrg_maps : MapsTo (x.1.g (τ x.1)) (x.1.dom (τ x.1)) D :=
        (hval.2 (τ x.1) (by rw [hlife]; exact ENNReal.coe_lt_top)).2.2.2.1.1.mapsTo
      have h1 : Harmonic (x.1.dom (τ x.1)) (fun v => (x.1.atCut o.a (τ x.1)).harmonic q C (x.1.g (τ x.1) v)) :=
        LQGMetric.harmonicOnNhd_comp_holo RadGen.isOpen_D hdom_open
          (N21_1.harmonic_harmonic (x.1.atCut o.a (τ x.1)) q C) hrg_d hrg_maps
      have hlr_d := (N21_1Pair.radialMap_logRatio_spec (W := x.1.W) (T := τ x.1) hWct).1
      have hld_d := (N21_1Pair.radialMap_logDeriv_spec (W := x.1.W) (T := τ x.1) hWct).1
      intro v hv
      exact (((h1 v hv).add ((hlr_d.analyticOnNhd hdom_open v hv).harmonicAt_im.const_smul _)).sub
        ((hld_d.analyticOnNhd hdom_open v hv).harmonicAt_im.const_smul _)).add
        ((hlr_d.analyticOnNhd hdom_open v hv).harmonicAt_re.const_smul _)
    let g_harm : ℂ → ℝ := fun z => x.1.survivorMean o.a q b C (τ x.1) (o.f z) - o.a.harmonic q C (o.f z)
    have hg_harm : Harmonic (A x) g_harm := by
      have h1 : Harmonic (A x) (fun z => x.1.survivorMean o.a q b C (τ x.1) (o.f z)) :=
        LQGMetric.harmonicOnNhd_comp_holo hdom_open hA_open hsurv_dom
          (ho.1.mono inter_subset_left) (fun z hz => hz.2)
      have h2 : Harmonic (A x) (fun z => o.a.harmonic q C (o.f z)) :=
        LQGMetric.harmonicOnNhd_comp_holo RadGen.isOpen_D hA_open (N21_1.harmonic_harmonic o.a q C)
          (ho.1.mono inter_subset_left) (fun z hz => by simpa [points, dWin, isOpen_ball.interior_eq] using ho.2.mapsTo hz.1)
      intro z hz; exact (h1 z hz).sub (h2 z hz)
    -- Rewrite LHS as `∫ z, g_harm z * dirTest (testFamH j) z` via `integral_mul_confPushTest`!
    have hdt_sub : tsupport (dirTest (testFamH j) : ℂ → ℝ) ⊆ tsupport (testFamH j : ℂ → ℝ) := by
      refine closure_minimal (fun w hw => ?_) isClosed_closure
      rw [Function.mem_support] at hw; by_contra hnot
      exact hw (by rw [N2_2Integrand.dirTest_apply, N2_2Integrand.negLap_eq ((testFamH j).contDiff.of_le (by norm_cast)),
        (InnerProductSpace.laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 hnot)).self_of_nhds]; simp [InnerProductSpace.laplacian])
    have h1 : against (x.1.survivorMean o.a q b C (τ x.1)) (pushT (dirTest (testFamH j))) =
        ∫ z, x.1.survivorMean o.a q b C (τ x.1) (o.f z) * dirTest (testFamH j) z := by
      unfold against pushT
      exact SupercriticalConformalCovariance.integral_mul_confPushTest ho (dirTest (testFamH j))
        (x.1.survivorMean o.a q b C (τ x.1))
    have hi1 : Integrable (fun z => x.1.survivorMean o.a q b C (τ x.1) (o.f z) * dirTest (testFamH j) z) := by
      have hcont : Continuous (fun z => x.1.survivorMean o.a q b C (τ x.1) (o.f z) * dirTest (testFamH j) z) := by
        rw [continuous_iff_continuousAt]; intro z
        by_cases hzA : z ∈ A x
        · exact ((hsurv_dom (o.f z) hzA.2).1.continuousAt.comp (ho.1.continuousOn.continuousAt
            (QuantumZipper.isOpen_H.mem_nhds hzA.1))).mul (dirTest (testFamH j)).continuous.continuousAt
        · exact continuousAt_const.congr (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm =>
            hzA (hjA (hdt_sub hm))) fun w hw => by simp [hw])
      exact hcont.integrable_of_hasCompactSupport ((dirTest (testFamH j)).hasCompactSupport.mul_left)
    have hi2 : Integrable (fun z => o.a.harmonic q C (o.f z) * dirTest (testFamH j) z) := by
      have hcont : Continuous (fun z => o.a.harmonic q C (o.f z) * dirTest (testFamH j) z) := by
        rw [continuous_iff_continuousAt]; intro z
        by_cases hzH : z ∈ QuantumZipper.H
        · exact ((N21_1.harmonic_harmonic o.a q C (o.f z) (by simpa [points, dWin, isOpen_ball.interior_eq] using ho.2.mapsTo hzH)).1.continuousAt.comp
            (ho.1.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hzH))).mul (dirTest (testFamH j)).continuous.continuousAt
        · exact continuousAt_const.congr (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm =>
            hzH ((dirTest (testFamH j)).tsupport_subset hm)) fun w hw => by simp [hw])
      exact hcont.integrable_of_hasCompactSupport ((dirTest (testFamH j)).hasCompactSupport.mul_left)
    rw [h1, ← integral_sub hi1 hi2]
    have hsub_eq : (fun z => x.1.survivorMean o.a q b C (τ x.1) (o.f z) * dirTest (testFamH j) z -
        o.a.harmonic q C (o.f z) * dirTest (testFamH j) z) =
        fun z => g_harm z * dirTest (testFamH j) z := funext fun z => by dsimp only [g_harm]; ring
    rw [hsub_eq]
    -- Green's identity with smooth cutoff `χ` (`= 1` on open `O ⊇ tsupport (testFamH j)`, `tsupport χ ⊆ A x`)!
    obtain ⟨O, hO_open, hηO, hO_comp, hO_sub⟩ :=
      exists_open_between_and_isCompact_closure (testFamH j).hasCompactSupport hA_open hjA
    obtain ⟨χ, hχ_cd, hχ_cs, hχ_one, hχ_supp⟩ := InteractingSLE.GFF.exists_cutoff hO_comp hA_open hO_sub
    let w : ℂ → ℝ := fun z => χ z * g_harm z
    have hw_cd : ContDiff ℝ 2 w := by
      rw [contDiff_iff_contDiffAt]; intro z
      by_cases hzA : z ∈ A x
      · exact ((hχ_cd.of_le (by norm_cast)).contDiffAt).mul
          ((hg_harm z hzA).1.analyticAt.contDiffAt.of_le (by norm_cast))
      · exact contDiffAt_const.congr_of_eventuallyEq
          (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm => hzA (hχ_supp hm)) fun y hy => by simp [w, hy])
    have hw_cs : HasCompactSupport w := hχ_cs.mul_right
    have hF1 := QuantumZipper.K3.integral_gradInner_eq_neg_integral_mul_laplacian
      (hw_cd.of_le (by norm_num)) ((testFamH j).contDiff.of_le (by norm_cast)) (testFamH j).hasCompactSupport
    have hF2 := QuantumZipper.K3.integral_gradInner_eq_neg_integral_mul_laplacian
      ((testFamH j).contDiff.of_le (by norm_cast)) hw_cd hw_cs
    simp only [QuantumZipper.K3.gradInner_comm_k3 w (testFamH j : ℂ → ℝ)] at hF1
    have hlap_eq : ∫ z, w z * InnerProductSpace.laplacian (testFamH j : ℂ → ℝ) z =
        ∫ z, (testFamH j : ℂ → ℝ) z * InnerProductSpace.laplacian w z := by linarith
    have hlap_w_zero : ∀ z, (testFamH j : ℂ → ℝ) z * InnerProductSpace.laplacian w z = 0 := fun z => by
      by_cases hts : z ∈ tsupport (testFamH j : ℂ → ℝ)
      · have hev : w =ᶠ[𝓝 z] g_harm :=
          Eventually.mono (hO_open.mem_nhds (hηO hts)) fun y hy => by simp [w, hχ_one (subset_closure hy)]
        have hΔ0 : InnerProductSpace.laplacian w z = 0 := by
          rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds]; exact (hg_harm z (hjA hts)).2.self_of_nhds
        rw [hΔ0, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hts, zero_mul]
    have h_int_w : ∫ z, w z * InnerProductSpace.laplacian (testFamH j : ℂ → ℝ) z = 0 := by
      rw [hlap_eq]; simp [hlap_w_zero]
    have hdt_eq : (fun z => g_harm z * dirTest (testFamH j) z) =
        fun z => (-(2 * π)⁻¹) * (w z * InnerProductSpace.laplacian (testFamH j : ℂ → ℝ) z) := funext fun z => by
      rw [N2_2Integrand.dirTest_apply, N2_2Integrand.negLap_eq ((testFamH j).contDiff.of_le (by norm_cast))]
      by_cases hts : z ∈ tsupport (testFamH j : ℂ → ℝ)
      · simp only [w, hχ_one (subset_closure (hηO hts)), one_mul]; ring
      · have hΔ0 : InnerProductSpace.laplacian (testFamH j : ℂ → ℝ) z = 0 := by
          rw [(InnerProductSpace.laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 hts)).self_of_nhds]
          simp [InnerProductSpace.laplacian]
        simp [hΔ0]
    rw [hdt_eq, integral_const_mul, h_int_w, mul_zero]
  -- Now bound `∫⁻ x, ENNReal.ofReal (‖f_lim x - f_n n x‖ ^ 2) ∂J ≤ ENNReal.ofReal (1 / (n + 1)^2)`!
  have hL2_bd : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (‖f_lim x - f_n n x‖ ^ 2) ∂J ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    have hpiece_eq : ∀ᵐ x ∂J,
        ENNReal.ofReal (‖f_lim x - f_n n x‖ ^ 2) =
        ∑' j : ℕ, (slice n j).indicator (fun y => ENNReal.ofReal (‖cis (H_ℍ y ψ) - phase_m y * cis (H_ℍ y (dirTest (testFamH j)))‖ ^ 2)) x := by
      filter_upwards [hcov_ae n] with x hcx
      by_cases hxE : x ∈ E_sub ψ
      · obtain ⟨j, hxj⟩ := hcx hxE
        have hmem_u : x ∈ ⋃ m, slice n m := mem_iUnion.2 ⟨j, hxj⟩
        have htsum : (∑' m : ℕ, (slice n m).indicator
            (fun y => ENNReal.ofReal (‖cis (H_ℍ y ψ) - phase_m y * cis (H_ℍ y (dirTest (testFamH m)))‖ ^ 2)) x) =
            ENNReal.ofReal (‖cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖ ^ 2) := by
          rw [tsum_eq_single j]
          · exact indicator_of_mem hxj _
          · intro m hmj
            exact indicator_of_notMem (fun hxm => Set.disjoint_left.1 (hslice_disj n hmj) hxm hxj) _
        rw [htsum]; dsimp only [f_lim, f_n]
        rw [indicator_of_mem hxE, indicator_of_mem hmem_u, hslice_eq n j x hxj]
      · have hnot_u : x ∉ ⋃ m, slice n m := fun h => by
          obtain ⟨m, hm⟩ := mem_iUnion.1 h; exact hxE hm.1.1
        have htsum : (∑' m : ℕ, (slice n m).indicator
            (fun y => ENNReal.ofReal (‖cis (H_ℍ y ψ) - phase_m y * cis (H_ℍ y (dirTest (testFamH m)))‖ ^ 2)) x) = 0 := by
          refine tsum_eq_zero fun m => indicator_of_notMem (fun hm => hxE hm.1.1) _
        rw [htsum]; dsimp only [f_lim, f_n]
        rw [indicator_of_notMem hxE, indicator_of_notMem hnot_u, sub_self, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hpiece_eq, lintegral_tsum fun j =>
      ((ENNReal.measurable_ofReal.comp ((((Continuous.measurable (by unfold cis; fun_prop)).comp
        ((N25_2.measurable_eval ψ).comp hH_meas)).sub ((hphase_meas.mono hread_le le_rfl).mul
        ((Continuous.measurable (by unfold cis; fun_prop)).comp ((N25_2.measurable_eval _).comp hH_meas)))).norm.pow_const 2)).indicator
        (hread_le _ (hslice_m n j))).aemeasurable]
    -- Bound each slice `j` by `ENNReal.ofReal (1 / (n + 1)^2) * J (slice n j)`!
    have hslice_bd : ∀ j : ℕ,
        ∫⁻ x, (slice n j).indicator (fun y => ENNReal.ofReal (‖cis (H_ℍ y ψ) - phase_m y * cis (H_ℍ y (dirTest (testFamH j)))‖ ^ 2)) x ∂J ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) * J (slice n j) := by
      intro j
      rw [lintegral_indicator (hread_le _ (hslice_m n j))]
      let φj : HTest := ψ - dirTest (testFamH j)
      have hnorm_id : ∀ᵐ x ∂J.restrict (slice n j),
          ‖cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖ ^ 2 =
          2 - 2 * (star (phase_m x) * cis (H_ℍ x φj)).re := by
        filter_upwards [ae_restrict_of_ae hphase_norm_ae, ae_restrict_mem (hread_le _ (hslice_m n j))] with x hpn hxs
        have hp1 : ‖phase_m x‖ = 1 := hpn hxs.1.1
        have h1 : ‖cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖ =
            ‖star (phase_m x) * cis (H_ℍ x φj) - 1‖ := by
          have hmul : phase_m x * cis (H_ℍ x (dirTest (testFamH j))) * (star (phase_m x) * cis (H_ℍ x φj) - 1) =
              cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j))) := by
            have hpp : phase_m x * star (phase_m x) = 1 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp1, one_pow, Complex.ofReal_one]
            have hcis : cis (H_ℍ x (dirTest (testFamH j))) * cis (H_ℍ x φj) = cis (H_ℍ x ψ) := by
              rw [← N21_2.cis_add]; congr 1
              dsimp only [φj]; rw [map_sub]; ring
            calc phase_m x * cis (H_ℍ x (dirTest (testFamH j))) * (star (phase_m x) * cis (H_ℍ x φj) - 1)
                = (phase_m x * star (phase_m x)) * (cis (H_ℍ x (dirTest (testFamH j))) * cis (H_ℍ x φj)) -
                  phase_m x * cis (H_ℍ x (dirTest (testFamH j))) := by ring
              _ = cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j))) := by rw [hpp, hcis, one_mul]
          rw [← hmul, norm_mul, norm_mul, hp1, one_mul, show ‖cis (H_ℍ x (dirTest (testFamH j)))‖ = 1 from norm_cis _, one_mul]
        rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_mul,
          Complex.normSq_conj, Complex.normSq_eq_norm_sq, hp1, one_pow, one_mul,
          Complex.normSq_eq_norm_sq, show ‖cis (H_ℍ x φj)‖ = 1 from norm_cis _, one_pow]
        simp [Complex.mul_re, Complex.one_re, Complex.one_im]
        ring
      have hInt_norm : IntegrableOn (fun x => ‖cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖ ^ 2) (slice n j) J := by
        refine IntegrableOn.mono' (integrableOn_const (hs := measure_lt_top J _))
          ((((Continuous.measurable (by unfold cis; fun_prop)).comp ((N25_2.measurable_eval ψ).comp hH_meas)).sub
            ((hphase_meas.mono hread_le le_rfl).mul ((Continuous.measurable (by unfold cis; fun_prop)).comp
            ((N25_2.measurable_eval _).comp hH_meas)))).norm.pow_const 2).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_of_ae hphase_norm_ae, ae_restrict_mem (hread_le _ (hslice_m n j))] with x hpn hxs
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have htri : ‖cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖ ≤ 2 := by
          calc ‖cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖
              ≤ ‖cis (H_ℍ x ψ)‖ + ‖phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖ := norm_sub_le _ _
            _ = 1 + ‖phase_m x‖ * 1 := by rw [norm_mul, norm_cis, norm_cis]
            _ = 2 := by rw [hpn hxs.1.1]; norm_num
        nlinarith [norm_nonneg (cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j))))]
      rw [← ofReal_integral_eq_lintegral_ofReal hInt_norm (ae_of_all _ fun _ => sq_nonneg _)]
      -- Compute `∫ x in slice n j, (2 - 2 * (star (phase_m x) * cis (H_ℍ x φj)).re) ∂J` via `setIntegral_condExp`!
      have hprod_int : Integrable (fun x => (slice n j).indicator (fun y => star (phase_m y) * cis (H_ℍ y φj)) x) J := by
        refine (integrable_const (1 : ℝ)).mono'
          ((((Complex.continuous_conj.measurable.comp (hphase_meas.mono hread_le le_rfl)).mul
            ((Continuous.measurable (by unfold cis; fun_prop)).comp ((N25_2.measurable_eval φj).comp hH_meas))).indicator
            (hread_le _ (hslice_m n j))).aestronglyMeasurable) ?_
        filter_upwards [hphase_norm_ae] with x hpn
        by_cases hxs : x ∈ slice n j
        · rw [indicator_of_mem hxs, norm_mul, norm_star, hpn hxs.1.1, norm_cis, mul_one]
        · rw [indicator_of_notMem hxs, norm_zero]; exact zero_le_one
      have hce_prod : ∫ x in slice n j, star (phase_m x) * cis (H_ℍ x φj) ∂J =
          ∫ x in slice n j, star (phase_m x) * condExp (readSigma J recd) J (fun y => cis (H_ℍ y φj)) x ∂J := by
        have h1 : ∫ x in slice n j, star (phase_m x) * cis (H_ℍ x φj) ∂J =
            ∫ x in slice n j, (slice n j).indicator (fun y => star (phase_m y) * cis (H_ℍ y φj)) x ∂J :=
          (setIntegral_indicator (hread_le _ (hslice_m n j))).symm
        rw [h1, ← setIntegral_condExp hread_le hprod_int (hslice_m n j)]
        have hpull : condExp (readSigma J recd) J
            (fun y => (slice n j).indicator (fun z => star (phase_m z) * cis (H_ℍ z φj)) y) =ᵐ[J]
            fun x => ((slice n j).indicator (fun z => star (phase_m z)) x) *
              condExp (readSigma J recd) J (fun y => cis (H_ℍ y φj)) x := by
          have heq : (fun y => (slice n j).indicator (fun z => star (phase_m z) * cis (H_ℍ z φj)) y) =
              fun y => ((slice n j).indicator (fun z => star (phase_m z)) y) * cis (H_ℍ y φj) := funext fun y => by
            by_cases hy : y ∈ slice n j <;> simp [hy]
          rw [heq]
          refine condExp_mul_of_stronglyMeasurable_left
            ((Complex.continuous_conj.measurable.comp hphase_meas).stronglyMeasurable.indicator (hslice_m n j))
            (by rwa [← heq])
            ((integrable_const (1 : ℝ)).mono' (((Continuous.measurable (by unfold cis; fun_prop)).comp
              ((N25_2.measurable_eval φj).comp hH_meas)).aestronglyMeasurable) (ae_of_all _ fun _ => by simp [cis]))
        refine setIntegral_congr_ae (hread_le _ (hslice_m n j)) ?_
        filter_upwards [hpull] with x hx hxs
        rw [hx, indicator_of_mem hxs]
      have hre_eval : ∀ᵐ x ∂J.restrict (slice n j),
          (star (phase_m x) * condExp (readSigma J recd) J (fun y => cis (H_ℍ y φj)) x).re =
          Real.exp (-greenCov (A x) φj φj / 2) ∧ greenCov (A x) φj φj < 1 / ((n : ℝ) + 1) ^ 2 := by
        filter_upwards [ae_restrict_of_ae hPath_J, ae_restrict_of_ae (hE_sub_ae ψ),
          ae_restrict_of_ae (hE_sub_ae (testFamH j)), ae_restrict_of_ae hphase_ae,
          ae_restrict_of_ae (hJ_cond_H φj), ae_restrict_of_ae (hv_m_ae φj),
          ae_restrict_mem (hread_le _ (hslice_m n j))] with x hpx hEψ hEj hph hJφ hvφ hxs
        have hψA : tsupport (ψ : ℂ → ℝ) ⊆ A x := by simpa using hEψ.1 hxs.1.1
        have hjA : tsupport (testFamH j : ℂ → ℝ) ⊆ A x := by simpa using hEj.1 hxs.1.2.1
        have hdt_sub : tsupport (dirTest (testFamH j) : ℂ → ℝ) ⊆ tsupport (testFamH j : ℂ → ℝ) := by
          refine closure_minimal (fun w hw => ?_) isClosed_closure
          rw [Function.mem_support] at hw; by_contra hnot
          exact hw (by rw [N2_2Integrand.dirTest_apply, N2_2Integrand.negLap_eq ((testFamH j).contDiff.of_le (by norm_cast)),
            (InnerProductSpace.laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 hnot)).self_of_nhds]; simp [InnerProductSpace.laplacian])
        have hφA : tsupport (φj : ℂ → ℝ) ⊆ A x :=
          (tsupport_sub (ψ : ℂ → ℝ) (dirTest (testFamH j) : ℂ → ℝ)).trans (union_subset hψA (hdt_sub.trans hjA))
        have hkill := hharm_kill j x hpx.1 hpx.2.1 hpx.2.2.1 hjA
        have hmean_eq : against (x.1.survivorMean o.a q b C (τ x.1)) (pushT φj) -
            ∫ z, o.a.harmonic q C (o.f z) * φj z =
            against (x.1.survivorMean o.a q b C (τ x.1)) (pushT ψ) -
            ∫ z, o.a.harmonic q C (o.f z) * ψ z := by
          have hlin : pushT φj = pushT ψ - pushT (dirTest (testFamH j)) := map_sub (confPushTest ho) _ _
          have ha_lin : against (x.1.survivorMean o.a q b C (τ x.1)) (pushT φj) =
              against (x.1.survivorMean o.a q b C (τ x.1)) (pushT ψ) -
              against (x.1.survivorMean o.a q b C (τ x.1)) (pushT (dirTest (testFamH j))) := by
            unfold against; rw [hlin]
            have h1 : Integrable (fun z => x.1.survivorMean o.a q b C (τ x.1) z * pushT ψ z) := by
              rw [SupercriticalConformalCovariance.integral_mul_confPushTest ho ψ] at *
              -- Use `N25_2.regular_apply` / direct compact support continuity on `x.1.dom (τ x.1)`!
              have hWct := (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn
              have hdom_open := RadGen.isOpen_radialDomain hWct
              have hsurv_c : ContinuousOn (x.1.survivorMean o.a q b C (τ x.1)) (x.1.dom (τ x.1)) := by
                have hrg_c : ContinuousOn (x.1.g (τ x.1)) (x.1.dom (τ x.1)) :=
                  (fun z hz => (N21_1Pair.radialMap_deriv_inverse hWct hz).differentiableAt.differentiableWithinAt :
                    DifferentiableOn ℂ (x.1.g (τ x.1)) (x.1.dom (τ x.1))).continuousOn
                have hrg_m := (hpx.2.1.2 (τ x.1) (by rw [hpx.1]; exact ENNReal.coe_lt_top)).2.2.2.1.1.mapsTo
                have h1 := (fun z hz => (N21_1.harmonic_harmonic (x.1.atCut o.a (τ x.1)) q C z hz).1.continuousAt.continuousWithinAt :
                  ContinuousOn ((x.1.atCut o.a (τ x.1)).harmonic q C) D).comp hrg_c hrg_m
                have h2 := (N21_1Pair.radialMap_logRatio_spec (W := x.1.W) (T := τ x.1) hWct).1.continuousOn
                have h3 := (N21_1Pair.radialMap_logDeriv_spec (W := x.1.W) (T := τ x.1) hWct).1.continuousOn
                exact ((h1.add (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2))).sub
                  (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h3))).add
                  (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h2))
              have hcont : Continuous (fun z => x.1.survivorMean o.a q b C (τ x.1) z * pushT ψ z) := by
                rw [continuous_iff_continuousAt]; intro z
                by_cases hzd : z ∈ x.1.dom (τ x.1)
                · exact (hsurv_c.continuousAt (hdom_open.mem_nhds hzd)).mul (pushT ψ).continuous.continuousAt
                · exact continuousAt_const.congr (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm =>
                    hzd (hpush_supp ψ x hψA hm)) fun w hw => by simp [hw])
              exact hcont.integrable_of_hasCompactSupport ((pushT ψ).hasCompactSupport.mul_left)
            have h2 : Integrable (fun z => x.1.survivorMean o.a q b C (τ x.1) z * pushT (dirTest (testFamH j)) z) := by
              have hWct := (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn
              have hdom_open := RadGen.isOpen_radialDomain hWct
              have hsurv_c : ContinuousOn (x.1.survivorMean o.a q b C (τ x.1)) (x.1.dom (τ x.1)) := by
                have hrg_c : ContinuousOn (x.1.g (τ x.1)) (x.1.dom (τ x.1)) :=
                  (fun z hz => (N21_1Pair.radialMap_deriv_inverse hWct hz).differentiableAt.differentiableWithinAt :
                    DifferentiableOn ℂ (x.1.g (τ x.1)) (x.1.dom (τ x.1))).continuousOn
                have hrg_m := (hpx.2.1.2 (τ x.1) (by rw [hpx.1]; exact ENNReal.coe_lt_top)).2.2.2.1.1.mapsTo
                have h1 := (fun z hz => (N21_1.harmonic_harmonic (x.1.atCut o.a (τ x.1)) q C z hz).1.continuousAt.continuousWithinAt :
                  ContinuousOn ((x.1.atCut o.a (τ x.1)).harmonic q C) D).comp hrg_c hrg_m
                have h2 := (N21_1Pair.radialMap_logRatio_spec (W := x.1.W) (T := τ x.1) hWct).1.continuousOn
                have h3 := (N21_1Pair.radialMap_logDeriv_spec (W := x.1.W) (T := τ x.1) hWct).1.continuousOn
                exact ((h1.add (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2))).sub
                  (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h3))).add
                  (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h2))
              have hcont : Continuous (fun z => x.1.survivorMean o.a q b C (τ x.1) z * pushT (dirTest (testFamH j)) z) := by
                rw [continuous_iff_continuousAt]; intro z
                by_cases hzd : z ∈ x.1.dom (τ x.1)
                · exact (hsurv_c.continuousAt (hdom_open.mem_nhds hzd)).mul (pushT (dirTest (testFamH j))).continuous.continuousAt
                · exact continuousAt_const.congr (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm =>
                    hzd (hpush_supp (dirTest (testFamH j)) x (hdt_sub.trans hjA) hm)) fun w hw => by simp [hw])
              exact hcont.integrable_of_hasCompactSupport ((pushT (dirTest (testFamH j))).hasCompactSupport.mul_left)
            rw [← integral_sub h1 h2]
            exact integral_congr_ae (ae_of_all _ fun z => by simp [mul_sub])
          have hh_lin : ∫ z, o.a.harmonic q C (o.f z) * φj z =
              (∫ z, o.a.harmonic q C (o.f z) * ψ z) - ∫ z, o.a.harmonic q C (o.f z) * dirTest (testFamH j) z := by
            have h1 := N4_1.integrable_mul_test_locW (ContinuousOn.locallyIntegrableOn
              (fun z hzH => (N21_1.harmonic_harmonic o.a q C (o.f z) (by simpa [points, dWin, isOpen_ball.interior_eq] using ho.2.mapsTo hzH)).1.continuousAt.continuousWithinAt.comp
                (ho.1.continuousOn z hzH) (fun _ hw => by simpa [points, dWin, isOpen_ball.interior_eq] using ho.2.mapsTo hw))
              QuantumZipper.isOpen_H.measurableSet) ψ
            have h2 := N4_1.integrable_mul_test_locW (ContinuousOn.locallyIntegrableOn
              (fun z hzH => (N21_1.harmonic_harmonic o.a q C (o.f z) (by simpa [points, dWin, isOpen_ball.interior_eq] using ho.2.mapsTo hzH)).1.continuousAt.continuousWithinAt.comp
                (ho.1.continuousOn z hzH) (fun _ hw => by simpa [points, dWin, isOpen_ball.interior_eq] using ho.2.mapsTo hw))
              QuantumZipper.isOpen_H.measurableSet) (dirTest (testFamH j))
            rw [← integral_sub h1 h2]
            exact integral_congr_ae (ae_of_all _ fun z => by dsimp only [φj]; simp [mul_sub])
          linarith
        rw [hph hψA, hJφ hφA, hmean_eq]
        refine ⟨?_, ?_⟩
        · unfold cis charGaussian
          have hst : star (Complex.exp (↑(against (x.1.survivorMean o.a q b C (τ x.1)) (pushT ψ) -
              ∫ z, o.a.harmonic q C (o.f z) * ψ z) * I)) =
              Complex.exp (-(↑(against (x.1.survivorMean o.a q b C (τ x.1)) (pushT ψ) -
              ∫ z, o.a.harmonic q C (o.f z) * ψ z) * I)) := by
            rw [Complex.star_def, ← Complex.exp_conj]; simp
          rw [hst, ← Complex.exp_add]
          have he : -(↑(against (x.1.survivorMean o.a q b C (τ x.1)) (pushT ψ) -
              ∫ z, o.a.harmonic q C (o.f z) * ψ z) * I) +
              (I * ↑(against (x.1.survivorMean o.a q b C (τ x.1)) (pushT ψ) -
              ∫ z, o.a.harmonic q C (o.f z) * ψ z) - ↑(greenCov (A x) φj φj) / 2) =
              ((-greenCov (A x) φj φj / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [he, ← Complex.ofReal_exp, Complex.ofReal_re]
        · rw [← hvφ hφA]; exact hxs.1.2.2
      have hInt_le : ∫ x in slice n j, ‖cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖ ^ 2 ∂J ≤
          (1 / ((n : ℝ) + 1) ^ 2) * J.real (slice n j) := by
        rw [integral_congr_ae hnorm_id]
        have hi_re : IntegrableOn (fun x => (star (phase_m x) * cis (H_ℍ x φj)).re) (slice n j) J := by
          have := Complex.reCLM.integrable_comp (hprod_int.integrableOn (s := slice n j))
          refine this.congr_fun (fun x hx => by simp [hx]) (hread_le _ (hslice_m n j))
        have hi_re_ce : IntegrableOn (fun x => (star (phase_m x) * condExp (readSigma J recd) J (fun y => cis (H_ℍ y φj)) x).re) (slice n j) J := by
          refine IntegrableOn.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_lt_top J _))
            (Complex.continuous_re.measurable.comp ((Complex.continuous_conj.measurable.comp (hphase_meas.mono hread_le le_rfl)).mul
              stronglyMeasurable_condExp.measurable)).aestronglyMeasurable ?_
          filter_upwards [hre_eval] with x ⟨hx, _⟩
          rw [hx, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.2 (by
            have h0 : 0 ≤ greenCov (A x) φj φj := by
              -- `greenCov = ‖covVec‖^2 ≥ 0` via `N2_2Integrand.greenCov_eq_inner`? Even simpler: `exp(-v/2) ≤ 1` when `v ≥ 0`!
              -- Wait: `greenCov (A x) φj φj = greenCov (x.1.dom (τ x.1)) (pushT φj) (pushT φj) ≥ 0` or `dualNormSq ≥ 0`!
              have hA_open_x : IsOpen (A x) :=
                ho.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H
                  (RadGen.isOpen_radialDomain (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn)
              exact InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg hA_open_x inter_subset_left φj
            linarith)
        rw [integral_sub (integrableOn_const (hs := measure_lt_top J _)) (hi_re.const_mul 2),
          integral_const_mul, show ∫ x in slice n j, (star (phase_m x) * cis (H_ℍ x φj)).re ∂J =
            (∫ x in slice n j, star (phase_m x) * cis (H_ℍ x φj) ∂J).re from
              (Complex.reCLM.integral_comp_comm (hprod_int.integrableOn (s := slice n j) |>.congr_fun
                (fun x hx => by simp [hx]) (hread_le _ (hslice_m n j)))).symm,
          hce_prod, Complex.reCLM.integral_comp_comm (by
            -- Integrability of `star (phase_m) * condExp` on `slice n j`
            refine IntegrableOn.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_lt_top J _))
              ((Complex.continuous_conj.measurable.comp (hphase_meas.mono hread_le le_rfl)).mul
                stronglyMeasurable_condExp.measurable).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_of_ae hphase_norm_ae, ae_restrict_of_ae (hJ_cond_H φj),
              ae_restrict_of_ae (hE_sub_ae ψ), ae_restrict_of_ae (hE_sub_ae (testFamH j)),
              ae_restrict_mem (hread_le _ (hslice_m n j))] with x hpn hJφ hEψ hEj hxs
            have hψA : tsupport (ψ : ℂ → ℝ) ⊆ A x := by simpa using hEψ.1 hxs.1.1
            have hjA : tsupport (testFamH j : ℂ → ℝ) ⊆ A x := by simpa using hEj.1 hxs.1.2.1
            have hdt_sub : tsupport (dirTest (testFamH j) : ℂ → ℝ) ⊆ tsupport (testFamH j : ℂ → ℝ) := by
              refine closure_minimal (fun w hw => ?_) isClosed_closure
              rw [Function.mem_support] at hw; by_contra hnot
              exact hw (by rw [N2_2Integrand.dirTest_apply, N2_2Integrand.negLap_eq ((testFamH j).contDiff.of_le (by norm_cast)),
                (InnerProductSpace.laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 hnot)).self_of_nhds]; simp [InnerProductSpace.laplacian])
            have hφA : tsupport (φj : ℂ → ℝ) ⊆ A x :=
              (tsupport_sub (ψ : ℂ → ℝ) (dirTest (testFamH j) : ℂ → ℝ)).trans (union_subset hψA (hdt_sub.trans hjA))
            rw [norm_mul, norm_star, hpn hxs.1.1, one_mul, hJφ hφA]
            unfold charGaussian; rw [Complex.norm_exp]
            simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub, Complex.div_ofNat_re]
            exact Real.exp_le_one_iff.2 (by
              have h0 : 0 ≤ greenCov (A x) φj φj :=
                InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg
                  (ho.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H
                    (RadGen.isOpen_radialDomain (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn))
                  inter_subset_left φj
              linarith)),
          ← integral_const_mul, ← integral_sub (integrableOn_const (hs := measure_lt_top J _)) (hi_re_ce.const_mul 2)]
        have hpt_le : ∀ᵐ x ∂J.restrict (slice n j),
            (2 : ℝ) - 2 * (star (phase_m x) * condExp (readSigma J recd) J (fun y => cis (H_ℍ y φj)) x).re ≤
            1 / ((n : ℝ) + 1) ^ 2 := by
          filter_upwards [hre_eval] with x ⟨hx, hlt⟩
          rw [hx]
          have hexp : 1 - greenCov (A x) φj φj / 2 ≤ Real.exp (-greenCov (A x) φj φj / 2) := by
            have := Real.add_one_le_exp (-greenCov (A x) φj φj / 2); linarith
          linarith
        calc ∫ x in slice n j, ((2 : ℝ) - 2 * (star (phase_m x) * condExp (readSigma J recd) J (fun y => cis (H_ℍ y φj)) x).re) ∂J
            ≤ ∫ _ in slice n j, (1 / ((n : ℝ) + 1) ^ 2) ∂J :=
              integral_mono_ae ((integrableOn_const (hs := measure_lt_top J _)).sub (hi_re_ce.const_mul 2))
                (integrableOn_const (hs := measure_lt_top J _)) hpt_le
          _ = (1 / ((n : ℝ) + 1) ^ 2) * J.real (slice n j) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      calc ENNReal.ofReal (∫ x in slice n j, ‖cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖ ^ 2 ∂J)
          ≤ ENNReal.ofReal ((1 / ((n : ℝ) + 1) ^ 2) * J.real (slice n j)) := ENNReal.ofReal_le_ofReal hInt_le
        _ = ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) * J (slice n j) := by
            rw [ENNReal.ofReal_mul (by positivity), Measure.real, ENNReal.ofReal_toReal (measure_ne_top J _)]
    calc ∑' j : ℕ, ∫⁻ x, (slice n j).indicator
            (fun y => ENNReal.ofReal (‖cis (H_ℍ y ψ) - phase_m y * cis (H_ℍ y (dirTest (testFamH j)))‖ ^ 2)) x ∂J
        ≤ ∑' j : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) * J (slice n j) := ENNReal.tsum_le_tsum hslice_bd
      _ = ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) * ∑' j : ℕ, J (slice n j) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) * J (⋃ j, slice n j) := by
          rw [measure_iUnion (hslice_disj n) (fun j => hread_le _ (hslice_m n j))]
      _ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) * 1 :=
          mul_le_mul_left' (prob_le_one) _
      _ = ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := mul_one _
  -- **Step 2f**: Summability of `1 / (n + 1)^2` gives `f_n n → f_lim` `J`-a.e., hence `Q`-a.e.!
  have hf_ae_J : ∀ᵐ x ∂J, Tendsto (fun n => f_n n x) atTop (𝓝 (f_lim x)) := by
    have hsum_ne_top : ∫⁻ x, ∑' n : ℕ, ENNReal.ofReal (‖f_lim x - f_n n x‖ ^ 2) ∂J ≠ ⊤ := by
      rw [lintegral_tsum fun n => (ENNReal.measurable_ofReal.comp
        ((hf_lim_meas.sub (hf_n_meas n)).norm.pow_const 2)).aemeasurable]
      have hsum_real : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
        simpa [one_div] using (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
      calc ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (‖f_lim x - f_n n x‖ ^ 2) ∂J
          ≤ ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := ENNReal.tsum_le_tsum hL2_bd
        _ = ENNReal.ofReal (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_real).symm
        _ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hfin := ae_lt_top (Measurable.ennreal_tsum fun n => ENNReal.measurable_ofReal.comp
      ((hf_lim_meas.sub (hf_n_meas n)).norm.pow_const 2)) hsum_ne_top
    filter_upwards [hfin] with x hx
    have hsum_x : Summable (fun n : ℕ => ‖f_lim x - f_n n x‖ ^ 2) :=
      (ENNReal.tsum_ofReal_ne_top_iff (fun _ => sq_nonneg _)).1 hx.ne
    have hlim0 : Tendsto (fun n => ‖f_n n x - f_lim x‖) atTop (𝓝 0) := by
      have h1 := hsum_x.tendsto_atTop_zero.sqrt
      simpa only [Real.sqrt_sq (norm_nonneg _), norm_sub_rev (f_lim x), Real.sqrt_zero] using h1
    exact tendsto_iff_norm_sub_tendsto_zero.2 hlim0
  have hf_ae_Q : ∀ᵐ x ∂Q, Tendsto (fun n => f_n n x) atTop (𝓝 (f_lim x)) :=
    hEquiv.1.ae_eq (by filter_upwards [hf_ae_J] with x hx; exact eq_true hx) |>.mono fun _ h => of_eq_true h
  -- **Step 2g**: Compute `Q[f_n n | readSigma Q recd]` explicitly on every slice `slice n j`, and pass to `n → ∞`!
  let G_n : ℕ → DiskPair → ℂ := fun n x =>
    (⋃ j, slice n j).indicator (fun y => phase_m y *
      charGaussian (-∫ z, uShift z * dirTest (testFamH (k_n n y)) z)
        (energy QuantumZipper.H (testFamH (k_n n y)))) x
  have hQ_fn_eq : ∀ n : ℕ, condExp (readSigma Q recd) Q (f_n n) =ᵐ[Q] G_n n := by
    intro n
    have hfn_int : Integrable (f_n n) Q := by
      refine (integrable_const (1 : ℝ)).mono' (hf_n_meas n).aestronglyMeasurable ?_
      filter_upwards [hEquiv.1.ae_eq (by filter_upwards [hphase_norm_ae] with x hx; exact eq_true hx)] with x hpn
      by_cases hu : x ∈ ⋃ j, slice n j
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hu
        dsimp only [f_n]; rw [indicator_of_mem hu, norm_mul, of_eq_true hpn hj.1.1, norm_cis, mul_one]
      · dsimp only [f_n]; rw [indicator_of_notMem hu, norm_zero]; exact zero_le_one
    have hGn_meas : StronglyMeasurable[readSigma Q recd] (G_n n) := by
      have hunion_m : MeasurableSet[readSigma Q recd] (⋃ j, slice n j) :=
        hread_eq ▸ MeasurableSet.iUnion (hslice_m n)
      refine Measurable.stronglyMeasurable (Measurable.indicator ?_ hunion_m)
      have hkn_Q : Measurable[readSigma Q recd] (k_n n) := hread_eq ▸ hkn_meas n
      have hchar_m : Measurable[readSigma Q recd] (fun y : DiskPair =>
          charGaussian (-∫ z, uShift z * dirTest (testFamH (k_n n y)) z)
            (energy QuantumZipper.H (testFamH (k_n n y)))) :=
        (measurable_of_countable (fun j : ℕ => charGaussian (-∫ z, uShift z * dirTest (testFamH j) z)
          (energy QuantumZipper.H (testFamH j)))).comp hkn_Q
      exact (hread_eq ▸ hphase_meas).mul hchar_m
    have hGn_int : Integrable (G_n n) Q := by
      refine (integrable_const (1 : ℝ)).mono' (hGn_meas.mono hreadQ_le).aestronglyMeasurable ?_
      filter_upwards [hEquiv.1.ae_eq (by filter_upwards [hphase_norm_ae] with x hx; exact eq_true hx)] with x hpn
      by_cases hu : x ∈ ⋃ j, slice n j
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hu
        dsimp only [G_n]; rw [indicator_of_mem hu, norm_mul, of_eq_true hpn hj.1.1, one_mul]
        unfold charGaussian; rw [Complex.norm_exp]
        simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub, Complex.div_ofNat_re]
        exact Real.exp_le_one_iff.2 (by
          have h0 : 0 ≤ energy QuantumZipper.H (testFamH (k_n n x)) :=
            mul_nonneg (by positivity) (setIntegral_nonneg QuantumZipper.isOpen_H.measurableSet fun _ _ => sq_nonneg _)
          linarith)
      · dsimp only [G_n]; rw [indicator_of_notMem hu, norm_zero]; exact zero_le_one
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hreadQ_le
      (fun s _ _ => integrable_condExp.integrableOn)
      (fun s _ _ => hGn_int.integrableOn) (fun s hs _ => ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable hGn_meas.aestronglyMeasurable
    rw [setIntegral_condExp hreadQ_le hfn_int hs]
    -- Split `s ∩ (⋃ j, slice n j)` into the countable disjoint union `⋃ j, s ∩ slice n j`!
    have hsplit_fn : ∫ x in s, f_n n x ∂Q = ∑' j : ℕ, ∫ x in s ∩ slice n j, f_n n x ∂Q := by
      have h1 : ∫ x in s, f_n n x ∂Q = ∫ x in s ∩ (⋃ j, slice n j), f_n n x ∂Q := by
        rw [← setIntegral_indicator (hreadQ_le _ hs), ← setIntegral_indicator (hreadQ_le _ (hs.inter (hread_eq ▸ MeasurableSet.iUnion (hslice_m n))))]
        congr 1; funext x; dsimp only [f_n]; by_cases hx : x ∈ s <;> by_cases hu : x ∈ ⋃ j, slice n j <;> simp [hx, hu]
      rw [h1, inter_iUnion]
      exact integral_iUnion (fun j => (hreadQ_le _ hs).inter (hread_le _ (hslice_m n j)))
        (fun i j hij => (hslice_disj n hij).mono inter_subset_right inter_subset_right)
        hfn_int.integrableOn
    have hsplit_Gn : ∫ x in s, G_n n x ∂Q = ∑' j : ℕ, ∫ x in s ∩ slice n j, G_n n x ∂Q := by
      have h1 : ∫ x in s, G_n n x ∂Q = ∫ x in s ∩ (⋃ j, slice n j), G_n n x ∂Q := by
        rw [← setIntegral_indicator (hreadQ_le _ hs), ← setIntegral_indicator (hreadQ_le _ (hs.inter (hread_eq ▸ MeasurableSet.iUnion (hslice_m n))))]
        congr 1; funext x; dsimp only [G_n]; by_cases hx : x ∈ s <;> by_cases hu : x ∈ ⋃ j, slice n j <;> simp [hx, hu]
      rw [h1, inter_iUnion]
      exact integral_iUnion (fun j => (hreadQ_le _ hs).inter (hread_le _ (hslice_m n j)))
        (fun i j hij => (hslice_disj n hij).mono inter_subset_right inter_subset_right)
        hGn_int.integrableOn
    rw [hsplit_fn, hsplit_Gn]
    congr 1; funext j
    have hsj_m : MeasurableSet[readSigma Q recd] (s ∩ slice n j) := hs.inter (hread_eq ▸ hslice_m n j)
    have hpull_j : ∫ x in s ∩ slice n j, f_n n x ∂Q =
        ∫ x in s ∩ slice n j, phase_m x * condExp (readSigma Q recd) Q (fun y => cis (H_ℍ y (dirTest (testFamH j)))) x ∂Q := by
      have h1 : ∫ x in s ∩ slice n j, f_n n x ∂Q =
          ∫ x in s ∩ slice n j, (s ∩ slice n j).indicator (fun y => phase_m y * cis (H_ℍ y (dirTest (testFamH j)))) x ∂Q := by
        refine setIntegral_congr_fun (hreadQ_le _ hsj_m) fun x hx => ?_
        dsimp only [f_n]; rw [indicator_of_mem (mem_iUnion.2 ⟨j, hx.2⟩), indicator_of_mem hx, hslice_eq n j x hx.2]
      have hint_j : Integrable (fun y => (s ∩ slice n j).indicator (fun z => phase_m z * cis (H_ℍ z (dirTest (testFamH j)))) y) Q := by
        refine (integrable_const (1 : ℝ)).mono' (((hphase_meas.mono hread_le le_rfl).mul
          ((Continuous.measurable (by unfold cis; fun_prop)).comp ((N25_2.measurable_eval _).comp hH_meas))).indicator
          (hreadQ_le _ hsj_m)).aestronglyMeasurable ?_
        filter_upwards [hEquiv.1.ae_eq (by filter_upwards [hphase_norm_ae] with x hx; exact eq_true hx)] with x hpn
        by_cases hx : x ∈ s ∩ slice n j
        · rw [indicator_of_mem hx, norm_mul, of_eq_true hpn hx.2.1.1, norm_cis, mul_one]
        · rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one
      rw [h1, ← setIntegral_condExp hreadQ_le hint_j hsj_m]
      have hpull := condExp_mul_of_stronglyMeasurable_left (m := readSigma Q recd) (μ := Q)
        ((hread_eq ▸ hphase_meas).stronglyMeasurable.indicator hsj_m)
        (by
          convert hint_j using 1; funext y; by_cases hy : y ∈ s ∩ slice n j <;> simp [hy])
        ((integrable_const (1 : ℝ)).mono' (((Continuous.measurable (by unfold cis; fun_prop)).comp
          ((N25_2.measurable_eval _).comp hH_meas)).aestronglyMeasurable) (ae_of_all _ fun _ => by simp [cis]))
      refine setIntegral_congr_ae (hreadQ_le _ hsj_m) ?_
      filter_upwards [hpull] with x hx hxsj
      have heq' : (fun y => (s ∩ slice n j).indicator (fun z => phase_m z * cis (H_ℍ z (dirTest (testFamH j)))) y) =
          fun y => (s ∩ slice n j).indicator phase_m y * cis (H_ℍ y (dirTest (testFamH j))) := funext fun y => by
        by_cases hy : y ∈ s ∩ slice n j <;> simp [hy]
      rw [heq'] at hx; rw [hx, indicator_of_mem hxsj]
    rw [hpull_j]
    refine setIntegral_congr_ae (hreadQ_le _ hsj_m) ?_
    filter_upwards [hQ_dir (testFamH j), hEquiv.1.ae_eq (by
      filter_upwards [hE_sub_ae (testFamH j)] with x hx; exact hx)] with x hQx hEj hxsj
    have hjA : tsupport (testFamH j : ℂ → ℝ) ⊆ A x := by simpa using hEj.1 hxsj.2.1.2.1
    rw [hQx hjA]
    dsimp only [G_n]
    rw [indicator_of_mem (mem_iUnion.2 ⟨j, hxsj.2⟩), hslice_eq n j x hxsj.2]
  -- Pointwise `Q`-a.e. limit of `G_n n x` as `n → ∞`!
  let G_lim : DiskPair → ℂ := (E_sub ψ).indicator fun x =>
    charGaussian (∫ z, (targetMean x z - o.word.mean q z - uShift z) * ψ z)
      (greenCov (A x) ψ ψ)
  have hG_lim_ae : ∀ᵐ x ∂Q, Tendsto (fun n => G_n n x) atTop (𝓝 (G_lim x)) := by
    have hall_cov := ae_all_iff.2 fun n => hEquiv.1.ae_eq (by
      filter_upwards [hcov_ae n] with x hx; exact eq_true hx)
    have hall_Ej := ae_all_iff.2 fun j => hEquiv.1.ae_eq (hE_sub_ae (testFamH j))
    have hall_vj := ae_all_iff.2 fun j => hEquiv.1.ae_eq (by
      filter_upwards [hv_m_ae (ψ - dirTest (testFamH j))] with x hx; exact eq_true hx)
    filter_upwards [hPath_Q, hEquiv.1.ae_eq (hE_sub_ae ψ),
      hEquiv.1.ae_eq (by filter_upwards [hphase_ae] with x hx; exact eq_true hx),
      hall_cov, hall_Ej, hall_vj,hData] with x hpx' hEψ hph' hcov' hEj hvj' hxData
    have hpx := of_eq_true hpx'
    by_cases hxE : x ∈ E_sub ψ
    · have hψA : tsupport (ψ : ℂ → ℝ) ⊆ A x := by simpa using hEψ.1 hxE
      obtain ⟨diffExt,hHarm,hCont,hSurv,hLimit⟩ := hxData
      let η : ℕ → HTest := fun n => testFamH (k_n n x)
      have hη_supp : ∀ n, tsupport (η n : ℂ → ℝ) ⊆ A x := by
        intro n
        obtain ⟨j, hj⟩ := of_eq_true (hcov' n) hxE
        dsimp only [η]; rw [hslice_eq n j x hj]
        exact (hEj j).1 hj.1.2.1
      have hη_gc : Tendsto (fun n => greenCov (A x)
          (ψ - dirTest (η n)) (ψ - dirTest (η n))) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg
          (ho.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H
            (RadGen.isOpen_radialDomain (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn)) inter_subset_left _) (fun n => ?_)
          (show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) from
            tendsto_const_div_atTop_nhds_zero_nat 1 |>.comp (tendsto_pow_atTop two_ne_zero |>.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)) |>.congr fun n => by simp)
        obtain ⟨j, hj⟩ := of_eq_true (hcov' n) hxE
        dsimp only [η]; rw [hslice_eq n j x hj]
        have hjA : tsupport (testFamH j : ℂ → ℝ) ⊆ A x := (hEj j).1 hj.1.2.1
        have hdt_sub : tsupport (dirTest (testFamH j) : ℂ → ℝ) ⊆ tsupport (testFamH j : ℂ → ℝ) := by
          refine closure_minimal (fun w hw => ?_) isClosed_closure
          rw [Function.mem_support] at hw; by_contra hnot
          exact hw (by rw [N2_2Integrand.dirTest_apply, N2_2Integrand.negLap_eq ((testFamH j).contDiff.of_le (by norm_cast)),
            (InnerProductSpace.laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 hnot)).self_of_nhds]; simp [InnerProductSpace.laplacian])
        have hφA : tsupport ((ψ - dirTest (testFamH j) : HTest) : ℂ → ℝ) ⊆ A x :=
          (tsupport_sub (ψ : ℂ → ℝ) (dirTest (testFamH j) : ℂ → ℝ)).trans (union_subset hψA (hdt_sub.trans hjA))
        rw [← of_eq_true (hvj' j) hφA]
        exact hj.1.2.2.le
      obtain ⟨hE_lim,hPair_lim⟩ := hLimit ψ hψA η hη_supp hη_gc
      have hchar_lim : Tendsto (fun n => phase_m x *
          charGaussian (-∫ z, uShift z * dirTest (η n) z) (energy QuantumZipper.H (η n))) atTop
          (𝓝 (phase_m x * charGaussian (-∫ z, (uShift z + diffExt z) * ψ z) (greenCov (A x) ψ ψ))) := by
        refine tendsto_const_nhds.mul ?_
        unfold charGaussian
        refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
        exact (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hPair_lim.neg)).sub
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hE_lim).div_const 2)
      -- Match the limit with `G_lim x`!
      have htarget_eq : phase_m x * charGaussian (-∫ z, (uShift z + diffExt z) * ψ z) (greenCov (A x) ψ ψ) =
          G_lim x := by
        dsimp only [G_lim]; rw [indicator_of_mem hxE, of_eq_true hph' hψA]
        have ha_eq : against (x.1.survivorMean o.a q b C (τ x.1)) (pushT ψ) =
            ∫ z, x.1.survivorMean o.a q b C (τ x.1) (o.f z) * ψ z :=
          SupercriticalConformalCovariance.integral_mul_confPushTest ho ψ (x.1.survivorMean o.a q b C (τ x.1))
        rw [ha_eq]
        have hi_surv : Integrable (fun z => x.1.survivorMean o.a q b C (τ x.1) (o.f z) * ψ z) := by
          have hWct := (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn
          have hdom_open := RadGen.isOpen_radialDomain hWct
          have hsurv_c : ContinuousOn (x.1.survivorMean o.a q b C (τ x.1)) (x.1.dom (τ x.1)) := by
            have hrg_c : ContinuousOn (x.1.g (τ x.1)) (x.1.dom (τ x.1)) :=
              (fun z hz => (N21_1Pair.radialMap_deriv_inverse hWct hz).differentiableAt.differentiableWithinAt :
                DifferentiableOn ℂ (x.1.g (τ x.1)) (x.1.dom (τ x.1))).continuousOn
            have hrg_m := (hpx.2.1.2 (τ x.1) (by rw [hpx.1]; exact ENNReal.coe_lt_top)).2.2.2.1.1.mapsTo
            have h1 := (fun z hz => (N21_1.harmonic_harmonic (x.1.atCut o.a (τ x.1)) q C z hz).1.continuousAt.continuousWithinAt :
              ContinuousOn ((x.1.atCut o.a (τ x.1)).harmonic q C) D).comp hrg_c hrg_m
            have h2 := (N21_1Pair.radialMap_logRatio_spec (W := x.1.W) (T := τ x.1) hWct).1.continuousOn
            have h3 := (N21_1Pair.radialMap_logDeriv_spec (W := x.1.W) (T := τ x.1) hWct).1.continuousOn
            exact ((h1.add (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2))).sub
              (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h3))).add
              (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h2))
          have hcont : Continuous (fun z => x.1.survivorMean o.a q b C (τ x.1) (o.f z) * ψ z) := by
            rw [continuous_iff_continuousAt]; intro z
            by_cases hzA : z ∈ A x
            · exact ((hsurv_c.continuousAt (hdom_open.mem_nhds hzA.2)).comp
                (ho.1.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hzA.1))).mul ψ.continuous.continuousAt
            · exact continuousAt_const.congr (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm =>
                hzA (hψA hm)) fun w hw => by simp [hw])
          exact hcont.integrable_of_hasCompactSupport (ψ.hasCompactSupport.mul_left)
        have hi_ha : Integrable (fun z => o.a.harmonic q C (o.f z) * ψ z) :=
          N4_1.integrable_mul_test_locW (ContinuousOn.locallyIntegrableOn
            (fun z hzH => (N21_1.harmonic_harmonic o.a q C (o.f z) (by simpa [points, dWin, isOpen_ball.interior_eq] using ho.2.mapsTo hzH)).1.continuousAt.continuousWithinAt.comp
              (ho.1.continuousOn z hzH) (fun _ hw => by simpa [points, dWin, isOpen_ball.interior_eq] using ho.2.mapsTo hw))
            QuantumZipper.isOpen_H.measurableSet) ψ
        have hi_Pφ : Integrable (fun z => (uShift z + diffExt z) * ψ z) := by
          have h1 := N4_1.integrable_mul_test_locW (hShiftLoc) ψ
          have h2 : Integrable (fun z => diffExt z * ψ z) := by
            have hcont : Continuous (fun z => diffExt z * ψ z) := by
              rw [continuous_iff_continuousAt]; intro z
              by_cases hzA : z ∈ A x
              · exact (hHarm z hzA).1.continuousAt.mul ψ.continuous.continuousAt
              · exact continuousAt_const.congr (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm =>
                  hzA (hψA hm)) fun w hw => by simp [hw])
            exact hcont.integrable_of_hasCompactSupport (ψ.hasCompactSupport.mul_left)
          exact (h1.add h2).congr (ae_of_all _ fun z => by ring)
        have hmean_comb : (∫ z, x.1.survivorMean o.a q b C (τ x.1) (o.f z) * ψ z) -
            (∫ z, o.a.harmonic q C (o.f z) * ψ z) - ∫ z, (uShift z + diffExt z) * ψ z =
            ∫ z, (targetMean x z - o.word.mean q z - uShift z) * ψ z := by
          rw [← integral_sub hi_surv hi_ha, ← integral_sub (hi_surv.sub hi_ha) hi_Pφ]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          by_cases hzA : z ∈ A x
          · have hid := hSurv z hzA
            linarith
          · have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hzA (hψA hm)
            simp [hψ0]
        unfold cis charGaussian
        rw [← Complex.exp_add]
        congr 1
        have hre_e : ↑((∫ z, x.1.survivorMean o.a q b C (τ x.1) (o.f z) * ψ z) -
              (∫ z, o.a.harmonic q C (o.f z) * ψ z)) * I +
            (I * ↑(-∫ z, (uShift z + diffExt z) * ψ z) - ↑(greenCov (A x) ψ ψ) / 2) =
            I * ↑((∫ z, x.1.survivorMean o.a q b C (τ x.1) (o.f z) * ψ z) -
              (∫ z, o.a.harmonic q C (o.f z) * ψ z) - ∫ z, (uShift z + diffExt z) * ψ z) -
            ↑(greenCov (A x) ψ ψ) / 2 := by push_cast; ring
        rw [hre_e, hmean_comb]
      rw [← htarget_eq]
      refine hchar_lim.congr fun n => ?_
      obtain ⟨j, hj⟩ := of_eq_true (hcov' n) hxE
      dsimp only [G_n, η]; rw [indicator_of_mem (mem_iUnion.2 ⟨j, hj⟩)]
    · dsimp only [G_lim]; rw [indicator_of_notMem hxE]
      refine tendsto_const_nhds.congr fun n => ?_
      have hnot : x ∉ ⋃ j, slice n j := fun h => by obtain ⟨j, hj⟩ := mem_iUnion.1 h; exact hxE hj.1.1
      dsimp only [G_n]; rw [indicator_of_notMem hnot]
  -- Pass to `L^1(Q)` to identify `condExp (readSigma Q recd) Q f_lim =ᵐ[Q] G_lim`!
  have hce_lim : condExp (readSigma Q recd) Q f_lim =ᵐ[Q] G_lim := by
    have hfl_int : Integrable f_lim Q :=
      (integrable_const (1 : ℝ)).mono' hf_lim_meas.aestronglyMeasurable (ae_of_all _ fun x => by
        dsimp only [f_lim]; by_cases hx : x ∈ E_sub ψ <;> simp [hx, cis])
    have hfn_dom : ∀ n, ∀ᵐ x ∂Q, ‖f_n n x - f_lim x‖ ≤ 2 := fun n => by
      filter_upwards [hEquiv.1.ae_eq (by filter_upwards [hphase_norm_ae] with x hx; exact eq_true hx)] with x hpn
      have h1 : ‖f_n n x‖ ≤ 1 := by
        dsimp only [f_n]; by_cases hu : x ∈ ⋃ j, slice n j
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hu
          rw [indicator_of_mem hu, norm_mul, of_eq_true hpn hj.1.1, norm_cis, mul_one]
        · rw [indicator_of_notMem hu, norm_zero]; exact zero_le_one
      have h2 : ‖f_lim x‖ ≤ 1 := by
        dsimp only [f_lim]; by_cases hx : x ∈ E_sub ψ <;> simp [hx, cis]
      linarith [norm_sub_le (f_n n x) (f_lim x)]
    have hL1_f : Tendsto (fun n => ∫ x, ‖f_n n x - f_lim x‖ ∂Q) atTop (𝓝 0) := by
      have := tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
        (fun n => ((hf_n_meas n).sub hf_lim_meas).norm.aestronglyMeasurable)
        (integrable_const (2 : ℝ))
        (fun n => (hfn_dom n).mono fun x hx => by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)])
        (hf_ae_Q.mono fun x hx => by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hx))
      simpa using this
    have hL1_ce : Tendsto (fun n => ∫ x, ‖G_n n x - condExp (readSigma Q recd) Q f_lim x‖ ∂Q) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hL1_f
      have hce_sub : G_n n - condExp (readSigma Q recd) Q f_lim =ᵐ[Q]
          condExp (readSigma Q recd) Q (fun x => f_n n x - f_lim x) := by
        have hfn_int : Integrable (f_n n) Q := (integrable_const (1 : ℝ)).mono' (hf_n_meas n).aestronglyMeasurable
          (hEquiv.1.ae_eq (by filter_upwards [hphase_norm_ae] with x hx; exact eq_true hx) |>.mono fun x hpn => by
            dsimp only [f_n]; by_cases hu : x ∈ ⋃ j, slice n j
            · obtain ⟨j, hj⟩ := mem_iUnion.1 hu; rw [indicator_of_mem hu, norm_mul, of_eq_true hpn hj.1.1, norm_cis, mul_one]
            · rw [indicator_of_notMem hu, norm_zero]; exact zero_le_one)
        filter_upwards [hQ_fn_eq n, condExp_sub hfn_int hfl_int (readSigma Q recd)] with x hx1 hx2
        simp only [Pi.sub_apply] at hx1 hx2 ⊢; rw [← hx1, ← hx2]
      calc ∫ x, ‖G_n n x - condExp (readSigma Q recd) Q f_lim x‖ ∂Q
          = ∫ x, ‖condExp (readSigma Q recd) Q (fun y => f_n n y - f_lim y) x‖ ∂Q :=
            integral_congr_ae (hce_sub.mono fun x hx => by simpa using congrArg norm hx)
        _ ≤ ∫ x, ‖f_n n x - f_lim x‖ ∂Q := by
            have hfn_int : Integrable (f_n n) Q := (integrable_const (1 : ℝ)).mono' (hf_n_meas n).aestronglyMeasurable
              (hEquiv.1.ae_eq (by filter_upwards [hphase_norm_ae] with x hx; exact eq_true hx) |>.mono fun x hpn => by
                dsimp only [f_n]; by_cases hu : x ∈ ⋃ j, slice n j
                · obtain ⟨j, hj⟩ := mem_iUnion.1 hu; rw [indicator_of_mem hu, norm_mul, of_eq_true hpn hj.1.1, norm_cis, mul_one]
                · rw [indicator_of_notMem hu, norm_zero]; exact zero_le_one)
            exact integral_norm_condExp_le_integral_norm (hfn_int.sub hfl_int)
    -- Meanwhile `‖G_n n x - condExp ... f_lim x‖ → ‖G_lim x - condExp ... f_lim x‖` `Q`-a.e., bounded by `1 + ‖condExp‖`!
    have hL1_lim : Tendsto (fun n => ∫ x, ‖G_n n x - condExp (readSigma Q recd) Q f_lim x‖ ∂Q) atTop
        (𝓝 (∫ x, ‖G_lim x - condExp (readSigma Q recd) Q f_lim x‖ ∂Q)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => 1 + ‖condExp (readSigma Q recd) Q f_lim x‖)
        (fun n => by
          have hunion_m : MeasurableSet (⋃ j, slice n j) := MeasurableSet.iUnion fun j => hread_le _ (hslice_m n j)
          have hGm : Measurable (G_n n) := Measurable.indicator ((hphase_meas.mono hread_le le_rfl).mul
            ((measurable_of_countable _).comp ((hkn_meas n).mono hread_le le_rfl))) hunion_m
          exact (hGm.aestronglyMeasurable.sub stronglyMeasurable_condExp.aestronglyMeasurable).norm)
        ((integrable_const (1 : ℝ)).add integrable_condExp.norm)
        (fun n => by
          filter_upwards [hEquiv.1.ae_eq (by filter_upwards [hphase_norm_ae] with x hx; exact eq_true hx)] with x hpn
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          have h1 : ‖G_n n x‖ ≤ 1 := by
            dsimp only [G_n]; by_cases hu : x ∈ ⋃ j, slice n j
            · obtain ⟨j, hj⟩ := mem_iUnion.1 hu
              rw [indicator_of_mem hu, norm_mul, of_eq_true hpn hj.1.1, one_mul]
              unfold charGaussian; rw [Complex.norm_exp]
              simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub, Complex.div_ofNat_re]
              exact Real.exp_le_one_iff.2 (by
                have h0 : 0 ≤ energy QuantumZipper.H (testFamH (k_n n x)) :=
                  mul_nonneg (by positivity) (setIntegral_nonneg QuantumZipper.isOpen_H.measurableSet fun _ _ => sq_nonneg _)
                linarith)
            · rw [indicator_of_notMem hu, norm_zero]; exact zero_le_one
          linarith [norm_sub_le (G_n n x) (condExp (readSigma Q recd) Q f_lim x)])
        (hG_lim_ae.mono fun x hx => (hx.sub tendsto_const_nhds).norm)
    have hzero : ∫ x, ‖G_lim x - condExp (readSigma Q recd) Q f_lim x‖ ∂Q = 0 :=
      tendsto_nhds_unique hL1_lim hL1_ce
    have hint_diff : Integrable (fun x => ‖G_lim x - condExp (readSigma Q recd) Q f_lim x‖) Q := by
      have hG_aesm : AEStronglyMeasurable G_lim Q :=
        aestronglyMeasurable_of_tendsto_ae atTop (fun n => by
          have hunion_m : MeasurableSet (⋃ j, slice n j) := MeasurableSet.iUnion fun j => hread_le _ (hslice_m n j)
          exact (Measurable.indicator ((hphase_meas.mono hread_le le_rfl).mul
            ((measurable_of_countable _).comp ((hkn_meas n).mono hread_le le_rfl))) hunion_m).aestronglyMeasurable)
          hG_lim_ae
      refine ((integrable_const (1 : ℝ)).add integrable_condExp.norm).mono'
        (hG_aesm.sub stronglyMeasurable_condExp.aestronglyMeasurable).norm ?_
      filter_upwards [hPath_Q] with x hpx'
      have hpx := of_eq_true hpx'
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have h1 : ‖G_lim x‖ ≤ 1 := by
        dsimp only [G_lim]; by_cases hx : x ∈ E_sub ψ
        · rw [indicator_of_mem hx]; unfold charGaussian; rw [Complex.norm_exp]
          simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub, Complex.div_ofNat_re]
          exact Real.exp_le_one_iff.2 (by
            have hA_op : IsOpen (A x) :=
              ho.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H
                (RadGen.isOpen_radialDomain (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn)
            have h0 : 0 ≤ greenCov (A x) ψ ψ :=
              InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg hA_op inter_subset_left ψ
            linarith)
        · rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one
      linarith [norm_sub_le (G_lim x) (condExp (readSigma Q recd) Q f_lim x)]
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hint_diff).1 hzero
    filter_upwards [hae0] with x hx
    exact (sub_eq_zero.1 (norm_eq_zero.1 hx)).symm
  -- Finally, multiply by the deterministic phase `cis (∫ (o.word.mean q + uShift) * ψ)`!
  have hloc_mean : LocallyIntegrableOn (o.word.mean q) (points hWin) := by
    obtain ⟨u₀, hu₀, -⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData
      q o.word.ρL o.word.ρR o.word.xL o.word.xR
    have hm := Classical.epsilon_spec (p := IsBoundedHarmonicExtension (o.word.heights q) o.word.marks) ⟨u₀, hu₀⟩
    exact ContinuousOn.locallyIntegrableOn
      (fun z hzH => (hm.1 z hzH).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have hloc_sh : LocallyIntegrableOn (uShift) (points hWin) :=
    hShiftLoc
  let c_shift : ℝ := (∫ z, o.word.mean q z * ψ z) + ∫ z, uShift z * ψ z
  have htilted_val : ∀ y : DiskPair, h' y ψ = H_ℍ y ψ + c_shift := fun y => by
    dsimp only [h', tiltedFieldOfShift, c_shift]
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
      N25_2.regular_apply hloc_mean, N25_2.regular_apply hloc_sh]
    ring
  have hce_ind : condExp (readSigma Q recd) Q f_lim =ᵐ[Q]
      (E_sub ψ).indicator (condExp (readSigma Q recd) Q (fun y => cis (H_ℍ y ψ))) :=
    condExp_indicator (m := readSigma Q recd)
      ((integrable_const (1 : ℝ)).mono' (((Continuous.measurable (by unfold cis; fun_prop)).comp
        ((N25_2.measurable_eval ψ).comp hH_meas)).aestronglyMeasurable) (ae_of_all _ fun _ => by simp [cis]))
      (hread_eq ▸ hE_sub_m ψ)
  have hce_shift : condExp (readSigma Q recd) Q (fun y => cis (h' y ψ)) =ᵐ[Q]
      fun x => cis c_shift * condExp (readSigma Q recd) Q (fun y => cis (H_ℍ y ψ)) x := by
    have heq : (fun y => cis (h' y ψ)) = fun y => cis c_shift * cis (H_ℍ y ψ) := funext fun y => by
      rw [htilted_val y, N21_2.cis_add, mul_comm]
    rw [heq]; exact condExp_const_mul (cis c_shift) _
  filter_upwards [hce_lim, hce_ind, hce_shift, hEquiv.1.ae_eq (hE_sub_ae ψ), hPath_Q,hData] with x hcl hci hcs hEψ hpx' hxData hψA
  have hxE : x ∈ E_sub ψ := hEψ.2 (by simpa using hψA)
  have hpx := of_eq_true hpx'
  rw [hcs]
  have hH_ce : condExp (readSigma Q recd) Q (fun y => cis (H_ℍ y ψ)) x = G_lim x := by
    have h1 := hci.symm.trans hcl
    simp only [indicator_of_mem hxE] at h1
    exact h1
  rw [hH_ce]
  dsimp only [G_lim]; rw [indicator_of_mem hxE]
  unfold cis charGaussian
  rw [← Complex.exp_add]
  congr 1
  -- Combine `c_shift + ∫ (couplingMean - o.word.mean - openingShift) * ψ = ∫ couplingMean * ψ`!
  have hi_m : Integrable (fun z => o.word.mean q z * ψ z) := N4_1.integrable_mul_test_locW hloc_mean ψ
  have hi_s : Integrable (fun z => uShift z * ψ z) := N4_1.integrable_mul_test_locW hloc_sh ψ
  obtain ⟨_,_,hCont,_,_⟩ := hxData
  have hi_cm : Integrable (fun z=>targetMean x z*ψ z) := by
    have hA_open : IsOpen (A x) := ho.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H
      (RadGen.isOpen_radialDomain (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn)
    have hcont : Continuous (fun z=>targetMean x z*ψ z) := by
      rw [continuous_iff_continuousAt];intro z
      by_cases hzA : z∈A x
      · exact (hCont.continuousAt (hA_open.mem_nhds hzA)).mul ψ.continuous.continuousAt
      · exact continuousAt_const.congr (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm=>
          hzA (hψA hm)) fun w hw=>by simp [hw])
    exact hcont.integrable_of_hasCompactSupport (ψ.hasCompactSupport.mul_left)
  have hsum_int : c_shift + ∫ z, (targetMean x z - o.word.mean q z - uShift z) * ψ z =
      ∫ z, targetMean x z * ψ z := by
    have heq_f : (fun z => (targetMean x z - o.word.mean q z - uShift z) * ψ z) =
        fun z => targetMean x z * ψ z - o.word.mean q z * ψ z - uShift z * ψ z :=
      funext fun z => by ring
    rw [heq_f, integral_sub (hi_cm.sub hi_m) hi_s, integral_sub hi_cm hi_m]
    dsimp only [c_shift]; ring
  have hcast : ↑c_shift * I + (I * ↑(∫ z, (targetMean x z - o.word.mean q z - uShift z) * ψ z) -
      ↑(greenCov (A x) ψ ψ) / 2) =
      I * ↑(c_shift + ∫ z, (targetMean x z - o.word.mean q z - uShift z) * ψ z) -
      ↑(greenCov (A x) ψ ψ) / 2 := by push_cast; ring
  rw [hcast, hsum_int]

/-- **Full `Q`-conditional survivor characteristic function**: for the tilted measure `Q ~ J`
from `exists_tilted_measure`, at every `RecordStop τ` with `τ r ≤ o.time r` a.s. and every
test `ψ : HTest`, `Q`-a.e. on `tsupport ψ ⊆ D_τ`, the conditional characteristic function of
`tiltedField y ψ` given `readSigma Q recd` is Gaussian with mean `∫ couplingMean * ψ` and
variance `greenCov (D_τ x) ψ ψ`. -/
theorem condExp_tiltedField_eq_couplingMean {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    {J Q : Measure DiskPair} (hDS : DiskSurvival q b C o.a J)
    [IsProbabilityMeasure Q] (hEquiv : Equivalent Q J)
    {τ : Radial → ℝ≥0} (hτ : RecordStop (J.map Prod.fst) Radial.past τ)
    (hτ_le : ∀ᵐ x ∂Q, τ x.1 ≤ o.time x.1)
    (hQ_dir :
      let hz_pos : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
      let recd := fun x : DiskPair => x.1.record o.a (τ x.1)
      let A := fun x : DiskPair => QuantumZipper.H ∩ o.f ⁻¹' (x.1.dom (τ x.1))
      ∀ η : HTest, ∀ᵐ x ∂Q, tsupport (η : ℂ → ℝ) ⊆ A x →
        condExp (readSigma Q recd) Q (fun y => cis (pulledCentered o q C hz_pos y (dirTest η))) x =
          charGaussian (-∫ z, openingShift o q b z * dirTest η z) (energy QuantumZipper.H η))
    (ψ : HTest) :
    let hz_pos : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
    let recd := fun x : DiskPair => x.1.record o.a (τ x.1)
    let A := fun x : DiskPair => QuantumZipper.H ∩ o.f ⁻¹' (x.1.dom (τ x.1))
    ∀ᵐ x ∂Q, tsupport (ψ : ℂ → ℝ) ⊆ A x →
      condExp (readSigma Q recd) Q (fun y => cis (tiltedField o q b C hz_pos y ψ)) x =
        charGaussian
          (∫ z, couplingMean q (openingChordalDriver o x.1) (openingClock o x.1 (τ x.1))
            (openingChordalHarm o q x.1 (τ x.1)) z * ψ z)
          (greenCov (A x) ψ ψ) := by
  intro hz_pos recd A
  have hR : 0<o.R := hv.2.1
  have hz : 8*o.R<o.z.im := hv.2.2.1
  haveI : IsProbabilityMeasure J := hDS.1
  have hPath_J : ∀ᵐ x ∂J,
      x.1.life = ⊤ ∧ x.1.valid ∧ Continuous x.1.W ∧ (∀ i, Continuous (x.1.V i)) ∧
      x.1.W 0 = o.a.w ∧ (∀ i : o.a.Idx, x.1.V i.val 0 = o.a.v i) ∧
      (∀ (i : o.a.Idx) (T : ℝ≥0), (T : ℝ≥0∞) ≤ x.1.life →
        GapOn (fun s => x.1.W s.toNNReal) (fun s => x.1.gap o.a i s.toNNReal) T) ∧
      τ x.1 ≤ o.time x.1 := by
    have hrad := ae_of_ae_map measurable_fst.aemeasurable
      (hDS.2.1.2.1.symm ▸ ae_radial_solves_all (μ := b / Real.sqrt q) hq hv.1)
    filter_upwards [hDS.2.2.1, hrad, hEquiv.2.ae_eq (by
      simpa using hτ_le : (fun x : DiskPair => τ x.1 ≤ o.time x.1) =ᵐ[Q] fun _ => True)] with x hlife hrad' hle
    exact ⟨hlife, hrad'.1, hrad'.2.1, hrad'.2.2.1, hrad'.2.2.2.1, hrad'.2.2.2.2.1, hrad'.2.2.2.2.2, of_eq_true hle⟩
  have hPath_Q := hEquiv.1.ae_eq (by
    filter_upwards [hPath_J] with x hx; exact eq_true hx)
  have hData : ∀ᵐ x∂Q,∃ diffExt : ℂ→ℝ,Harmonic (A x) diffExt ∧
      ContinuousOn (fun z=>couplingMean q (openingChordalDriver o x.1) (openingClock o x.1 (τ x.1))
        (openingChordalHarm o q x.1 (τ x.1)) z) (A x) ∧
      (∀ z∈A x,x.1.survivorMean o.a q b C (τ x.1) (o.f z)-o.a.harmonic q C (o.f z)-diffExt z+
        o.word.mean q z=couplingMean q (openingChordalDriver o x.1) (openingClock o x.1 (τ x.1))
        (openingChordalHarm o q x.1 (τ x.1)) z) ∧
      ∀ (ψ : HTest),tsupport (ψ : ℂ→ℝ)⊆A x→∀ η : ℕ→HTest,
        (∀ n,tsupport (η n : ℂ→ℝ)⊆A x)→
        Tendsto (fun n=>greenCov (A x) (ψ-dirTest (η n)) (ψ-dirTest (η n))) atTop (𝓝 0)→
        Tendsto (fun n=>energy QuantumZipper.H (η n)) atTop (𝓝 (greenCov (A x) ψ ψ)) ∧
        Tendsto (fun n=>∫ z,openingShift o q b z*dirTest (η n) z) atTop
          (𝓝 (∫ z,(openingShift o q b z+diffExt z)*ψ z)) := by
    filter_upwards [hPath_Q] with x hpx'
    have hpx := of_eq_true hpx'
    have hWc_x : Continuous (openingChordalDriver o x.1) :=
      (opening_chordal_window hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1).2.1.continuous_chordDriver
    have hWc0_x : openingChordalDriver o x.1 0 = 0 :=
      (opening_chordal_window hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1).2.2.1
    have hstep_x := (opening_chordal_window hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1).2.2.2 (τ x.1) hpx.2.2.2.2.2.2.2
    have hs_nn : 0 ≤ openingClock o x.1 (τ x.1) :=
      ((opening_chordal_window hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1).2.1.u_mem
        ⟨(τ x.1).2, NNReal.coe_le_coe.2 hpx.2.2.2.2.2.2.2⟩).1
    have hA_eq_D : A x = QuantumZipper.H \ QuantumZipper.fwdHull (openingChordalDriver o x.1) (openingClock o x.1 (τ x.1)) := by
      ext z; dsimp only [A]; simp only [mem_inter_iff, mem_preimage, mem_diff]
      exact ⟨fun ⟨hzH, hzd⟩ => ⟨hzH, ((opening_fwdMap_chart hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1
          hpx.2.2.2.2.2.2.2).1 z hzH).1 hzd⟩,
        fun ⟨hzH, hzd⟩ => ⟨hzH, ((opening_fwdMap_chart hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1
          hpx.2.2.2.2.2.2.2).1 z hzH).2 hzd⟩⟩
    obtain ⟨diffExt, R_inf, C_inf, hR_inf, hC_inf, hHarm, hDiffEq, hRefl, hGrad⟩ :=
      exists_diffExt (o.a.strength q) b hR hz hWc_x hWc0_x hs_nn hstep_x.1
    have hsurv_id := survivorMean_eq_couplingMean_add_diffExt hq hv hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1
      hpx.2.2.2.2.2.1 (fun i => hpx.2.2.2.2.2.2.1 i (o.time x.1) (by rw [hpx.1]; exact le_top))
      hpx.2.2.2.2.2.2.2 (openingChordalHarm_spec o q x.1 (τ x.1)) hHarm hDiffEq
    have hCont : ContinuousOn (fun z=>couplingMean q (openingChordalDriver o x.1) (openingClock o x.1 (τ x.1))
        (openingChordalHarm o q x.1 (τ x.1)) z) (A x) := by
      intro z hzA
      have hzD := hA_eq_D ▸ hzA
      have hDt_open := (isHPHull_fwdHull hWc_x hs_nn).isOpen
      have h1 : ContinuousAt (fun w=>openingChordalHarm o q x.1 (τ x.1)
          (QuantumZipper.fwdMap (openingChordalDriver o x.1) (openingClock o x.1 (τ x.1)) w)) z :=
        ((openingChordalHarm_spec o q x.1 (τ x.1)).1 _
          ((isMapOut_fwdMap hWc_x hWc0_x hs_nn).1.2.mapsTo hzD)).1.continuousAt.comp
          ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hWc_x hs_nn).continuousOn.continuousAt
            (hDt_open.mem_nhds hzD))
      have h2 : ContinuousAt (fun w=>QuantumZipper.chiC q*
          (QuantumZipper.logDerivFwd (openingChordalDriver o x.1) (openingClock o x.1 (τ x.1)) w).im) z :=
        continuousAt_const.mul (Complex.continuous_im.continuousAt.comp
          (InteractingSLE.DerivLog.continuousAt_logDerivFwd hWc_x hs_nn hzD))
      exact (h1.sub h2).continuousWithinAt
    refine ⟨diffExt,hA_eq_D.symm ▸ hHarm,hCont,fun z hz=>hsurv_id z (hA_eq_D ▸ hz),?_⟩
    intro ψ hψ η hη hGc
    rw [hA_eq_D] at hψ hη hGc ⊢
    exact tendsto_openingShift_dirTest_of_greenCov_zero hR hz hWc_x hWc0_x hs_nn hstep_x.1
      hR_inf hC_inf hHarm hDiffEq hRefl hGrad hψ hη hGc
  exact condExp_tiltedField_of_projection hq hv hDS hEquiv hτ o.time hτ_le
    (openingShift o q b) (locallyIntegrableOn_openingShift hR hz q b)
    (fun x z => couplingMean q (openingChordalDriver o x.1) (openingClock o x.1 (τ x.1)) (openingChordalHarm o q x.1 (τ x.1)) z) hData hQ_dir ψ

end IGBlueprint.Lib.N24_1
