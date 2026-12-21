import IGBlueprint.Lib.N76_1FreeTransferArea
import QuantumZipper.Proofs.LQG.AllOffsets
import QuantumZipper.Proofs.LQG.Positivity
import QuantumZipper.Proofs.LQG.AtomlessUncond
import QuantumZipper.Proofs.Zipper.SWCoreWinR
import QuantumZipper.Proofs.Zipper.BdryWinMkFinal

/-!
# Node 76.1 Normalized Free-Field Boundary-Length Window-Limit Transfer (`008.md` §§4–5)

Establishes the unconditional free-field boundary-length window/positivity/diffuseness transfer
on `unitI := Ioo (-1 : ℝ) 1`:

1. `lenDiff Y (x, r) := Y (x, min r (coarseRad unitI x)) - Y (x, coarseRad unitI x)`.
2. `lenDiffCov p q`: the exact concentric-increment covariance formula `(4)` with `k = 2`.
3. `ae_hasWindowProperty_length_of_diff_gaussian`: for ANY a.s.-continuous, pointwise measurable
   process `Y : Ω → ℝ × ℝ → ℝ` on `unitI ×ˢ Ioi 0` whose coarse-subtracted process `lenDiff (Y ω)`
   is a centered `IsGaussianProcess` with pairwise covariance `lenDiffCov`, `Y` a.s. satisfies
   `∃ ν, HasWindowProperty volume unitI (γ/2) (γ^2/4) (swC (γ/√2)) (swC' (γ/√2)) (fun x r => Y ω (x, r)) ν`
   (and therefore simultaneously satisfies `vagueLocal`, `dyadicVague`, `diffuseSupport`, and
   the variable-radius squeeze for every continuous positive `u` on `unitI`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Function Complex
open scoped ENNReal NNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N76_1FreeTransferLength

open N76_1VagueLocal N76_1FreeWindowCore N76_1FreeWindowBorel N76_1FreeTransferArea
open QuantumZipper QuantumZipper.E6 QuantumZipper.F1 QuantumZipper.SWCore
  QuantumZipper.KernelId QuantumZipper.GaussTK

/-- Exact factor-of-2 doubling of `fcPot` for real centers:
`fcPot r (x : ℂ) w = -2 * Real.log (max r ‖(x : ℂ) - w‖)`. -/
private theorem fcPot_ofReal (r x : ℝ) (w : ℂ) :
    fcPot r (x : ℂ) w = -2 * Real.log (max r ‖(x : ℂ) - w‖) := by
  unfold fcPot
  have hnorm : ‖(x : ℂ) - conj w‖ = ‖(x : ℂ) - w‖ := by
    rw [← Complex.norm_conj, map_sub, Complex.conj_ofReal, Complex.conj_conj]
  rw [hnorm]; ring

/-- Exact covariance identity `(4)` with `k = 2` for real centers. -/
private theorem fcPairCov_len_eq_lenDiffCov {p q : ℝ × ℝ}
    (hp : p ∈ unitI ×ˢ Ioi 0) (hq : q ∈ unitI ×ˢ Ioi 0) :
    let r' := min p.2 (coarseRad unitI p.1)
    let R₁ := coarseRad unitI p.1
    let s' := min q.2 (coarseRad unitI q.1)
    let R₂ := coarseRad unitI q.1
    fcPairCov ((q.1 : ℂ), s', (q.1 : ℂ), R₂) ((p.1 : ℂ), r', (p.1 : ℂ), R₁) = lenDiffCov p q := by
  intro r' R₁ s' R₂
  have hR₁pos : 0 < R₁ := coarseRad_pos isOpen_unitI compl_nonempty_unitI hp.1
  have hR₂pos : 0 < R₂ := coarseRad_pos isOpen_unitI compl_nonempty_unitI hq.1
  have hr'pos : 0 < r' := lt_min hp.2 hR₁pos
  have hs'pos : 0 < s' := lt_min hq.2 hR₂pos
  have hexp : fcPairCov ((q.1 : ℂ), s', (q.1 : ℂ), R₂) ((p.1 : ℂ), r', (p.1 : ℂ), R₁) =
      (kernelCov neumannH (foldedCircle (q.1 : ℂ) s') (foldedCircle (p.1 : ℂ) r') -
        kernelCov neumannH (foldedCircle (q.1 : ℂ) s') (foldedCircle (p.1 : ℂ) R₁)) -
      (kernelCov neumannH (foldedCircle (q.1 : ℂ) R₂) (foldedCircle (p.1 : ℂ) r') -
        kernelCov neumannH (foldedCircle (q.1 : ℂ) R₂) (foldedCircle (p.1 : ℂ) R₁)) := by
    unfold fcPairCov kernelCov2; ring
  rw [hexp, kernelCov_fc_eq_integral _ _ _ hr'pos, kernelCov_fc_eq_integral _ _ _ hR₁pos,
    kernelCov_fc_eq_integral _ _ _ hr'pos, kernelCov_fc_eq_integral _ _ _ hR₁pos]
  have hcirc : ∀ ρ : ℝ,
      (∫ w, fcPot r' (p.1 : ℂ) w ∂circleUnif (q.1 : ℂ) ρ) -
        (∫ w, fcPot R₁ (p.1 : ℂ) w ∂circleUnif (q.1 : ℂ) ρ) =
      2 * ∫ w, concPot (p.1 : ℂ) r' R₁ w ∂circleUnif (q.1 : ℂ) ρ := fun ρ => by
    rw [← integral_sub (integrable_circleUnif (continuous_fcPot hr'pos _) _ _)
      (integrable_circleUnif (continuous_fcPot hR₁pos _) _ _), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    rw [fcPot_ofReal, fcPot_ofReal]
    unfold concPot; ring
  rw [hcirc s', hcirc R₂]
  unfold lenDiffCov; ring

/-- **Free-field side for boundary length (`008.md` §§4–5).** -/
theorem exists_free_lenDiff_model {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Ω → ℝ × ℝ → ℝ),
      (∀ ω, ContinuousOn (Z ω) (unitI ×ˢ Ioi 0)) ∧
      (∀ p ∈ unitI ×ˢ Ioi 0, Measurable fun ω => Z ω p) ∧
      IsGaussianProcess (fun (p : ↥(unitI ×ˢ Ioi 0)) ω => Z ω p.1) P ∧
      (∀ p ∈ unitI ×ˢ Ioi 0, ∫ ω, Z ω p ∂P = 0) ∧
      (∀ p ∈ unitI ×ˢ Ioi 0, ∀ q ∈ unitI ×ˢ Ioi 0,
        cov[fun ω => Z ω p, fun ω => Z ω q; P] = lenDiffCov p q) ∧
      (∀ᵐ ω ∂P, ∃ ν, HasWindowProperty volume unitI (γ / 2) (γ ^ 2 / 4)
        (swC (γ / √2)) (swC' (γ / √2)) (fun x r => Z ω (x, r)) ν) := by
  obtain ⟨Ω, mΩ, P, X, hProb, hX⟩ := QuantumZipper.exists_freeGFF
  obtain ⟨G, hG⟩ := WedgeTK.exists_isRegVersion hX
  let Ys : Ω → ℝ × ℝ → ℝ := fun ω p => G ω ((p.1 : ℂ), p.2)
  let Z : Ω → ℝ × ℝ → ℝ := fun ω p => lenDiff (Ys ω) p
  have hYs_cont : ∀ ω, ContinuousOn (Ys ω) (unitI ×ˢ Ioi 0) := fun ω =>
    (hG.cont ω).comp ((Complex.continuous_ofReal.continuousOn.comp continuousOn_fst fun _ hp => hp.1).prodMk continuousOn_snd)
      fun p hp => ⟨GaussTK.ofReal_mem_Hbar p.1, hp.2⟩
  have hZ_cont : ∀ ω, ContinuousOn (Z ω) (unitI ×ˢ Ioi 0) := fun ω => by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => Ys ω (p.1, min p.2 (coarseRad unitI p.1))) (unitI ×ˢ Ioi 0) :=
      (hYs_cont ω).comp (continuousOn_fst.prodMk (continuousOn_snd.min ((continuous_coarseRad unitI).continuousOn.comp continuousOn_fst fun _ hp => hp.1)))
        fun p hp => ⟨hp.1, lt_min hp.2 (coarseRad_pos isOpen_unitI compl_nonempty_unitI hp.1)⟩
    have h2 : ContinuousOn (fun p : ℝ × ℝ => Ys ω (p.1, coarseRad unitI p.1)) (unitI ×ˢ Ioi 0) :=
      (hYs_cont ω).comp (continuousOn_fst.prodMk ((continuous_coarseRad unitI).continuousOn.comp continuousOn_fst fun _ hp => hp.1))
        fun p hp => ⟨hp.1, coarseRad_pos isOpen_unitI compl_nonempty_unitI hp.1⟩
    exact h1.sub h2
  have hZ_meas : ∀ p ∈ unitI ×ˢ Ioi 0, Measurable fun ω => Z ω p := fun p _ =>
    (hG.meas _).sub (hG.meas _)
  let idxOf : ↥(unitI ×ˢ Ioi (0 : ℝ)) → {q : FcIdx // q.Good} := fun p =>
    ⟨((p.1.1 : ℂ), min p.1.2 (coarseRad unitI p.1.1), (p.1.1 : ℂ), coarseRad unitI p.1.1),
      good_real (lt_min p.2.2 (coarseRad_pos isOpen_unitI compl_nonempty_unitI p.2.1))
        (coarseRad_pos isOpen_unitI compl_nonempty_unitI p.2.1)⟩
  have hZ_ae_fc : ∀ p : ↥(unitI ×ˢ Ioi (0 : ℝ)),
      (fun ω => Z ω p.1) =ᵐ[P] fcPairVal X (idxOf p).1 := fun p => by
    have h1 := hG.raw (p.1.1 : ℂ) (GaussTK.ofReal_mem_Hbar p.1.1)
      (min p.1.2 (coarseRad unitI p.1.1)) (lt_min p.2.2 (coarseRad_pos isOpen_unitI compl_nonempty_unitI p.2.1))
    have h2 := hG.raw (p.1.1 : ℂ) (GaussTK.ofReal_mem_Hbar p.1.1)
      (coarseRad unitI p.1.1) (coarseRad_pos isOpen_unitI compl_nonempty_unitI p.2.1)
    filter_upwards [h1, h2] with ω hω1 hω2
    show G ω ((p.1.1 : ℂ), min p.1.2 (coarseRad unitI p.1.1)) - G ω ((p.1.1 : ℂ), coarseRad unitI p.1.1) =
      X ω (foldedCircle (p.1.1 : ℂ) (min p.1.2 (coarseRad unitI p.1.1))) -
        X ω (foldedCircle (p.1.1 : ℂ) (coarseRad unitI p.1.1))
    rw [hω1, hω2]
  have hZ_gauss : IsGaussianProcess (fun (p : ↥(unitI ×ˢ Ioi 0)) ω => Z ω p.1) P :=
    ((isGaussianProcess_fcPair hX).comp_right idxOf).congr fun p => (hZ_ae_fc p).symm
  have hZ_mean : ∀ p ∈ unitI ×ˢ Ioi 0, ∫ ω, Z ω p ∂P = 0 := fun p hp => by
    rw [integral_congr_ae (hZ_ae_fc ⟨p, hp⟩)]
    exact integral_fcPairVal hX (idxOf ⟨p, hp⟩).2
  have hZ_cov : ∀ p ∈ unitI ×ˢ Ioi 0, ∀ q ∈ unitI ×ˢ Ioi 0,
      cov[fun ω => Z ω p, fun ω => Z ω q; P] = lenDiffCov p q := fun p hp q hq => by
    rw [covariance_congr_ae (hZ_ae_fc ⟨p, hp⟩) (hZ_ae_fc ⟨q, hq⟩),
      covariance_comm, covariance_fcPairVal hX (idxOf ⟨q, hq⟩).2 (idxOf ⟨p, hp⟩).2]
    exact fcPairCov_len_eq_lenDiffCov hp hq
  -- Prove `Ys ω` a.s. satisfies `HasWindowProperty volume unitI (γ/2) (γ^2/4) (swC (γ/√2)) (swC' (γ/√2))`!
  have hYs_win : ∀ᵐ ω ∂P, ∃ ν, HasWindowProperty volume unitI (γ / 2) (γ ^ 2 / 4)
      (swC (γ / √2)) (swC' (γ / √2)) (fun x r => Ys ω (x, r)) ν := by
    filter_upwards [hG.reg, AllOffsets.ae_hasBdryLimit hX hγ hγ2,
      SWCore.ae_bWindowLimits_of_splitR hγ hγ2 (SWCore.swBdryWindowSplitStmtR_holds hγ hγ2) hX,
      Positivity.ae_forall_pos_qBoundaryMeasure hX hγ hγ2,
      AtomlessUncond.ae_noAtoms_free' hX hγ hγ2] with ω hreg hBdry hWin hPos hAtom
    set ν₀ : Measure ℝ := qBoundaryMeasure γ (X ω)
    set ν : Measure ℝ := ν₀.restrict unitI
    haveI : IsLocallyFiniteMeasure ν₀ := hBdry.1
    haveI : NullSingletonClass ν₀ := hAtom
    have hν_int : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ unitI →
        ∫ x, f x ∂ν = ∫ x, f x ∂ν₀ := fun f _ _ hfI => by
      rw [← integral_indicator isOpen_unitI.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ unitI
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport fun hm => hx (hfI hm)]
    have hdens_eq : ∀ x : ℝ, ∀ r : ℝ, 0 < r →
        qDens (γ / 2) (γ ^ 2 / 4) (fun t ρ => Ys ω (t, ρ)) r x = bdryDens γ (X ω) r x := by
      intro x r hr
      unfold qDens bdryDens Ys
      rw [hreg.evalReg_fc (x : ℂ) hr]
      have hfold : foldH (x : ℂ) = (x : ℂ) := by unfold foldH; simp
      rw [hfold]
    refine ⟨ν, hYs_cont ω, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · -- `ν unitIᶜ = 0`
      simp [ν, Measure.restrict_apply isOpen_unitI.measurableSet.compl]
    · -- compact finiteness of `ν`
      intro K _ hKc
      exact (Measure.restrict_le_self K).trans_lt hKc.measure_lt_top
    · -- eventual compact finiteness of dyadic `qMeasure`
      intro K hKI hKc
      exact Eventually.of_forall fun n =>
        qMeasure_compact_lt_top isOpen_unitI (hYs_cont ω) hKc hKI (inv_pos.2 (pow_pos two_pos n))
    · -- dyadic vague limit of `Ys ω` to `ν`
      intro f hf hfc hfI
      rw [hν_int f hf hfc hfI]
      have hlim_a1 : Tendsto (fun n : ℕ => ∫ x, f x ∂bdryR γ (X ω) (radius n)) atTop (𝓝 (∫ x, f x ∂ν₀)) := by
        have h1 := (hBdry.2 f hf hfc).comp
          (tendsto_prodMk_iff.2 ⟨tendsto_id, tendsto_const_nhds.mono_right (le_principal_iff.2 (by norm_num : (1 : ℝ) ∈ Icc 1 2))⟩)
        simpa [Function.comp_def, goodRad, one_mul] using h1
      refine hlim_a1.congr fun n => ?_
      have hr : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := inv_pos.2 (pow_pos two_pos n)
      have hrad : radius n = ((2 : ℝ) ^ n)⁻¹ := by simp [radius, inv_pow]
      rw [hrad, integral_qMeasure isOpen_unitI (hYs_cont ω) hr]
      have hbdryR_eq : ∫ x, f x ∂bdryR γ (X ω) ((2 : ℝ) ^ n)⁻¹ =
          ∫ x, bdryDens γ (X ω) ((2 : ℝ) ^ n)⁻¹ x * f x := by
        unfold bdryR
        rw [GoodSample.integral_withDensity_ofReal
          (GoodSample.continuous_bdryDens γ hreg hr).measurable
          (fun x => GoodSample.bdryDens_nonneg γ (X ω) hr x)]
      rw [hbdryR_eq, ← integral_indicator isOpen_unitI.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ unitI
      · simp only [indicator_of_mem hx]; rw [hdens_eq x _ hr]
      · simp [hx, image_eq_zero_of_notMem_tsupport fun hm => hx (hfI hm)]
    · -- atomlessness of `ν`
      intro x
      exact measure_mono_null (inter_subset_left) (measure_singleton x)
        |> fun h => by rwa [Measure.restrict_apply (measurableSet_singleton x)]
    · -- positivity of `ν` on nonempty open `B ⊆ unitI`
      intro B hBI hBo hBne
      rw [Measure.restrict_apply hBo.measurableSet, inter_eq_left.2 hBI]
      exact hPos B (by rwa [hBo.interior_eq])
    · -- window sup/inf limits from `hWin : BdryWindowLimits γ (X ω) (swC (γ/√2)) (swC' (γ/√2))`!
      intro N hN f hf hfc hfI hf0
      rw [hν_int f hf hfc hfI]
      obtain ⟨hws, hwi⟩ := hWin N hN f hf hfc hf0
      have hsup_eq : ∀ j,
          ∫⁻ x in unitI, qSupWinENN (γ / 2) (γ ^ 2 / 4) (fun t r => Ys ω (t, r)) N j x * ENNReal.ofReal (f x) =
          ∫⁻ x, bSupWin γ (X ω) N j x * ENNReal.ofReal (f x) := fun j => by
        rw [← lintegral_indicator isOpen_unitI.measurableSet]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ unitI
        · simp only [indicator_of_mem hx]
          congr 1
          unfold qSupWinENN bSupWin
          refine iSup_congr fun ρ => iSup_congr fun hρ => ?_
          rw [hdens_eq x ρ (lt_of_lt_of_le (winLo_pos N j) hρ.1)]
        · simp [hx, image_eq_zero_of_notMem_tsupport fun hm => hx (hfI hm)]
      have hinf_eq : ∀ j,
          ∫⁻ x in unitI, qInfWinENN (γ / 2) (γ ^ 2 / 4) (fun t r => Ys ω (t, r)) N j x * ENNReal.ofReal (f x) =
          ∫⁻ x, bInfWin γ (X ω) N j x * ENNReal.ofReal (f x) := fun j => by
        rw [← lintegral_indicator isOpen_unitI.measurableSet]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ unitI
        · simp only [indicator_of_mem hx]
          congr 1
          unfold qInfWinENN bInfWin
          refine iInf_congr fun ρ => iInf_congr fun hρ => ?_
          rw [hdens_eq x ρ (lt_of_lt_of_le (winLo_pos N j) hρ.1)]
        · simp [hx, image_eq_zero_of_notMem_tsupport fun hm => hx (hfI hm)]
      exact ⟨by simpa only [hsup_eq] using hws, by simpa only [hinf_eq] using hwi⟩
  -- Subtract the continuous coarse semicircle average `Ys ω (x, coarseRad unitI x)`
  have hZ_win : ∀ᵐ ω ∂P, ∃ ν, HasWindowProperty volume unitI (γ / 2) (γ ^ 2 / 4)
      (swC (γ / √2)) (swC' (γ / √2)) (fun x r => Z ω (x, r)) ν := by
    filter_upwards [hYs_win] with ω ⟨ν, hν⟩
    refine ⟨weight ν (fun x => Real.exp (γ / 2 * (-Ys ω (x, coarseRad unitI x)))), ?_⟩
    refine hasWindowProperty_of_add_continuous isOpen_unitI hν (hZ_cont ω)
      (h := fun x => -Ys ω (x, coarseRad unitI x)) (R := coarseRad unitI)
      (((hYs_cont ω).comp (continuousOn_id.prodMk (continuous_coarseRad unitI).continuousOn)
        fun x hx => ⟨hx, coarseRad_pos isOpen_unitI compl_nonempty_unitI hx⟩).neg)
      (continuous_coarseRad unitI).continuousOn
      (fun x hx => coarseRad_pos isOpen_unitI compl_nonempty_unitI hx) ?_
    intro x _ r _ hrR
    show lenDiff (Ys ω) (x, r) = Ys ω (x, r) + (-Ys ω (x, coarseRad unitI x))
    simp only [lenDiff, min_eq_left hrR, sub_eq_add_neg]
  exact ⟨Ω, mΩ, P, hProb, Z, hZ_cont, hZ_meas, hZ_gauss, hZ_mean, hZ_cov, hZ_win⟩

/-- Safe-domain variant of `ae_hasWindowProperty_length_of_diff_gaussian`. -/
theorem ae_hasWindowProperty_length_of_diff_gaussian_safeDomain {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ × ℝ → ℝ}
    (hYc : ∀ᵐ ω ∂P, ContinuousOn (Y ω) (safeDomain unitI))
    (hYm : ∀ p ∈ safeDomain unitI, Measurable fun ω => Y ω p)
    (hG : IsGaussianProcess (fun (p : ↥(unitI ×ˢ Ioi 0)) ω => lenDiff (Y ω) p.1) P)
    (hzm : ∀ p ∈ unitI ×ˢ Ioi 0, ∫ ω, lenDiff (Y ω) p ∂P = 0)
    (hcov : ∀ p ∈ unitI ×ˢ Ioi 0, ∀ q ∈ unitI ×ˢ Ioi 0,
      cov[fun ω => lenDiff (Y ω) p, fun ω => lenDiff (Y ω) q; P] = lenDiffCov p q) :
    ∀ᵐ ω ∂P, ∃ ν, HasWindowProperty volume unitI (γ / 2) (γ ^ 2 / 4)
      (swC (γ / √2)) (swC' (γ / √2)) (fun x r => clampProcess unitI (Y ω) (x, r)) ν := by
  obtain ⟨Ω₂, _, P₂, _, Z₂, hZ₂c, hZ₂m, hG₂, hzm₂, hcov₂, hW₂⟩ :=
    exists_free_lenDiff_model hγ hγ2
  have hClamp_c : ∀ᵐ ω ∂P, ContinuousOn (clampProcess unitI (Y ω)) (unitI ×ˢ Ioi 0) :=
    hYc.mono fun _ hω => continuousOn_clampProcess isOpen_unitI compl_nonempty_unitI hω
  have hDiff_c : ∀ᵐ ω ∂P, ContinuousOn (lenDiff (Y ω)) (unitI ×ˢ Ioi 0) := by
    filter_upwards [hYc, hClamp_c] with ω hω hωcl
    have h2 : ContinuousOn (fun p : ℝ × ℝ => Y ω (p.1, coarseRad unitI p.1)) (unitI ×ˢ Ioi 0) :=
      hω.comp (continuousOn_fst.prodMk ((continuous_coarseRad unitI).continuousOn.comp continuousOn_fst fun _ hp => hp.1))
        fun p hp => ⟨hp.1, coarseRad_pos isOpen_unitI compl_nonempty_unitI hp.1, le_rfl⟩
    exact hωcl.sub h2
  have hDiff_m : ∀ p ∈ unitI ×ˢ Ioi 0, Measurable fun ω => lenDiff (Y ω) p := fun p hp =>
    (hYm (p.1, min p.2 (coarseRad unitI p.1))
        ⟨hp.1, lt_min hp.2 (coarseRad_pos isOpen_unitI compl_nonempty_unitI hp.1), min_le_right _ _⟩).sub
      (hYm (p.1, coarseRad unitI p.1)
        ⟨hp.1, coarseRad_pos isOpen_unitI compl_nonempty_unitI hp.1, le_rfl⟩)
  have hDiff_win : ∀ᵐ ω ∂P, ∃ ν, HasWindowProperty volume unitI (γ / 2) (γ ^ 2 / 4)
      (swC (γ / √2)) (swC' (γ / √2)) (fun x r => lenDiff (Y ω) (x, r)) ν :=
    ae_hasWindowProperty_of_centered_gaussian_cov_eq isOpen_unitI nonempty_unitI
      (fun N _ => swC_pos (γ / √2) N) (fun N _ => swC'_pos (γ / √2) N)
      hDiff_c (Eventually.of_forall hZ₂c) hDiff_m hZ₂m hG hG₂ hzm hzm₂
      (fun p hp q hq => (hcov p hp q hq).trans (hcov₂ p hp q hq).symm) hW₂
  filter_upwards [hDiff_win, hYc, hClamp_c] with ω ⟨ν, hν⟩ hωc hωcl
  refine ⟨weight ν (fun x => Real.exp (γ / 2 * Y ω (x, coarseRad unitI x))), ?_⟩
  refine hasWindowProperty_of_add_continuous isOpen_unitI hν hωcl
    (h := fun x => Y ω (x, coarseRad unitI x)) (R := coarseRad unitI)
    (hωc.comp (continuousOn_id.prodMk (continuous_coarseRad unitI).continuousOn)
      fun x hx => ⟨hx, coarseRad_pos isOpen_unitI compl_nonempty_unitI hx, le_rfl⟩)
    (continuous_coarseRad unitI).continuousOn
    (fun x hx => coarseRad_pos isOpen_unitI compl_nonempty_unitI hx) ?_
  intro x _ r _ hrR
  show clampProcess unitI (Y ω) (x, r) = lenDiff (Y ω) (x, r) + Y ω (x, coarseRad unitI x)
  simp only [clampProcess, lenDiff, min_eq_left hrR, sub_add_cancel]

/-- **Main Boundary-Length Window-Limit Transfer Theorem (`008.md` §§4–5, agreed lead interface).**
For `0 < γ < 2`, ANY probability space `(Ω, P)`, and ANY a.s.-continuous, pointwise measurable
process `Y : Ω → ℝ × ℝ → ℝ` on `unitI ×ˢ Ioi 0` whose coarse-subtracted process `lenDiff (Y ω)`
is a centered `IsGaussianProcess` with pairwise covariance `lenDiffCov`, `Y` a.s. satisfies
`∃ ν, HasWindowProperty volume unitI (γ/2) (γ^2/4) (swC (γ/√2)) (swC' (γ/√2)) (fun x r => Y ω (x, r)) ν`. -/
theorem ae_hasWindowProperty_length_of_diff_gaussian {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ × ℝ → ℝ}
    (hYc : ∀ᵐ ω ∂P, ContinuousOn (Y ω) (unitI ×ˢ Ioi 0))
    (hYm : ∀ p ∈ unitI ×ˢ Ioi 0, Measurable fun ω => Y ω p)
    (hG : IsGaussianProcess (fun (p : ↥(unitI ×ˢ Ioi 0)) ω => lenDiff (Y ω) p.1) P)
    (hzm : ∀ p ∈ unitI ×ˢ Ioi 0, ∫ ω, lenDiff (Y ω) p ∂P = 0)
    (hcov : ∀ p ∈ unitI ×ˢ Ioi 0, ∀ q ∈ unitI ×ˢ Ioi 0,
      cov[fun ω => lenDiff (Y ω) p, fun ω => lenDiff (Y ω) q; P] = lenDiffCov p q) :
    ∀ᵐ ω ∂P, ∃ ν, HasWindowProperty volume unitI (γ / 2) (γ ^ 2 / 4)
      (swC (γ / √2)) (swC' (γ / √2)) (fun x r => Y ω (x, r)) ν := by
  have hsub : safeDomain unitI ⊆ unitI ×ˢ Ioi 0 := fun _ hp => ⟨hp.1, hp.2.1⟩
  have hcl := ae_hasWindowProperty_length_of_diff_gaussian_safeDomain hγ hγ2
    (hYc.mono fun _ h => h.mono hsub) (fun p hp => hYm p (hsub hp)) hG hzm hcov
  filter_upwards [hcl, hYc] with ω ⟨ν, hν⟩ hωc
  refine ⟨ν, ?_⟩
  have h1 := hasWindowProperty_of_add_continuous isOpen_unitI hν hωc (h := fun _ => 0)
    (R := coarseRad unitI) continuousOn_const (continuous_coarseRad unitI).continuousOn
    (fun x hx => coarseRad_pos isOpen_unitI compl_nonempty_unitI hx)
    (fun x _ r _ hrR => by simp [clampProcess, min_eq_left hrR])
  have hwt1 : weight ν (fun _ => Real.exp (γ / 2 * 0)) = ν := by simp [weight]
  rwa [hwt1] at h1

/-- **Deterministic frozen-`S76Quantum` bridge for boundary length (`008.md` §6).**
If `Z` satisfies `HasWindowProperty` on `unitI` with limit `ν` and agrees locally at small radii
with `quantumCircle G (· : ℂ)` (where closed complex balls lie in `points U`), then
`LengthLimit γ unitI G ν`, `lengthLimit γ unitI G = ν`, and
`diffuseSupport unitI (lengthLimit γ unitI G)` all hold. -/
theorem lengthLimit_of_hasWindowProperty {U : Window} {γ : ℝ}
    {G : Fld U} {Z : ℝ → ℝ → ℝ} {ν : Measure ℝ}
    (hW : HasWindowProperty volume unitI (γ / 2) (γ ^ 2 / 4) (swC (γ / √2)) (swC' (γ / √2)) Z ν)
    (hagree : ∀ K ⊆ unitI, IsCompact K → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, ∀ r ∈ Ioo 0 δ, Metric.closedBall (x : ℂ) r ⊆ points U ∧ Z x r = quantumCircle G (x : ℂ) r) :
    LengthLimit γ unitI G ν ∧ lengthLimit γ unitI G = ν ∧
      diffuseSupport unitI (lengthLimit γ unitI G) := by
  have hvag := vagueLocal_of_hasWindowProperty isOpen_unitI hW
    (tendsto_swC (γ / √2)) (tendsto_swC' (γ / √2))
  have hrest_eq : ∀ K ⊆ unitI, IsCompact K → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (localLength γ unitI G ε).restrict K =
        (qMeasure volume unitI (γ / 2) (γ ^ 2 / 4) Z ε).restrict K := by
    intro K hKI hKc
    obtain ⟨δ, hδ, hδspec⟩ := hagree K hKI hKc
    refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun ε hεd hεpos => ?_⟩)
    have hεlt : ε < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hεpos] at hεd
    have hKS : K ⊆ {x ∈ unitI | Metric.closedBall (x : ℂ) ε ⊆ points U} :=
      fun x hx => ⟨hKI hx, (hδspec x hx ε ⟨hεpos, hεlt⟩).1⟩
    unfold localLength qMeasure weight
    rw [restrict_withDensity hKc.measurableSet, restrict_withDensity hKc.measurableSet,
      Measure.restrict_restrict hKc.measurableSet, Measure.restrict_restrict hKc.measurableSet,
      inter_eq_left.2 hKS, inter_eq_left.2 hKI]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hKc.measurableSet] with x hx
    unfold qDens
    rw [(hδspec x hx ε ⟨hεpos, hεlt⟩).2, div_mul_eq_mul_div]
  have hint_eq : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ unitI →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫ x, f x ∂localLength γ unitI G ε = ∫ x, f x ∂qMeasure volume unitI (γ / 2) (γ ^ 2 / 4) Z ε := by
    intro f _ hfc hfI
    filter_upwards [hrest_eq (tsupport f) hfI hfc] with ε hεeq
    have hkill : ∀ m : Measure ℝ, ∫ x, f x ∂m = ∫ x in tsupport f, f x ∂m := fun m => by
      rw [← integral_indicator hfc.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport f
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport hx]
    rw [hkill, hkill, hεeq]
  have hLen : LengthLimit γ unitI G ν :=
    ⟨hvag.1, hvag.2.1, fun f hf hfc hfI => (hvag.2.2 f hf hfc hfI).congr'
      ((hint_eq f hf hfc hfI).mono fun _ h => h.symm)⟩
  have hdyad_seq : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
      (Eventually.of_forall fun n => inv_pos.2 (pow_pos two_pos n))
  have hDyad : dyadicVague unitI (localLength γ unitI G) ν := by
    refine ⟨hLen.1, hLen.2.1, fun K hKI hKc => ?_,
      fun f hf hfc hfI => (hLen.2.2 f hf hfc hfI).comp hdyad_seq⟩
    filter_upwards [hdyad_seq.eventually (hrest_eq K hKI hKc), hW.2.1.2.2.1 K hKI hKc] with n hneq hnfin
    have hKeq : localLength γ unitI G ((2 : ℝ) ^ n)⁻¹ K =
        qMeasure volume unitI (γ / 2) (γ ^ 2 / 4) Z ((2 : ℝ) ^ n)⁻¹ K := by
      have h1 := congrArg (fun m : Measure ℝ => m univ) hneq
      rwa [Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h1
    rwa [hKeq]
  have hEq : lengthLimit γ unitI G = ν := dyadicMeasure_eq_of_dyadicVague isOpen_unitI hDyad
  exact ⟨hLen, hEq, hEq ▸ hW.2.2.1⟩

end IGBlueprint.Lib.N76_1FreeTransferLength
