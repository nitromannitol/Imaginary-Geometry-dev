import IGBlueprint.Lib.N76_1FreeWindowBorel
import QuantumZipper.Proofs.GFF.Existence
import QuantumZipper.Proofs.LQG.WedgeToolkit
import QuantumZipper.Proofs.LQG.GaussianToolkit
import QuantumZipper.Proofs.LQG.KernelIdentities
import QuantumZipper.Proofs.LQG.AreaOffsets
import QuantumZipper.Proofs.LQG.PositivityArea
import QuantumZipper.Proofs.LQG.WedgeCanonical
import QuantumZipper.Proofs.Zipper.SWCoreWinRArea
import QuantumZipper.Proofs.Zipper.AreaWinMkFinal

/-!
# Node 76.1 Normalized Free-Field Area Window-Limit Transfer (`008.md` §§4–5)

Establishes the unconditional free-field area window/positivity/diffuseness transfer on any
bounded open planar domain `U ⊆ ℂ`:

1. `concPot x r R y := Real.log (max R ‖x - y‖) - Real.log (max r ‖x - y‖)`.
2. `areaDiff U Y (x, r) := Y (x, min r (coarseRad U x)) - Y (x, coarseRad U x)`.
3. `areaDiffCov U p q`: the exact concentric-increment covariance formula `(4)` with `k = 1`.
4. `ae_hasWindowProperty_area_of_diff_gaussian`: for ANY a.s.-continuous, pointwise measurable
   process `Y : Ω → ℂ × ℝ → ℝ` on `U ×ˢ Ioi 0` whose coarse-subtracted process `areaDiff U (Y ω)`
   is a centered `IsGaussianProcess` with pairwise covariance `areaDiffCov U`, `Y` a.s. satisfies
   `∃ μ, HasWindowProperty volume U γ (γ^2 / 2) (swC γ) (swC' γ) (fun x r => Y ω (x, r)) μ`
   (and therefore simultaneously satisfies `vagueLocal`, `dyadicVague`, `diffuseSupport`, and
   the variable-radius squeeze for every continuous positive `u` on `U`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Function Complex
open scoped ENNReal NNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N76_1FreeTransferArea

open N76_1VagueLocal N76_1FreeWindowCore N76_1FreeWindowBorel
open QuantumZipper QuantumZipper.E6 QuantumZipper.SWCore QuantumZipper.KernelId
  QuantumZipper.GaussTK

theorem swC_pos (γ : ℝ) (N : ℕ) : 0 < swC γ N := by
  unfold swC
  refine inv_pos.2 (ENNReal.toReal_pos ?_ (swWinMean_ne_top γ N))
  exact (lt_of_lt_of_le zero_lt_one (one_le_swWinMean γ N)).ne'

theorem swC'_pos (γ : ℝ) (N : ℕ) : 0 < swC' γ N := by
  unfold swC'
  exact inv_pos.2 (ENNReal.toReal_pos (swWinMeanInf_pos γ N).ne' (swWinMeanInf_ne_top γ N))

/-- Exact cancellation of the reflected Neumann potential for interior circles in `{w | 2 ≤ w.im}`
with radii `≤ 1/2`. -/
private theorem fcPairCov_area_eq_areaDiffCov {U : Set ℂ} (hUo : IsOpen U)
    {M : ℝ} (hMU : ∀ z ∈ U, ‖z‖ ≤ M)
    {p q : ℂ × ℝ} (hp : p ∈ U ×ˢ Ioi 0) (hq : q ∈ U ×ˢ Ioi 0) :
    let shift : ℂ := ((max M 0 + 2 : ℝ) : ℂ) * I
    let r' := min p.2 (coarseRad U p.1)
    let R₁ := coarseRad U p.1
    let s' := min q.2 (coarseRad U q.1)
    let R₂ := coarseRad U q.1
    fcPairCov (q.1 + shift, s', q.1 + shift, R₂) (p.1 + shift, r', p.1 + shift, R₁) =
      areaDiffCov U p q := by
  intro shift r' R₁ s' R₂
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hMU' : ∀ z ∈ U, ‖z‖ ≤ max M 0 := fun z hz => (hMU z hz).trans (le_max_left M 0)
  have hUc : Uᶜ.Nonempty := by
    refine ⟨((max M 0 + 2 : ℝ) : ℂ), fun hwU => ?_⟩
    have h1 := hMU' _ hwU
    simp only [Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ max M 0 + 2)] at h1
    linarith
  have hR₁pos : 0 < R₁ := coarseRad_pos hUo hUc hp.1
  have hR₂pos : 0 < R₂ := coarseRad_pos hUo hUc hq.1
  have hr'pos : 0 < r' := lt_min hp.2 hR₁pos
  have hs'pos : 0 < s' := lt_min hq.2 hR₂pos
  have hR₁half : R₁ ≤ 1 / 2 := coarseRad_le_half U p.1
  have hR₂half : R₂ ≤ 1 / 2 := coarseRad_le_half U q.1
  have hr'half : r' ≤ 1 / 2 := (min_le_right _ _).trans hR₁half
  have hs'half : s' ≤ 1 / 2 := (min_le_right _ _).trans hR₂half
  have him_shift : ∀ z ∈ U, 2 ≤ (z + shift).im := fun z hz => by
    have h1 : |z.im| ≤ max M 0 := (Complex.abs_im_le_norm z).trans (hMU' z hz)
    have h2 : -(max M 0) ≤ z.im := (abs_le.1 h1).1
    simp [shift]; linarith
  have him_p : 2 ≤ (p.1 + shift).im := him_shift p.1 hp.1
  have him_q : 2 ≤ (q.1 + shift).im := him_shift q.1 hq.1
  -- Expand `fcPairCov` directly with `q` in the first slot and `p` in the second slot!
  have hexp : fcPairCov (q.1 + shift, s', q.1 + shift, R₂) (p.1 + shift, r', p.1 + shift, R₁) =
      (kernelCov neumannH (foldedCircle (q.1 + shift) s') (foldedCircle (p.1 + shift) r') -
        kernelCov neumannH (foldedCircle (q.1 + shift) s') (foldedCircle (p.1 + shift) R₁)) -
      (kernelCov neumannH (foldedCircle (q.1 + shift) R₂) (foldedCircle (p.1 + shift) r') -
        kernelCov neumannH (foldedCircle (q.1 + shift) R₂) (foldedCircle (p.1 + shift) R₁)) := by
    unfold fcPairCov kernelCov2; ring
  rw [hexp, kernelCov_fc_eq_integral _ _ _ hr'pos, kernelCov_fc_eq_integral _ _ _ hR₁pos,
    kernelCov_fc_eq_integral _ _ _ hr'pos, kernelCov_fc_eq_integral _ _ _ hR₁pos]
  -- On any circle `circleUnif (q.1 + shift) ρ` with `0 < ρ ≤ 1/2`, the reflected term cancels!
  have hcirc : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      (∫ w, fcPot r' (p.1 + shift) w ∂circleUnif (q.1 + shift) ρ) -
        (∫ w, fcPot R₁ (p.1 + shift) w ∂circleUnif (q.1 + shift) ρ) =
      ∫ w, concPot p.1 r' R₁ w ∂circleUnif q.1 ρ := by
    intro ρ hρ hρhalf
    rw [← integral_sub (integrable_circleUnif (continuous_fcPot hr'pos _) _ _)
      (integrable_circleUnif (continuous_fcPot hR₁pos _) _ _)]
    have hcongr : (fun w => fcPot r' (p.1 + shift) w - fcPot R₁ (p.1 + shift) w) =ᵐ[circleUnif (q.1 + shift) ρ]
        fun w => concPot (p.1 + shift) r' R₁ w := by
      filter_upwards [ae_circleUnif_norm_sub (q.1 + shift) hρ] with w hw
      have hwim : 3 / 2 ≤ w.im := by
        have h1 := im_sub_le_of_norm hw
        linarith
      have hconj : 7 / 2 ≤ ‖(p.1 + shift) - conj w‖ := by
        have h1 : (p.1 + shift).im + w.im ≤ ‖w - conj (p.1 + shift)‖ := by
          have := im_add_im_le_norm_sub_conj w (p.1 + shift); linarith
        rw [norm_sub_conj_swap] at h1
        linarith
      have hmax1 : max r' ‖(p.1 + shift) - conj w‖ = ‖(p.1 + shift) - conj w‖ :=
        max_eq_right (by linarith)
      have hmax2 : max R₁ ‖(p.1 + shift) - conj w‖ = ‖(p.1 + shift) - conj w‖ :=
        max_eq_right (by linarith)
      unfold fcPot concPot
      rw [hmax1, hmax2]
      ring
    rw [integral_congr_ae hcongr, circleUnif_add_right,
      integral_map (continuous_id.add continuous_const).measurable.aemeasurable
        ((continuous_const.max (continuous_const.sub continuous_id).norm).log
            (fun _ => (lt_of_lt_of_le hR₁pos (le_max_left _ _)).ne') |>.sub
          ((continuous_const.max (continuous_const.sub continuous_id).norm).log
            (fun _ => (lt_of_lt_of_le hr'pos (le_max_left _ _)).ne'))).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    unfold concPot
    simp only [add_sub_add_right_eq_sub]
  rw [hcirc s' hs'pos hs'half, hcirc R₂ hR₂pos hR₂half]
  rfl

/-- **Free-field side for area (`008.md` §§4–5).**
For any bounded open `U ⊆ ℂ`, `0 < γ < 2`, and free field `X` (`IsFreeGFFModConstH X P`),
shifting `U` into `{w | 2 ≤ w.im}` yields a continuous regular circle-average process `Y*` on
`U ×ˢ Ioi 0` such that:
1. `areaDiff U (Y* ω)` is a.s. continuous, pointwise measurable, centered `IsGaussianProcess`
   with pairwise covariance `areaDiffCov U`, and
2. `areaDiff U (Y* ω)` a.s. satisfies `∃ μ, HasWindowProperty volume U γ (γ^2/2) (swC γ) (swC' γ) ... μ`. -/
theorem exists_free_areaDiff_model {U : Set ℂ} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Ω → ℂ × ℝ → ℝ),
      (∀ ω, ContinuousOn (Z ω) (U ×ˢ Ioi 0)) ∧
      (∀ p ∈ U ×ˢ Ioi 0, Measurable fun ω => Z ω p) ∧
      IsGaussianProcess (fun (p : ↥(U ×ˢ Ioi 0)) ω => Z ω p.1) P ∧
      (∀ p ∈ U ×ˢ Ioi 0, ∫ ω, Z ω p ∂P = 0) ∧
      (∀ p ∈ U ×ˢ Ioi 0, ∀ q ∈ U ×ˢ Ioi 0,
        cov[fun ω => Z ω p, fun ω => Z ω q; P] = areaDiffCov U p q) ∧
      (∀ᵐ ω ∂P, ∃ μ, HasWindowProperty volume U γ (γ ^ 2 / 2) (swC γ) (swC' γ)
        (fun x r => Z ω (x, r)) μ) := by
  obtain ⟨Ω, mΩ, P, X, hProb, hX⟩ := QuantumZipper.exists_freeGFF
  obtain ⟨G, hG⟩ := WedgeTK.exists_isRegVersion hX
  obtain ⟨M, hMU⟩ := hUb.subset_closedBall (0 : ℂ)
  have hMU' : ∀ z ∈ U, ‖z‖ ≤ max M 0 := fun z hz => by
    have h1 := Metric.mem_closedBall.1 (hMU hz)
    rw [dist_zero_right] at h1
    exact h1.trans (le_max_left M 0)
  have hUc : Uᶜ.Nonempty := by
    refine ⟨((max M 0 + 2 : ℝ) : ℂ), fun hwU => ?_⟩
    have h1 := hMU' _ hwU
    simp only [Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_right M 0] : (0 : ℝ) ≤ max M 0 + 2)] at h1
    linarith
  set shift : ℂ := ((max M 0 + 2 : ℝ) : ℂ) * I
  have hshift_H : ∀ z ∈ U, z + shift ∈ H := fun z hz => by
    have h1 : |z.im| ≤ max M 0 := (Complex.abs_im_le_norm z).trans (hMU' z hz)
    have h2 : -(max M 0) ≤ z.im := (abs_le.1 h1).1
    show 0 < (z + shift).im
    simp [shift]; linarith
  -- Define shifted regular field `Y* ω (x, r) := G ω (x + shift, r)` and subtracted `Z ω := areaDiff U (Y* ω)`
  let Ys : Ω → ℂ × ℝ → ℝ := fun ω p => G ω (p.1 + shift, p.2)
  let Z : Ω → ℂ × ℝ → ℝ := fun ω p => areaDiff U (Ys ω) p
  have hYs_cont : ∀ ω, ContinuousOn (Ys ω) (U ×ˢ Ioi 0) := fun ω =>
    (hG.cont ω).comp ((continuousOn_fst.add continuousOn_const).prodMk continuousOn_snd)
      fun p hp => ⟨(hshift_H p.1 hp.1).le, hp.2⟩
  have hZ_cont : ∀ ω, ContinuousOn (Z ω) (U ×ˢ Ioi 0) := fun ω => by
    have h1 : ContinuousOn (fun p : ℂ × ℝ => Ys ω (p.1, min p.2 (coarseRad U p.1))) (U ×ˢ Ioi 0) :=
      (hYs_cont ω).comp (continuousOn_fst.prodMk (continuousOn_snd.min ((continuous_coarseRad U).continuousOn.comp continuousOn_fst fun _ hp => hp.1)))
        fun p hp => ⟨hp.1, lt_min hp.2 (coarseRad_pos hUo hUc hp.1)⟩
    have h2 : ContinuousOn (fun p : ℂ × ℝ => Ys ω (p.1, coarseRad U p.1)) (U ×ˢ Ioi 0) :=
      (hYs_cont ω).comp (continuousOn_fst.prodMk ((continuous_coarseRad U).continuousOn.comp continuousOn_fst fun _ hp => hp.1))
        fun p hp => ⟨hp.1, coarseRad_pos hUo hUc hp.1⟩
    exact h1.sub h2
  have hZ_meas : ∀ p ∈ U ×ˢ Ioi 0, Measurable fun ω => Z ω p := fun p _ =>
    (hG.meas _).sub (hG.meas _)
  -- A.s. agreement of `Z ω p` with `fcPairVal X (p.1 + shift, min p.2 (R p.1), p.1 + shift, R p.1) ω`
  let idxOf : ↥(U ×ˢ Ioi (0 : ℝ)) → {q : FcIdx // q.Good} := fun p =>
    ⟨(p.1.1 + shift, min p.1.2 (coarseRad U p.1.1), p.1.1 + shift, coarseRad U p.1.1),
      ⟨(hshift_H p.1.1 p.2.1).le, lt_min p.2.2 (coarseRad_pos hUo hUc p.2.1),
        (hshift_H p.1.1 p.2.1).le, coarseRad_pos hUo hUc p.2.1⟩⟩
  have hZ_ae_fc : ∀ p : ↥(U ×ˢ Ioi (0 : ℝ)),
      (fun ω => Z ω p.1) =ᵐ[P] fcPairVal X (idxOf p).1 := fun p => by
    have h1 := hG.raw (p.1.1 + shift) (hshift_H p.1.1 p.2.1).le
      (min p.1.2 (coarseRad U p.1.1)) (lt_min p.2.2 (coarseRad_pos hUo hUc p.2.1))
    have h2 := hG.raw (p.1.1 + shift) (hshift_H p.1.1 p.2.1).le
      (coarseRad U p.1.1) (coarseRad_pos hUo hUc p.2.1)
    filter_upwards [h1, h2] with ω hω1 hω2
    show G ω (p.1.1 + shift, min p.1.2 (coarseRad U p.1.1)) - G ω (p.1.1 + shift, coarseRad U p.1.1) =
      X ω (foldedCircle (p.1.1 + shift) (min p.1.2 (coarseRad U p.1.1))) -
        X ω (foldedCircle (p.1.1 + shift) (coarseRad U p.1.1))
    rw [hω1, hω2]
  have hZ_gauss : IsGaussianProcess (fun (p : ↥(U ×ˢ Ioi 0)) ω => Z ω p.1) P := by
    have hGfc := (isGaussianProcess_fcPair hX).comp_right idxOf
    exact hGfc.congr fun p => (hZ_ae_fc p).symm
  have hZ_mean : ∀ p ∈ U ×ˢ Ioi 0, ∫ ω, Z ω p ∂P = 0 := fun p hp => by
    rw [integral_congr_ae (hZ_ae_fc ⟨p, hp⟩)]
    exact integral_fcPairVal hX (idxOf ⟨p, hp⟩).2
  have hZ_cov : ∀ p ∈ U ×ˢ Ioi 0, ∀ q ∈ U ×ˢ Ioi 0,
      cov[fun ω => Z ω p, fun ω => Z ω q; P] = areaDiffCov U p q := fun p hp q hq => by
    rw [covariance_congr_ae (hZ_ae_fc ⟨p, hp⟩) (hZ_ae_fc ⟨q, hq⟩),
      covariance_comm, covariance_fcPairVal hX (idxOf ⟨q, hq⟩).2 (idxOf ⟨p, hp⟩).2]
    exact fcPairCov_area_eq_areaDiffCov hUo hMU' hp hq
  -- Prove `Ys ω` a.s. satisfies `HasWindowProperty volume U γ (γ^2/2) (swC γ) (swC' γ)` with shifted `qAreaMeasure`!
  have hYs_win : ∀ᵐ ω ∂P, ∃ μ, HasWindowProperty volume U γ (γ ^ 2 / 2) (swC γ) (swC' γ)
      (fun x r => Ys ω (x, r)) μ := by
    filter_upwards [hG.reg, AreaOffsets.ae_hasAreaLimit hX hγ hγ2,
      SWCore.ae_windowLimits_of_splitR hγ hγ2 (SWCore.swWindowSplitStmtR_holds hγ hγ2) hX,
      PositivityArea.ae_forall_pos_qAreaMeasure hX hγ hγ2,
      WedgeCan.ae_sphere_null_uncond hX hγ hγ2] with ω hreg hArea hWin hPos hSph
    -- Pulled-back restricted measure `μ := ((qAreaMeasure γ (X ω)).map (· - shift)).restrict U`
    set μ₀ : Measure ℂ := qAreaMeasure γ (X ω)
    set μ : Measure ℂ := (μ₀.map (· - shift)).restrict U
    have hT_meas : Measurable (fun w : ℂ => w - shift) := continuous_id.sub continuous_const |>.measurable
    have hTp_meas : Measurable (fun w : ℂ => w + shift) := continuous_id.add continuous_const |>.measurable
    have hvol_shift : ∀ (g : ℂ → ℝ≥0∞), ∫⁻ z in U, g z = ∫⁻ w in (· + shift) '' U, g (w - shift) := fun g => by
      have himg : (· + shift) '' U = (· - shift) ⁻¹' U := by
        ext w; simp only [mem_image, mem_preimage]; constructor
        · rintro ⟨z, hz, rfl⟩; simpa using hz
        · intro hw; exact ⟨w - shift, hw, by ring⟩
      rw [himg, ← lintegral_add_right_eq_self (fun w => ((· - shift) ⁻¹' U).indicator (fun u => g (u - shift)) w) shift]
      rw [← lintegral_indicator hUo.measurableSet, ← lintegral_indicator (hT_meas hUo.measurableSet)]
      refine lintegral_congr fun z => ?_
      simp [add_sub_cancel_right]
    have hvol_shift_R : ∀ (g : ℂ → ℝ), ∫ z in U, g z = ∫ w in (· + shift) '' U, g (w - shift) := fun g => by
      have himg : (· + shift) '' U = (· - shift) ⁻¹' U := by
        ext w; simp only [mem_image, mem_preimage]; constructor
        · rintro ⟨z, hz, rfl⟩; simpa using hz
        · intro hw; exact ⟨w - shift, hw, by ring⟩
      rw [himg, ← integral_indicator hUo.measurableSet, ← integral_indicator (hT_meas hUo.measurableSet),
        ← integral_add_right_eq_self (fun w => ((· - shift) ⁻¹' U).indicator (fun u => g (u - shift)) w) shift]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp [add_sub_cancel_right]
    have hμ_int : ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
        ∫ z, f z ∂μ = ∫ w, f (w - shift) ∂μ₀ := by
      intro f hf hfc hfU
      have h1 : ∫ z, f z ∂μ = ∫ z, f z ∂(μ₀.map (· - shift)) := by
        rw [← integral_indicator hUo.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ U
        · simp [hz]
        · simp [hz, image_eq_zero_of_notMem_tsupport fun hm => hz (hfU hm)]
      rw [h1, integral_map hT_meas.aemeasurable hf.aestronglyMeasurable]
    have hdens_eq : ∀ z ∈ U, ∀ r : ℝ, 0 < r →
        qDens γ (γ ^ 2 / 2) (fun x ρ => Ys ω (x, ρ)) r z = areaDens γ (X ω) r (z + shift) := by
      intro z hz r hr
      unfold qDens areaDens Ys
      rw [hreg.evalReg_fc (z + shift) hr]
      have hfold : foldH (z + shift) = z + shift := by
        unfold foldH; rw [if_pos (hshift_H z hz).le]
      rw [hfold]
    refine ⟨μ, hYs_cont ω, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · -- `μ Uᶜ = 0`
      simp [μ, Measure.restrict_apply hUo.measurableSet.compl]
    · -- compact finiteness of `μ`
      intro K hKU hKc
      rw [Measure.restrict_apply hKc.measurableSet, inter_eq_left.2 hKU,
        Measure.map_apply hT_meas hKc.measurableSet]
      have hpre : (· - shift) ⁻¹' K = (· + shift) '' K := by
        ext w; simp only [mem_preimage, mem_image]; constructor
        · intro hw; exact ⟨w - shift, hw, by ring⟩
        · rintro ⟨z, hz, rfl⟩; simpa using hz
      rw [hpre]
      exact hArea.2.1 _ (hKc.image (continuous_id.add continuous_const))
        (by rintro _ ⟨z, hz, rfl⟩; exact hshift_H z (hKU hz))
    · -- eventual compact finiteness of dyadic `qMeasure`
      intro K hKU hKc
      exact Eventually.of_forall fun n =>
        qMeasure_compact_lt_top hUo (hYs_cont ω) hKc hKU (inv_pos.2 (pow_pos two_pos n))
    · -- dyadic vague limit of `Ys ω` to `μ`
      intro f hf hfc hfU
      rw [hμ_int f hf hfc hfU]
      set g : ℂ → ℝ := fun w => f (w - shift)
      have hgc : Continuous g := hf.comp (continuous_id.sub continuous_const)
      have hsupp_g : tsupport g = (· + shift) '' tsupport f := by
        have hhomeo := Homeomorph.addRight shift
        have h1 : Function.support g = hhomeo '' Function.support f := by
          ext w
          simp only [Function.mem_support, mem_image, g, hhomeo, Homeomorph.addRight_apply]
          exact ⟨fun hw => ⟨w - shift, hw, sub_add_cancel w shift⟩, by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
        rw [tsupport, h1, ← hhomeo.image_closure]
        rfl
      have hgs : HasCompactSupport g := by
        rw [HasCompactSupport, hsupp_g]
        exact hfc.image (continuous_id.add continuous_const)
      have hgH : tsupport g ⊆ H := by
        rw [hsupp_g]
        rintro _ ⟨z, hz, rfl⟩
        exact hshift_H z (hfU hz)
      -- Specialize `hArea.2.2` at constant offset `a = 1` along `goodFilter`!
      have hlim_a1 : Tendsto (fun n : ℕ => ∫ w, g w ∂areaR γ (X ω) (radius n)) atTop (𝓝 (∫ w, g w ∂μ₀)) := by
        have h1 := (hArea.2.2 g hgc hgs hgH).comp
          (tendsto_prodMk_iff.2 ⟨tendsto_id, tendsto_const_nhds.mono_right (le_principal_iff.2 (by norm_num : (1 : ℝ) ∈ Icc 1 2))⟩)
        simpa [Function.comp_def, goodRad, one_mul] using h1
      refine hlim_a1.congr fun n => ?_
      have hr : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := inv_pos.2 (pow_pos two_pos n)
      have hrad : radius n = ((2 : ℝ) ^ n)⁻¹ := by simp [radius, inv_pow]
      rw [hrad, integral_qMeasure hUo (hYs_cont ω) hr]
      have hareaR_eq : ∫ w, g w ∂areaR γ (X ω) ((2 : ℝ) ^ n)⁻¹ =
          ∫ w in H, areaDens γ (X ω) ((2 : ℝ) ^ n)⁻¹ w * g w := by
        unfold areaR
        rw [GoodSample.integral_withDensity_ofReal
          (GoodSample.continuous_areaDens γ hreg hr).measurable
          (fun w => GoodSample.areaDens_nonneg γ (X ω) hr w)]
      rw [hareaR_eq, hvol_shift_R]
      -- Both integrals vanish outside `(· + shift) '' U ⊆ H`!
      have hUsubH : (· + shift) '' U ⊆ H := by rintro _ ⟨z, hz, rfl⟩; exact hshift_H z hz
      have hUopen : IsOpen ((· + shift) '' U) := (Homeomorph.addRight shift).isOpenMap U hUo
      rw [← integral_indicator hUopen.measurableSet, ← integral_indicator isOpen_H.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ (· + shift) '' U
      · obtain ⟨z, hzU, rfl⟩ := hw
        simp only [indicator_of_mem (mem_image_of_mem _ hzU), indicator_of_mem (hshift_H z hzU),
          g, add_sub_cancel_right]
        rw [hdens_eq z hzU _ hr]
      · have hgw : g w = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
          rw [hsupp_g] at hm
          obtain ⟨z, hzf, rfl⟩ := hm
          exact hw ⟨z, hfU hzf, rfl⟩
        by_cases hwH : w ∈ H <;> simp [hw, hwH, hgw]
    · -- atomlessness of `μ` via `WedgeCan.ae_sphere_null_uncond`!
      intro z
      by_cases hzU : z ∈ U
      · rw [Measure.restrict_apply (measurableSet_singleton z), inter_eq_left.2 (singleton_subset_iff.2 hzU),
          Measure.map_apply hT_meas (measurableSet_singleton z)]
        have hpre : (· - shift) ⁻¹' ({z} : Set ℂ) = {z + shift} := by
          ext w; simp [sub_eq_iff_eq_add]
        rw [hpre]
        refine measure_mono_null (fun w hw => ?_) (hSph ‖z + shift‖)
        rw [mem_singleton_iff.1 hw]
        exact ⟨by simp [Metric.mem_sphere, dist_zero_right], hshift_H z hzU⟩
      · rw [Measure.restrict_apply (measurableSet_singleton z)]
        have : ({z} : Set ℂ) ∩ U = ∅ := by ext w; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]; rintro ⟨rfl, h⟩; exact hzU h
        rw [this, measure_empty]
    · -- positivity of `μ` on nonempty open `B ⊆ U`
      intro B hBU hBo ⟨z₀, hz₀⟩
      rw [Measure.restrict_apply hBo.measurableSet, inter_eq_left.2 hBU,
        Measure.map_apply hT_meas hBo.measurableSet]
      have hpre : (· - shift) ⁻¹' B = (· + shift) '' B := by
        ext w; simp only [mem_preimage, mem_image]; constructor
        · intro hw; exact ⟨w - shift, hw, by ring⟩
        · rintro ⟨z, hz, rfl⟩; simpa using hz
      rw [hpre]
      exact hPos _ ((Homeomorph.addRight shift).isOpenMap B hBo)
        (by rintro _ ⟨z, hz, rfl⟩; exact hshift_H z (hBU hz)) ⟨z₀ + shift, mem_image_of_mem _ hz₀⟩
    · -- window sup/inf limits from `hWin : WindowLimits γ (X ω) (swC γ) (swC' γ)`!
      intro N hN f hf hfc hfU hf0
      rw [hμ_int f hf hfc hfU]
      set g : ℂ → ℝ := fun w => f (w - shift)
      have hgc : Continuous g := hf.comp (continuous_id.sub continuous_const)
      have hsupp_g : tsupport g = (· + shift) '' tsupport f := by
        have hhomeo := Homeomorph.addRight shift
        have h1 : Function.support g = hhomeo '' Function.support f := by
          ext w
          simp only [Function.mem_support, mem_image, g, hhomeo, Homeomorph.addRight_apply]
          exact ⟨fun hw => ⟨w - shift, hw, sub_add_cancel w shift⟩, by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
        rw [tsupport, h1, ← hhomeo.image_closure]
        rfl
      have hgs : HasCompactSupport g := by
        rw [HasCompactSupport, hsupp_g]
        exact hfc.image (continuous_id.add continuous_const)
      have hgH : tsupport g ⊆ H := by
        rw [hsupp_g]
        rintro _ ⟨z, hz, rfl⟩
        exact hshift_H z (hfU hz)
      obtain ⟨hws, hwi⟩ := hWin N hN g hgc hgs hgH (fun w => hf0 (w - shift))
      have hUopen : IsOpen ((· + shift) '' U) := (Homeomorph.addRight shift).isOpenMap U hUo
      have hsup_eq : ∀ j,
          ∫⁻ z in U, qSupWinENN γ (γ ^ 2 / 2) (fun x r => Ys ω (x, r)) N j z * ENNReal.ofReal (f z) =
          ∫⁻ w in H, supWin γ (X ω) N j w * ENNReal.ofReal (g w) := fun j => by
        rw [hvol_shift, ← lintegral_indicator hUopen.measurableSet, ← lintegral_indicator isOpen_H.measurableSet]
        refine lintegral_congr fun w => ?_
        by_cases hw : w ∈ (· + shift) '' U
        · obtain ⟨z, hzU, rfl⟩ := hw
          simp only [indicator_of_mem (mem_image_of_mem _ hzU), indicator_of_mem (hshift_H z hzU),
            g, add_sub_cancel_right]
          congr 1
          unfold qSupWinENN supWin
          refine iSup_congr fun ρ => iSup_congr fun hρ => ?_
          rw [hdens_eq z hzU ρ (lt_of_lt_of_le (winLo_pos N j) hρ.1)]
        · have hgw : g w = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
            rw [hsupp_g] at hm
            obtain ⟨z, hzf, rfl⟩ := hm
            exact hw ⟨z, hfU hzf, rfl⟩
          by_cases hwH : w ∈ H <;> simp [hw, hwH, hgw]
      have hinf_eq : ∀ j,
          ∫⁻ z in U, qInfWinENN γ (γ ^ 2 / 2) (fun x r => Ys ω (x, r)) N j z * ENNReal.ofReal (f z) =
          ∫⁻ w in H, infWin γ (X ω) N j w * ENNReal.ofReal (g w) := fun j => by
        rw [hvol_shift, ← lintegral_indicator hUopen.measurableSet, ← lintegral_indicator isOpen_H.measurableSet]
        refine lintegral_congr fun w => ?_
        by_cases hw : w ∈ (· + shift) '' U
        · obtain ⟨z, hzU, rfl⟩ := hw
          simp only [indicator_of_mem (mem_image_of_mem _ hzU), indicator_of_mem (hshift_H z hzU),
            g, add_sub_cancel_right]
          congr 1
          unfold qInfWinENN infWin
          refine iInf_congr fun ρ => iInf_congr fun hρ => ?_
          rw [hdens_eq z hzU ρ (lt_of_lt_of_le (winLo_pos N j) hρ.1)]
        · have hgw : g w = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
            rw [hsupp_g] at hm
            obtain ⟨z, hzf, rfl⟩ := hm
            exact hw ⟨z, hfU hzf, rfl⟩
          by_cases hwH : w ∈ H <;> simp [hw, hwH, hgw]
      exact ⟨by simpa only [hsup_eq] using hws, by simpa only [hinf_eq] using hwi⟩
  -- Subtract the continuous coarse circle average `Ys ω (x, coarseRad U x)` via `hasWindowProperty_of_add_continuous`!
  have hZ_win : ∀ᵐ ω ∂P, ∃ μ, HasWindowProperty volume U γ (γ ^ 2 / 2) (swC γ) (swC' γ)
      (fun x r => Z ω (x, r)) μ := by
    filter_upwards [hYs_win] with ω ⟨μ, hμ⟩
    refine ⟨weight μ (fun x => Real.exp (γ * (-Ys ω (x, coarseRad U x)))), ?_⟩
    refine hasWindowProperty_of_add_continuous hUo hμ (hZ_cont ω)
      (h := fun x => -Ys ω (x, coarseRad U x)) (R := coarseRad U)
      (((hYs_cont ω).comp (continuousOn_id.prodMk (continuous_coarseRad U).continuousOn)
        fun x hx => ⟨hx, coarseRad_pos hUo hUc hx⟩).neg)
      (continuous_coarseRad U).continuousOn (fun x hx => coarseRad_pos hUo hUc hx) ?_
    intro x _ r _ hrR
    show areaDiff U (Ys ω) (x, r) = Ys ω (x, r) + (-Ys ω (x, coarseRad U x))
    simp only [areaDiff, min_eq_left hrR, sub_eq_add_neg]
  exact ⟨Ω, mΩ, P, hProb, Z, hZ_cont, hZ_meas, hZ_gauss, hZ_mean, hZ_cov, hZ_win⟩

/-- Safe-domain variant of `ae_hasWindowProperty_area_of_diff_gaussian` (requiring continuity
and measurability only on `safeDomain U`, returning `HasWindowProperty` for `clampProcess U (Y ω)`). -/
theorem ae_hasWindowProperty_area_of_diff_gaussian_safeDomain {U : Set ℂ} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℂ × ℝ → ℝ}
    (hYc : ∀ᵐ ω ∂P, ContinuousOn (Y ω) (safeDomain U))
    (hYm : ∀ p ∈ safeDomain U, Measurable fun ω => Y ω p)
    (hG : IsGaussianProcess (fun (p : ↥(U ×ˢ Ioi 0)) ω => areaDiff U (Y ω) p.1) P)
    (hzm : ∀ p ∈ U ×ˢ Ioi 0, ∫ ω, areaDiff U (Y ω) p ∂P = 0)
    (hcov : ∀ p ∈ U ×ˢ Ioi 0, ∀ q ∈ U ×ˢ Ioi 0,
      cov[fun ω => areaDiff U (Y ω) p, fun ω => areaDiff U (Y ω) q; P] = areaDiffCov U p q) :
    ∀ᵐ ω ∂P, ∃ μ, HasWindowProperty volume U γ (γ ^ 2 / 2) (swC γ) (swC' γ)
      (fun x r => clampProcess U (Y ω) (x, r)) μ := by
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · refine Eventually.of_forall fun ω => ⟨0, by simp [ContinuousOn],
      ⟨by simp, fun K hK _ => by rw [subset_empty_iff.1 hK]; simp,
        fun K hK _ => Eventually.of_forall fun _ => by rw [subset_empty_iff.1 hK]; simp,
        fun f _ _ hfU => by
          have hf0 : f = 0 := funext fun x => image_eq_zero_of_notMem_tsupport (by simp [subset_empty_iff.1 hfU])
          simp [hf0]⟩,
      ⟨fun _ => by simp, fun B hB _ hne => absurd (subset_empty_iff.1 hB ▸ hne) not_nonempty_empty⟩,
      fun _ _ f _ _ hfU _ => by
        have hf0 : f = 0 := funext fun x => image_eq_zero_of_notMem_tsupport (by simp [subset_empty_iff.1 hfU])
        simp [hf0]⟩
  obtain ⟨M, hMU⟩ := hUb.subset_closedBall (0 : ℂ)
  have hUc : Uᶜ.Nonempty := by
    refine ⟨((max M 0 + 2 : ℝ) : ℂ), fun hwU => ?_⟩
    have h1 := Metric.mem_closedBall.1 (hMU hwU)
    rw [dist_zero_right] at h1
    simp only [Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_right M 0] : (0 : ℝ) ≤ max M 0 + 2)] at h1
    linarith [le_max_left M 0]
  obtain ⟨Ω₂, _, P₂, _, Z₂, hZ₂c, hZ₂m, hG₂, hzm₂, hcov₂, hW₂⟩ :=
    exists_free_areaDiff_model hUo hUb hγ hγ2
  have hClamp_c : ∀ᵐ ω ∂P, ContinuousOn (clampProcess U (Y ω)) (U ×ˢ Ioi 0) :=
    hYc.mono fun _ hω => continuousOn_clampProcess hUo hUc hω
  have hDiff_c : ∀ᵐ ω ∂P, ContinuousOn (areaDiff U (Y ω)) (U ×ˢ Ioi 0) := by
    filter_upwards [hYc, hClamp_c] with ω hω hωcl
    have h2 : ContinuousOn (fun p : ℂ × ℝ => Y ω (p.1, coarseRad U p.1)) (U ×ˢ Ioi 0) :=
      hω.comp (continuousOn_fst.prodMk ((continuous_coarseRad U).continuousOn.comp continuousOn_fst fun _ hp => hp.1))
        fun p hp => ⟨hp.1, coarseRad_pos hUo hUc hp.1, le_rfl⟩
    exact hωcl.sub h2
  have hDiff_m : ∀ p ∈ U ×ˢ Ioi 0, Measurable fun ω => areaDiff U (Y ω) p := fun p hp =>
    (hYm (p.1, min p.2 (coarseRad U p.1))
        ⟨hp.1, lt_min hp.2 (coarseRad_pos hUo hUc hp.1), min_le_right _ _⟩).sub
      (hYm (p.1, coarseRad U p.1) ⟨hp.1, coarseRad_pos hUo hUc hp.1, le_rfl⟩)
  have hDiff_win : ∀ᵐ ω ∂P, ∃ μ, HasWindowProperty volume U γ (γ ^ 2 / 2) (swC γ) (swC' γ)
      (fun x r => areaDiff U (Y ω) (x, r)) μ :=
    ae_hasWindowProperty_of_centered_gaussian_cov_eq hUo hUne
      (fun N _ => swC_pos γ N) (fun N _ => swC'_pos γ N)
      hDiff_c (Eventually.of_forall hZ₂c) hDiff_m hZ₂m hG hG₂ hzm hzm₂
      (fun p hp q hq => (hcov p hp q hq).trans (hcov₂ p hp q hq).symm) hW₂
  -- Add the continuous coarse circle average `Y ω (x, coarseRad U x)` back!
  filter_upwards [hDiff_win, hYc, hClamp_c] with ω ⟨μ, hμ⟩ hωc hωcl
  refine ⟨weight μ (fun x => Real.exp (γ * Y ω (x, coarseRad U x))), ?_⟩
  refine hasWindowProperty_of_add_continuous hUo hμ hωcl
    (h := fun x => Y ω (x, coarseRad U x)) (R := coarseRad U)
    (hωc.comp (continuousOn_id.prodMk (continuous_coarseRad U).continuousOn)
      fun x hx => ⟨hx, coarseRad_pos hUo hUc hx, le_rfl⟩)
    (continuous_coarseRad U).continuousOn (fun x hx => coarseRad_pos hUo hUc hx) ?_
  intro x _ r _ hrR
  show clampProcess U (Y ω) (x, r) = areaDiff U (Y ω) (x, r) + Y ω (x, coarseRad U x)
  simp only [clampProcess, areaDiff, min_eq_left hrR, sub_add_cancel]

/-- **Main Area Window-Limit Transfer Theorem (`008.md` §§4–5, agreed lead interface).**
For ANY bounded open `U ⊆ ℂ`, `0 < γ < 2`, ANY probability space `(Ω, P)`, and ANY a.s.-continuous,
pointwise measurable process `Y : Ω → ℂ × ℝ → ℝ` on `U ×ˢ Ioi 0` whose coarse-subtracted process
`areaDiff U (Y ω)` is a centered `IsGaussianProcess` with pairwise covariance `areaDiffCov U`,
`Y` a.s. satisfies `∃ μ, HasWindowProperty volume U γ (γ^2/2) (swC γ) (swC' γ) (fun x r => Y ω (x, r)) μ`. -/
theorem ae_hasWindowProperty_area_of_diff_gaussian {U : Set ℂ} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℂ × ℝ → ℝ}
    (hYc : ∀ᵐ ω ∂P, ContinuousOn (Y ω) (U ×ˢ Ioi 0))
    (hYm : ∀ p ∈ U ×ˢ Ioi 0, Measurable fun ω => Y ω p)
    (hG : IsGaussianProcess (fun (p : ↥(U ×ˢ Ioi 0)) ω => areaDiff U (Y ω) p.1) P)
    (hzm : ∀ p ∈ U ×ˢ Ioi 0, ∫ ω, areaDiff U (Y ω) p ∂P = 0)
    (hcov : ∀ p ∈ U ×ˢ Ioi 0, ∀ q ∈ U ×ˢ Ioi 0,
      cov[fun ω => areaDiff U (Y ω) p, fun ω => areaDiff U (Y ω) q; P] = areaDiffCov U p q) :
    ∀ᵐ ω ∂P, ∃ μ, HasWindowProperty volume U γ (γ ^ 2 / 2) (swC γ) (swC' γ)
      (fun x r => Y ω (x, r)) μ := by
  have hsub : safeDomain U ⊆ U ×ˢ Ioi 0 := fun _ hp => ⟨hp.1, hp.2.1⟩
  have hcl := ae_hasWindowProperty_area_of_diff_gaussian_safeDomain hUo hUb hγ hγ2
    (hYc.mono fun _ h => h.mono hsub) (fun p hp => hYm p (hsub hp)) hG hzm hcov
  rcases U.eq_empty_or_nonempty with rfl | _
  · filter_upwards [hcl] with ω ⟨μ, hμ⟩
    exact ⟨μ, by simpa [ContinuousOn] using hμ⟩
  obtain ⟨M, hMU⟩ := hUb.subset_closedBall (0 : ℂ)
  have hUc : Uᶜ.Nonempty := by
    refine ⟨((max M 0 + 2 : ℝ) : ℂ), fun hwU => ?_⟩
    have h1 := Metric.mem_closedBall.1 (hMU hwU)
    rw [dist_zero_right] at h1
    simp only [Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_right M 0] : (0 : ℝ) ≤ max M 0 + 2)] at h1
    linarith [le_max_left M 0]
  filter_upwards [hcl, hYc] with ω ⟨μ, hμ⟩ hωc
  refine ⟨μ, ?_⟩
  have h1 := hasWindowProperty_of_add_continuous hUo hμ hωc (h := fun _ => 0) (R := coarseRad U)
    continuousOn_const (continuous_coarseRad U).continuousOn (fun x hx => coarseRad_pos hUo hUc hx)
    (fun x _ r _ hrR => by simp [clampProcess, min_eq_left hrR])
  have hwt1 : weight μ (fun _ => Real.exp (γ * 0)) = μ := by
    simp [weight]
  rwa [hwt1] at h1

/-- **Deterministic frozen-`S76Quantum` bridge for area (`008.md` §6).**
If `Z` satisfies `HasWindowProperty` on `points U` with limit `μ` and agrees locally at small
radii with `quantumCircle h` (where closed balls lie in `points U`), then `AreaLimit γ h μ`,
`areaLimit γ h = μ`, and `diffuseSupport (points U) (areaLimit γ h)` all hold. -/
theorem areaLimit_of_hasWindowProperty {U : Window} (hUo : IsOpen (points U)) {γ : ℝ}
    {h : Fld U} {Z : ℂ → ℝ → ℝ} {μ : Measure ℂ}
    (hW : HasWindowProperty volume (points U) γ (γ ^ 2 / 2) (swC γ) (swC' γ) Z μ)
    (hagree : ∀ K ⊆ points U, IsCompact K → ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ K, ∀ r ∈ Ioo 0 δ, Metric.closedBall z r ⊆ points U ∧ Z z r = quantumCircle h z r) :
    AreaLimit γ h μ ∧ areaLimit γ h = μ ∧ diffuseSupport (points U) (areaLimit γ h) := by
  have hvag := vagueLocal_of_hasWindowProperty hUo hW (tendsto_swC γ) (tendsto_swC' γ)
  have hrest_eq : ∀ K ⊆ points U, IsCompact K → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (localArea γ h ε).restrict K =
        (qMeasure volume (points U) γ (γ ^ 2 / 2) Z ε).restrict K := by
    intro K hKU hKc
    obtain ⟨δ, hδ, hδspec⟩ := hagree K hKU hKc
    refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun ε hεd hεpos => ?_⟩)
    have hεlt : ε < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hεpos] at hεd
    have hKS : K ⊆ {z : ℂ | Metric.closedBall z ε ⊆ points U} :=
      fun z hz => (hδspec z hz ε ⟨hεpos, hεlt⟩).1
    unfold localArea qMeasure weight
    rw [restrict_withDensity hKc.measurableSet, restrict_withDensity hKc.measurableSet,
      Measure.restrict_restrict hKc.measurableSet, Measure.restrict_restrict hKc.measurableSet,
      inter_eq_left.2 hKS, inter_eq_left.2 hKU]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hKc.measurableSet] with z hz
    unfold qDens
    rw [(hδspec z hz ε ⟨hεpos, hεlt⟩).2]
  have hint_eq : ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ points U →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫ z, f z ∂localArea γ h ε = ∫ z, f z ∂qMeasure volume (points U) γ (γ ^ 2 / 2) Z ε := by
    intro f _ hfc hfU
    filter_upwards [hrest_eq (tsupport f) hfU hfc] with ε hεeq
    have hkill : ∀ m : Measure ℂ, ∫ z, f z ∂m = ∫ z in tsupport f, f z ∂m := fun m => by
      rw [← integral_indicator hfc.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ tsupport f
      · simp [hz]
      · simp [hz, image_eq_zero_of_notMem_tsupport hz]
    rw [hkill, hkill, hεeq]
  have hArea : AreaLimit γ h μ :=
    ⟨hvag.1, hvag.2.1, fun f hf hfc hfU => (hvag.2.2 f hf hfc hfU).congr'
      ((hint_eq f hf hfc hfU).mono fun _ h => h.symm)⟩
  have hdyad_seq : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
      (Eventually.of_forall fun n => inv_pos.2 (pow_pos two_pos n))
  have hDyad : dyadicVague (points U) (localArea γ h) μ := by
    refine ⟨hArea.1, hArea.2.1, fun K hKU hKc => ?_,
      fun f hf hfc hfU => (hArea.2.2 f hf hfc hfU).comp hdyad_seq⟩
    filter_upwards [hdyad_seq.eventually (hrest_eq K hKU hKc), hW.2.1.2.2.1 K hKU hKc] with n hneq hnfin
    have hKeq : localArea γ h ((2 : ℝ) ^ n)⁻¹ K =
        qMeasure volume (points U) γ (γ ^ 2 / 2) Z ((2 : ℝ) ^ n)⁻¹ K := by
      have h1 := congrArg (fun m : Measure ℂ => m univ) hneq
      rwa [Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h1
    rwa [hKeq]
  have hEq : areaLimit γ h = μ := dyadicMeasure_eq_of_dyadicVague hUo hDyad
  exact ⟨hArea, hEq, hEq ▸ hW.2.2.1⟩

end IGBlueprint.Lib.N76_1FreeTransferArea
