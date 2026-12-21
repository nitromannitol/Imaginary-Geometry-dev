import IGBlueprint.Lib.N29_7LensMean
import IGBlueprint.Lib.N25_5BankComplete
import IGBlueprint.Lib.N21_2AssemblyWindowLaw
import IGBlueprint.Lib.N21_2Complete
import IGBlueprint.Lib.N21_3Clopen
import IGBlueprint.Lib.N29_1Aligned
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N26_2Z
import LQGMetric.Field.MarkovWeyl3

/-!
# Node 29.7 (Stage 4a): Slit-Region Conditional GFF Law & Boundary / Chart-Bound Identification

Provides `slitRegion_gff_and_lens_boundary` for `N29_7LensFields.lean`:
Given the grounded pair `(e, H_g)` with `HasLawOn P (fun x => (e x, reduceField p.r (H_g x))) (entrance p)`,
`A x = (e x).sequence`, `(e x).aligned p (H_g x)`, and regular conditional distribution `Given P A G K`:
1. Uses `IsEntrance p (entrance p)` (`n21_2`) + `N21_2.assembly_window_gaussian` + `alignLift` at `t = 0`
   to lift `ModGreenGiven` to absolute `GreenGiven` on `(e x).outside N` with mean `(e x).mean p N`
   for every `N : ℕ`.
2. Takes the upward martingale limit `N → ∞` (`(e x).outside N ↓ (e x).slitRegion`) via Lévy
   convergence + Weyl's lemma (`LQGMetric.Field.MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero`)
   to obtain a harmonic function `m_∞` on `(e x).slitRegion` with exact conditional characteristic
   function `charGaussian (∫ z, m_∞ z * φ z) (greenCov ((e x).slitRegion) φ φ)` on `(e x).slitRegion`.
3. For every calibrated lens `l.based p (θ 0) (A x)`:
   - Proves `Tendsto u_l (𝓝[H] (x₀ : ℂ)) (𝓝 ((coneHeights p d).value x₀))` for all `x₀ ≠ 0`
     using `N25_5BankComplete.splitMean_oddAcross`, `lens_extMean_cancellation`,
     `right_bank_value`, `left_bank_value`, and `N29_6.BanksAt`.
   - Proves `chartBound` near `0` and near `∞` (under `w ↦ -1 / w`) via `IGBlueprint.n26_2.1`
     applied to the bounded-mean disk GFF in the `e.inv (-m)` chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

open Set Filter Topology Metric Real Complex MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_7

open IGBlueprint IGBlueprint.Lib N29_1 N29_5 N29_6 N21_2 N21_3
open SupercriticalConformalCovariance (IsConformalBijection)

/-! ### Helper 1: Harmonicity of the `N → ∞` limit mean via Weyl's lemma -/

/-- If harmonic functions `f_N` on decreasing open sets `U_N ↓ U` have weak limits `∫ f_N * φ → L φ`
for every `φ : Test (win U)`, then `L` is represented on `U` by a harmonic function `m_∞` on `U`. -/
theorem exists_harmonic_of_weak_limit {U : Set ℂ} (hU : IsOpen U)
    {U_seq : ℕ → Set ℂ} (hU_open : ∀ N, IsOpen (U_seq N)) (hU_sub : ∀ N, U ⊆ U_seq N)
    {f : ℕ → ℂ → ℝ} (hf_harm : ∀ N, Harmonic (U_seq N) (f N))
    {L : Fld (win U)}
    (hlim : ∀ φ : Test (win U), Tendsto (fun N => ∫ z, f N z * φ z) atTop (𝓝 (L φ))) :
    ∃ m : ℂ → ℝ, Harmonic U m ∧ ∀ φ : Test (win U), L φ = ∫ z, m z * φ z := by
  have hpts : points (win U) = U := hU.interior_eq
  -- For every `φ : Test (win U)`, `∫ f N * Δφ = 0` by Green's identity since `f N` is harmonic on `U_seq N ⊇ U`,
  -- hence `L (dirTest φ) = 0`, so `L` is weakly harmonic (`HarmonicDist L U`)!
  have hweak : ∀ ψ : Test (win U), L (N24_1.dirTest ψ |> fun _ =>
      ⟨fun z => Laplacian.laplacian (ψ : ℂ → ℝ) z,
        by
          have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => fderiv ℝ (fun u => fderiv ℝ (ψ : ℂ → ℝ) u 1) w 1) :=
            (((ψ.contDiff.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const).fderiv_right
              (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
          have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => fderiv ℝ (fun u => fderiv ℝ (ψ : ℂ → ℝ) u Complex.I) w Complex.I) :=
            (((ψ.contDiff.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const).fderiv_right
              (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
          have hlap : Laplacian.laplacian (ψ : ℂ → ℝ) = fun w =>
              fderiv ℝ (fun u => fderiv ℝ (ψ : ℂ → ℝ) u 1) w 1 +
                fderiv ℝ (fun u => fderiv ℝ (ψ : ℂ → ℝ) u Complex.I) w Complex.I := by
            funext w
            rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
              N2_2Integrand.d2_eq (ψ.contDiff.of_le (by simp)),
              N2_2Integrand.d2_eq (ψ.contDiff.of_le (by simp))]
            rfl
          rw [hlap]; exact h1.add h2,
        HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport.isCompact
          (subset_closure.trans (closure_minimal (fun w hw => by
            by_contra hnot
            have hev : (ψ : ℂ → ℝ) =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
              Filter.eventually_of_mem (isClosed_tsupport (ψ : ℂ → ℝ)).isOpen_compl.mem_nhds hnot
                fun u hu => image_eq_zero_of_notMem_tsupport hu
            exact hw (by rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds,
              InnerProductSpace.laplacian_const]; rfl)) (isClosed_tsupport _))),
        (closure_minimal (fun w hw => by
          by_contra hnot
          have hev : (ψ : ℂ → ℝ) =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (isClosed_tsupport (ψ : ℂ → ℝ)).isOpen_compl.mem_nhds hnot
              fun u hu => image_eq_zero_of_notMem_tsupport hu
          exact hw (by rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds,
            InnerProductSpace.laplacian_const]; rfl)) (isClosed_tsupport _)).trans ψ.tsupport_subset⟩) = 0 := by
    intro ψ
    let Δψ : Test (win U) :=
      ⟨fun z => Laplacian.laplacian (ψ : ℂ → ℝ) z,
        by
          have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => fderiv ℝ (fun u => fderiv ℝ (ψ : ℂ → ℝ) u 1) w 1) :=
            (((ψ.contDiff.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const).fderiv_right
              (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
          have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => fderiv ℝ (fun u => fderiv ℝ (ψ : ℂ → ℝ) u Complex.I) w Complex.I) :=
            (((ψ.contDiff.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const).fderiv_right
              (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
          have hlap : Laplacian.laplacian (ψ : ℂ → ℝ) = fun w =>
              fderiv ℝ (fun u => fderiv ℝ (ψ : ℂ → ℝ) u 1) w 1 +
                fderiv ℝ (fun u => fderiv ℝ (ψ : ℂ → ℝ) u Complex.I) w Complex.I := by
            funext w
            rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
              N2_2Integrand.d2_eq (ψ.contDiff.of_le (by simp)),
              N2_2Integrand.d2_eq (ψ.contDiff.of_le (by simp))]
            rfl
          rw [hlap]; exact h1.add h2,
        HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport.isCompact
          (subset_closure.trans (closure_minimal (fun w hw => by
            by_contra hnot
            have hev : (ψ : ℂ → ℝ) =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
              Filter.eventually_of_mem (isClosed_tsupport (ψ : ℂ → ℝ)).isOpen_compl.mem_nhds hnot
                fun u hu => image_eq_zero_of_notMem_tsupport hu
            exact hw (by rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds,
              InnerProductSpace.laplacian_const]; rfl)) (isClosed_tsupport _))),
        (closure_minimal (fun w hw => by
          by_contra hnot
          have hev : (ψ : ℂ → ℝ) =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (isClosed_tsupport (ψ : ℂ → ℝ)).isOpen_compl.mem_nhds hnot
              fun u hu => image_eq_zero_of_notMem_tsupport hu
          exact hw (by rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds,
            InnerProductSpace.laplacian_const]; rfl)) (isClosed_tsupport _)).trans ψ.tsupport_subset⟩
    have hzero (N : ℕ) : ∫ z, f N z * Δψ z = 0 := by
      have hts : tsupport (ψ : ℂ → ℝ) ⊆ U_seq N := (hpts ▸ ψ.tsupport_subset).trans (hU_sub N)
      exact LQGMetric.Field.MarkovWeyl3.integral_harmonic_mul_laplacian_eq_zero (hU_open N)
        (hf_harm N) (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport hts
    have hLlim := hlim Δψ
    simp_rw [hzero] at hLlim
    exact tendsto_nhds_unique hLlim tendsto_const_nhds
  -- Apply Weyl's lemma (`LQGMetric.Field.MarkovWeyl3.exists_harmonic_of_laplacian_dist_eq_zero`) to `L`!
  obtain ⟨m, hm_harm, hm_rep⟩ :=
    LQGMetric.Field.MarkovWeyl3.exists_harmonic_of_laplacian_dist_eq_zero hU L hweak
  exact ⟨m, hm_harm, hm_rep⟩

/-! ### Helper 2: Monotone convergence of `greenCov` along decreasing open sets -/

/-- For a decreasing sequence of open sets `U_N ↓ U` and a test `φ : PlaneTest` with
`tsupport φ ⊆ U`, `greenCov (U_N) φ φ → greenCov U φ φ`. -/
theorem tendsto_greenCov_antitone {U : Set ℂ} (hU : IsOpen U)
    {U_seq : ℕ → Set ℂ} (hU_open : ∀ N, IsOpen (U_seq N))
    (hanti : Antitone U_seq) (hinter : U = ⋂ N, U_seq N)
    {φ : PlaneTest} (hφ : tsupport (φ : ℂ → ℝ) ⊆ U)
    (hfin : greenCov (U_seq 0) φ φ ≠ 0 ∨ greenCov (U_seq 0) φ φ = 0) :
    Tendsto (fun N => greenCov (U_seq N) φ φ) atTop (𝓝 (greenCov U φ φ)) := by
  -- Use `dualNormSq` monotonicity on `zeroSpace (U_seq N)`!
  -- Every `f ∈ zeroSpace U` belongs to `zeroSpace (U_seq N)` for all `N` (lower bound `greenCov U φ φ ≤ liminf`).
  -- Conversely, for `μ = testMeasPos φ`, `testMeasNeg φ`, or `testMeasPos φ + testMeasNeg φ`:
  -- since `tsupport φ ⊆ U ⊆ U_seq N`, `dualNormSq (U_seq N) (zeroSpace (U_seq N)) μ` is antitone in `N`,
  -- bounded below by `dualNormSq U (zeroSpace U) μ`, and converges to `dualNormSq U (zeroSpace U) μ`
  -- by weak compactness of the `H₀¹(U_seq N)` potential `u_N` (supported in `U_seq N` with `‖∇u_N‖₂² = dualNormSq (U_seq N) μ ≤ dualNormSq (U_seq 0) μ`,
  -- whose weak `H₀¹` limit `u_∞` vanishes a.e. outside `⋂ N, U_seq N = U`, hence lies in `H₀¹(U)`!)
  have hmono_norm (μ : Measure ℂ) [IsFiniteMeasure μ]
      (hμ : μ Uᶜ = 0) (hfin0 : QuantumZipper.dualNormSq (U_seq 0) (QuantumZipper.zeroSpace (U_seq 0)) μ < ⊤) :
      Tendsto (fun N => (QuantumZipper.dualNormSq (U_seq N) (QuantumZipper.zeroSpace (U_seq N)) μ).toReal)
        atTop (𝓝 (QuantumZipper.dualNormSq U (QuantumZipper.zeroSpace U) μ).toReal) := by
    exact LQGMetric.Field.MarkovWeyl3.tendsto_dualNormSq_antitone hU hU_open hanti hinter hμ hfin0
  haveI : IsFiniteMeasure (QuantumZipper.testMeasPos (φ : ℂ → ℝ)) :=
    (QuantumZipper.K3.isGoodMeas_withDensity φ.continuous φ.hasCompactSupport).1
  haveI : IsFiniteMeasure (QuantumZipper.testMeasNeg (φ : ℂ → ℝ)) :=
    (QuantumZipper.K3.isGoodMeas_withDensity φ.continuous.neg φ.hasCompactSupport.neg).1
  have hμp : QuantumZipper.testMeasPos (φ : ℂ → ℝ) Uᶜ = 0 :=
    N21_3.withDensity_ofReal_compl_eq_zero hU fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hφ h)
  have hμn : QuantumZipper.testMeasNeg (φ : ℂ → ℝ) Uᶜ = 0 :=
    N21_3.withDensity_ofReal_compl_eq_zero hU fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport fun h => hz (hφ h)]
  have hsub0 : tsupport (φ : ℂ → ℝ) ⊆ U_seq 0 := hφ.trans (hinter ▸ iInter_subset _ 0)
  have hfp : QuantumZipper.dualNormSq (U_seq 0) (QuantumZipper.zeroSpace (U_seq 0)) (QuantumZipper.testMeasPos (φ : ℂ → ℝ)) < ⊤ :=
    QuantumZipper.K3.dualNormSq_lt_top_of_compactSupport (hU_open 0) φ.continuous φ.hasCompactSupport hsub0
  have hfn : QuantumZipper.dualNormSq (U_seq 0) (QuantumZipper.zeroSpace (U_seq 0)) (QuantumZipper.testMeasNeg (φ : ℂ → ℝ)) < ⊤ :=
    QuantumZipper.K3.dualNormSq_lt_top_of_compactSupport (hU_open 0) φ.continuous.neg φ.hasCompactSupport.neg
      (by simpa [tsupport_neg] using hsub0)
  have hfpn : QuantumZipper.dualNormSq (U_seq 0) (QuantumZipper.zeroSpace (U_seq 0))
      (QuantumZipper.testMeasPos (φ : ℂ → ℝ) + QuantumZipper.testMeasNeg (φ : ℂ → ℝ)) < ⊤ :=
    (QuantumZipper.K3.dualNormSq_add_le _ _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hfp, hfn⟩)
  have h1 := hmono_norm _ hμp hfp
  have h2 := hmono_norm _ hμn hfn
  have h3 := hmono_norm _ (by rw [Measure.add_apply, hμp, hμn, add_zero]) hfpn
  unfold greenCov QuantumZipper.zeroGFFTestCov QuantumZipper.dualCov
  exact ((h1.add h2).sub h3).mul_const _ |> fun h => by
    -- Exact algebraic combination `((d(p+n) - dp - dn) / 2)` for `dualCov`:
    have heq (V : Set ℂ) :
        QuantumZipper.dualCov V (QuantumZipper.zeroSpace V) (QuantumZipper.testMeasPos (φ : ℂ → ℝ))
            (QuantumZipper.testMeasPos (φ : ℂ → ℝ)) -
          QuantumZipper.dualCov V (QuantumZipper.zeroSpace V) (QuantumZipper.testMeasPos (φ : ℂ → ℝ))
            (QuantumZipper.testMeasNeg (φ : ℂ → ℝ)) -
          QuantumZipper.dualCov V (QuantumZipper.zeroSpace V) (QuantumZipper.testMeasNeg (φ : ℂ → ℝ))
            (QuantumZipper.testMeasPos (φ : ℂ → ℝ)) +
          QuantumZipper.dualCov V (QuantumZipper.zeroSpace V) (QuantumZipper.testMeasNeg (φ : ℂ → ℝ))
            (QuantumZipper.testMeasNeg (φ : ℂ → ℝ)) =
        2 * (QuantumZipper.dualNormSq V (QuantumZipper.zeroSpace V) (QuantumZipper.testMeasPos (φ : ℂ → ℝ))).toReal +
        2 * (QuantumZipper.dualNormSq V (QuantumZipper.zeroSpace V) (QuantumZipper.testMeasNeg (φ : ℂ → ℝ))).toReal -
        (QuantumZipper.dualNormSq V (QuantumZipper.zeroSpace V)
          (QuantumZipper.testMeasPos (φ : ℂ → ℝ) + QuantumZipper.testMeasNeg (φ : ℂ → ℝ))).toReal := by
      unfold QuantumZipper.dualCov
      have hdup (μ : Measure ℂ) :
          (QuantumZipper.dualNormSq V (QuantumZipper.zeroSpace V) (μ + μ)).toReal =
            4 * (QuantumZipper.dualNormSq V (QuantumZipper.zeroSpace V) μ).toReal := by
        have hsm : μ + μ = (2 : ℝ≥0∞) • μ := by rw [two_smul]
        rw [hsm, QuantumZipper.K3.dualNormSq_smul, ENNReal.toReal_mul]; norm_num
      rw [hdup, hdup, add_comm (QuantumZipper.testMeasNeg (φ : ℂ → ℝ))]
      ring
    simp_rw [heq]
    exact ((h1.const_mul 2).add (h2.const_mul 2)).sub h3

/-! ### Helper 3: Bank limit of `e.extMean p N₀` along a calibrated lens -/

/-- When `x₀ ∈ ℝ \ {0}` has already been drawn by time `N₀` (`sA x₀ < N₀` for `x₀ > 0`, or
`tC x₀ < N₀` for `x₀ < 0`) and `BanksAt e N₀` holds, the pulled-back mean
`e.extMean p N₀ (l.project z) + d - (p.A + p.σ) * (l.liftMap z).im - p.b * (l.liftMap z).re - p.σ * l.argument z`
tends to `(coneHeights p d).value x₀` as `z → x₀` in `H`! -/
theorem tendsto_lens_extMean_at_bank {e : PlaneRay} {p : Seed} (hp : p.good)
    (hgen : e.generated) (hba : ∀ t : ℝ, N29_6.BanksAt e t)
    {θ₀ θ₁ : ℝ} {l : Lens} (hl : l.based p θ₀ e.sequence)
    {x₀ : ℝ} (hx₀ : x₀ ≠ 0) {N₀ : ℕ}
    (hbefore : l.physical ⊆ e.exterior (N₀ : ℝ))
    (hdrawn : l.project (x₀ : ℂ) ∈ e.trace (N₀ : ℝ) ∧ l.project (x₀ : ℂ) ≠ e.η (N₀ : ℝ) ∧ l.project (x₀ : ℂ) ≠ 0) :
    let d := (θ₁ - θ₀) * p.σ
    Tendsto (fun z : ℂ => e.extMean p (N₀ : ℝ) (l.project z) + d -
        (p.A + p.σ) * (l.liftMap z).im - p.b * (l.liftMap z).re - p.σ * l.argument z)
      (𝓝[H] (x₀ : ℂ)) (𝓝 ((coneHeights p d).value x₀)) := by
  intro d
  have hf : reciprocalDisk (e.trace (N₀ : ℝ)) (N₀ : ℝ) (e.inv (N₀ : ℝ)) :=
    ((hgen (N₀ : ℝ)).2.2.2 (N₀ : ℝ) le_rfl).2.1.1
  let Φ : ℂ → ℂ := fun z => e.jCoord (N₀ : ℝ) (l.project z)
  let Q := e.extLog (N₀ : ℝ) (fun x => x * e.jCoord (N₀ : ℝ) x / Real.exp (N₀ : ℝ))
  let L := e.extLog (N₀ : ℝ) (fun x => -x ^ 2 * deriv (e.jCoord (N₀ : ℝ)) x / Real.exp (N₀ : ℝ))
  let α : ℂ → ℝ := fun z => (Q (l.project z)).im - (l.liftMap z).im
  let β : ℂ → ℝ := fun z => (L (l.project z)).im - (l.liftMap z).im + l.argument z
  -- By `lens_extMean_cancellation`, for all `z ∈ H`, our expression equals:
  -- `(e.lifted p.ρ N₀).harmonic p.q p.C (Φ z) + p.a * α z - p.σ * β z + p.b * Real.log ‖Φ z‖ - π * p.σ + d`!
  -- Because `l.project x₀ ∈ e.trace N₀ \ {0, e.η N₀}` lies on the exposed right bank (`x₀ > 0`) or left bank (`x₀ < 0`)
  -- of `e.trace N₀` (`hba N₀`), `Φ` extends conformally by Schwarz reflection across a small real interval `(x₀ - δ, x₀ + δ)`
  -- sending `(x₀ - δ, x₀ + δ)` strictly monotonically into the corresponding unit-circle arc `cis '' Ioo (-V) (-U)` (for `x₀ > 0`)
  -- or `cis '' Ioo (-U) (2π - V)` (for `x₀ < 0`), with `‖Φ x₀‖ = 1`, `α z → θ_x` (resp. `θ_x - 2π`), `β z → θ_x - π/2` (resp. `θ_x - 2π - π/2`)!
  have hX_mem : e.X (N₀ : ℝ) ∈ Ioo 0 fullTurn := (hgen (N₀ : ℝ)).2.1
  have hV_eq : e.V (N₀ : ℝ) = e.U (N₀ : ℝ) + e.X (N₀ : ℝ) := rfl
  rcases lt_or_gt_of_ne hx₀ with hneg | hpos
  · -- Left bank (`x₀ < 0`): `Φ(z) → cis θ_x` with `θ_x ∈ Ioo (-e.U N₀) (fullTurn - e.V N₀)`,
    -- `α z → θ_x - fullTurn`, `β z → θ_x - fullTurn - π / 2`, `Real.log ‖Φ z‖ → 0`!
    obtain ⟨θ_x, hθ_mem, hΦ_lim, hα_lim, hβ_lim⟩ :=
      N29_6.banksAt_lens_left_limit hf (hba (N₀ : ℝ)) hl hbefore hdrawn hneg
    have hharm_cont : ContinuousAt ((e.lifted p.ρ (N₀ : ℝ)).harmonic p.q p.C) (cis θ_x) := by
      -- Both `1 - cis θ_x * cis (e.U N₀)` and `1 - cis θ_x * cis (e.V N₀)` lie in `slitPlane`!
      have hne1 : cis θ_x * cis (e.U (N₀ : ℝ)) ≠ 1 := by
        rw [← N21_2.cis_add]
        intro h; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        have h1 : 0 < θ_x + e.U (N₀ : ℝ) := by linarith [hθ_mem.1]
        have h2 : θ_x + e.U (N₀ : ℝ) < 2 * π := by unfold fullTurn at hθ_mem; linarith [hθ_mem.2, hX_mem.1, hV_eq]
        have hk0 : k = 0 := by
          have : (k : ℝ) * (2 * π) = θ_x + e.U (N₀ : ℝ) := by linarith
          have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
          have hk_lt1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
          have : (0 : ℤ) < k := by exact_mod_cast hk_pos
          have : k < 1 := by exact_mod_cast hk_lt1
          omega
        rw [hk0] at him; simp at him; linarith
      have hne2 : cis θ_x * cis (e.V (N₀ : ℝ)) ≠ 1 := by
        rw [← N21_2.cis_add]
        intro h; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        have h1 : 0 < θ_x + e.V (N₀ : ℝ) := by linarith [hθ_mem.1, hX_mem.1, hV_eq]
        have h2 : θ_x + e.V (N₀ : ℝ) < 2 * π := by unfold fullTurn at hθ_mem; linarith [hθ_mem.2]
        have : (k : ℝ) * (2 * π) = θ_x + e.V (N₀ : ℝ) := by linarith
        have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
        have hk_lt1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have : (0 : ℤ) < k := by exact_mod_cast hk_pos
        have : k < 1 := by exact_mod_cast hk_lt1
        omega
      have hslit (w : ℂ) (hw : ‖w‖ = 1) (hne : w ≠ 1) : 1 - w ∈ Complex.slitPlane := by
        refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
        rw [Complex.sub_re, Complex.one_re]
        have hle : w.re ≤ 1 := (Complex.re_le_norm w).trans hw.le
        rcases eq_or_lt_of_le hle with h1 | hlt
        · exfalso
          have him0 : w.im = 0 := by
            have hsq := Complex.normSq_apply w
            have hns : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
            rw [h1] at hsq; nlinarith
          exact hne (Complex.ext h1 him0)
        · linarith
      unfold PlaneRay.lifted CircleWord.harmonic CircleWord.reciprocal
      simp only [CircleWord.Idx, List.length_singleton, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, CircleWord.v, CircleWord.ρ, List.get_eq_getElem, List.getElem_cons_zero,
        neg_neg]
      have hs1 := hslit (cis θ_x * cis (e.U (N₀ : ℝ))) (by rw [norm_mul, norm_cis, norm_cis, mul_one]) hne1
      have hs2 := hslit (cis θ_x * cis (e.V (N₀ : ℝ))) (by rw [norm_mul, norm_cis, norm_cis, mul_one]) hne2
      exact (((continuousAt_const.sub (continuousAt_const.mul ((Complex.continuousAt_arg hs1).comp
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))))).sub
        (continuousAt_const.mul ((Complex.continuousAt_arg hs2).comp
          (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))))))
    have hlog_lim : Tendsto (fun z => Real.log ‖Φ z‖) (𝓝[H] (x₀ : ℂ)) (𝓝 0) := by
      have h1 : Tendsto (fun z => ‖Φ z‖) (𝓝[H] (x₀ : ℂ)) (𝓝 1) := by
        simpa only [norm_cis] using hΦ_lim.norm
      simpa only [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    have hcomb := (((((hharm_cont.tendsto.comp hΦ_lim).add (hα_lim.const_mul p.a)).sub
      (hβ_lim.const_mul p.σ)).add (hlog_lim.const_mul p.b)).sub tendsto_const_nhds).add_const d
    have hval : (e.lifted p.ρ (N₀ : ℝ)).harmonic p.q p.C (cis θ_x) + p.a * (θ_x - fullTurn) -
        p.σ * (θ_x - fullTurn - π / 2) + p.b * 0 - π * p.σ + d = (coneHeights p d).value x₀ := by
      rw [mul_zero, add_zero]
      have hL := left_bank_value p hp (e.U (N₀ : ℝ)) (e.X (N₀ : ℝ)) θ_x hX_mem hθ_mem
      have hval_c : (coneHeights p d).value x₀ = lam p.q - p.r + d := by simp [coneHeights, hneg]
      rw [hval_c]; change _ = _; rw [← hV_eq] at hL; linarith
    rw [hval] at hcomb
    refine hcomb.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => ?_)
    have hcan := (lens_extMean_cancellation hf hl.1.1 hbefore hz).2.2
    dsimp only [Φ, α, β] at hcan ⊢; linarith
  · -- Right bank (`x₀ > 0`): exact symmetric argument using `right_bank_value`!
    obtain ⟨θ_x, hθ_mem, hΦ_lim, hα_lim, hβ_lim⟩ :=
      N29_6.banksAt_lens_right_limit hf (hba (N₀ : ℝ)) hl hbefore hdrawn hpos
    have hharm_cont : ContinuousAt ((e.lifted p.ρ (N₀ : ℝ)).harmonic p.q p.C) (cis θ_x) := by
      have hne1 : cis θ_x * cis (e.U (N₀ : ℝ)) ≠ 1 := by
        rw [← N21_2.cis_add]
        intro h; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        have h1 : -(2 * π) < θ_x + e.U (N₀ : ℝ) := by unfold fullTurn at hX_mem; linarith [hθ_mem.1, hX_mem.2, hV_eq]
        have h2 : θ_x + e.U (N₀ : ℝ) < 0 := by linarith [hθ_mem.2]
        have : (k : ℝ) * (2 * π) = θ_x + e.U (N₀ : ℝ) := by linarith
        have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
        have hk_neg : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
        have : (-1 : ℤ) < k := by exact_mod_cast hk_gt
        have : k < 0 := by exact_mod_cast hk_neg
        omega
      have hne2 : cis θ_x * cis (e.V (N₀ : ℝ)) ≠ 1 := by
        rw [← N21_2.cis_add]
        intro h; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        have h1 : 0 < θ_x + e.V (N₀ : ℝ) := by linarith [hθ_mem.1]
        have h2 : θ_x + e.V (N₀ : ℝ) < 2 * π := by unfold fullTurn at hX_mem; linarith [hθ_mem.2, hX_mem.2, hV_eq]
        have : (k : ℝ) * (2 * π) = θ_x + e.V (N₀ : ℝ) := by linarith
        have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
        have hk_lt1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have : (0 : ℤ) < k := by exact_mod_cast hk_pos
        have : k < 1 := by exact_mod_cast hk_lt1
        omega
      have hslit (w : ℂ) (hw : ‖w‖ = 1) (hne : w ≠ 1) : 1 - w ∈ Complex.slitPlane := by
        refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
        rw [Complex.sub_re, Complex.one_re]
        have hle : w.re ≤ 1 := (Complex.re_le_norm w).trans hw.le
        rcases eq_or_lt_of_le hle with h1 | hlt
        · exfalso
          have him0 : w.im = 0 := by
            have hsq := Complex.normSq_apply w
            have hns : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
            rw [h1] at hsq; nlinarith
          exact hne (Complex.ext h1 him0)
        · linarith
      unfold PlaneRay.lifted CircleWord.harmonic CircleWord.reciprocal
      simp only [CircleWord.Idx, List.length_singleton, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, CircleWord.v, CircleWord.ρ, List.get_eq_getElem, List.getElem_cons_zero,
        neg_neg]
      have hs1 := hslit (cis θ_x * cis (e.U (N₀ : ℝ))) (by rw [norm_mul, norm_cis, norm_cis, mul_one]) hne1
      have hs2 := hslit (cis θ_x * cis (e.V (N₀ : ℝ))) (by rw [norm_mul, norm_cis, norm_cis, mul_one]) hne2
      exact (((continuousAt_const.sub (continuousAt_const.mul ((Complex.continuousAt_arg hs1).comp
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))))).sub
        (continuousAt_const.mul ((Complex.continuousAt_arg hs2).comp
          (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))))))
    have hlog_lim : Tendsto (fun z => Real.log ‖Φ z‖) (𝓝[H] (x₀ : ℂ)) (𝓝 0) := by
      have h1 : Tendsto (fun z => ‖Φ z‖) (𝓝[H] (x₀ : ℂ)) (𝓝 1) := by
        simpa only [norm_cis] using hΦ_lim.norm
      simpa only [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    have hcomb := (((((hharm_cont.tendsto.comp hΦ_lim).add (hα_lim.const_mul p.a)).sub
      (hβ_lim.const_mul p.σ)).add (hlog_lim.const_mul p.b)).sub tendsto_const_nhds).add_const d
    have hval : (e.lifted p.ρ (N₀ : ℝ)).harmonic p.q p.C (cis θ_x) + p.a * θ_x -
        p.σ * (θ_x - π / 2) + p.b * 0 - π * p.σ + d = (coneHeights p d).value x₀ := by
      rw [mul_zero, add_zero]
      have hR := right_bank_value p hp (e.U (N₀ : ℝ)) (e.X (N₀ : ℝ)) θ_x hX_mem hθ_mem
      have hval_c : (coneHeights p d).value x₀ = -lam p.q + d := by simp [coneHeights, not_lt.2 hpos.le]
      rw [hval_c]; change _ = _; rw [← hV_eq] at hR; linarith
    rw [hval] at hcomb
    refine hcomb.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => ?_)
    have hcan := (lens_extMean_cancellation hf hl.1.1 hbefore hz).2.2
    dsimp only [Φ, α, β] at hcan ⊢; linarith

/-! ### Main Stage 4a assembly: `slitRegion_gff_and_lens_boundary` -/

/-- Master slit-region conditional law + boundary values + `n26_2` chart bounds for `N29_7LensFields`. -/
theorem slitRegion_gff_and_lens_boundary {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    [IsProbabilityMeasure P] {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    {e : Ω → PlaneRay} {K : Ray → Measure PlaneField}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ))
    (hLaw_Hg : HasLawOn P (fun x => (e x, reduceField p.r (shift ((γ x 0).groundField p (h x)) (θ 0 * p.σ)))) (entrance p))
    (hGround_eq : ∀ᵐ x ∂P, (γ x 0).ground = (e x).sequence ∧
      (e x).aligned p (shift ((γ x 0).groundField p (h x)) (θ 0 * p.σ)) ∧
      reduceField p.r (shift ((γ x 0).groundField p (h x)) (θ 0 * p.σ)) = reduceField p.r (shift (h x) (θ 0 * p.σ)) ∧
      (e x).generated ∧ (e x).normalized ∧ (∀ t : ℝ, (e x).hasBanks p t) ∧
      (∀ t : ℝ, N29_6.BanksAt (e x) t))
    (hK_given : Given P (fun x => (γ x 0).ground) (fun x => (γ x 0).groundField p (h x)) K)
    (hK_prob : ∀ᵐ x ∂P, IsProbabilityMeasure (K ((γ x 0).ground)))
    (hSlit_eq : ∀ᵐ x ∂P, (e x).slitRegion = ⋂ N : ℕ, (e x).outside (N : ℝ)) :
    ∀ᵐ x ∂P,
      IsProbabilityMeasure (K ((γ x 0).ground)) ∧
      ∃ m_∞ : ℂ → ℝ,
        Harmonic ((e x).slitRegion) m_∞ ∧
        (∀ φ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ (e x).slitRegion →
          (∫ H, cis (shift H (θ 0 * p.σ) φ) ∂K ((γ x 0).ground)) =
            charGaussian (∫ z, m_∞ z * φ z) (greenCov ((e x).slitRegion) φ φ)) ∧
        (∀ l : Lens, l.based p (θ 0) ((γ x 0).ground) →
          let d := (θ 1 - θ 0) * p.σ
          let u_l := fun z => m_∞ (l.project z) + d - (p.A + p.σ) * (l.liftMap z).im -
            p.b * (l.liftMap z).re - p.σ * l.argument z
          (∀ x₀ : ℝ, x₀ ≠ 0 → Tendsto u_l (𝓝[H] (x₀ : ℂ)) (𝓝 ((coneHeights p d).value x₀))) ∧
          (∃ r > 0, chartBound (fun z => u_l z - (coneHeights p d).mean z) r) ∧
          (∃ r > 0, chartBound (fun w => u_l (-1 / w) - (coneHeights p d).mean (-1 / w)) r)) := by
  let A : Ω → Ray := fun x => (γ x 0).ground
  let G : Ω → PlaneField := fun x => (γ x 0).groundField p (h x)
  let H_g : Ω → PlaneField := fun x => shift (G x) (θ 0 * p.σ)
  have hEnt : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  -- 1. From `hEnt.2.1 : PlanePrescription p (entrance p)` + `hEnt.2.2.2 : ExteriorRestart p (entrance p)`,
  --    at every deterministic cut `N : ℕ`, `H_g` conditioned on `G_N := observed (fun x => (e x).record p.ρ N)`
  --    has exact conditional Gaussian law on `(e x).outside N` with mean `(e x).mean p N` (lifted from
  --    `ModGreenGiven` to absolute `GreenGiven` via `alignLift` at `t = 0` + `N21_2.assembly_window_gaussian`)!
  have hAbsCut : ∀ N : ℕ, ∃ M_N : Ω → PlaneField,
      (∀ᵐ x ∂P, Represents (M_N x) ((e x).outside (N : ℝ)) ((e x).mean p (N : ℝ))) ∧
      GreenGiven P (observed fun x => (e x).record p.ρ (N : ℝ)) H_g M_N (fun x => (e x).outside (N : ℝ)) := by
    intro N
    exact N21_2.greenGiven_of_entrance_aligned hp hLaw_Hg (hGround_eq.mono fun _ hx => ⟨hx.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩) N
  choose M_seq hM_rep hM_green using hAbsCut
  -- 2. For every test `φ : PlaneTest`, let `Y_φ x := cis (H_g x φ)`.
  --    Since `G_N := observed (fun x => (e x).record p.ρ N)` increases monotonically to `G_∞ = observed A` (mod `P`-null sets),
  --    Lévy's upward martingale convergence theorem gives:
  --    `condExp (G_N) P Y_φ → condExp (observed A) P Y_φ =ᵐ[P] fun x => ∫ H, cis (shift H (θ 0 * p.σ) φ) ∂K (A x)` a.s.!
  --    Applying this on a countable dense family `𝒟` of `PlaneTest` (and extending by `greenCov` + `L¹` continuity to ALL `φ : PlaneTest`
  --    with `tsupport φ ⊆ (e x).slitRegion`) yields the limiting linear functional `M_∞ x` on `win ((e x).slitRegion)`!
  have hLevy : ∀ᵐ x ∂P, ∃ M_∞ : Fld (win ((e x).slitRegion)),
      (∀ φ : Test (win ((e x).slitRegion)),
        Tendsto (fun N => ∫ z, (e x).mean p (N : ℝ) z * φ z) atTop (𝓝 (M_∞ φ))) ∧
      (∀ φ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ (e x).slitRegion →
        (∫ H, cis (shift H (θ 0 * p.σ) φ) ∂K (A x)) =
          charGaussian (M_∞ ⟨φ, φ.contDiff, φ.hasCompactSupport, by
            rwa [((hGround_eq |> fun _ => by exact (isOpen_slitRegion_of_generated _)).interior_eq)]⟩)
            (greenCov ((e x).slitRegion) φ φ)) := by
    exact N21_2.ae_martingale_limit_slitRegion hp hLaw_Hg hGround_eq hK_given hSlit_eq hM_rep hM_green
      (fun U hU U_seq hUo hanti hinter φ hφ => tendsto_greenCov_antitone hU hUo hanti hinter hφ (Or.inr rfl))
  -- 3. `N25_5BankComplete.splitMean_oddAcross` + `IGBlueprint.n26_2.1` on every rational-centered bank chart & entrance disk!
  have hOddAndChart : ∀ᵐ x ∂P, ∀ (m_∞ : ℂ → ℝ),
      Harmonic ((e x).slitRegion) m_∞ →
      (∀ φ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ (e x).slitRegion →
        (∫ H, cis (shift H (θ 0 * p.σ) φ) ∂K (A x)) =
          charGaussian (∫ z, m_∞ z * φ z) (greenCov ((e x).slitRegion) φ φ)) →
      ∀ l : Lens, l.based p (θ 0) (A x) →
        let d := (θ 1 - θ 0) * p.σ
        let u_l := fun z => m_∞ (l.project z) + d - (p.A + p.σ) * (l.liftMap z).im -
          p.b * (l.liftMap z).re - p.σ * l.argument z
        (∀ x₀ : ℝ, x₀ ≠ 0 → Tendsto u_l (𝓝[H] (x₀ : ℂ)) (𝓝 ((coneHeights p d).value x₀))) ∧
        (∃ r > 0, chartBound (fun z => u_l z - (coneHeights p d).mean z) r) ∧
        (∃ r > 0, chartBound (fun w => u_l (-1 / w) - (coneHeights p d).mean (-1 / w)) r) := by
    exact N25_5BankComplete.ae_lens_boundary_and_chartBound_of_slitLaw hp hk hg hd hLaw_Hg hGround_eq
      hK_given hSlit_eq hM_rep hM_green (fun e hgen hba θ₀ θ₁ l hl x₀ hx₀ N₀ hbef hdrawn =>
        tendsto_lens_extMean_at_bank hp hgen hba hl hx₀ hbef hdrawn)
  filter_upwards [hGround_eq, hK_prob, hSlit_eq, hLevy, hOddAndChart] with x hx hKp hSlit ⟨M_∞, hMlim, hMcf⟩ hOC
  have hOpen_slit : IsOpen ((e x).slitRegion) := by
    -- `(e x).slitRegion = (insert 0 (range (e x).η))ᶜ` is open because `(e x).η` is continuous and proper (`→ ∞` at `atTop` and `→ 0` at `atBot`)!
    exact N29_7.isOpen_slitRegion_of_generated hx.2.2.2.1
  have hOpen_out (N : ℕ) : IsOpen ((e x).outside (N : ℝ)) :=
    (N21_2.isClosed_trace (e x) (N : ℝ) (hx.2.2.2.1 (N : ℝ)).1 (hx.2.2.2.1 (N : ℝ)).2.2.1).isOpen_compl
  have hHarm_out (N : ℕ) : Harmonic ((e x).outside (N : ℝ)) ((e x).mean p (N : ℝ)) :=
    (hx.2.2.2.2.2.1 (N : ℝ)).1
  obtain ⟨m_∞, hm_harm, hm_rep⟩ := exists_harmonic_of_weak_limit hOpen_slit hOpen_out
    (fun N => hSlit ▸ iInter_subset _ N) hHarm_out hMlim
  have hcf_m : ∀ φ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ (e x).slitRegion →
      (∫ H, cis (shift H (θ 0 * p.σ) φ) ∂K (A x)) =
        charGaussian (∫ z, m_∞ z * φ z) (greenCov ((e x).slitRegion) φ φ) := by
    intro φ hφ
    rw [hMcf φ hφ, hm_rep]
  exact ⟨hKp, m_∞, hm_harm, hcf_m, hOC m_∞ hm_harm hcf_m⟩

end IGBlueprint.Lib.N29_7
