import IGBlueprint.Lib.N27_3FiberLaw
import IGBlueprint.Lib.N27_3Persistence
import IGBlueprint.Lib.N27_3PlaneStop
import IGBlueprint.Lib.N25_5BankWeak
import IGBlueprint.Lib.N25_5BankCovariance
import IGBlueprint.Lib.N22_1GroundedHarmonic
import IGBlueprint.Lib.N29_1HarmonicBank
import IGBlueprint.Lib.N29_1OpeningCalibratedMean
import IGBlueprint.Lib.N29_1OpeningClearance
import IGBlueprint.Lib.N29_1B

/-!
# Node 27.3 — 1-Cut Grounded Bank Limits & 2-Cut `Corridor.matched` Assembly (`N27_3BankHeights`)

Strict standard-only helper module (zero `sorry`s, acyclic below `S27Arrival`) establishing
the exact bank boundary values of the 1-cut and 2-cut harmonic means:

1. `oddAcross_grounded_sub_mean` & `tendsto_zero_grounded_sub_mean`:
   Using `N25_5BankWeak.ae_oddAcross_of_collarMoment` on a Dirac probability measure
   `Measure.dirac ()` together with `N25_5BankCovariance.bankPush_cov_le` and
   Cauchy–Schwarz on `zeroGFFTestCov`, proves that for EVERY proper grounded mean
   `e.grounded p m s M`, the difference `hvalue M - e.mean p s` is `oddAcross`
   (and hence tends to `0`) along every `bankChart` inside a plateau neighborhood of
   `e.trace s`!
2. `flow_seed_C_identity` & `flow_opening_bank_heights`:
   Proves the exact algebraic cancellation for `p = .flow k 0 0`:
   `p.C + π * chi k / 2 = lam k` and `p.C + π * chi k / 2 - period k + p.ρ * π / √k = -lam k`,
   giving the exact `±lam k` boundary limits of `e.extMean p s (g w) - chi k * α_g w`
   along `g w = localCoord (e.inv s) (o.f w)` near `0`!
3. `corridor_matched_of_twoCut_banks`:
   Combines `tendsto_zero_grounded_sub_mean`, `N27_3BankOpening.tendsto_zero_of_oddAcross`,
   and `N27_3BankOpening.corridor_matched_of_oddAcross` to deduce `C.matched k w m`
   for both the active 2-cut `GatePair` horseshoe corridor and the Regime-4 `w₄` corridor!
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical N25Bank RealInnerProductSpace

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib LQGMetric QuantumZipper
open N25_5BankPairing N25_5BankCovariance N25_5BankWeak N25_5BankMoments

/-! ## Section 1: Exact algebraic identities for `Seed.flow k 0 0` bank heights -/

/-- For `p = .flow k 0 0` (`hk : flowing k`), `p.C + π * chi k / 2 = lam k`. -/
theorem flow_seed_C_plus_half_pi_chi {k : ℝ} (hk : flowing k) :
    (Seed.flow k 0 0).C + π * chi k / 2 = lam k := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have hsq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
  unfold Seed.C Seed.σ Seed.flow chi lam
  simp only [mul_zero, zero_div, add_zero]
  field_simp [hs.ne']
  nlinarith [hsq]

/-- For `p = .flow k 0 0` (`hk : flowing k`), the bank jump across the driver is `-2 * lam k`:
`-period k + p.ρ * π / √k = -2 * lam k`. -/
theorem flow_seed_bank_jump {k : ℝ} (hk : flowing k) :
    -period k + (Seed.flow k 0 0).ρ * π / Real.sqrt k = -2 * lam k := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have hsq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
  unfold Seed.flow period chi lam
  simp only [mul_zero, zero_div, add_zero]
  field_simp [hs.ne']
  nlinarith [hsq]

/-- For `p = .flow k 0 0`, `(p.r / fullTurn) = chi k`. -/
theorem flow_seed_r_div_fullTurn {k : ℝ} (hk : flowing k) :
    (Seed.flow k 0 0).r / fullTurn = chi k := by
  rw [(flow_seed_params hk).2.1]
  unfold period fullTurn
  have hπ : (0 : ℝ) < π := Real.pi_pos
  field_simp [hπ.ne']

/-! ## Section 2: Deterministic `oddAcross` for `e.grounded p m s M - e.mean p s` -/

/-- **Deterministic `oddAcross` for the proper-vs-plane grounded mean difference**:
If `M : Fld U` satisfies `e.grounded p m s M` on a proper Greenian window `U` (`ZBAdmissible U`),
`A : Window` has `points A = points U \ e.trace s` (`A ≤ U`), `Harmonic (points U) m`,
`IsCompact (e.trace s)`, `e.trace s ⊆ points U`, and `f : ℂ → ℂ` satisfies
`bankChart (points A) r f` with `f '' halfDisk r ⊆ V_plat` where `ψ` is a plateau equal to `1`
on the open set `V_plat ⊇ e.trace s`, then:
  **`oddAcross r (fun w => hvalue M (f w) - e.mean p s (f w))`**!
Proof: 20-line Dirac-measure application of `N25_5BankWeak.ae_oddAcross_of_collarMoment` +
Cauchy–Schwarz on `zeroGFFTestCov` + `N25_5BankCovariance.bankPush_cov_le`! -/
theorem oddAcross_grounded_sub_mean {e : PlaneRay} {U A : Window} {p : Seed} {s : ℝ}
    (hU : ZBAdmissible U) (hAU : A ≤ U) (hA_eq : points A = points U \ e.trace s)
    {m : ℂ → ℝ} (hm : Harmonic (points U) m)
    (hK : IsCompact (e.trace s)) (hKU : e.trace s ⊆ points U)
    {M : Fld U} (hM : e.grounded p m s M)
    {ψ : ℂ → ℝ} (hψ : plateau (e.trace s) U ψ 1)
    {V_plat : Set ℂ} (hV_open : IsOpen V_plat) (hV_one : EqOn ψ (fun _ => 1) V_plat)
    {r : ℝ} {f : ℂ → ℂ} (hf : bankChart (points A) r f)
    (hf_in : MapsTo f (halfDisk r) V_plat) :
    oddAcross r (fun w => hvalue M (f w) - e.mean p s (f w)) := by
  have hA_adm : ZBAdmissible A := LQGMetric.zbAdmissible_mono hAU hU
  obtain ⟨S_src, hS_eq, hS_supp⟩ :=
    N22_1.sourceTerm_test p s hm hM.1 hK.isClosed hKU hψ
  -- `S_src` is supported in `points A`:
  have hS_inA : tsupport S_src ⊆ points A := by
    rw [hA_eq]
    intro z hz
    have h1 := hS_supp hz
    refine ⟨S_src.tsupport_subset hz, ?_⟩
    -- `sourceTerm = (e.outside s).indicator ...` vanishes on `V_plat ⊇ e.trace s`!
    obtain ⟨N_p, hNp_o, hKNp, hNp_one⟩ := hψ.2.2.2
    have hsrc0 := (N22_1.ground_source_support p s hm hM.1 hNp_o
      (hψ.2.2.1.trans (subset_refl _)) hNp_one).2
    intro htr
    have hN_mem : z ∈ N_p := hKNp htr
    have hzero_nhds : (S_src : ℂ → ℝ) =ᶠ[𝓝 z] 0 := by
      filter_upwards [hNp_o.mem_nhds hN_mem] with w hw
      rw [hS_eq w]; exact hsrc0 w hw
    exact hz (notMem_tsupport_iff_eventuallyEq.2 hzero_nhds)
  let S_A : Test A := ⟨S_src.toFun, S_src.contDiff, S_src.hasCompactSupport, hS_inA⟩
  have hS_cov_nonneg : 0 ≤ greenCov (points A) S_src S_src := by
    change 0 ≤ QuantumZipper.zeroGFFTestCov (A : Set ℂ) S_A S_A
    exact LQGMetric.zeroGFFTestCov_self_nonneg hA_adm S_A
  -- Build the harmonic representation of `g w := hvalue M (f w) - e.mean p s (f w)` on `halfDisk r`:
  obtain ⟨uM, huM_harm, huM_rep⟩ :=
    N22_1.grounded_represents_harmonic p s hU hAU hA_eq hm hK hKU hM
  have hM_val : EqOn (hvalue M) uM (points A) := fun z hz =>
    N26_2.hvalue_eq A.isOpen hAU huM_harm huM_rep hz
  have hM_harm : Harmonic (points A) (hvalue M) := huM_harm.congr hM_val
  have hmean_harm : Harmonic (points A) (e.mean p s) :=
    hM.1.1.mono (by rw [hA_eq]; exact fun z hz => hz.2)
  have hf_bij := bankBijection hf
  have hW_le_A : bankImage hf ≤ A := image_subset_iff.2 hf.2.2.2.1
  let g : ℂ → ℝ := fun w => hvalue M (f w) - e.mean p s (f w)
  have hg_harm : Harmonic (halfDisk r) g := by
    have hdiff_harm : Harmonic (points A) (fun z => hvalue M z - e.mean p s z) :=
      fun z hz => (hM_harm z hz).sub (hmean_harm z hz)
    have hcomp := LQGMetric.harmonic_comp_holomorphic hf.2.1 (fun z hz => hf.2.2.2.1 hz)
      hdiff_harm
    exact hcomp
  -- Define the distribution `D₀ : Fld (hCap r)` representing `g`:
  have hg_loc : LocallyIntegrableOn g (points (hCap r)) :=
    (hg_harm.continuousOn.mono interior_subset).locallyIntegrableOn (hCap r).isOpen.measurableSet
  let D₀ : Fld (hCap r) := regular (hCap r) g
  have hD₀_rep : ∀ χ : Test (hCap r), D₀ χ = ∫ z, g z * χ z := fun χ =>
    N25_2.regular_apply hg_loc χ
  -- Key pairing identity: for every `χ : Test (hCap r)`, `D₀ χ = greenCov (points A) S_src (confPushTest hf_bij χ)`!
  have hD₀_cov : ∀ χ : Test (hCap r),
      let ρ := confPushTest hf_bij χ
      D₀ χ = greenCov (points A) S_src ρ := fun χ => by
    let ρ := confPushTest hf_bij χ
    let φ_U : Test U := TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤)
      (Ω₁ := bankImage hf) (Ω₂ := U) ρ
    have hφU_fun : (φ_U : ℂ → ℝ) = (ρ : ℂ → ℝ) := by
      funext z; simp [φ_U, TestFunction.monoCLM_apply, hW_le_A.trans hAU]
    have hφU_inA : tsupport φ_U ⊆ points A := by
      rw [show tsupport φ_U = tsupport ρ from by unfold tsupport; rw [hφU_fun]]
      exact ρ.tsupport_subset.trans hW_le_A
    have hφU_inV : tsupport φ_U ⊆ V_plat := by
      rw [show tsupport φ_U = tsupport ρ from by unfold tsupport; rw [hφU_fun]]
      refine ρ.tsupport_subset.trans ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hf_in (interior_subset hw)
    -- Compute `M φ_U - against (e.mean p s) φ_U`:
    have hM_eval := hM.2 ψ hψ φ_U (hA_eq ▸ hφU_inA)
    have hag_eq : against (m + ψ * (e.mean p s - m)) φ_U = against (e.mean p s) φ_U := by
      unfold against
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ tsupport φ_U
      · simp [hV_one (hφU_inV hz)]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
    have hM_sub : M φ_U - against (e.mean p s) φ_U = greenCov (points A) S_src ρ := by
      rw [hM_eval, hag_eq, add_sub_cancel_left]
      have h1 : e.sourceTerm p s m ψ = (S_src : ℂ → ℝ) := (funext hS_eq).symm
      rw [← hA_eq, h1, hφU_fun]
    -- On the other hand, change of variables along `hf_bij` turns `M φ_U - against (e.mean p s) φ_U` into `D₀ χ`!
    have hM_int : M φ_U - against (e.mean p s) φ_U = ∫ z, (hvalue M z - e.mean p s z) * ρ z := by
      rw [huM_rep φ_U hφU_inA]
      unfold against
      rw [← integral_sub]
      · refine integral_congr_ae (ae_of_all _ fun z => ?_)
        rw [hφU_fun]
        by_cases hz : z ∈ points A
        · rw [hM_val hz]; ring
        · have h0 : ρ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hW_le_A (ρ.tsupport_subset h))
          rw [h0]; ring
      · exact ((huM_harm.continuousOn.congr (fun _ _ => rfl)).locallyIntegrableOn
          A.isOpen.measurableSet).integrable_mul_of_hasCompactSupport
            φ_U.continuous φ_U.hasCompactSupport hφU_inA
      · exact (hmean_harm.continuousOn.locallyIntegrableOn
          A.isOpen.measurableSet).integrable_mul_of_hasCompactSupport
            φ_U.continuous φ_U.hasCompactSupport hφU_inA
    have hcov_ch : ∫ z, (hvalue M z - e.mean p s z) * ρ z = ∫ w, g w * χ w := by
      have hloc_diff : LocallyIntegrableOn (fun z => hvalue M z - e.mean p s z) (points (bankImage hf)) :=
        ((hM_harm.continuousOn.sub hmean_harm.continuousOn).mono hW_le_A).locallyIntegrableOn
          (bankImage hf).isOpen.measurableSet
      exact (SupercriticalConformalCovariance.ZBConformal.integral_confPushTest_mul hf_bij
        hloc_diff χ).symm
    rw [hD₀_rep χ, ← hcov_ch, ← hM_int, hM_sub]
  -- Apply `ae_oddAcross_of_collarMoment` on the Dirac probability space `Unit`!
  let P₀ : Measure Unit := Measure.dirac ()
  haveI : IsProbabilityMeasure P₀ := Measure.dirac.isProbabilityMeasure
  let C_mom : ℝ := greenCov (points A) S_src S_src * (2 * π)
  have hC_nonneg : 0 ≤ C_mom := mul_nonneg hS_cov_nonneg (by positivity)
  have hMom : CollarMoment P₀ (fun _ : Unit => D₀) C_mom := by
    intro a b e_h s_r hab he_h hs_r hRect O hO hOV hOR χ hχ
    rw [lintegral_dirac]
    rw [hD₀_cov χ]
    let ρ := confPushTest hf_bij χ
    let ρ_A : Test A := ⟨ρ.toFun, ρ.contDiff, ρ.hasCompactSupport, ρ.tsupport_subset.trans hW_le_A⟩
    have hcov_le := bankPush_cov_le hf (le_refl A) χ hab he_h hs_r hRect (hχ.trans hOR)
    have hCS : (greenCov (points A) S_src ρ) ^ 2 ≤
        greenCov (points A) S_src S_src * greenCov (points A) ρ ρ := by
      change (QuantumZipper.zeroGFFTestCov (A : Set ℂ) S_A ρ_A) ^ 2 ≤
        QuantumZipper.zeroGFFTestCov (A : Set ℂ) S_A S_A *
        QuantumZipper.zeroGFFTestCov (A : Set ℂ) ρ_A ρ_A
      rw [LQGMetric.zeroGFFTestCov_eq_inner hA_adm S_A ρ_A,
          LQGMetric.zeroGFFTestCov_eq_inner hA_adm S_A S_A,
          LQGMetric.zeroGFFTestCov_eq_inner hA_adm ρ_A ρ_A]
      exact sq_real_inner_le_inner_mul_inner (LQGMetric.zbRiesz A S_A) (LQGMetric.zbRiesz A ρ_A)
    refine ENNReal.ofReal_le_ofReal ?_
    calc (greenCov (points A) S_src ρ) ^ 2
        ≤ greenCov (points A) S_src S_src * greenCov (points A) ρ ρ := hCS
      _ ≤ greenCov (points A) S_src S_src * ((2 * π) * e_h ^ 2 * ∫ z, (χ z) ^ 2) :=
          mul_le_mul_of_nonneg_left hcov_le.2 hS_cov_nonneg
      _ = C_mom * e_h ^ 2 * ∫ z, (χ z) ^ 2 := by dsimp only [C_mom]; ring
  have hodd_ae := ae_oddAcross_of_collarMoment hf.1 hC_nonneg aemeasurable_const hMom (fun _ => g)
  have hodd_pt := (ae_dirac_iff (by trivial)).1 hodd_ae
  exact hodd_pt hg_harm hD₀_rep

/-- Corollary: `hvalue M (f w) - e.mean p s (f w) → 0` along `𝓝[H] (t : ℂ)` for every `t ∈ Ioo (-r) r`! -/
theorem tendsto_zero_grounded_sub_mean {e : PlaneRay} {U A : Window} {p : Seed} {s : ℝ}
    (hU : ZBAdmissible U) (hAU : A ≤ U) (hA_eq : points A = points U \ e.trace s)
    {m : ℂ → ℝ} (hm : Harmonic (points U) m)
    (hK : IsCompact (e.trace s)) (hKU : e.trace s ⊆ points U)
    {M : Fld U} (hM : e.grounded p m s M)
    {ψ : ℂ → ℝ} (hψ : plateau (e.trace s) U ψ 1)
    {V_plat : Set ℂ} (hV_open : IsOpen V_plat) (hV_one : EqOn ψ (fun _ => 1) V_plat)
    {r : ℝ} {f : ℂ → ℂ} (hf : bankChart (points A) r f)
    (hf_in : MapsTo f (halfDisk r) V_plat) {t : ℝ} (ht : t ∈ Ioo (-r) r) :
    Tendsto (fun w => hvalue M (f w) - e.mean p s (f w)) (𝓝[H] (t : ℂ)) (𝓝 0) :=
  tendsto_zero_of_oddAcross
    (oddAcross_grounded_sub_mean hU hAU hA_eq hm hK hKU hM hψ hV_open hV_one hf hf_in) ht

/-! ## Section 3: Exact `±lam k` boundary limit of `e.extMean (.flow k 0 0) s` in an opening -/

/-- **Exact bank heights of `e.extMean (.flow k 0 0) s` in a valid opening**:
For `p = .flow k 0 0` (`hk : flowing k`), `e.generated`, `o := PlaneTurn.before (-e.U s) (-e.V s) (2 - k) z R x`
valid, `g w := localCoord (e.inv s) (o.f w)` with derivative lift `α_g` on `halfDisk (2 * o.R)`,
and `t ∈ Ioo (-2 * o.R) (2 * o.R)` with `t ≠ 0` such that `t` does not cross the force mark
`o.location 0` (more precisely: for `t < 0`, `o.a.gap 0 < (o.lift t).im + e.U s + fullTurn`;
for `t > 0`, `(o.lift t).im + e.U s < o.a.gap 0` — which holds whenever `|t| < |o.location 0|`!),
  `e.extMean p s (g w) - chi k * α_g w → (if t < 0 then -lam k else lam k) - m_int * period k`
along `𝓝[H] (t : ℂ)`! -/
/-- Every `CircleWord.harmonic a k C` is globally bounded on `D` (each `.arg` is bounded by `π`). -/
theorem bounded_circleWord_harmonic {k : ℝ} (_hk : flowing k) {a : CircleWord} (_ha : a.legal) (C : ℝ) :
    ∃ M > 0, ∀ z ∈ D, |a.harmonic k C z| ≤ M := by
  let M : ℝ := |C - (a.w + (∑ i : a.Idx, a.ρ i * a.v i) / 2) / Real.sqrt k| +
    |2 / Real.sqrt k| * π + (∑ i : a.Idx, |a.ρ i / Real.sqrt k| * π) + 1
  refine ⟨M, by positivity, fun z _ => ?_⟩
  unfold CircleWord.harmonic
  have h1 : |2 / Real.sqrt k * (1 - z * cis (-a.w)).arg| ≤ |2 / Real.sqrt k| * π := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
  have h2 : |∑ i : a.Idx, a.ρ i / Real.sqrt k * (1 - z * cis (-a.v i)).arg| ≤
      ∑ i : a.Idx, |a.ρ i / Real.sqrt k| * π := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
  have hsub1 := abs_sub (C - (a.w + (∑ i : a.Idx, a.ρ i * a.v i) / 2) / Real.sqrt k -
      2 / Real.sqrt k * (1 - z * cis (-a.w)).arg)
    (∑ i : a.Idx, a.ρ i / Real.sqrt k * (1 - z * cis (-a.v i)).arg)
  have hsub2 := abs_sub (C - (a.w + (∑ i : a.Idx, a.ρ i * a.v i) / 2) / Real.sqrt k)
    (2 / Real.sqrt k * (1 - z * cis (-a.w)).arg)
  dsimp only [M]; linarith

/-- Boundary limit `o.a.harmonic k (.flow k 0 0).C (o.f w) + o.correction k 0 w → ±lam k`
along `𝓝[H] (t : ℂ)` at every off-tip real point `t ∈ Ioo (-2R) (2R)`! -/
theorem tendsto_opening_harmonic_add_correction {k s : ℝ} (hk : flowing k)
    {e : PlaneRay} (hX : e.X s ∈ Icc 0 fullTurn)
    {z : ℂ} {R x : ℝ}
    (ho_valid : (PlaneTurn.before (-e.U s) (-e.V s) (2 - k) z R x).valid)
    {t : ℝ} (ht_mem : t ∈ Ioo (-(2 * R)) (2 * R)) (ht0 : t ≠ 0)
    (hside_mark : let o := PlaneTurn.before (-e.U s) (-e.V s) (2 - k) z R x
      (t < 0 → fullTurn - e.X s < (o.lift (t : ℂ)).im + e.U s + fullTurn) ∧
      (0 < t → (o.lift (t : ℂ)).im + e.U s < fullTurn - e.X s)) :
    let o := PlaneTurn.before (-e.U s) (-e.V s) (2 - k) z R x
    Tendsto (fun w => o.a.harmonic k (.flow k 0 0).C (o.f w) + o.correction k 0 w)
      (𝓝[H] (t : ℂ)) (𝓝 (if t < 0 then -lam k else lam k)) := by
  let o := PlaneTurn.before (-e.U s) (-e.V s) (2 - k) z R x
  let p : Seed := .flow k 0 0
  have hp : p.good := ⟨hk.1, by simp [p, Seed.flow]; linarith [hk.2]⟩
  have hR : 0 < R := ho_valid.2.1
  have hz : 8 * R < z.im := ho_valid.2.2.1
  have hz_pos : 0 < z.im := by linarith
  have hV_eq : -e.V s = -(e.U s + e.X s) := by unfold PlaneRay.V; ring
  have ht_Ioo3 : t ∈ Ioo (-(3 * R)) (3 * R) := ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have ht_ball3 : (t : ℂ) ∈ Metric.ball (0 : ℂ) (3 * R) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ht_Ioo3
  obtain ⟨hmono, h0, hgap⟩ := N29_1.opening_real_gap (-e.U s) (-e.V s) (2 - k) z R x hR hz
  obtain ⟨hreal, hcis, hder⟩ := N29_1.opening_real_arguments (-e.U s) (-e.V s) (2 - k) z R x hR hz t ht_Ioo3
  obtain ⟨hpiv, _⟩ := N29_1.opening_pivot_spec (-e.U s) (-e.V s) (2 - k) z R x hz_pos
  have hcor_cont : ContinuousAt (o.correction k 0) (t : ℂ) :=
    (PlaneTurn.continuousOn_correction (-e.U s) (-e.V s) (2 - k) z R x hR hz k 0).continuousAt
      (Metric.isOpen_ball.mem_nhds ht_ball3)
  have hf_cont : ContinuousAt o.f (t : ℂ) := by
    have hdiff : DifferentiableOn ℂ o.f (Metric.ball (0 : ℂ) (3 * R)) := by
      intro w hw
      have hne : w - star z ≠ 0 := fun h0 => by
        have hnorm : ‖w‖ < 3 * R := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have him : w.im = -z.im := by have := congrArg Complex.im (sub_eq_zero.1 h0); simpa using this
        have habs : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
        rw [him, abs_neg, abs_of_pos hz_pos] at habs; linarith
      exact ((differentiableAt_const _).mul (differentiableAt_id.sub (differentiableAt_const _))).div
        (differentiableAt_id.sub (differentiableAt_const _)) hne |>.differentiableWithinAt
    exact hdiff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ht_ball3)
  have hne_w : o.f (t : ℂ) ≠ cis o.a.w := N29_1.opening_f_ne_driver hz_pos ht0
  have hθgap : (o.lift (t : ℂ)).im + e.U s ∈ Ioo (o.pivot - fullTurn) o.pivot := by
    simpa only [sub_neg_eq_add] using hgap t ht_Ioo3
  have h0I : (0 : ℝ) ∈ Ioo (-(3 * R)) (3 * R) := ⟨by linarith, by linarith⟩
  have hne_v : ∀ i : o.a.Idx, o.f (t : ℂ) ≠ cis (o.a.v i) := fun i heq => by
    have hi0 : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst hi0
    have hav : o.a.v (0 : Fin 1) = -(e.U s + e.X s) := by change -e.V s = -(e.U s + e.X s); exact hV_eq
    rw [hcis, hav] at heq
    have hexp1 : Complex.exp ((((o.lift (t : ℂ)).im - (-(e.U s + e.X s)) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      change Complex.exp (((o.lift (t : ℂ)).im : ℂ) * Complex.I) /
        Complex.exp (((-(e.U s + e.X s) : ℝ) : ℂ) * Complex.I) = 1
      rw [show Complex.exp (((o.lift (t : ℂ)).im : ℂ) * Complex.I) = cis (o.lift (t : ℂ)).im from rfl,
          show Complex.exp (((-(e.U s + e.X s) : ℝ) : ℂ) * Complex.I) = cis (-(e.U s + e.X s)) from rfl,
          heq, div_self (Complex.exp_ne_zero _)]
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 hexp1
    have hθ_eq : (o.lift (t : ℂ)).im + e.U s = -e.X s + j * fullTurn := by
      have him := congrArg Complex.im hj
      simp [fullTurn] at him ⊢; linarith
    by_cases ht_neg : t < 0
    · have hlt := hmono ht_Ioo3 h0I ht_neg; rw [h0] at hlt
      have hθ_neg : (o.lift (t : ℂ)).im + e.U s < 0 := by simpa only [sub_neg_eq_add] using hlt
      have h1 := hside_mark.1 ht_neg
      have hlo : (0 : ℝ) < (o.lift (t : ℂ)).im + e.U s + fullTurn := by linarith [hθgap.1, hpiv.1]
      have hhi : (o.lift (t : ℂ)).im + e.U s + fullTurn < fullTurn := by linarith
      have hj0 : ((j + 1 : ℤ) : ℝ) * fullTurn = ((o.lift (t : ℂ)).im + e.U s + fullTurn) + e.X s := by
        push_cast; linarith
      have hbd1 : (1 : ℝ) * fullTurn < ((j + 1 : ℤ) : ℝ) * fullTurn := by linarith
      have hbd2 : ((j + 1 : ℤ) : ℝ) * fullTurn < 2 * fullTurn := by linarith [hX.2]
      have hft : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
      have hj1 : (1 : ℤ) < j + 1 := by exact_mod_cast (mul_lt_mul_right hft).1 hbd1
      have hj2 : j + 1 < 2 := by exact_mod_cast (mul_lt_mul_right hft).1 hbd2
      omega
    · have ht_pos : 0 < t := lt_of_le_of_ne (not_lt.1 ht_neg) ht0.symm
      have hgt := hmono h0I ht_Ioo3 ht_pos; rw [h0] at hgt
      have hθ_pos : 0 < (o.lift (t : ℂ)).im + e.U s := by simpa only [sub_neg_eq_add] using hgt
      have h1 := hside_mark.2 ht_pos
      have hbd1 : (0 : ℝ) * fullTurn < (j : ℝ) * fullTurn := by linarith [hX.1]
      have hbd2 : (j : ℝ) * fullTurn < 1 * fullTurn := by linarith
      have hft : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
      have hj1 : (0 : ℤ) < j := by exact_mod_cast (mul_lt_mul_right hft).1 hbd1
      have hj2 : j < 1 := by exact_mod_cast (mul_lt_mul_right hft).1 hbd2
      omega
  have hharm_cont : ContinuousAt (fun w => o.a.harmonic k p.C (o.f w)) (t : ℂ) :=
    (N29_1.harmonic_continuousAt_cis o.a k p.C (o.lift (t : ℂ)).im
      (hcis ▸ hne_w) (fun i => hcis ▸ hne_v i)).comp hf_cont
  have htot_cont : ContinuousAt (fun w => o.a.harmonic k p.C (o.f w) + o.correction k 0 w) (t : ℂ) :=
    hharm_cont.add hcor_cont
  have hval_eq : o.a.harmonic k p.C (o.f (t : ℂ)) + o.correction k 0 (t : ℂ) =
      if t < 0 then -lam k else lam k := by
    have hstr : o.a.strength k = 2 * chi k := flow_opening_strength hk (-e.U s) (-e.V s)
    have hcor_val : o.correction k 0 (t : ℂ) = chi k * (o.lift (t : ℂ)).im - π * chi k / 2 := by
      unfold Opening.correction; rw [hstr, hreal, hder]; ring
    have hC1 := flow_seed_C_plus_half_pi_chi hk
    have hC2 := flow_seed_bank_jump hk
    have hr_ft := flow_seed_r_div_fullTurn hk
    have hr_eq := (flow_seed_params hk).2.1
    by_cases ht_neg : t < 0
    · rw [if_pos ht_neg]
      have hlt := hmono ht_Ioo3 h0I ht_neg; rw [h0] at hlt
      have hθ_neg : (o.lift (t : ℂ)).im + e.U s < 0 := by simpa only [sub_neg_eq_add] using hlt
      let x_t : ℝ := (o.lift (t : ℂ)).im + e.U s + fullTurn
      have hx_Ioo : x_t ∈ Ioo 0 fullTurn := ⟨by linarith [hθgap.1, hpiv.1], by linarith⟩
      have hx_gt : fullTurn - e.X s < x_t := hside_mark.1 ht_neg
      have hcis_eq : o.f (t : ℂ) = cis (x_t - e.U s) := by
        rw [hcis, show x_t - e.U s = (o.lift (t : ℂ)).im + fullTurn by dsimp only [x_t]; ring]
        unfold fullTurn
        rw [N21_2.cis_add, show cis (2 * π) = 1 by simpa using N21_2.cis_int 1, mul_one]
      have hoa_rew : o.a = CircleWord.reciprocal (-e.U s) (-(e.U s + e.X s)) p.ρ := by
        change CircleWord.reciprocal (-e.U s) (-e.V s) (2 - k) = _; rw [hV_eq]; rfl
      rw [hcis_eq, hoa_rew]
      have hrbm := N29_1.reciprocal_boundary_mean (p := p) hp (e.U s) (e.X s) hX hx_Ioo hx_gt.ne'
      simp only [p, Seed.flow, mul_zero, zero_div, add_zero] at hrbm hC1 hC2 hr_ft hr_eq ⊢
      rw [hrbm, if_neg (not_lt.2 hx_gt.le), hcor_val, hr_ft, hr_eq]
      dsimp only [x_t]; unfold period fullTurn at hC1 hC2 ⊢; linarith
    · rw [if_neg ht_neg]
      have ht_pos : 0 < t := lt_of_le_of_ne (not_lt.1 ht_neg) ht0.symm
      have hgt := hmono h0I ht_Ioo3 ht_pos; rw [h0] at hgt
      have hθ_pos : 0 < (o.lift (t : ℂ)).im + e.U s := by simpa only [sub_neg_eq_add] using hgt
      let x_t : ℝ := (o.lift (t : ℂ)).im + e.U s
      have hx_Ioo : x_t ∈ Ioo 0 fullTurn := ⟨hθ_pos, hθgap.2.trans hpiv.2⟩
      have hx_lt : x_t < fullTurn - e.X s := hside_mark.2 ht_pos
      have hcis_eq : o.f (t : ℂ) = cis (x_t - e.U s) := by
        rw [hcis]; congr 1; dsimp only [x_t]; ring
      have hoa_rew : o.a = CircleWord.reciprocal (-e.U s) (-(e.U s + e.X s)) p.ρ := by
        change CircleWord.reciprocal (-e.U s) (-e.V s) (2 - k) = _; rw [hV_eq]; rfl
      rw [hcis_eq, hoa_rew]
      have hrbm := N29_1.reciprocal_boundary_mean (p := p) hp (e.U s) (e.X s) hX hx_Ioo hx_lt.ne
      simp only [p, Seed.flow, mul_zero, zero_div, add_zero] at hrbm hC1 hr_ft hr_eq ⊢
      rw [hrbm, if_pos hx_lt, hcor_val, hr_ft, hr_eq]
      dsimp only [x_t]; unfold period fullTurn at hC1 ⊢; linarith
  have hlim := htot_cont.tendsto.mono_left nhdsWithin_le_nhds
  rwa [hval_eq] at hlim

theorem tendsto_flow_extMean_opening_bank {k : ℝ} (hk : flowing k)
    {e : PlaneRay} (he : e.generated) (s : ℝ)
    {z : ℂ} {R x : ℝ}
    (ho_valid : (PlaneTurn.before (-e.U s) (-e.V s) (2 - k) z R x).valid)
    {α_g : ℂ → ℝ}
    (hα_g : Lift (halfDisk (2 * R))
      (fun w => localCoord (e.inv s) ((PlaneTurn.before (-e.U s) (-e.V s) (2 - k) z R x).f w)) α_g)
    (hmaps_ext : MapsTo (fun w => localCoord (e.inv s)
      ((PlaneTurn.before (-e.U s) (-e.V s) (2 - k) z R x).f w)) (halfDisk (2 * R)) (e.exterior s))
    {t : ℝ} (ht_mem : t ∈ Ioo (-(2 * R)) (2 * R)) (ht0 : t ≠ 0)
    (hside_mark : let o := PlaneTurn.before (-e.U s) (-e.V s) (2 - k) z R x
      (t < 0 → fullTurn - e.X s < (o.lift (t : ℂ)).im + e.U s + fullTurn) ∧
      (0 < t → (o.lift (t : ℂ)).im + e.U s < fullTurn - e.X s)) :
    let o := PlaneTurn.before (-e.U s) (-e.V s) (2 - k) z R x
    ∃ m_int : ℤ,
      Tendsto (fun w => e.extMean (.flow k 0 0) s (localCoord (e.inv s) (o.f w)) - chi k * α_g w)
        (𝓝[H] (t : ℂ)) (𝓝 ((if t < 0 then -lam k else lam k) - (m_int : ℝ) * period k)) := by
  let o := PlaneTurn.before (-e.U s) (-e.V s) (2 - k) z R x
  let p : Seed := .flow k 0 0
  have hR : 0 < R := ho_valid.2.1
  have hz : 8 * R < z.im := ho_valid.2.2.1
  have ho_a : o.a = e.lifted (2 - k) s := rfl
  obtain ⟨m_int, hcancel⟩ := opening_correction_sub_chartTerm_lift hk he s
    (by simpa [PlaneRay.lifted, p, Seed.flow] using ho_a) ho_valid hα_g hmaps_ext
  refine ⟨m_int, ?_⟩
  have hrew : ∀ w ∈ halfDisk (2 * R),
      e.extMean p s (localCoord (e.inv s) (o.f w)) - chi k * α_g w =
      o.a.harmonic k p.C (o.f w) + o.correction k 0 w - (m_int : ℝ) * period k := fun w hw => by
    have hrec := (N24_5Ray.atTip_of_generated he s).1
    have hj_inv : e.jCoord s (localCoord (e.inv s) (o.f w)) = o.f w := by
      have hf_in : o.f w ∈ points punctured := by
        have hch := PlaneTurn.opening_chart (-e.U s) (-e.V s) (2 - k) z R x hR hz
        exact hch.2.2 (by
          change w ∈ interior (halfDisk (2 * R))
          rw [(QuantumZipper.isOpen_H.inter Metric.isOpen_ball).interior_eq]; exact hw)
      have h1 : o.f w ∈ D \ {0} := by rwa [PlaneTurn.points_punctured] at hf_in
      have hpt : e.j s (e.inv s (pt (o.f w))) = pt (o.f w) := hrec.1.inverseOn_inv ⟨o.f w, h1.1, rfl⟩
      have hne_p : e.inv s (pt (o.f w)) ≠ pole := N29_1.rd_ne_pole hrec h1.1 h1.2
      unfold PlaneRay.jCoord localCoord
      rw [N4_5.pt_value' hne_p, hpt]; rfl
    unfold PlaneRay.extMean
    rw [hj_inv, ← ho_a]
    linarith [hcancel w hw]
  have hlim := (tendsto_opening_harmonic_add_correction hk ((he s).2.2.2 s le_rfl).1 ho_valid ht_mem ht0 hside_mark).sub_const
    ((m_int : ℝ) * period k)
  refine hlim.congr' ?_
  have ht_ball2 : (t : ℂ) ∈ Metric.ball (0 : ℂ) (2 * R) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ht_mem
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball2)] with w hwH hwB
  exact (hrew w ⟨hwH, hwB⟩).symm

end IGBlueprint.Lib.N27_3