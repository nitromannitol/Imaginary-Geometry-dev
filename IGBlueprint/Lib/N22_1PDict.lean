import IGBlueprint.Lib.N22_1FinDictB
import IGBlueprint.Lib.N22_1FinIdx
import IGBlueprint.Lib.N22_1FinGerm

/-!
# Node 22.1: far tests on the whole plane

Let `D` be an anchored open set with compact complement. For a test `ξ` vanishing near the
complement of `D`, the square of its mass and the whole-plane variance of `ξ - mass ξ • ϖ` are
bounded by a constant times the Green form of `ξ` on `D` (`far_bounds`). The proof pairs `ξ` with
`(1 - ψ) lam (f - ∫ f ϖ)`, with `ψ` a cutoff near the complement of `D` and `lam` a cutoff at
infinity of small energy.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real ENNReal RealInnerProductSpace ContDiff

namespace IGBlueprint.Lib.N22_1PDict

open IGBlueprint LQGMetric LQGMetric.MarkovGermVer LQGMetric.MarkovZB LQGMetric.MarkovNorm
  QuantumZipper QuantumZipper.K3 IGBlueprint.Lib.N22_1Fin
  IGBlueprint.Lib.N30_2MeanAnchor IGBlueprint.Lib.N30_2PlanarSquare

/-- the functions of the plane -/
abbrev ZT := zeroSpace ((⊤ : Opens ℂ) : Set ℂ)

/-- Multiplication by a cutoff, with the local square integral as error. -/
theorem mult_energy {ψ : ℂ → ℝ} (h : Mult ψ) : ∃ C R : ℝ, 0 ≤ C ∧ ∀ f ∈ ZT,
    gradEnergy (fun z => ψ z * f z) ≤
      2 * gradEnergy f + C * ∫ z in Metric.closedBall (0 : ℂ) R, f z ^ 2 := by
  have hcd : Continuous (fderiv ℝ ψ) := h.smooth.continuous_fderiv (by simp)
  obtain ⟨L, hL⟩ := h.cpt.exists_bound_of_continuous hcd
  obtain ⟨R, hR⟩ := h.cpt.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hpi := Real.pi_pos
  refine ⟨(2 * π)⁻¹ * (2 * L ^ 2), R, by positivity, fun f hf => ?_⟩
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  have hi : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := integrable_norm_fderiv_sq hf.1 hf.2.1
  have hi2 : IntegrableOn (fun z => f z ^ 2) (Metric.closedBall 0 R) :=
    ((hf1.continuous.pow 2).continuousOn).integrableOn_compact (isCompact_closedBall _ _)
  have hi2' : Integrable ((Metric.closedBall (0 : ℂ) R).indicator fun z => f z ^ 2) :=
    hi2.integrable_indicator Metric.isClosed_closedBall.measurableSet
  have hpt : ∀ z, ‖fderiv ℝ (fun z => ψ z * f z) z‖ ^ 2 ≤ 2 * ‖fderiv ℝ f z‖ ^ 2 +
      2 * L ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator (fun z => f z ^ 2) z := fun z => by
    have e : fderiv ℝ (fun z => ψ z * f z) z = ψ z • fderiv ℝ f z + f z • fderiv ℝ ψ z :=
      fderiv_fun_mul (h.smooth.differentiable (by simp) z) (hf1.differentiable (by simp) z)
    rw [e]
    have n1 : ‖ψ z • fderiv ℝ f z‖ ≤ ‖fderiv ℝ f z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.mem z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (h.mem z).2
    have n2 : ‖f z • fderiv ℝ ψ z‖ ^ 2 ≤
        L ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator (fun z => f z ^ 2) z := by
      by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
      · rw [indicator_of_mem hz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hL z) 2) (sq_nonneg _)
      · have : fderiv ℝ ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hs => hz (hR hs)
        rw [this, smul_zero, norm_zero, indicator_of_notMem hz]; simp
    have n3 := norm_add_le (ψ z • fderiv ℝ f z) (f z • fderiv ℝ ψ z)
    have n4 := pow_le_pow_left₀ (norm_nonneg _) n3 2
    have n5 := pow_le_pow_left₀ (norm_nonneg _) n1 2
    nlinarith [sq_nonneg (‖ψ z • fderiv ℝ f z‖ - ‖f z • fderiv ℝ ψ z‖)]
  have hint := integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
    ((hi.const_mul 2).add (hi2'.const_mul (2 * L ^ 2))) (Eventually.of_forall hpt)
  have e2 : ∫ z, (2 * ‖fderiv ℝ f z‖ ^ 2 +
      2 * L ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator (fun z => f z ^ 2) z) =
      2 * (∫ z, ‖fderiv ℝ f z‖ ^ 2) + 2 * L ^ 2 * ∫ z in Metric.closedBall (0 : ℂ) R, f z ^ 2 := by
    rw [integral_add (hi.const_mul 2) (hi2'.const_mul _), integral_const_mul, integral_const_mul,
      integral_indicator Metric.isClosed_closedBall.measurableSet]
  have h1 : gradEnergy (fun z => ψ z * f z) ≤ (2 * π)⁻¹ * (2 * (∫ z, ‖fderiv ℝ f z‖ ^ 2) +
      2 * L ^ 2 * ∫ z in Metric.closedBall (0 : ℂ) R, f z ^ 2) := by
    unfold gradEnergy
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← e2]; exact hint
  refine h1.trans (le_of_eq ?_)
  unfold gradEnergy
  ring

/-- **Local square bound for a function minus its mean against a unit test.** -/
theorem local_sub (φ : TestC) (hφ1 : mass φ = 1) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ ZT,
    ∫ z in Metric.closedBall (0 : ℂ) R, (f z - ∫ y, f y * φ y) ^ 2 ≤ C * gradEnergy f := by
  replace hφ1 : ∫ z, φ z = 1 := hφ1
  obtain ⟨R', hR'⟩ := (φ.hasCompactSupport.isCompact.isBounded).subset_closedBall (0 : ℂ)
  set S := max (max R R') 0 + 1 with hS
  have hS0 : 0 < S := by positivity
  have hSR : R < S := by rw [hS]; linarith [le_max_left (max R R') 0, le_max_left R R']
  have hSR' : R' < S := by rw [hS]; linarith [le_max_left (max R R') 0, le_max_right R R']
  set l := 2 * S with hl
  have hl0 : 0 < l := by positivity
  set K := meshSquare (-S) (-S) l with hK
  have hball : ∀ ρ < S, Metric.closedBall (0 : ℂ) ρ ⊆ K := fun ρ hρ z hz => by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have h1 := (abs_le.1 (Complex.abs_re_le_norm z))
    have h2 := (abs_le.1 (Complex.abs_im_le_norm z))
    show (z.re ∈ Ioc (-S) (-S + l)) ∧ (z.im ∈ Ioc (-S) (-S + l))
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [hl] at * <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hφK : tsupport (φ : ℂ → ℝ) ⊆ K := hR'.trans (hball R' hSR')
  set V := ∫ z in K, (φ z) ^ 2 with hV0
  set B := 4 * π * l ^ 2 with hB0
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := by positivity
  refine ⟨2 * B + 2 * l ^ 2 * (B * V), by positivity, fun f hf => ?_⟩
  set E := gradEnergy f with hE0
  have hE : 0 ≤ E := gradEnergy_nonneg f
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  set m := (∫ z in K, f z) / l ^ 2 with hm
  set c := ∫ y, f y * φ y with hc
  let g : ℂ → ℝ := fun z => f z - m
  have hg : Continuous g := hf1.continuous.sub continuous_const
  have hi : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := integrable_norm_fderiv_sq hf.1 hf.2.1
  have hdK : ∫ z in K, ‖fderiv ℝ f z‖ ^ 2 ≤ 2 * π * E := by
    refine (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)).trans
      (le_of_eq ?_)
    rw [hE0]
    unfold gradEnergy
    have := Real.pi_pos
    field_simp
  have hdev : ∫ z in K, g z ^ 2 ≤ B * E := by
    refine (integral_sq_sub_mean hf1 (-S) (-S) hl0).trans ?_
    refine (mul_le_mul_of_nonneg_left hdK (by positivity)).trans_eq ?_
    rw [hB0]; ring
  have hφKone : ∫ z in K, φ z = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (hφK h), hφ1]
  have hfφ : ∫ z in K, f z * φ z = c :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [show φ z = 0 from image_eq_zero_of_notMem_tsupport fun h => hz (hφK h), mul_zero]
  have hgφsq : (∫ z in K, g z * φ z) ^ 2 ≤ B * E * V := by
    have h := MarkovVer2.sq_integral_mul_le (μ := volume.restrict K)
      (integrableOn_meshSquare (hg.pow 2) (-S) (-S) l)
      (integrableOn_meshSquare (φ.continuous.pow 2) (-S) (-S) l)
      (integrableOn_meshSquare (hg.mul φ.continuous) (-S) (-S) l)
    exact h.trans (mul_le_mul_of_nonneg_right hdev hV)
  have hmread : c - m = ∫ z in K, g z * φ z := by
    have h1 : IntegrableOn (fun z => f z * φ z) K :=
      integrableOn_meshSquare (hf1.continuous.mul φ.continuous) _ _ _
    have h2 : IntegrableOn (fun z => m * φ z) K :=
      integrableOn_meshSquare (continuous_const.mul φ.continuous) _ _ _
    have he : (fun z => g z * φ z) = fun z => f z * φ z - m * φ z := by
      funext z; show (f z - m) * φ z = _; ring
    rw [he, integral_sub h1 h2, integral_const_mul, hφKone, hfφ]; ring
  have hfsq : ∫ z in K, (f z - c) ^ 2 ≤ 2 * (∫ z in K, g z ^ 2) + 2 * l ^ 2 * (c - m) ^ 2 := by
    have hfint : IntegrableOn (fun z => (f z - c) ^ 2) K :=
      integrableOn_meshSquare ((hf1.continuous.sub continuous_const).pow 2) _ _ _
    have hgint : IntegrableOn (fun z => g z ^ 2) K := integrableOn_meshSquare (hg.pow 2) _ _ _
    have hconst : IntegrableOn (fun _ : ℂ => 2 * (c - m) ^ 2 * 1) K :=
      integrableOn_meshSquare continuous_const _ _ _
    refine (integral_mono hfint ((hgint.const_mul 2).add hconst) fun z => ?_).trans (le_of_eq ?_)
    · show (f z - c) ^ 2 ≤ 2 * (f z - m) ^ 2 + 2 * (c - m) ^ 2 * 1
      nlinarith [sq_nonneg ((f z - m) + (c - m))]
    · show ∫ z in K, (2 * g z ^ 2 + 2 * (c - m) ^ 2 * 1) = _
      rw [integral_add (hgint.const_mul 2) hconst, integral_const_mul, integral_const_mul,
        square_area _ _ hl0.le]
      ring
  have hmono : ∫ z in Metric.closedBall (0 : ℂ) R, (f z - c) ^ 2 ≤ ∫ z in K, (f z - c) ^ 2 :=
    setIntegral_mono_set
      (integrableOn_meshSquare ((hf1.continuous.sub continuous_const).pow 2) _ _ _)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hz => hball R hSR hz)
  refine hmono.trans (hfsq.trans ?_)
  rw [hmread]
  have h9 := mul_le_mul_of_nonneg_left hgφsq (show 0 ≤ 2 * l ^ 2 by positivity)
  calc _ ≤ 2 * (B * E) + 2 * l ^ 2 * (B * E * V) := by linarith
    _ = _ := by ring

/-- The whole-plane variance of a mass-zero test is at most any constant bounding its pairings. -/
theorem planeCov_le {η : TestC} (hη : mass η = 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f ∈ ZT, (∫ z, f z * η z) ^ 2 ≤ c * gradEnergy f) : planeCov η η ≤ c := by
  obtain ⟨Ω, mΩ, P, hP, h0, hh⟩ := GFFExist.exists_normalizedWPGFF
  have e := planeCov_eq hh.1 ⟨η, hη⟩
  replace e : planeCov η η = ‖pv hh.1 ⟨η, hη⟩‖ ^ 2 := e
  rw [e]
  set X := pv hh.1 ⟨η, hη⟩ with hX
  obtain ⟨v, hv⟩ : X ∈ Set.range (cmIso hh.1 ⊤) := pair_mem_range_cmIso_top hh.1 ⟨η, hη⟩
  have hd := denseRange_gradLin (⊤ : Opens ℂ)
  have h1 : ∀ w, ⟪cmIso hh.1 ⊤ w, X⟫ ≤ √c * ‖w‖ := fun w => by
    refine hd.induction_on w ?_ fun f => ?_
    · exact isClosed_le ((cmIso hh.1 ⊤).continuous.inner continuous_const)
        (continuous_const.mul continuous_norm)
    · rw [cmIso_gradLin, show ⟪cmLin hh.1 ⊤ f, X⟫ = ∫ z, η z * f.1 z from
        inner_cmLin_pair hh.1 ⊤ f ⟨η, hη⟩]
      have h2 := h f.1 f.2
      rw [show gradEnergy f.1 = ‖gradLin (⊤ : Opens ℂ) f‖ ^ 2 by rw [ngl, en_eq_grad f.2]] at h2
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt hc]
      simpa only [mul_comm] using h2
  have h3 := h1 v
  rw [hv, real_inner_self_eq_norm_sq, ← (cmIso hh.1 ⊤).norm_map v, hv] at h3
  have h4 : ‖X‖ ≤ √c := by
    rcases (norm_nonneg X).lt_or_eq with hp | h0
    · nlinarith
    · rw [← h0]; exact Real.sqrt_nonneg _
  calc _ ≤ √c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    _ = c := Real.sq_sqrt hc

/-- **Tests vanishing near a compact set: mass and whole-plane variance.** -/
theorem far_bounds {D : Opens ℂ} (hD : Anch D) (hDne : (D : Set ℂ).Nonempty) {ψ : ℂ → ℝ}
    (hψ : Mult ψ) (hoff : tsupport (fun z => 1 - ψ z) ⊆ D) (ϖ : TestC) (hϖ : mass ϖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : TestC, (∀ z, ψ z ≠ 0 → ξ z = 0) →
      mass ξ ^ 2 ≤ C * greenCov D ξ ξ ∧
      planeCov (ξ - mass ξ • ϖ) (ξ - mass ξ • ϖ) ≤ C * greenCov D ξ ξ := by
  obtain ⟨Ω, mΩ, P, hP, h0, hh⟩ := GFFExist.exists_normalizedWPGFF
  obtain ⟨lam, M, hl1, hl2, hl3, hM, hl4⟩ := exists_trunc hh ϖ.contDiff ϖ.hasCompactSupport hϖ
  obtain ⟨C1, R, hC1, b1⟩ := mult_energy hψ.one_sub
  obtain ⟨C2, hC2, b2⟩ := local_sub ϖ hϖ R
  set V := ∫ _ in Metric.closedBall (0 : ℂ) R, (1 : ℝ) with hV
  have hV0 : 0 ≤ V := integral_nonneg fun _ => zero_le_one
  refine ⟨(2 + C1 * V) + (2 * M + C1 * C2), by positivity, fun ξ hξ => ?_⟩
  have hG := gc_nonneg hD hDne ξ
  -- a cutoff which is one on all relevant sets
  obtain ⟨R', hR'⟩ := (ξ.hasCompactSupport.isCompact.isBounded).subset_closedBall (0 : ℂ)
  obtain ⟨n, hnE, hn⟩ : ∃ n : ℕ, gradEnergy (lam n) < 1 ∧ max R R' ≤ n :=
    ((hl3.eventually (gt_mem_nhds zero_lt_one)).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (max R R'))).exists
  have hnR : ∀ z ∈ Metric.closedBall (0 : ℂ) R, lam n z = 1 := fun z hz => hl2 n z (by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact hz.trans ((le_max_left _ _).trans hn))
  have hnξ : ∀ z, ξ z ≠ 0 → (1 - ψ z) * lam n z = 1 := fun z hz => by
    have h1 : lam n z = 1 := hl2 n z (by
      have := hR' (subset_tsupport _ hz)
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans ((le_max_right _ _).trans hn))
    have h2 : ψ z = 0 := by by_contra h; exact hz (hξ z h)
    rw [h1, h2]; ring
  have hmem : ∀ u ∈ ZT, (fun z => (1 - ψ z) * u z) ∈ zeroSpace (D : Set ℂ) := fun u hu =>
    mul_mem_zs hψ.one_sub.smooth hu fun z hz => hoff hz.1
  -- the pairing with a cut off function
  have key : ∀ u ∈ ZT, (∫ z, (1 - ψ z) * u z * ξ z) ^ 2 ≤
      greenCov D ξ ξ * (2 * gradEnergy u + C1 * ∫ z in Metric.closedBall (0 : ℂ) R, u z ^ 2) :=
    fun u hu => by
      refine (sq_int_le hD hDne ξ ⟨_, hmem u hu⟩).trans (mul_le_mul_of_nonneg_left ?_ hG)
      rw [en_eq_grad (hmem u hu)]
      exact b1 u hu
  constructor
  · have h1 := key _ (hl1 n)
    have e1 : ∫ z, (1 - ψ z) * lam n z * ξ z = mass ξ :=
      integral_congr_ae (Eventually.of_forall fun z => by
        show (1 - ψ z) * lam n z * ξ z = ξ z
        by_cases hz : ξ z = 0
        · rw [hz, mul_zero]
        · rw [hnξ z hz, one_mul])
    have e2 : ∫ z in Metric.closedBall (0 : ℂ) R, lam n z ^ 2 = V :=
      setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun z hz => by
        show lam n z ^ 2 = 1
        rw [hnR z hz, one_pow]
    rw [e1, e2] at h1
    refine h1.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hG
    have : 0 ≤ 2 * M + C1 * C2 := by positivity
    linarith
  · have hiϖ : Integrable ϖ := ϖ.continuous.integrable_of_hasCompactSupport ϖ.hasCompactSupport
    have hiξ : Integrable ξ := ξ.continuous.integrable_of_hasCompactSupport ξ.hasCompactSupport
    have hη : mass (ξ - mass ξ • ϖ) = 0 := by
      show ∫ z, (ξ z - mass ξ * ϖ z) = 0
      rw [integral_sub hiξ (hiϖ.const_mul _), integral_const_mul, show ∫ z, ϖ z = 1 from hϖ,
        mul_one]
      exact sub_self _
    refine planeCov_le hη (by positivity) fun f hf => ?_
    set c := ∫ y, f y * ϖ y with hc
    have hu : (fun x => lam n x * (f x - c)) ∈ ZT :=
      ⟨(hl1 n).1.mul (hf.1.sub contDiff_const), (hl1 n).2.1.mul_right, subset_univ _⟩
    have h1 := key _ hu
    have e1 : ∫ z, (1 - ψ z) * (lam n z * (f z - c)) * ξ z = ∫ z, f z * (ξ - mass ξ • ϖ) z := by
      have hi1 : Integrable fun z => f z * ξ z :=
        (hf.1.continuous.mul ξ.continuous).integrable_of_hasCompactSupport hf.2.1.mul_right
      have hi2 : Integrable fun z => f z * ϖ z :=
        (hf.1.continuous.mul ϖ.continuous).integrable_of_hasCompactSupport hf.2.1.mul_right
      have e3 : ∀ z, (1 - ψ z) * (lam n z * (f z - c)) * ξ z = f z * ξ z - c * ξ z := fun z => by
        by_cases hz : ξ z = 0
        · rw [hz]; ring
        · rw [← mul_assoc, hnξ z hz]; ring
      have e4 : ∀ z, f z * (ξ - mass ξ • ϖ) z = f z * ξ z - mass ξ * (f z * ϖ z) := fun z => by
        show f z * (ξ z - mass ξ * ϖ z) = _
        ring
      simp only [e3, e4]
      rw [integral_sub hi1 (hiξ.const_mul _), integral_sub hi1 (hi2.const_mul _),
        integral_const_mul, integral_const_mul]
      show _ - c * mass ξ = _ - mass ξ * c
      ring
    have e2 : ∫ z in Metric.closedBall (0 : ℂ) R, (lam n z * (f z - c)) ^ 2 =
        ∫ z in Metric.closedBall (0 : ℂ) R, (f z - c) ^ 2 :=
      setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun z hz => by
        show (lam n z * (f z - c)) ^ 2 = _
        rw [hnR z hz, one_mul]
    rw [e1, e2] at h1
    refine h1.trans ?_
    have h2 := hl4 n f hf
    have h3 := mul_le_mul_of_nonneg_left (b2 f hf) hC1
    have h4 : 2 * gradEnergy (fun x => lam n x * (f x - c)) +
        C1 * ∫ z in Metric.closedBall (0 : ℂ) R, (f z - c) ^ 2 ≤
        ((2 + C1 * V) + (2 * M + C1 * C2)) * gradEnergy f := by
      have : 0 ≤ (2 + C1 * V) * gradEnergy f := mul_nonneg (by positivity) (gradEnergy_nonneg f)
      linarith
    calc _ ≤ greenCov D ξ ξ * (((2 + C1 * V) + (2 * M + C1 * C2)) * gradEnergy f) :=
          mul_le_mul_of_nonneg_left h4 hG
      _ = _ := by ring

end IGBlueprint.Lib.N22_1PDict
