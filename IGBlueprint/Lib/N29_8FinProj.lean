import IGBlueprint.Lib.N29_8FinCov
import IGBlueprint.Lib.N24_1FinMem

/-!
# Node 29.8: projection identities at clock times

`Fib.proj_at`: over an event known at a stopping time of the clock on which an open set survives, the Dirichlet
directions of that set enter the characters of the field with their own Gaussian factor.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart
open InteractingSLE.LocalSets (lapTest covVec_lapTest)
open LQGMetric.MarkovZB (zsSub zsTest)
open QuantumZipper (zeroSpace)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {J : ℚ → MeasurableSpace Ω}
  {I : Ω → Set ℝ} {Z : Ω → ℝ → ℂ} {f : Ω → HField} {q b : ℝ} {w : Word} {W : Ω → ℝ≥0 → ℝ} {M : ℚ → Ω → HField}

theorem cis_eq (x : ℝ) : Complex.exp (Complex.I * (x : ℂ)) = cis x := by unfold cis; rw [mul_comm]

theorem lap_eq {V : Window} (hV : (V : Set ℂ) ⊆ H) (g : zsSub (V : Set ℂ)) :
    (lapTest V g : ℂ → ℝ) = negLap g.1 := funext (N24_1Fin.negLap_of_mem hV g)

/-- A distribution harmonic on `A` does not see the Dirichlet directions of `A`. -/
theorem harm_lap {m : HField} {A : Set ℂ} (hA : IsOpen A) (hm : HarmonicDist m A) {V : Window}
    (hV : (V : Set ℂ) ⊆ H) (hVA : (V : Set ℂ) ⊆ A) (g : zsSub (V : Set ℂ)) : m (lapTest V g) = 0 := by
  obtain ⟨u, hu, hr⟩ := hm
  have hg : tsupport g.1 ⊆ A := g.2.2.2.trans hVA
  have h := LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic hA hu (zsTest g.2) hg
  have hs : tsupport (lapTest V g : ℂ → ℝ) ⊆ A := by
    rw [InteractingSLE.LocalSets.coe_lapTest (show V ≤ upperHalfPlaneOpens from hV)]
    exact (LQGMetric.MarkovHarm.tsupport_cmTest_subset g.2).trans hg
  rw [hr _ hs, InteractingSLE.LocalSets.coe_lapTest (show V ≤ upperHalfPlaneOpens from hV)]
  exact h

/-- The Gaussian factor of a direction. -/
theorem factor_eq {V : Window} (hV : (V : Set ℂ) ⊆ H) (g : zsSub (V : Set ℂ)) (Ξ : HTest) :
    projFactor V g Ξ = Complex.exp (((-(1 / 2) * (∫ z, g.1 z * lapTest V g z) - ∫ z, g.1 z * Ξ z : ℝ) : ℂ)) := by
  unfold projFactor
  rw [N24_1Fin.inner_grad_cov hV g Ξ, ← N24_1Fin.inner_grad_cov hV g (lapTest V g),
    show QuantumZipper.Thm11Asm.covVec (V : Set ℂ) (lapTest V g) = QuantumZipper.K3.gradFeat (V : Set ℂ) g.1 from
      covVec_lapTest (show V ≤ upperHalfPlaneOpens from hV) V.isOpen hV subset_rfl g, real_inner_self_eq_norm_sq]

theorem cg_factor {A : Set ℂ} (hA : IsOpen A) (hAH : A ⊆ H) {m : HField} (hm : HarmonicDist m A) {V : Window}
    (hV : (V : Set ℂ) ⊆ H) (hVA : (V : Set ℂ) ⊆ A) (g : zsSub (V : Set ℂ)) (Ξ : HTest) :
    charGaussian (m (lapTest V g + Ξ)) (greenCov A (lapTest V g + Ξ : HTest) (lapTest V g + Ξ : HTest)) =
      projFactor V g Ξ * charGaussian (m Ξ) (greenCov A Ξ Ξ) := by
  have h1 : (⟨A, hA⟩ : Window) ≤ hWin := hAH
  have hz : g.1 ∈ zeroSpace ((⟨A, hA⟩ : Window) : Set ℂ) := ⟨g.2.1, g.2.2.1, g.2.2.2.trans hVA⟩
  have h2 := N26_1Fin.greenCov_quad adm h1 1 (lapTest V g) Ξ
  have h3 : ∀ φ : HTest, greenCov A (lapTest V g) φ = ∫ z, g.1 z * φ z := fun φ => by
    rw [lap_eq hV g]; exact N26_1Fin.greenCov_lap adm h1 hz φ
  rw [one_smul] at h2
  change greenCov A _ _ = 1 ^ 2 * greenCov A _ _ + 2 * 1 * greenCov A _ _ + greenCov A _ _ at h2
  rw [h2, h3, h3, map_add, harm_lap hA hm hV hVA g, zero_add, factor_eq hV]
  unfold charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

section
variable (h : Fib P J I Z f q w b W M) [IsProbabilityMeasure P]
include h

/-- **The projection identity at a rational ray time.** -/
theorem Fib.proj_t (t : ℚ) {V : Window} (hV : (V : Set ℂ) ⊆ H) (g : zsSub (V : Set ℂ)) (Ξ : HTest) {D : Set Ω}
    (hD : MeasurableSet[J t] D) (hs : ∀ ω ∈ D, (t : ℝ) ∈ I ω ∧ Z ω t ∈ H ∧
      (V : Set ℂ) ⊆ (pth I Z ω).exterior (ckt I Z t ω)) :
    ∫ ω in D, cis (f ω (lapTest V g + Ξ)) ∂P = projFactor V g Ξ * ∫ ω in D, cis (f ω Ξ) ∂P := by
  have hY : ∀ φ : HTest, Integrable (fun ω => cis (f ω φ)) P := fun φ =>
    Integrable.of_bound (cisf_meas h.fm φ).aestronglyMeasurable 1 (ae_of_all _ fun ω => (norm_cis _).le)
  have hharm := h.harm t
  have hval := h.val
  obtain ⟨J', hJ1, hle, hlaw⟩ := h.law t
  have hD := hJ1 _ hD
  rw [← setIntegral_condExp hle (hY _) hD, ← setIntegral_condExp hle (hY _) hD, ← integral_const_mul]
  refine setIntegral_congr_ae (hle _ hD) ?_
  filter_upwards [hlaw (lapTest V g + Ξ), hlaw Ξ, hharm] with ω h1 h2 h3 h4
  obtain ⟨h5, h6, h7⟩ := hs ω h4
  have ha := hval ω
  have hO : IsOpen (H \ (pth I Z ω).track (ckt I Z t ω)) :=
    QuantumZipper.isOpen_H.sdiff (N29_3.isCompact_image ha.1 _).isClosed
  rw [h1 h5 h6, h2 h5 h6]
  exact cg_factor hO sdiff_subset (h3 h5 h6) hV (h7.trans (ext_clopen ha _).1) g Ξ

/-- **The projection identity at a stopping time of the clock.** -/
theorem Fib.proj_at {T : Ω → ℝ≥0} (hT : ST (obsF h.obs) T) {S : Set Ω} (hS : MeasurableSet[hT.measurableSpace] S)
    {V : Window} {K : Set ℂ} (hK : IsCompact K) (hVK : (V : Set ℂ) ⊆ K) (hKH : K ⊆ H) (g : zsSub (V : Set ℂ)) (Ξ : HTest)
    (hs : ∀ ω ∈ S, K ⊆ (pth I Z ω).exterior (T ω)) :
    ∫ ω in S, cis (f ω (lapTest V g + Ξ)) ∂P = projFactor V g Ξ * ∫ ω in S, cis (f ω Ξ) ∂P := by
  set c := projFactor V g Ξ with hc
  have hY : ∀ φ : HTest, Integrable (fun ω => cis (f ω φ)) P := fun φ =>
    Integrable.of_bound (cisf_meas h.fm φ).aestronglyMeasurable 1 (ae_of_all _ fun ω => (norm_cis _).le)
  set Y : Ω → ℂ := fun ω => cis (f ω (lapTest V g + Ξ)) - c * cis (f ω Ξ) with hYd
  have hYi : Integrable Y P := (hY _).sub ((hY _).const_mul c)
  have key : ∫ ω in S, Y ω ∂P = ∫ ω in S, (0 : ℂ) ∂P := by
    refine pass h.obs (stp_of_st h.obs hT) (past_of_st h.obs hT hS) (A := fun ω s => K ⊆ (pth I Z ω).exterior s)
      (R := fun _ _ => 0) (K := 1 + ‖c‖) (fun t => surv_meas h.obs t hK) hYi.aestronglyMeasurable (fun ω => ?_)
      (fun t => aestronglyMeasurable_const) (fun ω s _ => by rw [norm_zero]; positivity) (fun ω hω => ?_)
      (fun ω _ => tendsto_const_nhds) fun t D hD hDs => ?_
    · refine (norm_sub_le _ _).trans (add_le_add (norm_cis _).le ?_)
      rw [norm_mul, norm_cis, mul_one]
    · exact comp_right (h.dr ω _) hK (hs ω hω)
    · rw [integral_zero, hYd]
      rw [integral_sub (hY _).integrableOn ((hY _).const_mul c).integrableOn, integral_const_mul, sub_eq_zero]
      exact h.proj_t t (hVK.trans hKH) g Ξ hD fun ω hω => by
        obtain ⟨h1, h2, h3⟩ := hDs ω hω
        exact ⟨h1, h2, hVK.trans h3⟩
  rw [integral_zero, hYd] at key
  rwa [integral_sub (hY _).integrableOn ((hY _).const_mul c).integrableOn, integral_const_mul, sub_eq_zero] at key

end

end IGBlueprint.Lib.N29_8Fin
