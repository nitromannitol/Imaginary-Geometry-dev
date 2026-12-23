import IGBlueprint.Lib.N79_1FsdCut
import IGBlueprint.Lib.N79_1FgrRoot
import IGBlueprint.Lib.N22_1CutoffPatch
import IGBlueprint.Lib.N21_1DiskHarmonicAE
import IGBlueprint.Lib.N21_2FinTests
import IGBlueprint.Lib.N21_2FinGreen
import IGBlueprint.Lib.N24_1OpeningGeom

/-!
# Node 79.1, `DiskStep`: a function with a logarithmic bound at the centre

`loc_int`: a mean on `A \ {0}` which grows like the logarithm of the distance is integrable at 0. `exists_rep`: with a field on the punctured disc it is given by a field of the disc.
`weak_harm`: if this field kills the Laplacians of the tests in `A`, the mean has no pole at 0.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Fsd

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N24_2Fin
open QuantumZipper QuantumZipper.K3 InteractingSLE.LocalSets
open N30_2AmbientCov (ambientRiesz)

variable {A : Set ℂ} {M : ℂ → ℝ}

theorem ae_ne : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 := by rw [ae_iff]; simp

/-- The logarithmic growth is integrable at the centre. -/
theorem loc_int (hA : IsOpen A) (h0 : (0 : ℂ) ∈ A) (hAD : A ⊆ D) (hM : ContinuousOn M (A \ {0})) (hb : logBound M D (A \ {0})ᶜ) : LocallyIntegrableOn M A := by
  obtain ⟨C, hC, hb⟩ := hb
  have hA' : IsOpen (A \ {0}) := hA.sdiff isClosed_singleton
  intro x hx
  by_cases h : x = 0
  · subst h
    obtain ⟨ρ, hρ, hρA⟩ := Metric.isOpen_iff.1 hA 0 h0
    have hρ2 : 0 < ρ / 2 := by positivity
    have hs : ball (0 : ℂ) (ρ / 2) ⊆ A := (ball_subset_ball (by linarith)).trans hρA
    refine ⟨ball 0 (ρ / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ2), ?_⟩
    have hl : IntegrableOn (fun z : ℂ => C * (1 + |Real.log ‖z‖|)) (ball 0 (ρ / 2)) := by
      have h1 : IntegrableOn (fun z : ℂ => Real.log ‖z‖) (ball 0 (ρ / 2)) :=
        (locallyIntegrable_log_norm.integrableOn_isCompact (isCompact_closedBall (0 : ℂ) (ρ / 2))).mono_set ball_subset_closedBall
      have h2 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (ball 0 (ρ / 2)) := integrableOn_const measure_ball_lt_top.ne
      exact (h2.add h1.abs).const_mul C
    have hr : volume.restrict (ball (0 : ℂ) (ρ / 2) \ {0}) = volume.restrict (ball (0 : ℂ) (ρ / 2)) :=
      Measure.restrict_congr_set (sdiff_null_ae_eq_self (by simp))
    refine hl.mono' ?_ ?_
    · rw [← hr]
      exact (hM.mono (sdiff_subset_sdiff_left hs)).aestronglyMeasurable (isOpen_ball.sdiff isClosed_singleton).measurableSet
    · refine (ae_restrict_iff' measurableSet_ball).2 ?_
      filter_upwards [ae_ne] with z hz hzb
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
      have h1 := hb z ⟨hAD (hs hzb), fun h => h ⟨hs hzb, hz⟩⟩
      have h2 : ‖z‖ ≤ infDist z (A \ {0})ᶜ := by
        refine (le_infDist ⟨0, fun h => h.2 rfl⟩).2 fun y hy => ?_
        by_cases hy0 : y = 0
        · rw [hy0, dist_zero_right]
        · have hyA : y ∉ A := fun h => hy ⟨h, hy0⟩
          have h3 : ρ ≤ ‖y‖ := by
            by_contra h4
            exact hyA (hρA (mem_ball_zero_iff.2 (not_le.1 h4)))
          have h4 := mem_ball_zero_iff.1 hzb
          have h5 := norm_sub_norm_le y z
          rw [dist_eq_norm, norm_sub_rev]; linarith
      rw [Real.norm_eq_abs]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      have h3 : -Real.log (infDist z (A \ {0})ᶜ) ≤ -Real.log ‖z‖ := neg_le_neg (Real.log_le_log hn h2)
      have h4 := max_le (abs_nonneg (Real.log ‖z‖)) (h3.trans (neg_le_abs _))
      linarith
  · have h1 := (hM.locallyIntegrableOn hA'.measurableSet : LocallyIntegrableOn M (A \ {0}) volume) x ⟨hx, h⟩
    have h2 : 𝓝[A \ {0}] x = 𝓝[A] x := by
      rw [hA'.nhdsWithin_eq ⟨hx, h⟩, hA.nhdsWithin_eq hx]
    rwa [h2] at h1

theorem int_test (hM : LocallyIntegrableOn M A) (ψ : DiskTest) (h : tsupport ψ ⊆ A) : IntegrableOn M (tsupport ψ) :=
  hM.integrableOn_compact_subset h ψ.hasCompactSupport

theorem int_mul {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hM : IntegrableOn M (tsupport f)) : Integrable fun z => M z * f z := by
  have h1 : IntegrableOn (fun z => M z * f z) (tsupport f) := by
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
    have h2 : Integrable M (volume.restrict (tsupport f)) := hM
    exact h2.mul_bdd (c := C) hf.aestronglyMeasurable (ae_of_all _ hC)
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h1
  exact subset_tsupport _ fun h => hz (by show M z * f z = 0; rw [h, mul_zero])

/-- **The mean is given by a field of the disc.** -/
theorem exists_rep (hA : IsOpen A) (h0 : (0 : ℂ) ∈ A) (hM : LocallyIntegrableOn M A)
    (hr : ∃ N : Fld punctured, ∀ ψ : Test punctured, tsupport ψ ⊆ A → N ψ = ∫ z, M z * ψ z) : ∃ T : DiskField, Represents T A M := by
  obtain ⟨N, hN⟩ := hr
  obtain ⟨ρ, hρ, hρA⟩ := Metric.isOpen_iff.1 hA 0 h0
  have hr : 0 < ρ / 8 := by positivity
  have hrR : 2 * (ρ / 8) < ρ / 2 := by linarith
  set g : ℂ → ℝ := logCutoff 0 (ρ / 8) (ρ / 2) with hg
  have hgs : smooth g := IGBlueprint.Lib.N21_3.contDiff_logCutoff 0 hr hrR
  have hg0 : (0 : ℂ) ∉ tsupport g := by
    refine notMem_tsupport_iff_eventuallyEq.2 ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) (by positivity : 0 < 2 * (ρ / 8))] with y hy
    rw [mem_ball, dist_eq_norm] at hy
    exact bubbleCutoff_logCutoff_eq_zero 0 hr hrR hy.le
  have hg1 : tsupport (fun z => 1 - g z) ⊆ closedBall 0 (ρ / 2) := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    by_contra h
    rw [mem_closedBall_zero_iff, not_le] at h
    exact hz (by show 1 - g z = 0; rw [hg, bubbleCutoff_logCutoff_eq_one 0 hr hrR (by rw [sub_zero]; exact h.le), sub_self])
  have hg1c : HasCompactSupport fun z => 1 - g z := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hg1
  have hsA : closedBall (0 : ℂ) (ρ / 2) ⊆ A := (closedBall_subset_ball (by linarith)).trans hρA
  have i1 : Integrable fun z => M z * (1 - g z) :=
    int_mul (continuous_const.sub hgs.continuous) hg1c (hM.integrableOn_compact_subset (hg1.trans hsA) hg1c)
  have hw : points dWin ∩ tsupport g ⊆ points punctured := fun z hz => by
    rw [N24_1.points_punctured]
    rw [points_diskWin] at hz
    exact ⟨hz.1, fun h => hg0 (by rw [← show z = 0 from h]; exact hz.2)⟩
  let N' : DiskField := ContinuousLinearMap.comp N (N22_1.cutoff_test_to_window hgs hw)
  refine ⟨regular dWin (fun z => M z * (1 - g z)) + N', fun ψ hψ => ?_⟩
  have e1 : ∀ z, N22_1.cutoff_test_to_window hgs hw ψ z = ψ z * g z := fun z => rfl
  have e2 : tsupport (N22_1.cutoff_test_to_window hgs hw ψ) ⊆ tsupport ψ := tsupport_mul_subset_left
  show regular dWin (fun z => M z * (1 - g z)) ψ + N (N22_1.cutoff_test_to_window hgs hw ψ) = _
  rw [N25_2.regular_apply (i1.locallyIntegrable.locallyIntegrableOn _), hN _ (e2.trans hψ)]
  simp only [e1]
  have j1 : Integrable fun z => M z * (1 - g z) * ψ z := by
    obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
    exact i1.mul_bdd (c := C) ψ.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have j2 : Integrable fun z => M z * (ψ z * g z) :=
    int_mul (ψ.continuous.mul hgs.continuous) ψ.hasCompactSupport.mul_right ((int_test hM ψ hψ).mono_set tsupport_mul_subset_left)
  rw [← integral_add j1 j2]
  exact integral_congr_ae (ae_of_all _ fun z => by show M z * (1 - g z) * ψ z + M z * (ψ z * g z) = M z * ψ z; ring)

/-- **No pole.** -/
theorem weak_harm (hA : IsOpen A) (hAD : A ⊆ D) (hM : Harmonic (A \ {0}) M) {T : DiskField} (hT : Represents T A M)
    (hw : ∀ i : DiskBasisIndex, (diskLocalWindow i : Set ℂ) ⊆ A → ∀ j, T (dirTest (diskLocalTest i j)) = 0) :
    ∃ M' : ℂ → ℝ, Harmonic A M' ∧ Represents T A M' ∧ ∀ z ∈ A, z ≠ 0 → M' z = M z := by
  obtain ⟨M', hM', hr⟩ := disk_harmonicDist_of_localTests hA hAD hw
  refine ⟨M', hM', hr, fun z hz h => ?_⟩
  have hU : IsOpen (A \ {0}) := hA.sdiff isClosed_singleton
  have c1 : ContinuousOn M' (A \ {0}) := (InnerProductSpace.HarmonicOnNhd.continuousOn hM').mono sdiff_subset
  have c2 : ContinuousOn M (A \ {0}) := InnerProductSpace.HarmonicOnNhd.continuousOn hM
  refine N21_2Fin.eqOn_of_tested hU c1 c2 (fun ψ => ?_) ⟨hz, h⟩
  have hle : (⟨A \ {0}, hU⟩ : Window) ≤ dWin := fun z hz => by
    show z ∈ points dWin
    rw [points_diskWin]; exact hAD hz.1
  have hs : tsupport (N2_3R.incl ⟨A \ {0}, hU⟩ dWin ψ) ⊆ A := by
    rw [N21_1Sealed.coe_incl hle]; exact ψ.tsupport_subset.trans sdiff_subset
  have h1 := hr _ hs
  rw [hT _ hs, N21_1Sealed.coe_incl hle] at h1
  exact h1.symm

/-- A point does not change the variance of a test which vanishes near it. -/
theorem cov_punct (hA : IsOpen A) {ψ : DiskTest} (h : (0 : ℂ) ∉ tsupport ψ) : greenCov (A \ {0}) ψ ψ = greenCov A ψ ψ := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (notMem_tsupport_iff_eventuallyEq.1 h)
  exact N21_2Fin.greenCov_congr_of measurableSet_ball hb hb fun μ hμ => N21_2Fin.dualNormSq_puncture hA 0 hε hμ

/-- The variances in a smaller set converge. -/
theorem cov_lim (hA : IsOpen A) (hAD : A ⊆ D) {ψ : DiskTest} {u : ℕ → DiskTest}
    (h : Tendsto (fun n => greenCov (points dWin) (ψ - u n : DiskTest) (ψ - u n : DiskTest)) atTop (𝓝 0)) :
    Tendsto (fun n => greenCov A (u n) (u n)) atTop (𝓝 (greenCov A ψ ψ)) := by
  let V : Window := ⟨A, hA⟩
  have hV : V ≤ dWin := fun z hz => by
    show z ∈ points dWin
    rw [points_diskWin]; exact hAD hz
  have e : ∀ f : DiskTest, greenCov A f f = ‖ambientRiesz V f‖ ^ 2 := fun f => by
    rw [← real_inner_self_eq_norm_sq]; exact N26_1Fin.greenCov_eq diskWin_admissible hV f f
  have h1 : Tendsto (fun n => ‖ambientRiesz V (ψ - u n)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) h
    rw [← e, points_diskWin]
    exact N21_2.disk_greenCov_mono hA hAD _
  have h2 : Tendsto (fun n => ambientRiesz V (ψ - u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := h1.sqrt
    simpa [Real.sqrt_sq] using this
  have h3 : Tendsto (fun n => ambientRiesz V (u n)) atTop (𝓝 (ambientRiesz V ψ)) := by
    have := (tendsto_const_nhds (x := ambientRiesz V ψ)).sub h2
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    have h4 := N26_1Fin.ambientRiesz_add diskWin_admissible hV (ψ - u n) (u n)
    rw [sub_add_cancel] at h4
    rw [h4, add_sub_cancel_left]
  simp only [e]
  exact h3.norm.pow 2

end IGBlueprint.Lib.N79_1Fsd
