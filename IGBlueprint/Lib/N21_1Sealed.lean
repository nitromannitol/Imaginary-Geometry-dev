import IGBlueprint.Lib.N21_1SealedTime
import IGBlueprint.Lib.N21_1SealedTest
import IGBlueprint.Lib.N21_1SealedSum
import IGBlueprint.Lib.N21_1SurvivorMeas
import IGBlueprint.Lib.N21_1PartsTerminal

/-!
# Node 21.1, Fact 4: the pathwise properties of a simultaneous mean

`main` proves `SurvivorMean q b C → SealedMeans q b C`: almost surely, for all times before the
lifetime and all tests at once, the mean is the explicit survivor mean on the active component, is
harmonic off the trace, and does not change on components already sealed.

For one test and one time each property compares two limits in measure of the same block-average sums
(`ae_survivor`, `ae_initial`, `ae_frozen`). When the integrand vanishes the sums are zero, or
eventually constant, along the path itself, so no locality of the stochastic integral is needed.
Countably many tests and times then suffice, because the mean is a distribution at each time
and is continuous in time against each test (`sealedMeans_of_countable`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Sealed

open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N21_1Parts IGBlueprint.Lib.N21_1Survivor
open IGBlueprint.Lib.RadSew (contW radialDomain_subset_D)
open IGBlueprint.Lib.N2_3R (incl)

theorem recordStop_const (ν : Measure Radial) (t : ℝ≥0) :
    RecordStop ν Radial.past (fun _ => t) :=
  ⟨aemeasurable_const, fun s => ⟨{_r | t ≤ s}, @MeasurableSet.const _ (_) (t ≤ s),
    ae_of_all _ fun _ => Iff.rfl⟩⟩

section FixedTest

variable {q b C : ℝ} {a : CircleWord} {M : Radial → ℝ≥0 → DiskField}

theorem measurableSet_live (t : ℝ≥0) : MeasurableSet {r : Radial | (t:ℝ≥0∞) < r.life} :=
  measurableSet_lt measurable_const IGBlueprint.Lib.OneUnique.measurable_life

/-- One test and one time: the mean is the explicit one while the test survives. -/
theorem ae_survivor (hq : 0 < q) (ha : a.ordered) (hk : ¬a.killed) (hS : SurvivorMean q b C)
    (hM : MeanPath q b C a M) (φ : DiskTest) (t : ℝ≥0) :
    ∀ᵐ r ∂radial q (b/Real.sqrt q) a, (t:ℝ≥0∞) < r.life ∧ tsupport φ ⊆ r.dom t →
      M r t φ = against (r.survivorMean a q b C t) φ := by
  have hcont : ∀ᵐ r ∂radial q (b/Real.sqrt q) a, r ∈ IGBlueprint.Lib.RadTransfer.Cont :=
    (ae_cont_termRead hq ha 0).mono fun _ h => h.1
  have hsub : {r : Radial | (t:ℝ≥0∞) < r.life ∧ tsupport φ ⊆ r.dom t} ⊆
      {r : Radial | (t:ℝ≥0∞) < r.life} := fun _ hr => hr.1
  have h := tendstoInMeasure_ae_unique (hS a ha hk φ t) (tendstoInMeasure_restrict_mono hsub
    (hM.2.2 (fun _ => t) (recordStop_const _ t) φ))
  refine (ae_restrict_iff'₀ (nullMeasurableSet_survive hcont t φ.hasCompactSupport)).1 ?_
  filter_upwards [h] with r hr
  linarith

/-- One test and one time: the mean is the initial one if the integrand vanished so far. -/
theorem ae_initial (hM : MeanPath q b C a M) (φ : DiskTest) (t : ℝ≥0) :
    ∀ᵐ r ∂radial q (b/Real.sqrt q) a, (t:ℝ≥0∞) < r.life →
      (∀ u ≤ t, against (r.poisson u) φ = 0) → M r t φ = against (a.harmonic q C) φ := by
  have h0 : TendstoInMeasure ((radial q (b/Real.sqrt q) a).restrict {r | (t:ℝ≥0∞) < r.life})
      (fun (_ : ℕ) (_ : Radial) => (0:ℝ)) atTop (fun _ => 0) := fun ε hε => by
    simp [not_le.2 hε]
  have h := ae_eq_of_eventually_eq h0 (hM.2.2 (fun _ => t) (recordStop_const _ t) φ)
  filter_upwards [(ae_restrict_iff' (measurableSet_live t)).1 h] with r hr hl hz
  have := hr hl (Eventually.of_forall fun n => (predictableSum_eq_zero _ n hz).symm)
  linarith

/-- One test and two times: the mean does not change while the integrand vanishes. -/
theorem ae_frozen (hM : MeanPath q b C a M) (φ : DiskTest) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ r ∂radial q (b/Real.sqrt q) a, (t:ℝ≥0∞) < r.life →
      (∃ s₀ < s, ∀ u, s₀ ≤ u → against (r.poisson u) φ = 0) → M r s φ = M r t φ := by
  have hsub : {r : Radial | (t:ℝ≥0∞) < r.life} ⊆ {r : Radial | (s:ℝ≥0∞) < r.life} :=
    fun r hr => lt_of_le_of_lt (ENNReal.coe_le_coe.2 hst) hr
  have h1 := tendstoInMeasure_restrict_mono hsub
    (hM.2.2 (fun _ => s) (recordStop_const _ s) φ)
  have h := ae_eq_of_eventually_eq h1 (hM.2.2 (fun _ => t) (recordStop_const _ t) φ)
  filter_upwards [(ae_restrict_iff' (measurableSet_live t)).1 h] with r hr hl hz
  obtain ⟨s₀, hs₀, hz⟩ := hz
  have := hr hl (predictableSum_eventually_eq _ hs₀ hst hz)
  linarith

end FixedTest

/-! ### All tests and all times -/

theorem exists_seq_below {S : Set ℝ≥0} (hS : Dense S) (h0 : 0 ∈ S) (t : ℝ≥0) :
    ∃ u : ℕ → ℝ≥0, (∀ k, u k ∈ S ∧ u k ≤ t) ∧ Tendsto u atTop (𝓝 t) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht
  · exact ⟨fun _ => 0, fun _ => ⟨h0, le_rfl⟩, tendsto_const_nhds⟩
  · obtain ⟨u, -, hu, hlim⟩ := hS.exists_seq_strictMono_tendsto_of_lt ht
    exact ⟨u, fun k => ⟨(hu k).2, (hu k).1.2.le⟩, hlim⟩

/-- Along one path, the three properties for countably many tests and times give them for all. -/
theorem sealedMeans_of_countable {q b C : ℝ} {a : CircleWord} {r : Radial} {M : ℝ≥0 → DiskField}
    (hc : r ∈ IGBlueprint.Lib.RadTransfer.Cont) (hv : r.valid)
    (hMc : ∀ φ : DiskTest, Continuous fun t => M t φ) {S : Set ℝ≥0} (hS : Dense S) (h0 : 0 ∈ S)
    (h1 : ∀ i, ∀ t ∈ S, (t:ℝ≥0∞) < r.life ∧ tsupport (tst i) ⊆ r.dom t →
      M t (tst i) = against (r.survivorMean a q b C t) (tst i))
    (h2 : ∀ i, ∀ t ∈ S, (t:ℝ≥0∞) < r.life → (∀ u ≤ t, against (r.poisson u) (dirTest (tst i)) = 0) →
      M t (dirTest (tst i)) = against (a.harmonic q C) (dirTest (tst i)))
    (h3 : ∀ i, ∀ s ∈ S, ∀ t ∈ S, s ≤ t → (t:ℝ≥0∞) < r.life →
      (∃ s₀ < s, ∀ u, s₀ ≤ u → against (r.poisson u) (tst i) = 0) → M s (tst i) = M t (tst i)) :
    r.sealedMeans a q b C M := by
  have hle {U : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ D) : (⟨U, hU⟩ : Window) ≤ dWin := by
    change U ⊆ points dWin; rw [points_diskWin]; exact hUD
  intro t ht
  have hlife {s : ℝ≥0} (hs : s ≤ t) : (s:ℝ≥0∞) < r.life := (ENNReal.coe_le_coe.2 hs).trans_lt ht
  refine ⟨fun φ hφ => ?_, ?_, fun s hst φ hφ => ?_⟩
  · -- the active component
    obtain ⟨u, hu, hlim⟩ := exists_seq_below hS h0 t
    have key (k : ℕ) : M (u k) φ = against (r.survivorMean a q b C (u k)) φ := by
      have hUo : IsOpen (r.dom (u k)) := RadGen.isOpen_radialDomain (contW hc.1 _)
      let U : Window := ⟨r.dom (u k), hUo⟩
      have hUD : U ≤ dWin := hle hUo fun _ h => radialDomain_subset_D h
      have hg : LocallyIntegrableOn (r.survivorMean a q b C (u k)) (points U) :=
        (survivorMean_harmonic r hc.1 a q b C (u k)).continuousOn.locallyIntegrableOn hUo.measurableSet
      obtain ⟨ψ, rfl⟩ := exists_incl hUD φ (hφ.trans (dom_mono (hu k).2))
      have hreg (χ : Test U) : regular U (r.survivorMean a q b C (u k)) χ =
          against (r.survivorMean a q b C (u k)) (incl U dWin χ) := by
        rw [IGBlueprint.Lib.N25_2.regular_apply hg, coe_incl hUD]; rfl
      rw [← hreg]
      refine eq_of_tst hUD (f := fun χ => M (u k) (incl U dWin χ))
        ((M (u k)).continuous.comp (incl U dWin).continuous)
        (regular U (r.survivorMean a q b C (u k))).continuous (fun i χ hi => ?_) ψ
      have e := h1 i (u k) (hu k).1 ⟨hlife (hu k).2, by rw [hi]; exact tsupport_incl hUD χ⟩
      rw [hi] at e
      exact e.trans (hreg χ).symm
    have hR : Tendsto (fun k => ((u k:ℝ≥0):ℝ)) atTop (𝓝[Icc 0 (t:ℝ)] (t:ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(NNReal.continuous_coe.tendsto t).comp hlim,
        Eventually.of_forall fun k => ⟨(u k).2, NNReal.coe_le_coe.2 (hu k).2⟩⟩
    have hl := ((survivorMean_tested_continuousOn (a := a) (q := q) (b := b) (C := C) hc φ hφ
      (t:ℝ) (right_mem_Icc.2 t.2)).tendsto).comp hR
    simp only [Function.comp_def, Real.toNNReal_coe, ← key] at hl
    exact tendsto_nhds_unique (((hMc φ).tendsto t).comp hlim) hl
  · -- harmonicity off the trace
    have hUo := (radial_residual_open hv ht).1
    have hUD : (⟨r.residual t, hUo⟩ : Window) ≤ dWin := hle hUo fun _ h => h.1
    refine disk_harmonicDist_of_weak hUo (fun _ h => h.1) fun φ hφ => ?_
    obtain ⟨u, hu, hlim⟩ := exists_seq_below hS h0 t
    refine tendsto_nhds_unique (((hMc (dirTest φ)).tendsto t).comp hlim)
      (tendsto_const_nhds.congr fun k => ?_)
    obtain ⟨ψ, rfl⟩ := exists_incl hUD φ hφ
    have := eq_of_tst hUD (f := fun χ => M (u k) (dirCLM (incl _ dWin χ))) (g := fun _ => 0)
      ((M (u k)).continuous.comp (dirCLM.continuous.comp (incl _ dWin).continuous)) continuous_const
      (fun i χ hi => by
        rw [← hi, dirCLM_apply, h2 i (u k) (hu k).1 (hlife (hu k).2) fun v hv' =>
          radial_poisson_dirTest_zero_before hc.1 hv (hv'.trans (hu k).2) ht _
            (by rw [hi]; exact tsupport_incl hUD χ)]
        exact against_dirTest_zero (IGBlueprint.Lib.N21_1.harmonic_harmonic a q C) _) ψ
    rw [dirCLM_apply] at this
    exact this.symm
  · -- sealed components
    have hs := hlife hst.le
    have hUo := (radial_residual_open hv hs).2.1
    have hUD : (⟨r.residual s \ r.dom s, hUo⟩ : Window) ≤ dWin := hle hUo fun _ h => h.1.1
    have key : ∀ s' ∈ S, ∀ t' ∈ S, s < s' → s' ≤ t' → t' ≤ t → M s' φ = M t' φ := by
      intro s' hs' t' ht' h1' h2' h3'
      obtain ⟨ψ, rfl⟩ := exists_incl hUD φ hφ
      refine eq_of_tst hUD (f := fun χ => M s' (incl _ dWin χ)) (g := fun χ => M t' (incl _ dWin χ))
        ((M s').continuous.comp (incl _ dWin).continuous)
        ((M t').continuous.comp (incl _ dWin).continuous) (fun i χ hi => ?_) ψ
      rw [← hi]
      exact h3 i s' hs' t' ht' h2' (hlife h3') ⟨s, h1', fun u hu =>
        radial_poisson_sealed_zero hu _ (by rw [hi]; exact tsupport_incl hUD χ)⟩
    have key2 : ∀ s' ∈ S, s < s' → s' < t → M s' φ = M t φ := by
      intro s' hs' h1' h2'
      obtain ⟨v, -, hv', hlim⟩ := hS.exists_seq_strictMono_tendsto_of_lt h2'
      exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k =>
        key s' hs' (v k) (hv' k).2 h1' (hv' k).1.1.le (hv' k).1.2.le) (((hMc φ).tendsto t).comp hlim)
    obtain ⟨u, -, hu, hlim⟩ := hS.exists_seq_strictAnti_tendsto_of_lt hst
    exact tendsto_nhds_unique (((hMc φ).tendsto s).comp hlim) (tendsto_const_nhds.congr fun k =>
      (key2 (u k) (hu k).2 (hu k).1.1 (hu k).1.2).symm)

/-- **Fact 4 of node 21.1.** -/
theorem main (q b C : ℝ) (hq : 0 < q) : SurvivorMean q b C → SealedMeans q b C := by
  intro hS a ha hk M hM
  obtain ⟨S₀, hS₀c, hS₀⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hSc : (insert 0 S₀).Countable := hS₀c.insert 0
  have hSd : Dense (insert 0 S₀) := hS₀.mono (subset_insert _ _)
  have h1 := ae_all_iff.2 fun i => (ae_ball_iff hSc).2 fun t _ => ae_survivor hq ha hk hS hM (tst i) t
  have h2 := ae_all_iff.2 fun i => (ae_ball_iff hSc).2 fun t _ => ae_initial hM (dirTest (tst i)) t
  have h3 := ae_all_iff.2 fun i => (ae_ball_iff hSc).2 fun s _ => (ae_ball_iff hSc).2 fun t _ =>
    ae_all_iff.2 fun hst : s ≤ t => ae_frozen hM (tst i) hst
  filter_upwards [ae_cont_termRead hq ha 0, ae_radial_valid_all hq ha, hM.2.1, h1, h2, h3]
    with r hc hv hMc h1 h2 h3
  exact sealedMeans_of_countable hc.1 hv.1 hMc hSd (mem_insert _ _) h1 h2 h3

end IGBlueprint.Lib.N21_1Sealed
