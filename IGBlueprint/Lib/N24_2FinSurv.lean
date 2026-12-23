import IGBlueprint.Lib.N24_2FinStop

/-!
# Node 24.2: the countable property gives the survival tests

`survival_of_core`: a pair law with the property `Core` relative to the disk kernel satisfies the
frozen `DiskSurvival` at every record stop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.RMk (Rec)

variable {q b C : ℝ} {L : CircleWord → Measure DiskPair} {a : CircleWord} {P : Measure DiskPair}

theorem dom_zero (W : Angle) : radialDomain W 0 = D := by
  refine Subset.antisymm (fun _ h => RadSew.radialDomain_subset_D h) fun z hz => ?_
  refine ⟨fun _ => z, rfl, fun _ _ => hz, fun u hu => ?_⟩
  have h0 : u = 0 := le_antisymm (by simpa using hu.2) hu.1
  have h1 : Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ) = {0} := by simp
  rw [h1, h0]
  exact HasFDerivWithinAt.of_finite (finite_singleton (0 : ℝ))

/-- A field law is determined by its characters. -/
theorem fld_law_ext {μ ν : Measure DiskField} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ : DiskTest, ∫ k, cis (k φ) ∂μ = ∫ k, cis (k φ) ∂ν) : μ = ν := by
  refine InteractingSLE.RandomTest.ext_of_integral_cexp_rat fun s c => ?_
  simp only [cis_eq'']
  exact h _

theorem Core.snd {K : Measure DiskPair} [IsProbabilityMeasure K] {μ : ℝ} (h : Core q μ a K P) :
    P.map Prod.snd = K.map Prod.snd := by
  have := h.prob
  refine fld_law_ext fun φ => ?_
  rw [integral_map measurable_snd.aemeasurable (measurable_cisf φ).aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable (measurable_cisf φ).aestronglyMeasurable]
  have h1 := h.char 0 φ univ MeasurableSet.univ fun c _ => by
    have : dm ((0 : ℚ≥0) : ℝ≥0) c = D := by
      rw [show ((0 : ℚ≥0) : ℝ≥0) = 0 from by simp]
      exact dom_zero _
    rw [this, ← points_diskWin]
    exact φ.tsupport_subset
  simpa using h1

/-- **The survival tests from the countable property.** -/
theorem survival_of_core (hq : 0 < q) (ha : a.ordered) (hL : DiskKernels q b C L)
    (hg : ∀ᵐ r ∂radial q (b/Real.sqrt q) a, Gp q (b/Real.sqrt q) a r)
    (hc : ∀ᵐ r ∂radial q (b/Real.sqrt q) a, Continuous r.tip)
    (h : Core q (b/Real.sqrt q) a (L a) P) : DiskSurvival q b C a P := by
  have hpP := h.prob
  have hpK := hL.1.2 a ha
  have hK := (hL.2 a ha).1
  refine ⟨hpP, ⟨h.fst, h.snd.trans hK.2⟩, (ae_pair h.fst hg).mono fun x hx => hx.life, fun τ hτ => ?_⟩
  rw [h.fst] at hτ
  obtain ⟨R, hRm, hR⟩ := exists_rm hg hτ.1
  have hRm' : Measurable fun x : DiskPair => R x.1 := hRm.comp measurable_fst
  refine ⟨?_, fun φ => ?_⟩
  · refine proj_of_shift (N21_3.readSigma_le P _) measurable_snd (harmonic_word a q C) (fun K hKc => ?_)
      fun φ ψ E hE hEA => ?_
    · obtain ⟨E, hE, hEs⟩ := exists_surv hg hR hKc
      refine ⟨(fun x : DiskPair => R x.1) ⁻¹' E, ?_, ae_pair h.fst hEs⟩
      rw [sigma_rm h.fst hR]
      exact mem_readSigma.2 ⟨hRm' hE, E, hE, ae_of_all _ fun x => Iff.rfl⟩
    · rw [sigma_rm h.fst hR] at hE
      obtain ⟨-, C', hC', hEC⟩ := mem_readSigma.1 hE
      have h1 : E =ᵐ[P] (fun x : DiskPair => R x.1) ⁻¹' C' := hEC.mono fun x hx => propext hx
      rw [setIntegral_congr_set h1, setIntegral_congr_set h1]
      refine stop_int h.fst h.fst hg hc hτ hRm hR (integrable_test measurable_snd _)
        (integrable_test measurable_snd _) (show IsCompact (tsupport ψ) from ψ.hasCompactSupport)
        (fun t B hB hs => h.lin t φ ψ B hB hs) hC' ?_
      refine ae_path h.fst (p := fun r => R r ∈ C' → tsupport ψ ⊆ r.dom (τ r)) ?_
      filter_upwards [hEA, hEC] with x h2 h3 h4
      exact h2 (h3.2 h4)
  · refine char_transfer h.fst hK.1 hg hRm hR (charAt_disk hq ha hL hg hτ φ) fun C' hC' hs => ?_
    have := stop_int h.fst hK.1 hg hc hτ hRm hR (integrable_test measurable_snd φ)
      (integrable_test measurable_snd φ) (k₀ := 1) (show IsCompact (tsupport φ) from φ.hasCompactSupport)
      (fun t B hB hs => by rw [one_mul]; exact h.char t φ B hB hs) hC' hs
    rwa [one_mul] at this

end IGBlueprint.Lib.N24_2Fin
