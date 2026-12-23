import IGBlueprint.Lib.N24_2FinRm
import IGBlueprint.Lib.N24_2FinProjB
import IGBlueprint.Lib.N21_1DiskSewResidual
import IGBlueprint.Lib.N21_3Clopen
import IGBlueprint.Lib.N21_1Final

/-!
# Node 24.2: the survival property of the disk kernel and of a surviving pair

`charAt_disk`, `shift_disk`: the disk kernel has the explicit conditional characters at every stop,
and its characters shift by `lc` along surviving Dirichlet directions.
`core_of_stops` turns the two properties at deterministic times into `Core`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin
open QuantumZipper (zeroSpace)
open IGBlueprint.Lib.RMk (Rec)

/-- The explicit conditional character of the surviving field. -/
def psi (q b C : ℝ) (a : CircleWord) (τ : Radial → ℝ≥0) (φ : DiskTest) (r : Radial) : ℂ :=
  charGaussian (against (r.survivorMean a q b C (τ r)) φ) (greenCov (r.dom (τ r)) φ φ)

theorem harmonic_dir {M : DiskField} {A : Set ℂ} (hA : IsOpen A) (hM : HarmonicDist M A)
    {u : DiskTest} (hu : tsupport u ⊆ A) : M (dirTest u) = 0 := by
  obtain ⟨f, hf, hr⟩ := hM
  have hu' : (u : ℂ → ℝ) ∈ zeroSpace A := ⟨u.contDiff, u.hasCompactSupport, hu⟩
  have h := LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic hA hf (LQGMetric.MarkovZB.zsTest hu') hu
  rw [hr _ ((disk_dirTest_spec u).2.trans hu)]
  simp_rw [(disk_dirTest_spec u).1, N2_2Integrand.negLap_eq (u.contDiff.of_le (by simp))]
  exact h

theorem isOpen_diff_comp {V : Set ℂ} (hV : IsOpen V) (x : ℂ) : IsOpen (V \ connectedComponentIn V x) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hzV, hzC⟩
  refine mem_of_superset ((hV.connectedComponentIn (x := z)).mem_nhds (mem_connectedComponentIn hzV))
    fun y hy => ⟨connectedComponentIn_subset _ _ hy, fun hyC => hzC ?_⟩
  rw [connectedComponentIn_eq hyC, ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hzV

variable {q b C : ℝ} {L : CircleWord → Measure DiskPair} {a : CircleWord} {P : Measure DiskPair}

/-- The Green data of the disk kernel at the stops. -/
theorem green_disk (hq : 0 < q) (ha : a.ordered) (hL : DiskKernels q b C L)
    (hg : ∀ᵐ r ∂radial q (b/Real.sqrt q) a, Gp q (b/Real.sqrt q) a r) :
    ∃ M : Radial → ℝ≥0 → DiskField, ∀ τ : Radial → ℝ≥0, RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ →
      GreenGiven (L a) (readSigma (L a) fun x : DiskPair => x.1.record a (τ x.1)) Prod.snd
        (fun x => M x.1 (τ x.1)) (fun x => x.1.residual (τ x.1)) ∧
      ∀ᵐ x ∂L a, IsOpen (x.1.residual (τ x.1)) ∧ HarmonicDist (M x.1 (τ x.1)) (x.1.residual (τ x.1)) ∧
        x.1.dom (τ x.1) = connectedComponentIn (x.1.residual (τ x.1)) 0 ∧
        Represents (M x.1 (τ x.1)) (x.1.dom (τ x.1)) (x.1.survivorMean a q b C (τ x.1)) := by
  obtain ⟨hcp, -, M, hM, hK⟩ := hL.2 a ha
  have hgK := ae_pair hcp.1 hg
  have hv := ae_pair hcp.1 (((N21_1Final.n21_1 q b C hq).1 a ha).2.2.2.2)
  have hs := ae_pair hcp.1 hM
  refine ⟨M, fun τ hτ => ⟨?_, ?_⟩⟩
  · have h := (hK τ hτ).1
    have hr : (L a).restrict {x : DiskPair | (τ x.1 : ℝ≥0∞) < x.1.life} = L a :=
      Measure.restrict_eq_self_of_ae_mem (hgK.mono fun x hx => by
        show _ < x.1.life; rw [hx.life]; exact ENNReal.coe_lt_top)
    rwa [hr] at h
  · filter_upwards [hgK, hv, hs] with x h1 h2 h3
    have ht : (τ x.1 : ℝ≥0∞) < x.1.life := by rw [h1.life]; exact ENNReal.coe_lt_top
    exact ⟨(radial_residual_open h2.1 ht).1, (h3 _ ht).2.1, (h2.1.2 _ ht).2.2.2.2.2, (h3 _ ht).1⟩

theorem charAt_disk (hq : 0 < q) (ha : a.ordered) (hL : DiskKernels q b C L)
    (hg : ∀ᵐ r ∂radial q (b/Real.sqrt q) a, Gp q (b/Real.sqrt q) a r) {τ : Radial → ℝ≥0}
    (hτ : RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ) (φ : DiskTest) :
    CharAt (L a) a τ φ (psi q b C a τ φ) := by
  obtain ⟨M, hM⟩ := green_disk hq ha hL hg
  obtain ⟨h1, h2⟩ := hM τ hτ
  unfold CharAt
  filter_upwards [h1.2.2 φ, h2] with x h3 h4 hx
  rw [h3, h4.2.2.2 φ hx]
  have h5 : greenCov (x.1.residual (τ x.1)) φ φ = greenCov (x.1.dom (τ x.1)) φ φ := by
    rw [h4.2.2.1] at hx ⊢
    exact N21_3.zeroGFFTestCov_eq_of_isClopen_general h4.1.connectedComponentIn
      (connectedComponentIn_subset _ _) (isOpen_diff_comp h4.1 0)
      fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hx h)
  rw [h5]
  rfl

theorem shift_disk (hq : 0 < q) (ha : a.ordered) (hL : DiskKernels q b C L)
    (hg : ∀ᵐ r ∂radial q (b/Real.sqrt q) a, Gp q (b/Real.sqrt q) a r) {τ : Radial → ℝ≥0}
    (hτ : RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ) :
    ShiftLaw (L a) (readSigma (L a) fun x : DiskPair => x.1.record a (τ x.1)) Prod.snd
      fun x => x.1.dom (τ x.1) := by
  have := hL.1.2 a ha
  obtain ⟨M, hM⟩ := green_disk hq ha hL hg
  obtain ⟨h1, h2⟩ := hM τ hτ
  intro φ ψ E hE hEA
  have hle := N21_3.readSigma_le (L a) fun x : DiskPair => x.1.record a (τ x.1)
  rw [← setIntegral_condExp hle (integrable_test measurable_snd _) hE,
    ← setIntegral_condExp hle (integrable_test measurable_snd _) hE, ← integral_const_mul]
  refine setIntegral_congr_ae (hle _ hE) ?_
  filter_upwards [h1.2.2 (φ + dirTest ψ), h1.2.2 φ, h2, hEA] with x e1 e2 e3 e4 hx
  have hsub : tsupport ψ ⊆ x.1.residual (τ x.1) := (e4 hx).trans (by
    show x.1.dom (τ x.1) ⊆ _
    rw [e3.2.2.1]; exact connectedComponentIn_subset _ _)
  have hAD : (⟨x.1.residual (τ x.1), e3.1⟩ : Window) ≤ dWin := fun z hz => by
    show z ∈ points dWin
    rw [points_diskWin]; exact hz.1
  have h5 := cov_quad hAD hsub φ
  change greenCov (x.1.residual (τ x.1)) _ _ = greenCov (x.1.residual (τ x.1)) _ _ + _ + _ at h5
  rw [e1, e2, h5, map_add, harmonic_dir e3.1 e3.2.1 hsub, add_zero]
  unfold charGaussian lc
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-- The code events at `t` are events of the record at `t`. -/
theorem cod_event {ρ : Measure Radial} (hP : P.map Prod.fst = ρ)
    (hg : ∀ᵐ r ∂ρ, Gp q (b/Real.sqrt q) a r) (t : ℝ≥0) {B : Set RadialCode} (hB : MeasurableSet B) :
    MeasurableSet[readSigma P fun x : DiskPair => x.1.record a t] ((fun x : DiskPair => cod t x.1) ⁻¹' B) := by
  refine mem_readSigma.2 ⟨measurable_cod1 t hB, {z | (recordCode z).2 ∈ B},
    (measurable_snd.comp measurable_recordCode) hB, ?_⟩
  filter_upwards [ae_pair hP hg] with x hx
  show cod t x.1 ∈ B ↔ (recordCode (x.1.record a t)).2 ∈ B
  rw [code_record hx.cset]

/-- **The survival property from the deterministic times.** -/
theorem core_of_stops {K : Measure DiskPair} [IsProbabilityMeasure P] [IsProbabilityMeasure K]
    (hP : P.map Prod.fst = radial q (b/Real.sqrt q) a) (hK : K.map Prod.fst = radial q (b/Real.sqrt q) a)
    (hg : ∀ᵐ r ∂radial q (b/Real.sqrt q) a, Gp q (b/Real.sqrt q) a r)
    (h1 : ∀ (t : ℝ≥0) φ, CharAt P a (fun _ => t) φ (psi q b C a (fun _ => t) φ))
    (h2 : ∀ (t : ℝ≥0) φ, CharAt K a (fun _ => t) φ (psi q b C a (fun _ => t) φ))
    (h3 : ∀ t : ℝ≥0, ShiftLaw P (readSigma P fun x : DiskPair => x.1.record a t) Prod.snd
      fun x => x.1.dom t) : Core q (b/Real.sqrt q) a K P := by
  refine ⟨inferInstance, hP, fun t φ B hB hs => ?_, fun t φ ψ B hB hs => ?_⟩
  · obtain ⟨R, hRm, hR⟩ := exists_rm (τ := fun _ => (t : ℝ≥0)) hg aemeasurable_const
    have hC : MeasurableSet {z : Rec | (recordCode z).2 ∈ B} := (measurable_snd.comp measurable_recordCode) hB
    have he : ∀ᵐ r ∂radial q (b/Real.sqrt q) a, (R r ∈ {z : Rec | (recordCode z).2 ∈ B}) ↔ cod t r ∈ B := by
      filter_upwards [hg, hR] with r e1 e2
      show (recordCode (R r)).2 ∈ B ↔ _
      rw [e2, code_record e1.cset]
    have h4 := char_int hP hK hRm hR (h1 t φ) (h2 t φ) hC (by
      filter_upwards [he, hg] with r e1 e2 hr
      have := hs _ (e1.1 hr)
      rwa [dm_cod e2.cset e2.life] at this)
    have h5 : ∀ {Q : Measure DiskPair}, Q.map Prod.fst = radial q (b/Real.sqrt q) a →
        ∫ x in (fun x : DiskPair => R x.1) ⁻¹' {z : Rec | (recordCode z).2 ∈ B}, cis (x.2 φ) ∂Q =
          ∫ x in (fun x : DiskPair => cod t x.1) ⁻¹' B, cis (x.2 φ) ∂Q := fun hQ =>
      setIntegral_congr_set ((ae_pair hQ he).mono fun x hx => propext hx)
    rw [← h5 hP, ← h5 hK, h4]
  · refine h3 t φ ψ _ (cod_event hP hg t hB) ?_
    filter_upwards [ae_pair hP hg] with x hx hxB
    have := hs _ hxB
    rwa [dm_cod hx.cset hx.life] at this

theorem core_disk (hq : 0 < q) (ha : a.ordered) (hL : DiskKernels q b C L)
    (hg : ∀ᵐ r ∂radial q (b/Real.sqrt q) a, Gp q (b/Real.sqrt q) a r) :
    Core q (b/Real.sqrt q) a (L a) (L a) := by
  have := hL.1.2 a ha
  exact core_of_stops ((hL.2 a ha).1.1) ((hL.2 a ha).1.1) hg
    (fun t φ => charAt_disk hq ha hL hg (recordStop_const t) φ)
    (fun t φ => charAt_disk hq ha hL hg (recordStop_const t) φ)
    fun t => shift_disk hq ha hL hg (recordStop_const t)

theorem harmonic_word (a : CircleWord) (q C : ℝ) : Harmonic D (a.harmonic q C) :=
  N21_1.harmonic_harmonic a q C

/-- **A surviving pair has the survival property relative to the disk kernel.** -/
theorem core_survival (hq : 0 < q) (ha : a.ordered) (hL : DiskKernels q b C L)
    (hg : ∀ᵐ r ∂radial q (b/Real.sqrt q) a, Gp q (b/Real.sqrt q) a r) (hJ : DiskSurvival q b C a P) :
    Core q (b/Real.sqrt q) a (L a) P := by
  have := hL.1.2 a ha
  obtain ⟨h1, h2, -, h4⟩ := hJ
  refine core_of_stops h2.1 ((hL.2 a ha).1.1) hg (fun t φ => (h4 _ (recordStop_const t)).2 φ)
    (fun t φ => charAt_disk hq ha hL hg (recordStop_const t) φ) fun t => ?_
  exact shift_of_proj (N21_3.readSigma_le P _) measurable_snd (harmonic_word a q C)
    (h4 _ (recordStop_const t)).1

end IGBlueprint.Lib.N24_2Fin
