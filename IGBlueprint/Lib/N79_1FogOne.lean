import IGBlueprint.Lib.N79_1FogFib
import IGBlueprint.Lib.N27_4FiberBridge
import IGBlueprint.Lib.N21_1SurvivorPath

/-!
# Node 79.1, second line: from the conditional laws to the disk kernel

`tests_one`: conditional laws with the tests `Cg` give `TestsAt` for one pair. `snd_one`: the law of the field, from the
tests at the time 0. `fibre_law`: a pair of a gap and a disk pair with the joint tests has the disk kernel over almost every gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fog

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.RMk (Rec)

variable {q C : ℝ} {a : CircleWord} {M : Measure DiskPair} {t : ℝ≥0}

/-- The record and the code of the past carry the same events. -/
theorem sigma_record (hW : ∀ᵐ y ∂M, y.1 ∈ N21_3.Cset ∧ y.1.life = ⊤) :
    readSigma M (fun x : DiskPair => x.1.record a t) = readSigma M fun x : DiskPair => cod t x.1 := by
  refine MeasurableSpace.ext fun A => ?_
  rw [mem_readSigma, mem_readSigma]
  refine and_congr_right fun _ => ⟨fun ⟨B, hB, h⟩ => ?_, fun ⟨B, hB, h⟩ => ?_⟩
  · refine ⟨{c | decodeRecordCode a (t, c) ∈ B}, ((measurable_decodeRecordCode a).comp measurable_prodMk_left) hB, ?_⟩
    filter_upwards [h, hW] with x h1 h2
    have e : (t, cod t x.1) = recordCode (x.1.record a t) := Prod.ext rfl (code_record h2.1 a t).symm
    show _ ↔ decodeRecordCode a (t, cod t x.1) ∈ B
    rw [h1, e, decodeRecordCode_record h2.1]
  · refine ⟨{z : Rec | (recordCode z).2 ∈ B}, (measurable_snd.comp measurable_recordCode) hB, ?_⟩
    filter_upwards [h, hW] with x h1 h2
    show _ ↔ (recordCode (x.1.record a t)).2 ∈ B
    rw [h1, code_record h2.1]

theorem harmonic_zero : Harmonic D (0 : ℂ → ℝ) := fun _ _ => InnerProductSpace.harmonicAt_const 0

theorem tests_one [IsProbabilityMeasure M] (hW : ∀ᵐ y ∂M, y.1 ∈ N21_3.Cset ∧ y.1.life = ⊤)
    {k : Kernel RadialCode DiskField} [IsMarkovKernel k] (hk : GivenL M (fun y => cod t y.1) Prod.snd k)
    (hc : ∀ᵐ y ∂M, Cg (y.1.dom t) (y.1.survivorMean a q 0 C t) (k (cod t y.1))) : TestsAt q C a M t := by
  unfold TestsAt
  rw [sigma_record (a := a) (t := t) hW]
  refine ⟨proj_of_shift (N21_3.readSigma_le M _) measurable_snd harmonic_zero (fun K hKc => ?_)
    fun φ ψ E hE hEA => ?_, fun φ => ?_⟩
  · refine ⟨(fun x : DiskPair => cod t x.1) ⁻¹' {c | K ⊆ dm t c}, mem_readSigma.2
      ⟨measurable_cod1 t (measurableSet_dm t hKc), _, measurableSet_dm t hKc, ae_of_all _ fun _ => Iff.rfl⟩, ?_⟩
    filter_upwards [hW] with x hx
    show K ⊆ dm t (cod t x.1) ↔ _
    rw [dm_cod hx.1 hx.2]
  · obtain ⟨hE1, B, hB, hEB⟩ := mem_readSigma.1 hE
    have h1 : E =ᵐ[M] (fun x : DiskPair => cod t x.1) ⁻¹' B := hEB.mono fun x hx => propext hx
    have h2 : ∀ χ : DiskTest, ∫ x in E, cis (x.2 χ) ∂M = ∫ x in E, ∫ h, cis (h χ) ∂k (cod t x.1) ∂M := fun χ => by
      rw [setIntegral_congr_set h1, setIntegral_congr_set h1]
      exact hk.setIntegral (f := fun x => cis (x.2 χ)) ((measurable_cisf χ).comp measurable_snd)
        (fun _ => (N22_1Fin.norm_cis _).le) hB
    rw [h2, h2, ← integral_const_mul]
    refine setIntegral_congr_ae hE1 ?_
    filter_upwards [hc, hEA] with x h3 h4 hx
    exact h3.2 φ ψ (h4 hx)
  · filter_upwards [N22_1.condExp_readSigma_given_ae hk.given (measurable_cisf φ) fun _ => (N22_1Fin.norm_cis _).le, hc]
      with x h1 h2 hx
    exact h1.trans (h2.1 φ hx)

theorem mean_zero (hq : 0 < q) {x : DiskPair} (h : Marked x.1 a) {z : ℂ} (hz : z ∈ D) :
    x.1.survivorMean a q 0 C 0 z = a.harmonic q C z := by
  have hd : D ⊆ radialDomain x.1.W 0 := by rw [dom_zero]
  have hB : drv q a 0 x = 0 := by
    have hV : ∀ i : a.Idx, x.1.V i.val 0 - a.v i = 0 := fun i => by
      rw [((h.2.2.2 0).2.2 i).2]; simp [cotInt]
    simp only [drv, hV, h.2.2.1, mul_zero, Finset.sum_const_zero, sub_self, zero_div, add_zero]
  have := IGBlueprint.Lib.N21_1Survivor.survivorMean_zero (C := C) (b := 0) hB (h.solves hq) hd ⟨z, hz⟩
  simpa using this

/-- The law of the field, from the tests at the time 0. -/
theorem snd_one (hq : 0 < q) [IsProbabilityMeasure M] (hc : ∀ᵐ x ∂M, Marked x.1 a) (h0 : TestsAt q C a M 0) :
    M.map Prod.snd = gffLaw dWin (a.harmonic q C) := by
  have hm : LocallyIntegrableOn (a.harmonic q C) (points dWin) := by
    rw [points_diskWin]
    exact (harmonic_word a q C).continuousOn.locallyIntegrableOn RadGen.isOpen_D.measurableSet
  have := N25_2.isProbabilityMeasure_gffLaw diskWin_admissible hm
  refine fld_law_ext fun φ => ?_
  rw [integral_map measurable_snd.aemeasurable (measurable_cisf φ).aestronglyMeasurable,
    N27_4.integral_cis_gffLaw diskWin_admissible hm φ,
    ← integral_condExp (N21_3.readSigma_le M fun x : DiskPair => x.1.record a 0)]
  have hφ : tsupport φ ⊆ D := by rw [← points_diskWin]; exact φ.tsupport_subset
  refine (integral_congr_ae (g := fun _ => charGaussian (∫ z, a.harmonic q C z * φ z) (greenCov (points dWin) φ φ)) ?_).trans
    (by simp)
  filter_upwards [h0.2 φ, hc] with x h1 h2
  have hd : x.1.dom 0 = D := dom_zero _
  rw [h1 (by rw [hd]; exact hφ), hd, points_diskWin]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ D
  · show _ * _ = _ * _
    rw [mean_zero hq h2 hz]
  · show _ * _ = _ * _
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (hφ h), mul_zero, mul_zero]

/-- **The disk kernel over almost every gap.** -/
theorem fibre_law (hq : 0 < q) {a : ℝ → CircleWord} {ν : Measure ℝ} [IsProbabilityMeasure ν] {κ : Kernel ℝ DiskPair}
    [IsMarkovKernel κ] (ha : ∀ᵐ x ∂ν, (a x).legal) (hm : ∀ᵐ x ∂(ν ⊗ₘ κ), Marked x.2.1 (a x.1))
    (hj : ∀ m n : ℕ, JointAt q C a (ν ⊗ₘ κ) ((m : ℝ≥0) / (n + 1))) : ∀ᵐ x ∂ν, κ x = diskK q 0 C (a x) := by
  have hW : ∀ᵐ x ∂(ν ⊗ₘ κ), x.2.1 ∈ N21_3.Cset ∧ x.2.1.life = ⊤ := hm.mono fun x hx => ⟨⟨hx.1.1, hx.1.2.1⟩, hx.2.1⟩
  have key : ∀ m n : ℕ, ∀ᵐ z ∂ν, TestsAt q C (a z) (κ z) ((m : ℝ≥0) / (n + 1)) := fun m n => by
    set t : ℝ≥0 := (m : ℝ≥0) / (n + 1)
    obtain ⟨K, hKm, hK⟩ := exists_givenL (P := ν ⊗ₘ κ) (measurable_seen t)
      (measurable_snd.snd : Measurable fun x : ℝ × DiskPair => x.2.2)
    filter_upwards [fibers_of_givenL (F := fun y : DiskPair => cod t y.1) (G := Prod.snd) (measurable_cod1 t) measurable_snd hK,
      Measure.ae_ae_of_ae_compProd (cond_joint hW (hj m n) hK), Measure.ae_ae_of_ae_compProd hW] with z h1 h2 h3
    exact tests_one h3 h1 h2
  filter_upwards [ha, Measure.ae_ae_of_ae_compProd hm, ae_all_iff.2 fun m => ae_all_iff.2 (key m)] with z h1 h2 h3
  refine pair_law hq h1 (κ z) (snd_one hq h2 ?_) h2 h3
  have := h3 0 0
  simpa using this

end IGBlueprint.Lib.N79_1Fog
