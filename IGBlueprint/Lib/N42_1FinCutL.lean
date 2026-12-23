import IGBlueprint.Lib.N42_1FinHarm
import IGBlueprint.Lib.N42_1FinInfo
import IGBlueprint.Lib.N42_1FinFac

/-!
# Node 42.1: the law at a stage, from the invariant

Let `c` be a stage of the walk with the invariant for the observation `d`, and `Z` its record.

* `given_of_fibers`: a conditional law read in the fibers of `d`.
* `Inv.given`: the current field, turned to the last angle, has the law of the current word.
* `Inv.sigma`: `Z` and `d` give the same completed σ-algebra.
* `Inv.green`: the whole field given `Z` is Gaussian with the Green form of the free set, and its mean is
  harmonic there.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint

section Given

variable {Ω C X H' : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace C]
  [MeasurableSpace X] [MeasurableSpace H'] {P : Measure Ω} [IsProbabilityMeasure P] {d : Ω → C}

/-- Disintegration on null-measurable sets. -/
theorem lintegral_fib {E : Set Ω} (hE : NullMeasurableSet E P) :
    ∫⁻ ω₀, fib P d ω₀ E ∂P = P E := by
  obtain ⟨t, -, ht, he⟩ := hE.exists_measurable_superset_ae_eq
  rw [← measure_congr he, ← CondKernelAe.lintegral_condExpKernel (m := observed d) ht]
  refine lintegral_congr_ae ?_
  filter_upwards [CondKernelAe.ae_ae_condExpKernel (m := observed d) he] with ω₀ h1
  exact (measure_congr h1).symm

/-- **A conditional law read in the fibers.** -/
theorem given_of_fibers {E : Set Ω} (hE : NullMeasurableSet E P) {Y : Ω → X} (hY : AEMeasurable Y P)
    {G : Ω → H'} (hG : AEMeasurable G P) {K : X → Measure H'} (hK : AEMeasurable K ((P.restrict E).map Y))
    (hKp : ∀ x, IsProbabilityMeasure (K x))
    (h : ∀ᵐ ω₀ ∂P, (∀ᵐ ω ∂fib P d ω₀, (ω ∈ E ↔ ω₀ ∈ E) ∧ Y ω = Y ω₀) ∧
      (ω₀ ∈ E → (fib P d ω₀).map G = K (Y ω₀))) : Given (P.restrict E) Y G K := by
  refine ⟨hY.restrict, hG.restrict, hK, Eventually.of_forall hKp, fun A B hA hB => ?_⟩
  have h1 : NullMeasurableSet (Y ⁻¹' A) P := hY.nullMeasurableSet_preimage hA
  have h2 : NullMeasurableSet (G ⁻¹' B) P := hG.nullMeasurableSet_preimage hB
  have h3 : {ω | Y ω ∈ A ∧ G ω ∈ B} = Y ⁻¹' A ∩ G ⁻¹' B := rfl
  rw [h3, Measure.restrict_apply₀' hE, ← lintegral_fib (d := d) ((h1.inter h2).inter hE),
    Measure.restrict_restrict₀ (hY.restrict.nullMeasurableSet_preimage hA), ← lintegral_indicator₀ (h1.inter hE)]
  refine lintegral_congr_ae ?_
  filter_upwards [h, CondKernelAe.ae_ae_condExpKernel (m := observed d) hG.ae_eq_mk] with ω₀ ⟨a1, a2⟩ a3
  by_cases h4 : ω₀ ∈ Y ⁻¹' A ∩ E
  · rw [indicator_of_mem h4, ← a2 h4.2, Measure.map_apply_of_aemeasurable ⟨_, hG.measurable_mk, a3⟩ hB]
    refine measure_congr ?_
    filter_upwards [a1] with ω e1
    refine propext ⟨fun e => e.1.2, fun e => ⟨⟨?_, e⟩, e1.1.2 h4.2⟩⟩
    show Y ω ∈ A
    rw [e1.2]
    exact h4.1
  · rw [indicator_of_notMem h4]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [a1] with ω e1 e2
    refine h4 ⟨?_, e1.1.1 e2.2⟩
    show Y ω₀ ∈ A
    rw [← e1.2]
    exact e2.1.1

end Given

variable {P : Measure HField} [IsProbabilityMeasure P] {k : ℝ} {b : Steps} {u : BoundaryPlan}
  {c : HField → Outward} {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C}
  {Φ : C → Skel} {γ : WordLog → C}

/-- **The current field given the record.** -/
theorem Inv.given (h : Inv P k b u c n d Φ γ) (hZ : AEMeasurable (Outward.info ∘ c) P) :
    Given (P.restrict {ω | (c ω).state.done = false})
      (fun ω => ((Outward.info ∘ c) ω, (c ω).state.w, (c ω).state.last))
      (fun ω => shift (c ω).state.h ((c ω).state.last * chi k)) (fun z => z.2.1.field k) := by
  have hE : NullMeasurableSet {ω | (c ω).state.done = false} P :=
    h.mo.done.nullMeasurableSet_preimage (measurableSet_singleton false)
  have hY : AEMeasurable (fun ω => ((Outward.info ∘ c) ω, (c ω).state.w, (c ω).state.last)) P :=
    hZ.prodMk (h.mo.w.prodMk h.mo.last)
  have hGe : ∀ ω, (c ω).state.done = false →
      Yf k c ω = shift (c ω).state.h ((c ω).state.last * chi k) := fun ω hd => by
    unfold Yf
    rw [gfld_live hd]
  have key : Given (P.restrict {ω | (c ω).state.done = false})
      (fun ω => ((Outward.info ∘ c) ω, (c ω).state.w, (c ω).state.last)) (Yf k c)
      (fun z => z.2.1.field k) := by
    refine given_of_fibers (d := d) hE hY (aem_Yf h.mo)
      ((measurable_wfield k).comp (measurable_fst.comp measurable_snd)).aemeasurable
      (fun x => N7_1F.isProb_word k _) ?_
    filter_upwards [h.fibers, h.same] with ω₀ ⟨a0, a1, a2⟩ a3
    refine ⟨?_, fun hd => ?_⟩
    · filter_upwards [a1] with ω e1
      have e2 : (c ω).state.done = (c ω₀).state.done := e1.done.trans a3.done.symm
      refine ⟨by rw [e2], ?_⟩
      have e3 : (c ω).info = (c ω₀).info := e1.info.trans a3.info.symm
      have e4 : (c ω).state.w = (c ω₀).state.w := e1.w.trans a3.w.symm
      have e5 : (c ω).state.last = (c ω₀).state.last := e1.l.trans a3.l.symm
      show ((c ω).info, (c ω).state.w, (c ω).state.last) = ((c ω₀).info, (c ω₀).state.w, (c ω₀).state.last)
      rw [e3, e4, e5]
    · have hd' : (Φ (d ω₀)).done = false := a3.done.symm.trans hd
      show _ = (c ω₀).state.w.field k
      rw [show (c ω₀).state.w = (Φ (d ω₀)).w from a3.w, ← a2.field hd']
      refine Measure.map_congr ?_
      filter_upwards [a1] with ω e1
      unfold Yf
      rw [gfld_live (e1.done.trans hd'), e1.h (e1.done.trans hd'), e1.l]
      rfl
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  have hae : ∀ᵐ ω ∂P.restrict {ω | (c ω).state.done = false},
      Yf k c ω = shift (c ω).state.h ((c ω).state.last * chi k) :=
    (ae_restrict_mem₀ hE).mono hGe
  refine ⟨k1, k2.congr hae, k3, k4, fun A B hA hB => (measure_congr ?_).trans (k5 A B hA hB)⟩
  filter_upwards [hae] with ω e1
  refine propext ?_
  show _ ∧ shift (c ω).state.h ((c ω).state.last * chi k) ∈ B ↔ _ ∧ Yf k c ω ∈ B
  rw [e1]

/-- **The record and the observation give the same completed σ-algebra.** -/
theorem Inv.sigma (h : Inv P k b u c n d Φ γ) :
    readSigma P (Outward.info ∘ c) = readSigma P d := by
  refine le_antisymm (fun E hE => ?_) ?_
  · obtain ⟨hEm, B, ⟨S, hS, rfl⟩, hB⟩ := mem_readSigma.1 hE
    refine mem_readSigma.2 ⟨hEm, known_of_const hEm.nullMeasurableSet ?_⟩
    filter_upwards [h.fibers, h.same, CondKernelAe.ae_ae_condExpKernel (m := observed d) hB, hB] with
      ω₀ a1 a2 a3 a4
    filter_upwards [a1.2.1, a3] with ω e1 e2
    have e3 : (Outward.info ∘ c) ω = (Outward.info ∘ c) ω₀ := e1.info.trans a2.info.symm
    rw [e2, a4, mem_preimage, mem_preimage, e3]
  · exact readSigma_mono_of (f := fun z : WordLog × _ => γ z.1) (h.mγ.comp measurable_fst) h.read

/-- **The whole field given the record.** -/
theorem Inv.green {m : ℂ → ℝ} (hP : gffLaw hWin m = P) (hm : LocallyIntegrableOn m (points hWin))
    (hmh : InteractingSLE.IsHarmonicDistOn (regular hWin m) IGBlueprint.H)
    (h : Inv P k b u c n d Φ γ) :
    ∃ M : HField → HField,
      GreenGiven P (observed d) id M (fun ω => offC (c ω).state.past) ∧
      GreenGiven P (readSigma P (Outward.info ∘ c)) id M (fun ω => offC (c ω).state.past) ∧
      ∀ᵐ ω ∂P, HarmonicDist (M ω) (offC (c ω).state.past) := by
  subst hP
  obtain ⟨M, hM, hMe, hMh⟩ := exists_mean hm hmh h.md
    (A := fun ω => offC (c ω).state.past) (Eventually.of_forall fun ω => ⟨offC_open _, offC_sub _⟩) h.int h.gauss
  have hle : observed d ≤ (inferInstance : MeasurableSpace HField) := h.md.comap_le
  have h1 : ∀ φ : HTest, (gffLaw hWin m)[fun ω : HField => cis (id ω φ) | observed d] =ᵐ[gffLaw hWin m]
      fun ω => charGaussian (M ω φ) (greenCov (offC (c ω).state.past) φ φ) := fun φ => by
    filter_upwards [h.gauss φ, hMe φ] with ω a1 a2
    rw [a2]
    exact a1
  refine ⟨M, ⟨(hM.mono hle le_rfl).aemeasurable, fun B hB => ⟨_, hM hB, Eventually.of_forall fun _ => Iff.rfl⟩,
    h1⟩, ⟨(hM.mono hle le_rfl).aemeasurable, fun B hB => ⟨M ⁻¹' B, ?_, Eventually.of_forall fun _ => Iff.rfl⟩,
    fun φ => ?_⟩, hMh⟩
  · rw [h.sigma]
    exact observed_le_readSigma h.md _ (hM hB)
  · rw [h.sigma]
    exact (condExp_readSigma h.md (integrable_cis (h.int φ).aestronglyMeasurable)).trans (h1 φ)

end IGBlueprint.Lib.N42_1Fin
