import IGBlueprint.Lib.N78_KmnThr
import IGBlueprint.Lib.N78_KmnOff
import IGBlueprint.Lib.N78_KmiInt
import IGBlueprint.Lib.N78_KmiId
import IGBlueprint.Lib.N37_3Given
import IGBlueprint.Lib.N15_3G1Cut

/-! Node 78.1: `hmean` of `whole_given` and its stopped form (`KernelMean.lean` of the other group, l. 98 to 153, text and names unchanged). Five of the six pieces are
proved (`N78_Kmn*`, `N78_Kmi*`); `thin_trace` is the hypothesis `ThinTraceStep`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- **Open.** The words of `thin_trace`. -/
def ThinTraceStep : Prop := ∀ (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) (hr : w.ready),
    ThinTrace ((paired k w).map Prod.fst)

variable (thin_trace : ThinTraceStep)

/-! ### Assembly -/

theorem trace_through (S : Set Sph) (c : Curve) : (c.through S).trace ⊆ c.trace := by
  refine (Lib.N15_3G1Cut.trace_through_subset c S).trans (image_mono (Icc_subset_Icc_right ?_))
  exact (Lib.N15_3G1Cut.firstTime_mem c S).2

theorem measurable_pairing (M : Curve → ℂ → ℝ) (hM : Measurable fun p : Curve × ℂ => M p.1 p.2)
    (φ : Test hWin) : Measurable fun c => ∫ z, M c z * φ z := by
  have h : Measurable fun p : Curve × ℂ => M p.1 p.2 * φ p.2 :=
    hM.mul (φ.continuous.measurable.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

include thin_trace

/-- `hmean` of P48, in its words. -/
theorem hmean_of_pieces (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) (hr : w.ready)
    [IsProbabilityMeasure (paired k w)] :
    ∃ M : Curve → ℂ → ℝ, (∀ φ : Test hWin, Measurable fun c => ∫ z, M c z * φ z) ∧
      (∀ᵐ c ∂(paired k w).map Prod.fst, LocallyIntegrableOn (M c) (points hWin) ∧
        Harmonic (points hWin \ pt ⁻¹' c.trace) (M c)) ∧
      ∀ φ : Test hWin, ∀ᵐ c ∂(paired k w).map Prod.fst,
        Lib.N4_5KernelMean.kernelMean k w φ c = ∫ z, M c z * φ z := by
  obtain ⟨M, hM⟩ := off_mean k hk hk4 w hw hr
  have hthin := thin_trace k hk hk4 w hw hr
  have hint := mean_integrable k hk hk4 w hw hr (paired k w) rfl hthin M hM
  refine ⟨M, fun φ => measurable_pairing M hM.1 φ, ?_,
    mean_identity k hk hk4 w hw hr (paired k w) rfl hthin M hM hint⟩
  filter_upwards [hint, hM.2.1] with c h1 h2 using ⟨h1, h2⟩

/-- The stopped form, for `stopped_given`. -/
theorem hmean_stopped (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) (hr : w.ready)
    (S : Set Sph) (hS : IsClosed S) [IsProbabilityMeasure (paired k w)] :
    let μ := (paired k w).map fun x => (x.1.through S, x.2)
    ∃ (_ : IsProbabilityMeasure μ) (M : Curve → ℂ → ℝ),
      (∀ φ : Test hWin, Measurable fun c => ∫ z, M c z * φ z) ∧
      (∀ᵐ c ∂μ.map Prod.fst, LocallyIntegrableOn (M c) (points hWin) ∧
        Harmonic (points hWin \ pt ⁻¹' c.trace) (M c)) ∧
      ∀ φ : Test hWin, ∀ᵐ c ∂μ.map Prod.fst, ∫ u, u φ ∂μ.condKernel c = ∫ z, M c z * φ z := by
  intro μ
  have hm : Measurable fun c : Curve => c.through S := Lib.N37_3.measurable_through hS
  have hf : Measurable fun x : Curve × HField => (x.1.through S, x.2) :=
    (hm.comp measurable_fst).prodMk measurable_snd
  have hP : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hsnd : μ.map Prod.snd = (paired k w).map Prod.snd := by
    rw [Measure.map_map measurable_snd hf]
    rfl
  have hfst : μ.map Prod.fst = ((paired k w).map Prod.fst).map fun c => c.through S := by
    rw [Measure.map_map measurable_fst hf, Measure.map_map hm measurable_fst]
    rfl
  have hthin : ThinTrace (μ.map Prod.fst) := by
    rw [hfst]
    exact thin_through _ S hS (trace_through S) (thin_trace k hk hk4 w hw hr)
  obtain ⟨M, hM⟩ := off_mean_stopped k hk hk4 w hw hr S hS
  have hint := mean_integrable k hk hk4 w hw hr μ hsnd hthin M hM
  refine ⟨hP, M, fun φ => measurable_pairing M hM.1 φ, ?_,
    mean_identity k hk hk4 w hw hr μ hsnd hthin M hM hint⟩
  filter_upwards [hint, hM.2.1] with c h1 h2 using ⟨h1, h2⟩

end IGBlueprint.E3
