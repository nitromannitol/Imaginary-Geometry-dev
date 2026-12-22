import IGBlueprint.Lib.N42_1FinLaw
import IGBlueprint.Lib.N4_5M

/-!
# Node 42.1: the conditional laws after a step

**`Inv.step`**: the invariant `Inv` passes from the state `c` to the next state, for the observation
enlarged by the code of the record of the step.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N4_5L

variable {P : Measure HField} [IsProbabilityMeasure P] {k : ℝ} {b : Steps} {u : BoundaryPlan}
  {c : HField → Outward} {n : ℕ} {C : Type} [MeasurableSpace C] {d : HField → C}
  {Φ : C → Skel} {γ : WordLog → C}

/-- Observations which determine each other give the same conditional expectations. -/
theorem condExp_obs_congr {Ω X Y E : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {κ : Measure Ω} [IsFiniteMeasure κ]
    {F : Ω → X} {G : Ω → Y} (hF : Measurable F) (hG : Measurable G) {e : X → Y} {r : Y → X}
    (he : Measurable e) (hr : Measurable r) (h1 : ∀ᵐ ω ∂κ, G ω = e (F ω)) (h2 : ∀ᵐ ω ∂κ, F ω = r (G ω))
    {f : Ω → E} (hf : Integrable f κ) : κ[f | observed F] =ᵐ[κ] κ[f | observed G] := by
  have h3 : readSigma κ F = readSigma κ G := le_antisymm (readSigma_mono_of hr h2) (readSigma_mono_of he h1)
  have h4 := condExp_readSigma (P := κ) hF hf
  rw [h3] at h4
  exact h4.symm.trans (condExp_readSigma (P := κ) hG hf)

theorem measurable_gc_off (φ : HTest) : Measurable fun q : Curve => gc (offC q) φ φ :=
  N4_5M.measurable_cov_offTr φ φ

omit [IsProbabilityMeasure P] in
theorem aem_target (h : MO c P) (φ : HTest) :
    AEMeasurable (fun ω => charGaussian (∫ z, (c ω).state.w.mean k z * φ z) (gc IGBlueprint.H φ φ)) P := by
  have h1 : Measurable fun w : Word => charGaussian (∫ z, w.mean k z * φ z) (gc IGBlueprint.H φ φ) :=
    N4_5L.continuous_charGaussian.measurable.comp ((measurable_mean_int k φ).prodMk measurable_const)
  have h2 := h1.comp_aemeasurable h.w
  exact h2

theorem aem_Yc (h : MO c P) (φ : HTest) : Integrable (fun ω => cis (Yf k c ω φ)) P :=
  integrable_cis ((N25_2.measurable_eval φ).comp_aemeasurable (aem_Yf h)).aestronglyMeasurable

variable [StandardBorelSpace C]

/-- **The invariant after a step.** -/
theorem Inv.step (hk : flowing k) (hu : u.valid) (ha : b.permits k u) (h : Inv P k b u c n d Φ γ) :
    ∃ r : HField → RC, Inv P k b u (fun ω => (c ω).step k u) (n + 1) (fun ω => (d ω, r ω))
      (fun p => skStep k u (Φ p.1) (decR p.2)) (readLog γ n) := by
  have := borel_RC
  have hR := aem_recO (k := k) hu.2.1 h.mo
  have hl := h.launch hk hu ha
  have hs : ∀ᵐ ω ∂P, St k b u (c ω) := by
    filter_upwards [h.same, h.sst] with ω a1 a2
    exact a1.symm.st (a2.st' ω)
  let r : HField → RC := fun ω => encR (hR.mk _ ω)
  have hr : Measurable r := measurable_encR.comp hR.measurable_mk
  have hre : ∀ᵐ ω ∂P, r ω = encR (recO k u (c ω)) := by
    filter_upwards [hR.ae_eq_mk] with ω e
    show encR (hR.mk _ ω) = _
    rw [← e]
  have hrd : ∀ᵐ ω ∂P, decR (r ω) = record k u (Φ (d ω)) ω := by
    filter_upwards [hre, h.same] with ω e a1
    rw [e, decR_encR (cont_recO _), a1.recO, record_eq]
  have hmo := h.mo.step hk hu.2.1 hs hl
  have hsame : ∀ᵐ ω ∂P, Same ((c ω).step k u) ((skStep k u (Φ (d ω)) (decR (r ω))).out ω) ∧
      ContinuousOn (skStep k u (Φ (d ω)) (decR (r ω))).m IGBlueprint.H := by
    filter_upwards [h.same, h.sst, hl, hrd] with ω a1 a2 a3 a4
    obtain ⟨h1, h2⟩ := same_step a2 (a1.symm.launch a3) fun i hi => ownT_of_valid (hu.2.1 i hi) _
    rw [a4]
    exact ⟨a1.step.trans h1, h2⟩
  have hfib := h.fibers
  have hkey : ∀ᵐ ω₀ ∂P, FibOK (fib P d ω₀) k b u (Φ (d ω₀)) ∧ (∀ᵐ ω ∂fib P d ω₀,
      r ω = encR (record k u (Φ (d ω₀)) ω) ∧ record k u (Φ (d ω₀)) ω = decR (r ω) ∧
      Same ((c ω).step k u) ((skStep k u (Φ (d ω₀)) (record k u (Φ (d ω₀)) ω)).out ω)) := by
    filter_upwards [hfib, CondKernelAe.ae_ae_condExpKernel (m := observed d) hrd,
      CondKernelAe.ae_ae_condExpKernel (m := observed d) hre,
      CondKernelAe.ae_ae_condExpKernel (m := observed d) hsame] with ω₀ a1 a2 a3 a4
    refine ⟨a1.2.2, ?_⟩
    filter_upwards [a1.1, a1.2.1, a2, a3, a4] with ω e1 e2 e3 e4 e5
    rw [e1] at e3 e5
    refine ⟨by rw [e4, e2.recO, record_eq], e3.symm, ?_⟩
    rw [← e3]
    exact e5.1
  refine ⟨r, h.md.prodMk hr, measurable_readLog h.mγ n, h.int, hsame.mono fun ω a => a.1, ?_, ?_, ?_,
    fun φ => ?_, fun φ => ?_, hmo⟩
  · filter_upwards [hsame, hs, hl] with ω a1 a2 a3
    have h1 := a1.1.st (a2.step hk hu.2.2 fun i hi hr => (a3 i hi hr).ok)
    exact ⟨⟨h1.tame, h1.live, h1.dead⟩, a1.2⟩
  · filter_upwards [h.read, h.len, hl, hre] with ω a1 a2 a3 a4
    by_cases he : (c ω).ended u
    · rw [step_ended he, readLog_same γ a2.1, ← a1, a4, recO_ended he]
    · obtain ⟨e, h1, h2⟩ := log_step a3 he
      rw [h1, readLog_snoc γ (a2.2 he), ← a1, a4, h2]
  · filter_upwards [h.len, hl] with ω a2 a3
    by_cases he : (c ω).ended u
    · rw [step_ended he]
      exact ⟨a2.1.trans (Nat.le_succ n), fun h' => absurd he h'⟩
    · obtain ⟨e, h1, -⟩ := log_step a3 he
      rw [h1]
      have h2 := a2.2 he
      simp [h2]
  · refine char_of_fibers h.md hr (integrable_cis (h.int φ).aestronglyMeasurable) (h.int φ)
      ((measurable_gc_off φ).comp_aemeasurable hmo.past) ?_
    filter_upwards [hkey, (integrable_cis (h.int φ).aestronglyMeasurable).condExpKernel_ae (m := observed d),
      (h.int φ).condExpKernel_ae (m := observed d)] with ω₀ a1 a2 a3
    have hT := fun i hi => ownT_of_valid (hu.2.1 i hi) (Φ (d ω₀)).log
    have h1 := step_ok hk hu.2.2 ha hT a1.1
    have hm := measurable_record a1.1.sst hT
    have h2 := condExp_obs_congr hm hr measurable_encR measurable_decR (a1.2.mono fun _ a => a.1)
      (a1.2.mono fun _ a => a.2.1) a2
    have h3 := condExp_obs_congr hm hr measurable_encR measurable_decR (a1.2.mono fun _ a => a.1)
      (a1.2.mono fun _ a => a.2.1) a3
    filter_upwards [h1.char φ, h2, h3, a1.2] with ω e1 e2 e3 e4
    rw [← e2, ← e3, e1]
    have e5 : ((c ω).step k u).state.past = (skStep k u (Φ (d ω₀)) (record k u (Φ (d ω₀)) ω)).q := e4.2.2.q
    show _ = charGaussian _ (gc (offC ((c ω).step k u).state.past) φ φ)
    rw [e5]
  · have hI := aem_Yc (k := k) hmo φ
    have hE : NullMeasurableSet {ω | ((c ω).step k u).state.done = false} P :=
      hmo.done.nullMeasurableSet_preimage (measurableSet_singleton false)
    refine known_of_fibers h.md hr hI (aem_target hmo φ) hE ?_
    filter_upwards [hkey, hI.condExpKernel_ae (m := observed d)] with ω₀ a1 a2
    have hT := fun i hi => ownT_of_valid (hu.2.1 i hi) (Φ (d ω₀)).log
    have h1 := step_ok hk hu.2.2 ha hT a1.1
    have hm := measurable_record a1.1.sst hT
    have h2 := condExp_obs_congr hm hr measurable_encR measurable_decR (a1.2.mono fun _ a => a.1)
      (a1.2.mono fun _ a => a.2.1) a2
    have h3 : (fib P d ω₀)[fun ω => cis (Yf k (fun ω => (c ω).step k u) ω φ) |
        observed (record k u (Φ (d ω₀)))] =ᵐ[fib P d ω₀] _ :=
      condExp_congr_ae (g := fun h => cis (shift ((skStep k u (Φ (d ω₀)) (record k u (Φ (d ω₀)) h)).gf h)
        ((skStep k u (Φ (d ω₀)) (record k u (Φ (d ω₀)) h)).l * chi k) φ)) (by
          filter_upwards [a1.2] with ω e
          have e1 := e.2.2.gfld
          have e2 := e.2.2.l
          show cis (shift (gfld ((c ω).step k u)) (((c ω).step k u).state.last * chi k) φ) = _
          rw [e1, e2]
          rfl)
    filter_upwards [h1.field φ, h2, h3, a1.2] with ω e1 e2 e3 e4 e5
    have e6 : (skStep k u (Φ (d ω₀)) (record k u (Φ (d ω₀)) ω)).done = false := e4.2.2.done.symm.trans e5
    refine (e2.symm.trans e3).trans ((e1 e6).trans ?_)
    have e7 : ((c ω).step k u).state.w = (skStep k u (Φ (d ω₀)) (record k u (Φ (d ω₀)) ω)).w := e4.2.2.w
    show _ = charGaussian (∫ z, ((c ω).step k u).state.w.mean k z * φ z) _
    rw [e7]

end IGBlueprint.Lib.N42_1Fin
