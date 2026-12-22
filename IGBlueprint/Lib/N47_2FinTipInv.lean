import IGBlueprint.Lib.N47_2FinTipStep
import IGBlueprint.Lib.N42_1FinInit

/-!
# Node 47.2, the single step on the blueprint walk

`Inv P k b u c n d Φ γ` is the invariant of node 42.1 of the walk `c` after `n` stages, with the record `d`.

* `Knows.of_inv`: if the retained history `r` of the staged construction is on `A` any function of the
  log of the walk, and `A` is an event of `r` and an event of the log, then the record of the walk knows
  the retained history.
* `step_inv`: a flow-line driver of angle `θ` in the current field of the walk drives the strand of angle
  `θ` of the walk; if that launch is not possible, the lifetime is zero.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinTip

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open IGBlueprint.Lib.N42_1Fin (Inv Skel gfld gfld_live turnW fib)

variable {k : ℝ} {P : Measure HField} [IsProbabilityMeasure P] {b : Steps} {u : BoundaryPlan}
  {c : HField → Outward} {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C}
  {Φ : C → Skel} {γ : WordLog → C}

/-- A measurable variable which is almost surely some function of the log is a measurable function of the
record. -/
theorem factor_log (h : Inv P k b u c n d Φ γ) {R : Type} [MeasurableSpace R] [StandardBorelSpace R] [Nonempty R]
    {r : HField → R} (hr : Measurable r) {ψ : WordLog → R} (hψ : ∀ᵐ ω ∂P, r ω = ψ (c ω).log) :
    ∃ g : C → R, Measurable g ∧ ∀ᵐ ω ∂P, r ω = g (d ω) := by
  have : StandardBorelSpace HField := standardBorelSpace_distOn hWin
  obtain ⟨g, hg, -, h1⟩ := AeFactor.ae_factor (P := P) h.md hr (ψ := fun x => ψ ((Φ x).log)) (by
    filter_upwards [hψ, h.same] with ω a1 a2
    rw [a1, a2.log]
    rfl)
  exact ⟨g, hg, h1⟩

open scoped Classical in
/-- **The record of the walk knows the retained history.** -/
theorem knows_of_inv (h : Inv P k b u c n d Φ γ) {R : Type} [MeasurableSpace R] [StandardBorelSpace R]
    {r : HField → R} (hr : Measurable r) {A : Set HField} {A' : Set R} (hA' : MeasurableSet A')
    (hA : A =ᵐ[P] r ⁻¹' A') {ψ : WordLog → R} (hψ : ∀ᵐ ω ∂P, ω ∈ A → r ω = ψ (c ω).log) {L : Set WordLog}
    (hL : ∀ᵐ ω ∂P, ω ∈ A ↔ (c ω).log ∈ L) :
    Knows (observed r) (observed d) P A := by
  have hR : Nonempty R := ⟨r 0⟩
  have hm : Measurable fun ω => (decide (r ω ∈ A'), if r ω ∈ A' then r ω else r 0) :=
    (measurable_to_bool (by
      convert hr hA' using 1
      ext ω
      simp)).prodMk (Measurable.ite (hr hA') hr measurable_const)
  obtain ⟨g, hg, h1⟩ := factor_log h hm (ψ := fun l => (decide (l ∈ L), if l ∈ L then ψ l else r 0)) (by
    filter_upwards [hA, hψ, hL] with ω a1 a2 a3
    have a4 : (ω ∈ A) = (r ω ∈ A') := a1
    by_cases h0 : ω ∈ A
    · have h2 : r ω ∈ A' := a4 ▸ h0
      have h3 := a3.1 h0
      rw [a2 h0] at h2
      simp only [a2 h0, h2, h3, decide_true, ite_true]
    · have h2 : r ω ∉ A' := a4 ▸ h0
      have h3 : (c ω).log ∉ L := fun h => h0 (a3.2 h)
      simp only [h2, h3, decide_false, ite_false])
  refine Knows.of_factor (A'' := (fun x => (g x).1) ⁻¹' {true}) hA' hA
    ((measurable_fst.comp hg) (measurableSet_singleton _)) ?_ (F := fun x => (g x).2) (measurable_snd.comp hg) ?_
  · filter_upwards [hA, h1] with ω a1 a2
    have a4 : (ω ∈ A) = (r ω ∈ A') := a1
    show (ω ∈ A) = ((g (d ω)).1 = true)
    rw [← a2, a4]
    simp
  · filter_upwards [hA, h1] with ω a1 a2 a3
    have a4 : (ω ∈ A) = (r ω ∈ A') := a1
    have a5 : r ω ∈ A' := a4 ▸ a3
    show r ω = (g (d ω)).2
    rw [← a2]
    simp only [a5, ite_true]

/-- **The single step on the walk.** -/
theorem step_inv (hk : flowing k) (h : Inv P k b u c n d Φ γ) {R : Type} [MeasurableSpace R]
    {r : HField → R} (hr : Measurable r) {A : Set HField} (hA : Knows (observed r) (observed d) P A)
    (hd : ∀ᵐ ω ∂P, ω ∈ A → (c ω).state.done = false) {E : HField → (ℝ≥0 → ℝ) × ℝ≥0∞} (hE : Measurable E) {θ : ℝ}
    (h1 : ∀ᵐ ω₀ ∂P, ω₀ ∈ A → ∃ (b' : ℝ → ℝ) (J' : Finset ℝ) (h' : HField → HField),
      (∀ᵐ ω ∂condExpKernel P (observed r) ω₀, ω ∈ A → h' ω = (c ω).state.h) ∧
        IsFlowLineDriver k b' J' θ (condExpKernel P (observed r) ω₀) h' (fun t ω => (E ω).1 t) fun ω => (E ω).2) :
    ∀ᵐ ω ∂P, ω ∈ A → Agree k (E ω) ((c ω).state.turn k θ) (shift (c ω).state.h (θ * chi k)) := by
  have : StandardBorelSpace HField := standardBorelSpace_distOn hWin
  have hv : AEMeasurable (fun ω => turnW k (c ω).state.w (θ - (c ω).state.last)) P :=
    (N42_1Fin.measurable_turnW (Ω := Word × ℝ) measurable_fst k (measurable_const.sub measurable_snd)).comp_aemeasurable
      (h.mo.w.prodMk h.mo.last)
  have h2 := step (X := fun ω => gfld (c ω)) (v := fun ω => turnW k (c ω).state.w (θ - (c ω).state.last)) (θ := θ)
    hk hr.comap_le h.md.comap_le hA hE h.mo.fld hv (by
      filter_upwards [h1, hA.ae_mem hr.comap_le, CondKernelAe.ae_ae_condExpKernel (m := observed r) hd] with ω₀ a1 a2 a3 a4
      obtain ⟨b', J', h', e, hF⟩ := a1 a4
      refine ⟨b', J', h', ?_, hF⟩
      filter_upwards [e, a2 a4, a3] with ω c1 c2 c3
      rw [c1 c2, gfld_live (c3 c2)]) (by
      filter_upwards [h.fibers, hd, h.same] with ω₀ a1 a2 a3 a4
      obtain ⟨b1, b2, b3⟩ := a1
      have hdS : (Φ (d ω₀)).done = false := a3.done.symm.trans (a2 a4)
      have hm := b3.sst.meas_fld hdS
      have hfit := (b3.sst.conf hdS).1
      refine ⟨?_, ?_, ?_⟩
      · rw [a3.w, a3.l]
        exact N42_1Fin.turnW_ordered hfit.ord _
      · filter_upwards [b2] with ω e
        rw [e.w, e.l, a3.w, a3.l]
        rfl
      · have h3 := N42_1Fin.map_turn hk.1 ((N42_1Fin.measurable_shift _).comp hm) (b3.field hdS)
          (θ - (Φ (d ω₀)).l)
        rw [a3.w, a3.l]
        refine Eq.trans (Measure.map_congr ?_) h3
        filter_upwards [b2] with ω e
        show shift (gfld (c ω)) (θ * chi k) = shift (shift ((Φ (d ω₀)).fld ω) ((Φ (d ω₀)).l * chi k)) _
        rw [gfld_live (e.done.trans hdS), e.h (e.done.trans hdS), N25_2Pin.shift_shift]
        congr 1
        ring)
  filter_upwards [h2, hd] with ω a1 a2 a3
  have a4 := a1 a3
  rw [gfld_live (a2 a3)] at a4
  exact a4

end IGBlueprint.Lib.N47_2FinTip
