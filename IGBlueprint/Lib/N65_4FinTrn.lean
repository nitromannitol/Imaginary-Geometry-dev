import IGBlueprint.Lib.N59_1FinTrkLaw

/-!
# Node 65.4: a strand with any fixed angle at the stages of a valid program

`BoundaryPlan.valid` asks that two angles of a plan differ by at most `π`. The walk in the witness of 65.1 turns by more. So it is not the walk of a valid
plan: the valid plan is `c.plan ++ [τ]`, and behind it a strand with another fixed angle `φ` is launched. `ae_launchAt`: this strand with its field lies in
every set `E` which has full measure for all ready words, at all stages at which it runs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin

/-- The strand with the angle `φ` lies in `E` with its word and its field. -/
def LaunchAt (k φ : ℝ) (E : Set (Word × (Stage × HField))) (c : Outward) : Prop :=
  c.state.runs k φ → (c.state.turn k φ, (c.state.strand k φ, shift c.state.h (φ * chi k))) ∈ E

variable {k φ : ℝ} {E : Set (Word × (Stage × HField))} {b : Steps} {u : BoundaryPlan} {c c' : Outward}

theorem Same.launchAt (e : Same c c') (h : LaunchAt k φ E c') : LaunchAt k φ E c := by
  intro hr
  have h1 := e.turn (k := k) φ
  rw [h1, e.strand (k := k) hr.1 φ, e.h hr.1]
  refine h ⟨by rw [← e.done]; exact hr.1, ?_⟩
  rw [← h1]; exact hr.2

theorem fib_launchAt {κ : Measure HField} [IsProbabilityMeasure κ] {S : Skel} (hk : flowing k)
    (hf : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) (hF : FibOK κ k b u S) : ∀ᵐ h ∂κ, LaunchAt k φ E (S.out h) := by
  by_cases hd : S.done = false
  swap
  · exact Eventually.of_forall fun h hr => absurd hr.1 hd
  by_cases hr : (S.turn k (foreverTurn φ .left)).ready
  · have h1 := hf _ hr
    rw [← strand_law hk hF hd hr] at h1
    filter_upwards [ae_of_ae_map ((hF.sst.meas_strand hd (foreverTurn φ .left)).prodMk
      (hF.sst.meas_src hd (foreverTurn φ .left))).aemeasurable h1] with h h2 _
    exact h2
  · exact Eventually.of_forall fun h hr' => absurd hr'.2 hr

/-- The event is null-measurable. -/
theorem null_launchAt {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {c : Ω → Outward} (hE : MeasurableSet E)
    (h : MO c Q) : NullMeasurableSet {ω | LaunchAt k φ E (c ω)} Q := by
  have hr : MeasurableSet {w : Word | w.ready} := measurableSet_ready measurable_id
  have hA : NullMeasurableSet {ω | (c ω).state.done = false} Q := h.done.nullMeasurableSet_preimage (measurableSet_singleton false)
  have hac : Q.restrict {ω | (c ω).state.done = false} ≪ Q := Measure.restrict_le_self.absolutelyContinuous
  have hd : ∀ᵐ ω ∂Q.restrict {ω | (c ω).state.done = false}, (c ω).state.done = false := ae_restrict_mem₀ hA
  have h2 := h.mono hac
  have hv := aem_turn (k := k) h2 (foreverTurn φ .left)
  have ha := aem_strand (k := k) h2 hd (foreverTurn φ .left)
  have hh := (measurable_shift (φ * chi k)).comp_aemeasurable (aem_field h2 hd)
  have hT := (hv.nullMeasurableSet_preimage hr.compl).union ((hv.prodMk (ha.prodMk hh)).nullMeasurableSet_preimage hE)
  obtain ⟨t, -, ht, hte⟩ := hT.exists_measurable_superset_ae_eq
  have h3 : ∀ᵐ ω ∂Q, (c ω).state.done = false → (ω ∈ t ↔ (¬ ((c ω).state.turn k φ).ready ∨
      ((c ω).state.turn k φ, ((c ω).state.strand k φ, shift (c ω).state.h (φ * chi k))) ∈ E)) :=
    (ae_restrict_iff'₀ hA).1 hte.mem_iff
  refine (hA.compl.union ht.nullMeasurableSet).congr ?_
  filter_upwards [h3] with ω e1
  refine propext ?_
  show (ω ∈ {ω | (c ω).state.done = false}ᶜ ∨ ω ∈ t) ↔ ((c ω).state.runs k φ → _)
  by_cases e : (c ω).state.done = false
  · refine ⟨fun e2 hr' => ((e1 e).1 (e2.resolve_left fun e3 => e3 e)).resolve_left fun e3 => e3 hr'.2, fun e2 => Or.inr ((e1 e).2 ?_)⟩
    by_cases hr' : ((c ω).state.turn k φ).ready
    · exact Or.inr (e2 ⟨e, hr'⟩)
    · exact Or.inl hr'
  · exact ⟨fun _ hr' => absurd hr'.1 e, fun _ => Or.inl e⟩

/-- **The strands with the angle `φ` at all stages of a program lie in `E`.** -/
theorem ae_launchAt (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) (hE : MeasurableSet E)
    (hf : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) :
    ∀ᵐ g ∂b.law, ∀ n, LaunchAt k φ E (Outward.atStage k b u g n) := by
  have := prob_law hk hb
  refine ae_all_iff.2 fun n => ?_
  obtain ⟨C, m1, m2, d, Φ, γ, h⟩ := inv_all hk hb hu ha n
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) (null_launchAt hE h.mo).compl ?_
  filter_upwards [h.fibers] with ω₀ a1
  filter_upwards [a1.2.1, fib_launchAt hk hf a1.2.2] with ω e1 e2
  exact Same.launchAt e1 e2

end IGBlueprint.Lib.N65_4Fin
