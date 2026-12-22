import IGBlueprint.Lib.N59_1FinTrkFar
import IGBlueprint.Lib.N59_1FinTrkCln
import IGBlueprint.Lib.N47_2FinPieRay

/-!
# Node 59.1, Step 1: almost sure facts about all strands of a walk

`LaunchE`: the launched strand and its field lie in the set `E`. If `E` has full measure for every ready word, this holds almost
surely at all stages of a program (`ae_launchE`), and at all stages of the walk of a candidate (`walk_launchE`).
`slit_good`: the slit of a candidate in the common coordinates.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf inv_mo inv_transfer slit_transfer tipPlan side_valid side_sub permits_mono)

/-- The launched strand lies in `E` with its word and its field. -/
def LaunchE (k : ℝ) (E : Set (Word × (Stage × HField))) (u : BoundaryPlan) (c : Outward) : Prop :=
  ∀ i, u[c.index]? = some i → c.state.runs k i.θ →
    (c.state.turn k i.θ, (c.state.strand k i.θ, shift c.state.h (i.θ * chi k))) ∈ E

variable {k : ℝ} {E : Set (Word × (Stage × HField))} {b : Steps} {u : BoundaryPlan} {c c' : Outward}

theorem Same.launchE (e : Same c c') (h : LaunchE k E u c') : LaunchE k E u c := by
  intro i hidx hr
  have h1 := e.turn (k := k) i.θ
  rw [h1, e.strand (k := k) hr.1 i.θ, e.h hr.1]
  refine h i (by rw [← e.idx]; exact hidx) ⟨by rw [← e.done]; exact hr.1, ?_⟩
  rw [← h1]; exact hr.2

theorem fib_launchE {κ : Measure HField} [IsProbabilityMeasure κ] {S : Skel} (hk : flowing k)
    (hf : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) (hF : FibOK κ k b u S) : ∀ᵐ h ∂κ, LaunchE k E u (S.out h) := by
  by_cases hd : S.done = false
  swap
  · exact Eventually.of_forall fun h i _ hr => absurd hr.1 hd
  cases hi : u[S.idx]? with
  | none =>
    refine Eventually.of_forall fun h i hidx _ => ?_
    have h1 : u[S.idx]? = some i := hidx
    rw [hi] at h1; exact absurd h1 (by simp)
  | some i =>
    by_cases hr : (S.turn k i).ready
    · have h1 := hf _ hr
      rw [← strand_law hk hF hd hr] at h1
      filter_upwards [ae_of_ae_map ((hF.sst.meas_strand hd i).prodMk (hF.sst.meas_src hd i)).aemeasurable h1] with h h2 j hj _
      have h3 : u[S.idx]? = some j := hj
      rw [hi] at h3
      obtain rfl := Option.some_injective _ h3
      exact h2
    · refine Eventually.of_forall fun h j hj hj' => ?_
      have h3 : u[S.idx]? = some j := hj
      rw [hi] at h3
      obtain rfl := Option.some_injective _ h3
      exact absurd hj'.2 hr

/-- The event is null-measurable. -/
theorem null_launchE {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {c : Ω → Outward} (hE : MeasurableSet E) (h : MO c Q) :
    NullMeasurableSet {ω | LaunchE k E u (c ω)} Q := by
  have key : AEMeasurable (fun ω => decide (LaunchE k E u (c ω))) Q := by
    refine aem_turns (k := k) (u := u) (x := true) h (Eventually.of_forall fun ω h1 => ?_) fun i hi Q' hQ h1 => ?_
    · refine decide_eq_true fun i hidx hr => ?_
      rcases h1 with h1 | h1
      · rcases h1 with h1 | h1
        · rw [hr.1] at h1
          exact absurd h1 Bool.false_ne_true
        · rw [List.getElem?_eq_none h1] at hidx
          exact absurd hidx (by simp)
      · exact absurd hr.2 (h1 i hidx)
    · have h2 := h.mono hQ.absolutelyContinuous
      have hd := h1.mono fun ω h => h.1
      have ha := aem_strand (k := k) h2 hd i
      have hv := aem_turn (k := k) h2 i
      have hh := (measurable_shift (i.θ * chi k)).comp_aemeasurable (aem_field h2 hd)
      have h3 := (hv.prodMk (ha.prodMk hh)).nullMeasurableSet_preimage hE
      refine (aem_decide h3).congr ?_
      filter_upwards [h1] with ω h3
      refine decide_eq_decide.2 ⟨fun h7 j hj _ => ?_, fun h7 => h7 i h3.2.2.1 ⟨h3.1, h3.2.2.2⟩⟩
      rw [h3.2.2.1] at hj
      obtain rfl := Option.some_injective _ hj
      exact h7
  have h1 := key.nullMeasurableSet_preimage (measurableSet_singleton true)
  have h2 : (fun ω => decide (LaunchE k E u (c ω))) ⁻¹' {true} = {ω | LaunchE k E u (c ω)} := by
    ext ω; simp
  rwa [h2] at h1

/-- **All launched strands of a program lie in `E`.** -/
theorem ae_launchE (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) (hE : MeasurableSet E)
    (hf : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) :
    ∀ᵐ g ∂b.law, ∀ n, LaunchE k E u (Outward.atStage k b u g n) := by
  have := prob_law hk hb
  refine ae_all_iff.2 fun n => ?_
  obtain ⟨C, m1, m2, d, Φ, γ, h⟩ := inv_all hk hb hu ha n
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) (null_launchE hE h.mo).compl ?_
  filter_upwards [h.fibers] with ω₀ a1
  filter_upwards [a1.2.1, fib_launchE hk hf a1.2.2] with ω e1 e2
  exact Same.launchE e1 e2

variable {K : ℝ} {w : Word} {d : Candidate}

/-- **All strands of the walk of a candidate lie in `E`.** -/
theorem walk_launchE (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) (s : Side) (hE : MeasurableSet E)
    (hf : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled (dual K) w, (w, p) ∈ E) :
    ∀ᵐ g ∂w.field K, d.available K w g → ∀ n, LaunchE (dual K) E [foreverTurn s.θ s]
      (runOf (dual K) [foreverTurn s.θ s] (d.slit K w g) n) := by
  have hk := N47_2Fin.dual_flowing hK
  have hb := N47_2Fin.moved_valid (N47_2Fin.profile_valid d K w) d.x
  have := prob_law hk hb
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := N47_2Fin.slit_inv hK hw hd
  refine slit_transfer hK hw hd (q := fun b' g => ∀ n, LaunchE (dual K) E [foreverTurn s.θ s]
    (Outward.atStage (dual K) b' [foreverTurn s.θ s] g n)) (fun b' hb' hp => ?_) ?_
  · exact ae_launchE hk hb' (side_valid s) (permits_mono hp (side_sub s)) hE hf
  · set c := Outward.result (dual K) ((d.profile K w).moved d.x) d.plan with hc
    set P := ((d.profile K w).moved d.x).law with hP
    have hL := N47_2Fin.inv_live hI
    have h0 : ∀ m, NullMeasurableSet {ω | (c ω).state.done = false → LaunchE (dual K) E [foreverTurn s.θ s]
        (runOf (dual K) [foreverTurn s.θ s] (c ω) m)} P := by
      intro m
      have h1 := null_launchE (k := dual K) (u := [foreverTurn s.θ s]) hE (inv_mo hk (side_valid s) hI
        ((N47_2Fin.slit_permits hK hw hd).mono fun h a hl => permits_mono (a hl) (side_sub s)) m)
      obtain ⟨t, -, ht, hte⟩ := h1.exists_measurable_superset_ae_eq
      have h2 : ∀ᵐ ω ∂P, (c ω).state.done = false → (ω ∈ t ↔ LaunchE (dual K) E [foreverTurn s.θ s]
          (runOf (dual K) [foreverTurn s.θ s] (c ω) m)) := by
        have := (ae_restrict_iff'₀ hL).1 hte.mem_iff
        exact this
      refine (hL.compl.union ht.nullMeasurableSet).congr ?_
      filter_upwards [h2] with ω e1
      refine propext ?_
      show (ω ∈ {ω | (c ω).state.done = false}ᶜ ∨ ω ∈ t) ↔ ((c ω).state.done = false → _)
      by_cases e : (c ω).state.done = false
      · exact ⟨fun e2 _ => (e1 e).1 (e2.resolve_left fun e3 => e3 e), fun e2 => Or.inr ((e1 e).2 (e2 e))⟩
      · exact ⟨fun _ e2 => absurd e2 e, fun _ => Or.inl e⟩
    refine (NullMeasurableSet.iInter h0).congr (Eventually.of_forall fun ω => propext ?_)
    show ω ∈ ⋂ m, _ ↔ _
    rw [mem_iInter]
    exact ⟨fun h hd n => h n hd, fun h n hd => h hd n⟩

/-- The data of a candidate in the common coordinates, moved to its root. -/
def own (K : ℝ) (w : Word) (d : Candidate) : Steps := (clean (w.outerSteps K)).moved (N47_2Fin.Pie.root d)

theorem own_valid : (own K w d).valid := N47_2Fin.moved_valid (clean_valid (N47_2Fin.outerSteps_valid K w)) _

/-- **The slit in the common coordinates.** -/
theorem slit_good (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, St (dual K) (own K w d) (d.plan ++ tipPlan) (d.slit K w g) ∧
      ∃ f θ, View (dual K) (translate ((N47_2Fin.Pie.root d : ℝ) : ℂ)) (d.slit K w g) (centeredOut (dual K) g) f θ := by
  have hk := N47_2Fin.dual_flowing hK
  have hb := N47_2Fin.moved_valid (N47_2Fin.profile_valid d K w) d.x
  obtain ⟨S, hS⟩ := prof_value (by linarith) hw.1.1 hd.1 hd.2.1 (K := K) (w := w) (d := d)
  have hS' : ∀ y ∉ S, (own K w d).value y = ((d.profile K w).moved d.x).value y := hS
  have hlaw : (own K w d).law = ((d.profile K w).moved d.x).law :=
    N47_2Fin.law_congr own_valid hb S.finite_toSet fun y hy => hS' y hy
  have ha := permits_agree own_valid hS' (N47_2Fin.profile_permits hK hw hd (N47_2Fin.long_angles hd))
  have h1 := ae_path hk own_valid (N47_2Fin.long_valid hd) ha
  rw [hlaw] at h1
  filter_upwards [N47_2Fin.slit_ae hK hw hd h1] with g hP
  obtain ⟨n, hn⟩ := N47_2Fin.result_append (k := dual K) (b := (d.profile K w).moved d.x) (u := d.plan) (v := tipPlan)
    (N47_2Fin.slitField d K g)
  have h2 : d.slit K w g = Outward.atStage (dual K) (own K w d) (d.plan ++ tipPlan) (N47_2Fin.slitField d K g) n := by
    rw [N47_2Fin.slit_eq, ← hn, stage_agree hb own_valid hS']
  rw [h2]
  refine ⟨hP.st n, ?_⟩
  clear hn h2
  induction n with
  | zero =>
    rw [N47_2Fin.Pie.slit_move (by linarith) hd.1 hd.2.1]
    exact ⟨_, _, view_first _ _⟩
  | succ n ih =>
    obtain ⟨f, θ, h3⟩ := ih
    rw [atStage_succ]
    exact view_step (hP.launch n) h3

end IGBlueprint.Lib.N59_1Fin
