import IGBlueprint.Lib.N65_1FinTst
import IGBlueprint.Lib.N59_1FinTrkLaw
import IGBlueprint.Lib.N59_1FinTrkTst

/-!
# Node 72.8, `RideStep`: the good times of the strands of a walk

`Rode`: what is used of a strand: at almost every time, and at the time of each test of the plan which stops it before its end, the rest of the strand is a sample
in the carrier `C`. `exists_rode`: a Borel set of full measure for every ready word and every log. `LaunchL`, `ae_launchL`: the version of `N59_1Fin.LaunchE` with the log.
`ae_rode`: **almost surely all strands of the walk of a plan are such strands.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Rid

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N4_6Gen
open IGBlueprint.Lib.N62_8Fin (Sample Carrier later later_rst)
open IGBlueprint.Lib.N65_1Fin (testCarrier measurableSet_testCarrier ae_testCarrier testCarrier_at)
open IGBlueprint.Lib.N59_1Fin (Tested exists_tested)
open N42_1WordReads

/-! ### All stages of a walk, with the log -/

/-- The launched strand lies in `E` with its word, its log and its field. -/
def LaunchL (k : ℝ) (E : Set ((Word × WordLog) × (Stage × HField))) (u : BoundaryPlan) (c : Outward) : Prop :=
  ∀ i, u[c.index]? = some i → c.state.runs k i.θ →
    ((c.state.turn k i.θ, c.log), (c.state.strand k i.θ, shift c.state.h (i.θ * chi k))) ∈ E

variable {k : ℝ} {E : Set ((Word × WordLog) × (Stage × HField))} {b : Steps} {u : BoundaryPlan} {c c' : Outward}

theorem same_launchL (e : Same c c') (h : LaunchL k E u c') : LaunchL k E u c := by
  intro i hidx hr
  have h1 := e.turn (k := k) i.θ
  rw [h1, e.strand (k := k) hr.1 i.θ, e.h hr.1, e.log]
  refine h i (by rw [← e.idx]; exact hidx) ⟨by rw [← e.done]; exact hr.1, ?_⟩
  rw [← h1]; exact hr.2

theorem fib_launchL {κ : Measure HField} [IsProbabilityMeasure κ] {S : Skel} (hk : flowing k)
    (hf : ∀ (w : Word) (l : WordLog), w.ready → ∀ᵐ p ∂coupled k w, ((w, l), p) ∈ E) (hF : FibOK κ k b u S) : ∀ᵐ h ∂κ, LaunchL k E u (S.out h) := by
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
    · have h1 := hf _ S.log hr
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
theorem null_launchL {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {c : Ω → Outward} (hE : MeasurableSet E) (h : MO c Q) :
    NullMeasurableSet {ω | LaunchL k E u (c ω)} Q := by
  have key : AEMeasurable (fun ω => decide (LaunchL k E u (c ω))) Q := by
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
      have h3 := ((hv.prodMk h2.log).prodMk (ha.prodMk hh)).nullMeasurableSet_preimage hE
      refine (aem_decide h3).congr ?_
      filter_upwards [h1] with ω h3
      refine decide_eq_decide.2 ⟨fun h7 j hj _ => ?_, fun h7 => h7 i h3.2.2.1 ⟨h3.1, h3.2.2.2⟩⟩
      rw [h3.2.2.1] at hj
      obtain rfl := Option.some_injective _ hj
      exact h7
  have h1 := key.nullMeasurableSet_preimage (measurableSet_singleton true)
  have h2 : (fun ω => decide (LaunchL k E u (c ω))) ⁻¹' {true} = {ω | LaunchL k E u (c ω)} := by
    ext ω; simp
  rwa [h2] at h1

/-- **All launched strands of a program lie in `E`, with their logs.** -/
theorem ae_launchL (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) (hE : MeasurableSet E)
    (hf : ∀ (w : Word) (l : WordLog), w.ready → ∀ᵐ p ∂coupled k w, ((w, l), p) ∈ E) :
    ∀ᵐ g ∂b.law, ∀ n, LaunchL k E u (Outward.atStage k b u g n) := by
  have := prob_law hk hb
  refine ae_all_iff.2 fun n => ?_
  obtain ⟨C, m1, m2, d, Φ, γ, h⟩ := inv_all hk hb hu ha n
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) (null_launchL hE h.mo).compl ?_
  filter_upwards [h.fibers] with ω₀ a1
  filter_upwards [a1.2.1, fib_launchL hk hf a1.2.2] with ω e1 e2
  exact same_launchL e1 e2

/-! ### Almost every time -/

/-- The sample test at the time `q.1`. -/
def timed (k : ℝ) (S : Set Sample) : Set (ℝ × (Word × (Stage × HField))) :=
  {q | let t := q.1.toNNReal
    0 < t → (t : ℝ≥0∞) < q.2.2.1.life → futureStage q.2.2.1 t ∈ Gen ∧
      (rewordC q.2.2.1 q.2.1 t, (futureCode q.2.2.1 t, activeCode k q.2.2.1 q.2.2.2 t)) ∈ S}

theorem measurableSet_timed (k : ℝ) {S : Set Sample} (hS : MeasurableSet S) : MeasurableSet (timed k S) := by
  let P := ℝ × (Word × (Stage × HField))
  let t (p : P) : ℝ≥0 := p.1.toNNReal
  have ht : Measurable t := measurable_fst.real_toNNReal
  let A (p : P) := (p.2.2.1, t p)
  have hA : Measurable A := measurable_snd.snd.fst.prodMk ht
  have hgen := measurable_futureStage.comp hA measurableSet_gen
  have htest := ((measurable_rewordC.comp (hA.prodMk measurable_snd.fst)).prodMk
    ((measurable_futureCode.comp hA).prodMk ((measurable_activeCode k).comp (hA.prodMk measurable_snd.snd.snd)))) hS
  have hm := (measurableSet_lt (measurable_const (a := (0:ℝ≥0))) ht).compl.union
    ((measurableSet_lt (measurable_coe_nnreal_ennreal.comp ht) (PathMeasurable.measurable_life.comp measurable_snd.snd.fst)).compl.union (hgen.inter htest))
  convert hm using 1
  ext p
  show (_ → _ → _) ↔ (¬ _ ∨ (¬ _ ∨ _))
  rw [← imp_iff_not_or, ← imp_iff_not_or]
  exact Iff.rfl

/-- The strands which are good at almost every time. -/
def aeTimed (k : ℝ) (S : Set Sample) : Set (Word × (Stage × HField)) := {p | ∀ᵐ s : ℝ, (s, p) ∈ timed k S}

theorem measurableSet_aeTimed (k : ℝ) {S : Set Sample} (hS : MeasurableSet S) : MeasurableSet (aeTimed k S) :=
  (measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) (measurableSet_timed k hS).compl) (measurableSet_singleton 0)

/-- **Almost every time is good** (Fubini). -/
theorem ae_aeTimed (hk : flowing k) {S : Set Sample} (hS : Carrier k S) {w : Word} (hw : w.ready) : ∀ᵐ p ∂coupled k w, (w, p) ∈ aeTimed k S := by
  have hP : IsProbabilityMeasure (coupled k w) := N4_1.isProbabilityMeasure_coupled hk.1 hw.1
  have h1 : MeasurableSet {q : ℝ × (Stage × HField) | (q.1, (w, q.2)) ∈ timed k S} :=
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)) (measurableSet_timed k hS.1)
  refine (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := coupled k w) (p := fun s p => (s, (w, p)) ∈ timed k S) h1).1 (Eventually.of_forall fun s => ?_)
  filter_upwards [ae_testCarrier (T := fun _ (_ : Unit) _ => ((s.toNNReal : ℝ≥0) : ℝ≥0∞)) hk hw [] (fun _ => ⟨measurable_const, fun _ _ _ _ => Iff.rfl⟩)
    hS.1 hS.2.2] with p hp h0 hl
  have := hp.2 ()
  simp only [ENNReal.toNNReal_coe] at this
  exact this h0 hl

/-- What the code of the rest means on a strand. -/
theorem read_code {v : Word} {X : Stage} {g : HField} {S : Set Sample} {t : ℝ≥0} (ha : X ∈ Gen) (ht0 : 0 < t) (htL : (t : ℝ≥0∞) < X.life)
    (h : futureStage X t ∈ Gen ∧ (rewordC X v t, (futureCode X t, activeCode k X g t)) ∈ S) :
    (X.reword v t, (X.liftedFuture t, X.active k g t)) ∈ S := by
  refine testCarrier_at (T := fun (_ : Unit) _ _ => (t : ℝ≥0∞)) (l := []) (j := ()) ⟨ha, fun _ => ?_⟩ rfl ht0 htL
  simp only [ENNReal.toNNReal_coe]
  exact fun _ _ => h

/-! ### The strands -/

/-- **What is used of a strand** of the word `v` with the field `g`, launched with the log `l` in the plan `u`. -/
structure Rode (k : ℝ) (C : Set Sample) (u : BoundaryPlan) (l : WordLog) (v : Word) (X : Stage) (g : HField) : Prop where
  base : Tested k C v X g
  ae : ∀ᵐ s : ℝ, 0 < s.toNNReal → ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < X.life →
    Rst X (later X v s.toNNReal) s.toNNReal ∧ (X.reword v s.toNNReal, (X.liftedFuture s.toNNReal, X.active k g s.toNNReal)) ∈ C
  test : ∀ i ∈ u, ∀ t : ℝ≥0, i.test l X = t → 0 < t → (t : ℝ≥0∞) < X.life →
    Rst X (later X v t) t ∧ (X.reword v t, (X.liftedFuture t, X.active k g t)) ∈ C

/-- **A Borel set of such strands.** -/
theorem exists_rode (hk : flowing k) {C : Set Sample} (hC : Carrier k C) (hu : ∀ i ∈ u, BoundaryTurn.valid i) :
    ∃ E : Set ((Word × WordLog) × (Stage × HField)), MeasurableSet E ∧ (∀ (w : Word) (l : WordLog), w.ready → ∀ᵐ p ∂coupled k w, ((w, l), p) ∈ E) ∧
      ∀ v l X g, ((v, l), (X, g)) ∈ E → Rode k C u l v X g := by
  obtain ⟨E₁, hE₁, hf₁, hT⟩ := exists_tested hk hC
  have hcu : Countable {i // i ∈ u} := (List.finite_toSet u).countable.to_subtype
  let T : {i // i ∈ u} → WordLog → Stage → ℝ≥0∞ := fun i => i.1.test
  have hpm : Measurable fun p : (Word × WordLog) × (Stage × HField) => (p.1.1, p.2) := measurable_fst.fst.prodMk measurable_snd
  refine ⟨{p | (p.1.1, p.2) ∈ E₁ ∧ p ∈ testCarrier k T C ∧ (p.1.1, p.2) ∈ aeTimed k C}, ?_, fun w l hw => ?_, ?_⟩
  · have h1 : MeasurableSet (testCarrier k T C) := measurableSet_testCarrier k (T := T) (fun i => (hu i.1 i.2).1) hC.1
    exact (hpm hE₁).inter (h1.inter (hpm (measurableSet_aeTimed k hC.1)))
  · filter_upwards [hf₁ w hw, ae_testCarrier (T := fun l i => T i l) hk hw l (fun i => ownT_of_valid (hu i.1 i.2) l) hC.1 hC.2.2,
      ae_aeTimed hk hC hw] with p h1 h2 h3 using ⟨h1, h2, h3⟩
  · rintro v l X g ⟨h1, h2, h3⟩
    have hb := hT _ _ _ h1
    have hG : X ∈ Gen := h2.1
    refine ⟨hb, ?_, fun i hi t ht h0 hl => ?_⟩
    · filter_upwards [h3] with s hs h0 hl
      obtain ⟨a1, a2⟩ := hs h0 hl
      exact ⟨later_rst hb.reg a1 h0 hl, read_code hG h0 hl ⟨a1, a2⟩⟩
    · have h4 := h2.2 ⟨i, hi⟩
      simp only [T, ht, ENNReal.toNNReal_coe] at h4
      exact ⟨later_rst hb.reg (h4 h0 hl).1 h0 hl, read_code hG h0 hl (h4 h0 hl)⟩

/-- The strand of the current turn is such a strand. -/
def RodeAt (k : ℝ) (C : Set Sample) (u : BoundaryPlan) (c : Outward) : Prop :=
  ∀ i, u[c.index]? = some i → c.state.runs k i.θ → Rode k C u c.log (c.state.turn k i.θ) (c.state.strand k i.θ) (shift c.state.h (i.θ * chi k))

/-- **Almost surely all strands of the walk of a plan are good at almost every time and at their tests.** -/
theorem ae_rode (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) {C : Set Sample} (hC : Carrier k C) :
    ∀ᵐ g ∂b.law, ∀ n, RodeAt k C u (Outward.atStage k b u g n) := by
  obtain ⟨E, h1, h2, h3⟩ := exists_rode hk hC hu.2.1
  filter_upwards [ae_launchL hk hb hu ha h1 h2] with g hg n i hi hr
  exact h3 _ _ _ _ (hg n i hi hr)

end IGBlueprint.Lib.N72_8Fin.Rid
