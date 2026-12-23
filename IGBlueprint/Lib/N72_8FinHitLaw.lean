import IGBlueprint.Lib.N72_8FinHitRnd
import IGBlueprint.Lib.N59_1FinTrkLaw
import IGBlueprint.Lib.N72_8FinHitStg

/-!
# Node 72.8, `HitStep`: the restart at the stops of a walk

`stopOK_of`: a sample in `stopCarrier` restarts at its test. `LaunchL`: a property of the strand together with the log of the walk; `ae_launchL`: it holds at all stages when it holds
for every fixed log and almost every sample (the proof of `N59_1Fin.ae_launchE`, with the log). `ae_stop`: almost surely all stops of a walk are restarts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N62_8Fin
open N4_6RestartActual IGBlueprint.Lib.N4_6RestartGen
open IGBlueprint.Lib.N59_1Fin (later_good exists_tested)

variable {k : ℝ} {C : Set Sample} {i : BoundaryTurn} {l : WordLog} {v : Word} {X : Stage} {g : HField}

/-- **A sample restarts at its test.** -/
theorem stopOK_of (hC : Carrier k C) (hX : Reg v X) (h : (l, (v, (X, g))) ∈ stopCarrier k C i) : StopOK k C i l v X g := by
  intro τ hτ h0 hl
  obtain ⟨ha, hT⟩ := h
  change X ∈ Gen at ha
  obtain ⟨N, hN⟩ := exists_nat_ge τ
  have he : capT (i.test l) N X = τ := by
    unfold capT
    rw [hτ, min_eq_left hl.le, min_eq_left (ENNReal.coe_le_coe.2 hN), ENNReal.toNNReal_coe]
  have hT := hT N
  dsimp only at hT
  rw [he] at hT
  obtain ⟨hb, hE⟩ := hT h0 hl
  have hbg := generated_of_mem hb
  have hread : futureCode X τ = (futureStage X τ).path := (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hbg)).symm
  have hword : N42_1WordReads.rewordC X v τ = X.reword v τ := N42_1WordReads.rewordC_eq hX.fr τ
  have hW : ∀ u : ℝ≥0, (u : ℝ≥0∞) < (futureStage X τ).life → (futureStage X τ).W u = X.W (τ + u) - X.W τ := by
    intro u _
    simp [futureStage, futureDrive, StageLaw.reg_eq ha.1.1.1]
  have hpath := N4_6Lifted.liftedFuture_eq (generated_of_mem ha) hbg ha.1.1.1 hb.1.1.1 ha.1.2.1 hb.1.2.1 h0 hl rfl hW
  rw [hword, hread, ← hpath, activeCode_eq ha.1.1.1 ha.1.2.1] at hE
  have hr := hC.2.1 _ hE
  obtain ⟨a1, a2⟩ := later_good hX hb h0 hl hr.1
  refine ⟨later X v τ, a1, a2, hr, ?_⟩
  rwa [N4_6Lifted.liftedFuture_eq a1.ga a1.gb a1.Wa a1.Wb a1.a0 a1.b0 a1.pos a1.lt a1.life a1.shift] at hE

/-- The launched strand lies in `E` with the log, its word and its field. -/
def LaunchL (k : ℝ) (E : BoundaryTurn → Set (WordLog × (Word × (Stage × HField)))) (u : BoundaryPlan) (c : Outward) : Prop :=
  ∀ i, u[c.index]? = some i → c.state.runs k i.θ →
    (c.log, (c.state.turn k i.θ, (c.state.strand k i.θ, shift c.state.h (i.θ * chi k)))) ∈ E i

variable {E : BoundaryTurn → Set (WordLog × (Word × (Stage × HField)))} {b : Steps} {u : BoundaryPlan} {c c' : Outward}

theorem same_launchL (e : Same c c') (h : LaunchL k E u c') : LaunchL k E u c := by
  intro i hidx hr
  have h1 := e.turn (k := k) i.θ
  rw [h1, e.strand (k := k) hr.1 i.θ, e.h hr.1, e.log]
  refine h i (by rw [← e.idx]; exact hidx) ⟨by rw [← e.done]; exact hr.1, ?_⟩
  rw [← h1]; exact hr.2

theorem fib_launchL {κ : Measure HField} [IsProbabilityMeasure κ] {S : Skel} (hk : flowing k)
    (hf : ∀ i ∈ u, ∀ l, ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (l, (w, p)) ∈ E i) (hF : FibOK κ k b u S) : ∀ᵐ h ∂κ, LaunchL k E u (S.out h) := by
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
    · have h1 := hf i (List.mem_of_getElem? hi) S.log _ hr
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
theorem null_launchL {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {c : Ω → Outward} (hE : ∀ i ∈ u, MeasurableSet (E i)) (h : MO c Q) :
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
      have h3 := (h2.log.prodMk (hv.prodMk (ha.prodMk hh))).nullMeasurableSet_preimage (hE i hi)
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

/-- **All launched strands of a program lie in `E`**, with their logs. -/
theorem ae_launchL (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) (hE : ∀ i ∈ u, MeasurableSet (E i))
    (hf : ∀ i ∈ u, ∀ l, ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (l, (w, p)) ∈ E i) :
    ∀ᵐ g ∂b.law, ∀ n, LaunchL k E u (Outward.atStage k b u g n) := by
  have := prob_law hk hb
  refine ae_all_iff.2 fun n => ?_
  obtain ⟨C, m1, m2, d, Φ, γ, h⟩ := inv_all hk hb hu ha n
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) (null_launchL hE h.mo).compl ?_
  filter_upwards [h.fibers] with ω₀ a1
  filter_upwards [a1.2.1, fib_launchL hk hf a1.2.2] with ω e1 e2
  exact same_launchL e1 e2

/-- **Almost surely all strands of a walk are tested, and all their stops are restarts.** -/
theorem ae_stop (hk : flowing k) (hC : Carrier k C) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) :
    ∀ᵐ g ∂b.law, ∀ n i, u[(Outward.atStage k b u g n).index]? = some i → (Outward.atStage k b u g n).state.runs k i.θ →
      N59_1Fin.Tested k C ((Outward.atStage k b u g n).state.turn k i.θ) ((Outward.atStage k b u g n).state.strand k i.θ)
        (shift (Outward.atStage k b u g n).state.h (i.θ * chi k)) ∧
      StopOK k C i (Outward.atStage k b u g n).log ((Outward.atStage k b u g n).state.turn k i.θ) ((Outward.atStage k b u g n).state.strand k i.θ)
        (shift (Outward.atStage k b u g n).state.h (i.θ * chi k)) := by
  obtain ⟨E, hE, hf, hT⟩ := exists_tested hk hC
  have h1 := ae_launchL (E := fun i => {p | p.2 ∈ E} ∩ stopCarrier k C i) hk hb hu ha
    (fun i hi => (measurable_snd hE).inter (measurableSet_stopCarrier k hC.1 (hu.2.1 i hi)))
    fun i hi l w hw => (hf w hw).and (ae_stopCarrier hk.1 hw hC.1 hC.2.2 (hu.2.1 i hi) l)
  filter_upwards [h1] with g h2 n i hi hr
  obtain ⟨h3, h4⟩ := h2 n i hi hr
  have h5 := hT _ _ _ h3
  exact ⟨h5, stopOK_of hC h5.reg h4⟩

end IGBlueprint.Lib.N72_8Fin
