import IGBlueprint.Lib.N69_4FinUseRch
import IGBlueprint.Lib.N69_3FinRoI
import IGBlueprint.Lib.N69_3FinRun

/-!
# Gap by gap: the programs in one gap with fixed data

`GapB`: what is used about the programs in a half-plane with the data `b`, the tests read through `F`. `gapB_ae`: it holds for almost every field, when the data
permit the whole window and some rational first angle is ready at the root.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_4Use

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf dual_flowing Open42_2)
open IGBlueprint.Lib.N47_3Fin (planOf Prg planOf_length planOf_complete run_pre crd strict_abs)
open IGBlueprint.Lib.N47_4Fin (dic nm angs PL prg prg_letters s0 list_ds last_run)
open IGBlueprint.Lib.N40_1Fin (Al ds)
open IGBlueprint.Lib.N42_3Fin (hK_dual chord)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N69_1Fin (Chart Pool pool_valid plan_abs countable_pool dicG dicG_valid dicG_dense enl ds_enl en_range ins angs_countable prg_pool strict_of)
open IGBlueprint.Lib.N69_3Fin (rt run_rt after_nil PerA root_prg root_in result_plan)

variable {K : ℝ} {b : Steps} {D : HitBook} {F : SphereMap} {G : HField} {q : HitProgram}

/-- The program `q` in the half-plane with the data `b` and the outward field `G`. -/
def runB (D : HitBook) (K : ℝ) (F : SphereMap) (b : Steps) (q : HitProgram) (G : HField) : Outward :=
  q.result D F (dual K) (Outward.initial (dual K) b G)

/-- Its path. -/
def wayB (D : HitBook) (K : ℝ) (F : SphereMap) (b : Steps) (q : HitProgram) (G : HField) : Curve := (runB D K F b q G).state.past

/-- The chord, in outward coordinates. -/
def chdB (K : ℝ) (b : Steps) (G : HField) : Curve := (crd K b G).map exchange

/-- The programs of the dictionary whose first test is inside the image. -/
def Frs (D : HitBook) (F : SphereMap) : Set HitProgram :=
  {q ∈ HitProgram.dictionary D | ∀ i l, q.tests = i::l → pt '' D.tests i.2 ⊆ F '' half}

/-- **What is used about the programs in one gap.** -/
structure GapB (D : HitBook) (K : ℝ) (F : SphereMap) (b : Steps) (G : HField) : Prop where
  done : ∀ q ∈ Pool, (runB D K F b q G).state.done = true
  simple : ∀ q ∈ Pool, (wayB D K F b q G).Simple
  start : ∀ q ∈ Pool, (wayB D K F b q G).start = pt 0
  finish : ∀ q ∈ Pool, (wayB D K F b q G).finish = pole
  chord : ∀ q ∈ Pool, (wayB D K F b q G).trace ⊆ (chdB K b G).trace
  half : (chdB K b G).trace ⊆ closure half
  dense : (chdB K b G).trace ⊆ closure (⋃ q ∈ Frs D F, ⋃ (_ : RchF D (F ∘ (wayB D K F b q G).run) 1 0 q.tests), (wayB D K F b q G).trace)
  pth : ∀ q ∈ Pool, Path (dual K) (N47_2Fin.tipSteps (dual K) (b.word (dual K) 0 0) 0) (planOf q D F) G

/-- The run depends only on the word of the data. -/
theorem runB_congr {b' : Steps} (h : b.word (dual K) 0 0 = b'.word (dual K) 0 0) (q : HitProgram) (G : HField) : runB D K F b q G = runB D K F b' q G := by
  unfold runB Outward.initial SwitchState.start; rw [h]

/-- **The program is a stage of its plan.** -/
theorem runB_at (hK : 4 < K) (hb : b.valid) (hF : Chart F) {C : Set Sample} {c₀ : Steps} {ω : HField}
    (h : Prg (dual K) C c₀ 0 (planOf q D F) (rt (dual K) b G) ω) :
    ∃ N, runB D K F b q G = Outward.atStage (dual K) b (planOf q D F) G N ∧ (Outward.atStage (dual K) b (planOf q D F) G N).ended (planOf q D F) := by
  have hk := dual_flowing hK
  have h2 : (rt (dual K) b G).state.h = G := pullAdd_zero G
  have hP : Path (dual K) ((Outward.initial (dual K) b G).stepMean (dual K)) (planOf q D F) G := by have := h.path; rwa [h2] at this
  have e1 := result_plan (q := q) (D := D) hF.cont hP
  have he := ended_bound hk h.ang hP
  have hst : ∀ n, Outward.atStage (dual K) ((Outward.initial (dual K) b G).stepMean (dual K)) (planOf q D F) G n =
      Outward.atStage (dual K) b (planOf q D F) G n := fun n => by
    have h3 := run_rt hK hb (planOf q D F) G n
    unfold runOf at h3
    rwa [h2] at h3
  refine ⟨bound ((Outward.initial (dual K) b G).stepMean (dual K)) (planOf q D F), ?_, ?_⟩
  · unfold runB; rw [e1, result_eq hk h.ang hP]; exact hst _
  · rw [← hst]; exact he

theorem ready_word (hK : 4 < K) (hb : b.valid) : ((b.innerWord K).outerSteps K).word (dual K) 0 0 = b.word (dual K) 0 0 ∧ ((b.innerWord K).outerSteps K).law = b.law := by
  obtain ⟨S, hS, h⟩ := N47_3Fin.outer_inner (K := K) (by linarith) hb
  exact ⟨N63_6Fin.word_congr_ae (N47_2Fin.outerSteps_valid K _) hb hS h _, N47_2Fin.law_congr (N47_2Fin.outerSteps_valid K _) hb hS h⟩

/-- The programs of the small dictionary are fresh. -/
theorem prg_frs {l : List (angs × ℕ)} {ψ : angs} (hl : ∀ i ∈ l, i.2 ∈ ins D F) : prg l ψ ∈ Frs D F := by
  have hp := prg_pool l ψ
  have h1 : ∀ i r, (prg l ψ).tests = i::r → pt '' D.tests i.2 ⊆ F '' half \ {pt 0} := fun i r h => by
    rcases l with _ | ⟨j, l⟩
    · exact absurd h (by simp [prg])
    · have h2 : ((j.1 : ℝ) + π, nm j.2) = i := (List.cons.inj h).1
      rw [← h2]; exact hl j List.mem_cons_self
  exact ⟨⟨hp.1, hp.2, fun i r h h2 => (h1 i r h h2).2 rfl⟩, fun i r h x hx => (h1 i r h hx).1⟩

/-- **One gap with fixed data.** -/
theorem gapB_ae (h42 : Open42_2) (hK : 4 < K) (hb : b.valid) (hp : PerA (dual K) b) {φ : ℝ} (hφ : φ ∈ angs)
    (hr : (((b.innerWord K).outerSteps K).word (dual K) 0 φ).ready) (hF : Chart F) : ∀ᵐ G ∂b.law, GapB D K F b G := by
  have hk := dual_flowing hK
  have hF' : ContinuousOn F half := hF.cont.mono subset_closure
  have hK0 : 0 < K := by linarith
  have hleg : (b.innerWord K).legal := N47_2Fin.Wal.inner_legal hK hb (hp _ N69_3Fin.tip_abs)
  obtain ⟨C, hC, -⟩ := N59_1Fin.exists_loaded hk.1
  obtain ⟨hw, hlaw⟩ := ready_word hK hb
  have hle : ∀ q ∈ Pool, ∀ i ∈ planOf q D F, |i.θ| ≤ π / 2 := fun q hq i hi => (plan_abs hq i hi).le
  have a1 : ∀ᵐ G ∂b.law, ∀ q ∈ Pool, Prg (dual K) C (N59_1Fin.clean b) 0 (planOf q D F) (rt (dual K) b G) G :=
    (ae_ball_iff countable_pool).2 fun q hq => root_prg hK hC hb hp (pool_valid hF' hq) (hle q hq)
  have a2 : ∀ᵐ G ∂b.law, ∀ q ∈ Pool, Path (dual K) b (planOf q D F) G :=
    (ae_ball_iff countable_pool).2 fun q hq => ae_path hk hb (pool_valid hF' hq) (hp _ (hle q hq))
  have a3 : ∀ᵐ G ∂b.law, ∀ q ∈ Pool, ∀ n, (Outward.atStage (dual K) b (planOf q D F) G n).state.past.trace ⊆ exchange '' (crd K b G).trace :=
    (ae_ball_iff countable_pool).2 fun q hq => root_in h42 hK hb hp (strict_of (pool_valid hF' hq) (plan_abs hq))
  have e : angs = N42_4Fin.lowA := by
    ext x
    constructor
    · intro h; exact ⟨x + π, h, by show x + π - π = x; ring⟩
    · rintro ⟨θ, h, rfl⟩; show θ - π + π ∈ rationalAngles; rwa [sub_add_cancel]
  have es : ∀ G, s0 (dual K) ((b.innerWord K).outerSteps K) G = s0 (dual K) b G := fun G => by
    unfold s0 SwitchState.start; rw [hw]
  have hPL : ∀ G, (∀ q ∈ Pool, Path (dual K) b (planOf q D F) G) → ∀ (l : List (angs × ℕ)) (ψ : angs), Path (dual K) b (PL l ψ D F []) G :=
    fun G h l ψ => by rw [pl_plan]; exact h _ (prg_pool l ψ)
  have key := (N42_3Fin.n42_3 K (b.innerWord K) angs φ (dicG D F) hK hleg angs_countable (e ▸ N42_4Fin.lowA_sub)
    (e ▸ N42_4Fin.lowA_dense) hφ hr (dicG_valid hF') (by
      rw [hlaw]
      filter_upwards [a2] with G h
      have := dicG_dense (D := D) hF (hPL G h)
      rwa [← es] at this)).1
  rw [hlaw] at key
  have a5 : ∀ᵐ G ∂b.law, graphPath K (b.innerWord K) (signedIn (dual K) G) = crd K b G := by
    have h1 := N47_3Fin.graph_joint hK0 (N47_2Fin.Wal.inner_ordered (K := K) b)
    rw [← N66_1Fin.inner_law hK0 hb] at h1
    exact ae_of_ae_map (N47_2FinLaw.meas_signed _).aemeasurable h1
  have a6 : ∀ᵐ G ∂b.law, (crd K b G).trace ⊆ closure half := by
    have h1 := N47_2FinLaw.graph_half hK0 hleg
    rw [← N66_1Fin.inner_law hK0 hb] at h1
    exact ae_of_ae_map (N47_2FinLaw.meas_signed _).aemeasurable h1
  filter_upwards [a1, a2, a3, key, a5, a6] with G b1 b2 b3 b4 b5 b6
  have b4' : ordinaryRanges (s0 (dual K) b G) (dual K) (fixedStart (dicG D F) angs φ) = (chdB K b G).trace := by
    rw [← es]; unfold chdB; rw [← b5]; exact b4.1
  -- every stage is inside the path
  have stage : ∀ q ∈ Pool, ∀ m, (Outward.atStage (dual K) b (planOf q D F) G m).state.past.trace ⊆ (wayB D K F b q G).trace := fun q hq m => by
    obtain ⟨N, e1, e2⟩ := runB_at hK hb hF (b1 q hq)
    unfold wayB; rw [e1]
    rcases le_total m N with h | h
    · exact N49_3Fin.trace_prefix (run_pre hk (b2 q hq) h)
    · rw [atStage_ended h e2]
  -- the chord is the closure of the reached programs
  have hd : (chdB K b G).trace ⊆ closure (⋃ q ∈ Frs D F, ⋃ (_ : RchF D (F ∘ (wayB D K F b q G).run) 1 0 q.tests), (wayB D K F b q G).trace) := by
    rw [← b4']
    refine closure_mono ?_
    rintro z ⟨_, ⟨⟨u, hu, θ, hθ, rfl⟩, -⟩, hi, hz⟩
    obtain ⟨l₀, rfl⟩ := list_ds hu
    obtain ⟨l', ψ', c1, c2, -⟩ := N69_1Fin.reduce_prog l₀ [] ⟨θ, hθ⟩ trivial hi hz
    rw [ds_enl] at c1 c2
    obtain ⟨m, hm⟩ := last_run (ψ := ψ') c1
    rw [hm, pl_plan] at c2
    have hin : ∀ i ∈ enl D F l', i.2 ∈ ins D F := fun i hi => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
      rw [en_range]; exact ⟨_, rfl⟩
    have hq := prg_pool (enl D F l') ψ'
    refine mem_iUnion₂.2 ⟨_, prg_frs (ψ := ψ') hin, mem_iUnion.2 ⟨?_, stage _ hq m c2⟩⟩
    obtain ⟨N, e1, e2⟩ := runB_at hK hb hF (b1 _ hq)
    unfold wayB; rw [e1]
    refine prog_reached hK hb hF (b2 _ hq) (b1 _ hq) c1 (fun hl h5 => ?_) N e2
    have h6 := (hin _ (List.getElem_mem hl) h5).1
    have h7 := ((b2 _ hq).st 0).tame
    exact hF.off (pt 0) ⟨h7.sub (h7.start ▸ N7_3Fin.start_mem _), fun h => N57_2Fin.half_ne h rfl⟩ h6
  have hcl : (chdB K b G).trace ⊆ closure half := by
    refine hd.trans (closure_minimal (iUnion₂_subset fun q hq => iUnion_subset fun _ => ?_) isClosed_closure)
    obtain ⟨N, e1, -⟩ := runB_at hK hb hF (b1 q ⟨hq.1.1, hq.1.2.1⟩)
    unfold wayB; rw [e1]; exact ((b2 q ⟨hq.1.1, hq.1.2.1⟩).st N).tame.sub
  have facts : ∀ q ∈ Pool, (runB D K F b q G).state.done = true ∧ (wayB D K F b q G).Simple ∧ (wayB D K F b q G).start = pt 0 ∧ (wayB D K F b q G).finish = pole := fun q hq => by
    obtain ⟨N, e1, e2⟩ := runB_at hK hb hF (b1 q hq)
    have hst := (b2 q hq).st N
    have hdn : (Outward.atStage (dual K) b (planOf q D F) G N).state.done = true := e2.elim id fun h => by
      have h4 := planOf_complete (p := q) (D := D) (F := F) hq.2 []
      rw [after_nil] at h4
      exact complete_done h4 _ h
    unfold wayB; rw [e1]
    have hfin := hst.dead hdn
    exact ⟨hdn, hst.tame.simple ⟨pt 0, hst.tame.start ▸ N7_3Fin.start_mem _, pole, hfin ▸ N7_3Fin.finish_mem _, OnePoint.coe_ne_infty _⟩, hst.tame.start, hfin⟩
  refine ⟨fun q hq => (facts q hq).1, fun q hq => (facts q hq).2.1, fun q hq => (facts q hq).2.2.1, fun q hq => (facts q hq).2.2.2, fun q hq => ?_, hcl, hd,
    fun q hq => ?_⟩
  swap
  · have h2 : (rt (dual K) b G).state.h = G := pullAdd_zero G
    have := (b1 q hq).path; rwa [h2] at this
  obtain ⟨N, e1, -⟩ := runB_at hK hb hF (b1 q hq)
  unfold wayB; rw [e1]
  refine (b3 q hq N).trans ?_
  unfold chdB
  rw [(N7_3Fin.map_facts b6 N17_2Rev.continuous_exchange.continuousOn).2.2]

end IGBlueprint.Lib.N69_4Use
