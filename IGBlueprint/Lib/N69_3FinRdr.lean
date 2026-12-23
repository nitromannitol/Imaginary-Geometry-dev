import IGBlueprint.Lib.N69_2FinRdm
import IGBlueprint.Lib.N47_3FinRun
import IGBlueprint.Lib.N47_3FinSlt

/-!
# Node 69.3: programs which read a random chart

The chart of a copy is a function of the landing record. A plan has no random parameter, but it may read the log. So the record `y` is written into one idle
event `enc y` in front of the log: `planR q D F` is a fixed plan, and behind the log `[enc y]` it is the plan of `q` in the chart `F y` (`after_planR`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N30_2Rec (entry measurable_entry)
open IGBlueprint.Lib.N47_3Fin (mv evMap HP robT robT_congr measurable_robT logG hitTurn planOf shiftT after pre continuous_mv measurable_mv measurable_joint)
open IGBlueprint.Lib.N42_1Fin (MO St Path ae_path atStage_succ st_initial bound ended_bound result_eq atStage_ended)
open IGBlueprint.Lib.N47_2Fin (mo_step mild_launch mild_of)
open IGBlueprint.Lib.N69_2Fin (Rdm)

attribute [-instance] curveTopology

/-! ### The record as an event -/

section Code

variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- The idle event which carries `y`. -/
def enc (y : Y) : WordEvent := ⟨embeddingReal Y y, none, none, 0, false, false⟩

/-- The record of an event. -/
def dec (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] (e : WordEvent) : Y :=
  Function.extend (embeddingReal Y) id (fun _ => Classical.arbitrary Y) e.θ

theorem dec_enc (y : Y) : dec Y (enc y) = y := (measurableEmbedding_embeddingReal Y).injective.extend_apply _ _ y

theorem measurable_dec : Measurable (dec Y) :=
  ((measurableEmbedding_embeddingReal Y).measurable_extend measurable_id measurable_const).comp (measurable_fst.comp N47_3Fin.measurable_event)

omit [Nonempty Y] in
theorem measurable_enc : Measurable (enc : Y → WordEvent) := by
  refine measurable_comap_iff.2 ?_
  exact (measurableEmbedding_embeddingReal Y).measurable.prodMk
    (measurable_const (a := ((none : Option Stage), (none : Option Side), (0 : ℝ≥0∞), false, false)))

omit [Nonempty Y] in
theorem evMap_enc (y : Y) (z : HP) : evMap (enc y) z = z := by
  refine Subtype.ext ?_
  have h := N47_3Fin.fix_driver (N42_1Fin.evR (enc y)).1
  unfold evMap
  rw [ite_eq_left (show (enc y).direction = none from rfl)]
  show (N42_1Fin.fixS (N42_1Fin.evR (enc y)).1).unzip (0 : ℝ≥0∞).toNNReal z = z
  rw [ENNReal.toNNReal_zero]
  exact InteractingSLE.fwdMapInv_zero_time h.1 h.2 z.2

omit [Nonempty Y] in
theorem mv_enc (y : Y) (l : WordLog) (z : HP) : mv (enc y :: l) z = mv l z := evMap_enc y _

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- A family of charts which is measurable in the record. -/
structure Charts (F : Y → SphereMap) : Prop where
  cont : ∀ y, ContinuousOn (F y) half
  meas : ∀ z : HP, Measurable fun y => F y (pt z)

/-- The chart of a log which starts with a record. -/
def logR (F : Y → SphereMap) (l : WordLog) (z : HP) : Sph := F (dec Y (entry l 0)) (pt (mv l z))

theorem logR_enc (F : Y → SphereMap) (y : Y) (l : WordLog) : logR F (enc y :: l) = logG (F y) l := by
  funext z
  show F (dec Y (enc y)) (pt (mv (enc y :: l) z)) = _
  rw [dec_enc, mv_enc]; rfl

variable {F : Y → SphereMap}

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem Charts.cont' (hF : Charts F) (y : Y) : Continuous fun z : HP => F y (pt z) :=
  (hF.cont y).comp_continuous (OnePoint.continuous_coe.comp continuous_subtype_val) fun z => ⟨_, z.2, rfl⟩

theorem Charts.log_cont (hF : Charts F) (l : WordLog) : Continuous (logR F l) := (hF.cont' _).comp (continuous_mv l)

theorem Charts.log_meas (hF : Charts F) (z : HP) : Measurable fun l => logR F l z := by
  have hu : Measurable (Function.uncurry fun (z : HP) (y : Y) => F y (pt z)) := measurable_uncurry_of_continuous_of_measurable hF.cont' hF.meas
  exact hu.comp ((measurable_mv z).prodMk (measurable_dec.comp (measurable_entry 0)))

/-- The turn with the first hit of `A`, read in the chart of the record. -/
def hitTurnR (F : Y → SphereMap) (A : Set Sph) (θ : ℝ) : BoundaryTurn :=
  ⟨θ, if θ ≤ 0 then .right else .left, fun l a => robT A (logR F l) a.η, fun l s => robT A (logR F l) fun t => ((s.sign * t : ℝ) : ℂ)⟩

theorem hitTurnR_valid (hF : Charts F) (A : Set Sph) (θ : ℝ) : (hitTurnR F A θ).valid := by
  refine ⟨?_, ?_, fun l a b t h => robT_congr (hF.log_cont l) fun s hs => ?_⟩
  · exact measurable_robT (F := fun p : WordLog × Stage => logR F p.1) (Z := fun p => p.2.η)
      (fun z => (hF.log_meas z).comp measurable_fst) (fun p => hF.log_cont _)
      fun t => (PathMeasurable.measurable_eta_at t).comp measurable_snd
  · refine measurable_robT (F := fun p : WordLog × Side => logR F p.1) (Z := fun p t => ((p.2.sign * t : ℝ) : ℂ))
      (fun z => (hF.log_meas z).comp measurable_fst) (fun p => hF.log_cont _) fun t => ?_
    exact Complex.measurable_ofReal.comp (((show Measurable Side.sign from fun _ _ => trivial).comp measurable_snd).mul_const _)
  · have h1 : a.η ∘ min t = b.η ∘ min t := congrArg (fun p => p.2.2.1) h
    have h2 := congrFun h1 s
    simpa [min_eq_right hs] using h2

/-- **The turns of a program in the chart of the record.** -/
def planR (p : HitProgram) (D : HitBook) (F : Y → SphereMap) : BoundaryPlan :=
  p.letters.mapIdx fun j θ => hitTurnR F (p.aim D j) (θ - π)

variable {p : HitProgram} {D : HitBook}

theorem planR_length : (planR p D F).length = p.letters.length := List.length_mapIdx

theorem planR_get {j : ℕ} (hj : j < p.letters.length) : (planR p D F)[j]? = some (hitTurnR F (p.aim D j) (p.letters[j]?.getD 0 - π)) := by
  unfold planR
  rw [List.getElem?_mapIdx, List.getElem?_eq_getElem hj]; rfl

theorem mem_planR {i : BoundaryTurn} (hi : i ∈ planR p D F) : ∃ j, j < p.letters.length ∧ i = hitTurnR F (p.aim D j) (p.letters[j]?.getD 0 - π) := by
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hi
  have hj' : j < p.letters.length := planR_length (F := F) (D := D) ▸ hj
  have h1 := planR_get (D := D) (F := F) hj'
  rw [List.getElem?_eq_getElem hj, Option.some_inj] at h1
  exact ⟨j, hj', he ▸ h1⟩

/-- The programs which can run: strict, or an extreme one. -/
def Able (p : HitProgram) : Prop := p.strict ∨ ∃ s, p = HitProgram.extreme s

theorem Able.letter (hp : Able p) {j : ℕ} (hj : j < p.letters.length) : |p.letters[j]?.getD 0 - π| ≤ π / 2 := by
  have hm : p.letters[j]?.getD 0 ∈ p.letters := by
    rw [List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
  rcases hp with h | ⟨s, rfl⟩
  · have h1 := h.2 _ hm
    unfold strictAngles at h1
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  · have h1 : (HitProgram.extreme s).letters = [s.θ + π] := rfl
    rw [h1, List.mem_singleton] at hm
    rw [h1, hm, add_sub_cancel_right]
    exact N47_2Fin.abs_θ s

theorem Able.ne (hp : Able p) : p.letters ≠ [] := by
  rcases hp with h | ⟨s, rfl⟩
  · exact h.1
  · simp [HitProgram.extreme, HitProgram.letters]

theorem planOf_angles' {F : SphereMap} (hp : Able p) : ∀ i ∈ planOf p D F, |i.θ| ≤ π / 2 := fun i hi => by
  obtain ⟨j, hj, rfl⟩ := N47_3Fin.mem_planOf hi
  exact hp.letter hj

theorem planOf_valid' {F : SphereMap} (hF : ContinuousOn F half) (hp : Able p) : (planOf p D F).valid := by
  refine N47_2Fin.plan_valid (fun h => hp.ne ?_) (fun i hi => ?_) (planOf_angles' hp)
  · rw [← List.length_eq_zero_iff, ← N47_3Fin.planOf_length (D := D) (F := F), h]; rfl
  · obtain ⟨j, -, rfl⟩ := N47_3Fin.mem_planOf hi
    exact N47_3Fin.hitTurn_valid hF _ _

theorem planR_angles (hp : Able p) : ∀ i ∈ planR p D F, |i.θ| ≤ π / 2 := fun i hi => by
  obtain ⟨j, hj, rfl⟩ := mem_planR hi
  exact hp.letter hj

theorem planR_valid (hF : Charts F) (hp : Able p) : (planR p D F).valid := by
  refine N47_2Fin.plan_valid (fun h => hp.ne ?_) (fun i hi => ?_) (planR_angles hp)
  · rw [← List.length_eq_zero_iff, ← planR_length (D := D) (F := F), h]; rfl
  · obtain ⟨j, -, rfl⟩ := mem_planR hi
    exact hitTurnR_valid hF _ _

/-- **Behind the record the plan is the plan of the program in the chart of the record.** -/
theorem after_planR (y : Y) : after (planR p D F) [enc y] = planOf p D (F y) := by
  have e : ∀ A θ, shiftT [enc y] (hitTurnR F A θ) = hitTurn (F y) A θ := fun A θ => by
    unfold shiftT hitTurnR hitTurn
    simp only [List.cons_append, List.nil_append, logR_enc]
  refine List.ext_getElem? fun j => ?_
  rw [N47_3Fin.after_get]
  by_cases hj : j < p.letters.length
  · rw [planR_get hj, N47_3Fin.planOf_get hj]; exact congrArg some (e _ _)
  · rw [List.getElem?_eq_none (planR_length (D := D) (F := F) ▸ not_lt.1 hj), List.getElem?_eq_none (N47_3Fin.planOf_length (D := D) (F := F y) ▸ not_lt.1 hj)]
    rfl

end Code

end IGBlueprint.Lib.N69_3Fin
