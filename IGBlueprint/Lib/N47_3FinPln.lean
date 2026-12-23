import IGBlueprint.Lib.N47_3FinHit
import IGBlueprint.Lib.N42_1FinTerm
import IGBlueprint.Lib.N42_1FinCode
import IGBlueprint.Lib.N42_1FinMPiece
import IGBlueprint.Lib.N47_2FinSli

/-!
# Node 47.3: the tests of a program as turns of a boundary plan

`mv l`: the chart of a state, read from its log (`mv_atStage`). `planOf p D F`: the turns of the program `p`, with the tests read from the log and the
stage. This is a valid boundary plan (`planOf_valid`), for every log and every stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N30_2Rec

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-! ### The chart read from the log -/

theorem fix_driver (a : Stage) : Continuous (fixS a).toDrive.realDriver ∧ (fixS a).toDrive.realDriver 0 = 0 := by
  refine ⟨(fixS_cont a).comp continuous_real_toNNReal, ?_⟩
  unfold Drive.realDriver
  rw [Real.toNNReal_zero]
  exact fixS_zero a

/-- The displacement of a step along the boundary. -/
def slide (e : WordEvent) : ℝ := (match e.direction with | some s => s.sign | none => 0) * e.duration.toReal

/-- The map of the half-plane which belongs to one event. -/
def evMap (e : WordEvent) (z : HP) : HP :=
  if e.direction = none then ⟨(fixS (evR e).1).unzip e.duration.toNNReal z, by
    exact (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (fix_driver _).1 (fix_driver _).2 e.duration.toNNReal.coe_nonneg z.2).1⟩
  else ⟨z + (slide e : ℂ), by
    show 0 < ((z : ℂ) + (slide e : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact z.2⟩

theorem continuous_evMap (e : WordEvent) : Continuous (evMap e) := by
  unfold evMap
  split_ifs
  · refine Continuous.subtype_mk ?_ _
    exact (QuantumZipper.RS.differentiableOn_fwdMapInv (fix_driver _).1 (fix_driver _).2
      e.duration.toNNReal.coe_nonneg).continuousOn.comp_continuous continuous_subtype_val fun z => z.2
  · exact Continuous.subtype_mk (by fun_prop) _

theorem measurable_event : Measurable fun e : WordEvent => (e.θ, e.active, e.direction, e.duration, e.naturalEnd, e.used) :=
  comap_measurable _

theorem measurable_dir : Measurable fun e : WordEvent => e.direction :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_event))

theorem measurable_dur : Measurable fun e : WordEvent => e.duration :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_event)))

theorem measurable_slide : Measurable slide := by
  refine Measurable.mul ?_ (ENNReal.measurable_toReal.comp measurable_dur)
  have h : Measurable fun o : Option Side => (match o with | some s => s.sign | none => (0 : ℝ)) := by
    intro B _
    have h1 : ∀ s : Side, MeasurableSet ({some s} : Set (Option Side)) := fun s =>
      MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨{s}, trivial, by simp⟩)
    have h2 : MeasurableSet ({none} : Set (Option Side)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    have h3 : MeasurableSingletonClass (Option Side) := ⟨fun o => by cases o with | none => exact h2 | some s => exact h1 s⟩
    have h4 : Countable (Option Side) := by
      have : Countable Side := ⟨⟨fun s => match s with | .left => 0 | .right => 1, fun a b => by cases a <;> cases b <;> simp⟩⟩
      infer_instance
    exact (Set.to_countable _).measurableSet
  exact h.comp measurable_dir

theorem measurable_evMap (z : HP) : Measurable fun e => evMap e z := by
  have h4 : MeasurableSet {e : WordEvent | e.direction = none} :=
    measurable_dir (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl))
  refine Measurable.ite h4 ?_ ?_
  · refine Measurable.subtype_mk ?_
    exact N37_3Gm.measurable_unzip (measurable_fixS.comp (measurable_fst.comp measurable_evR)) (fun e => fixS_cont _) (fun e => fixS_zero _)
      (ENNReal.measurable_toNNReal.comp measurable_dur) z.2
  · exact Measurable.subtype_mk (measurable_const.add (Complex.measurable_ofReal.comp measurable_slide))

/-- The chart of a log. -/
def mv (l : WordLog) (z : HP) : HP := l.foldr evMap z

theorem mv_append (l r : WordLog) (z : HP) : mv (l ++ r) z = mv l (mv r z) := List.foldr_append ..

theorem continuous_mv (l : WordLog) : Continuous (mv l) := by
  induction l with
  | nil => exact continuous_id
  | cons e l ih => exact (continuous_evMap e).comp ih

/-- The chart of the first events. -/
def mvN : ℕ → WordLog → HP → HP
  | 0, _, z => z
  | n + 1, l, z => mvN n l (evMap (entry l n) z)

theorem mvN_congr : ∀ (n : ℕ) (l l' : WordLog), (∀ i < n, entry l i = entry l' i) → ∀ z, mvN n l z = mvN n l' z
  | 0, _, _, _, _ => rfl
  | n + 1, l, l', h, z => by
    show mvN n l _ = mvN n l' _
    rw [h n (Nat.lt_succ_self n), mvN_congr n l l' fun i hi => h i (hi.trans (Nat.lt_succ_self n))]

theorem mv_eq (l : WordLog) : ∀ z, mv l z = mvN l.length l z := by
  induction l using List.reverseRecOn with
  | nil => exact fun z => rfl
  | append_singleton l e ih =>
    intro z
    rw [mv_append, List.length_append, List.length_singleton]
    show mv l (evMap e z) = mvN l.length (l ++ [e]) (evMap (entry (l ++ [e]) l.length) z)
    have h1 : entry (l ++ [e]) l.length = e := by
      unfold entry; rw [List.getElem?_append_right le_rfl]; simp
    rw [h1, ih]
    refine mvN_congr _ _ _ (fun i hi => ?_) _
    unfold entry; rw [List.getElem?_append_left hi]

theorem measurable_joint {f : WordLog → HP → HP} (hc : ∀ l, Continuous (f l)) (hm : ∀ z, Measurable fun l => f l z)
    {x : WordLog → HP} (hx : Measurable x) : Measurable fun l => f l (x l) := by
  have hu : Measurable (Function.uncurry fun (z : HP) (l : WordLog) => f l z) := measurable_uncurry_of_continuous_of_measurable hc hm
  exact hu.comp (hx.prodMk measurable_id)

theorem mvN_cm (n : ℕ) : (∀ l, Continuous (mvN n l)) ∧ ∀ z, Measurable fun l => mvN n l z := by
  induction n with
  | zero => exact ⟨fun l => continuous_id, fun z => measurable_const⟩
  | succ n ih =>
    exact ⟨fun l => (ih.1 l).comp (continuous_evMap _), fun z => measurable_joint ih.1 ih.2 ((measurable_evMap z).comp (measurable_entry n))⟩

theorem measurable_mv (z : HP) : Measurable fun l => mv l z := by
  simp only [mv_eq]
  have h : Measurable (Function.uncurry fun (l : WordLog) (n : ℕ) => mvN n l z) := measurable_from_prod_countable_left fun n => (mvN_cm n).2 z
  exact h.comp (measurable_id.prodMk measurable_length)

/-! ### The plan -/

/-- The chart of a log, followed by a fixed map. -/
def logG (F : SphereMap) (l : WordLog) (z : HP) : Sph := F (pt (mv l z))

theorem continuous_logG {F : SphereMap} (hF : ContinuousOn F half) (l : WordLog) : Continuous (logG F l) :=
  hF.comp_continuous (OnePoint.continuous_coe.comp (continuous_subtype_val.comp (continuous_mv l))) fun z => ⟨_, (mv l z).2, rfl⟩

theorem measurable_logG {F : SphereMap} (hF : ContinuousOn F half) (z : HP) : Measurable fun l => logG F l z := by
  have h : Continuous fun y : HP => F (pt y) :=
    hF.comp_continuous (OnePoint.continuous_coe.comp continuous_subtype_val) fun z => ⟨_, z.2, rfl⟩
  exact h.measurable.comp (measurable_mv z)

/-- The turn with the first hit of `A`. -/
def hitTurn (F : SphereMap) (A : Set Sph) (θ : ℝ) : BoundaryTurn :=
  ⟨θ, if θ ≤ 0 then .right else .left, fun l a => robT A (logG F l) a.η, fun l s => robT A (logG F l) fun t => ((s.sign * t : ℝ) : ℂ)⟩

theorem hitTurn_valid {F : SphereMap} (hF : ContinuousOn F half) (A : Set Sph) (θ : ℝ) : (hitTurn F A θ).valid := by
  refine ⟨?_, ?_, fun l a b t h => robT_congr (continuous_logG hF l) fun s hs => ?_⟩
  · exact measurable_robT (F := fun p : WordLog × Stage => logG F p.1) (Z := fun p => p.2.η)
      (fun z => (measurable_logG hF z).comp measurable_fst) (fun p => continuous_logG hF _)
      fun t => (PathMeasurable.measurable_eta_at t).comp measurable_snd
  · refine measurable_robT (F := fun p : WordLog × Side => logG F p.1) (Z := fun p t => ((p.2.sign * t : ℝ) : ℂ))
      (fun z => (measurable_logG hF z).comp measurable_fst) (fun p => continuous_logG hF _) fun t => ?_
    exact Complex.measurable_ofReal.comp (((show Measurable Side.sign from fun _ _ => trivial).comp measurable_snd).mul_const _)
  · have h1 : a.η ∘ min t = b.η ∘ min t := congrArg (fun p => p.2.2.1) h
    have h2 := congrFun h1 s
    simpa [min_eq_right hs] using h2

/-- **The turns of a program.** -/
def planOf (p : HitProgram) (D : HitBook) (F : SphereMap) : BoundaryPlan :=
  p.letters.mapIdx fun j θ => hitTurn F (p.aim D j) (θ - π)

variable {p : HitProgram} {D : HitBook} {F : SphereMap}

theorem planOf_length : (planOf p D F).length = p.letters.length := List.length_mapIdx

theorem planOf_get {j : ℕ} (hj : j < p.letters.length) :
    (planOf p D F)[j]? = some (hitTurn F (p.aim D j) (p.letters[j]?.getD 0 - π)) := by
  unfold planOf
  rw [List.getElem?_mapIdx, List.getElem?_eq_getElem hj]
  rfl

theorem mem_planOf {i : BoundaryTurn} (hi : i ∈ planOf p D F) : ∃ j, j < p.letters.length ∧ i = hitTurn F (p.aim D j) (p.letters[j]?.getD 0 - π) := by
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hi
  have hj' : j < p.letters.length := planOf_length (F := F) (D := D) ▸ hj
  have h1 := planOf_get (D := D) (F := F) hj'
  rw [List.getElem?_eq_getElem hj, Option.some_inj] at h1
  exact ⟨j, hj', he ▸ h1⟩

/-- The angles of the turns are between `-π/2` and `π/2`. -/
theorem letter_abs (hp : p.offered D) {j : ℕ} (hj : j < p.letters.length) : |p.letters[j]?.getD 0 - π| ≤ π / 2 := by
  have hm : p.letters[j]?.getD 0 ∈ p.letters := by
    rw [List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
  rcases hp.2 with h | ⟨s, rfl⟩
  · have h1 := h.2 _ hm
    unfold strictAngles at h1
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  · have h1 : (HitProgram.extreme s).letters = [s.θ + π] := rfl
    rw [h1, List.mem_singleton] at hm
    rw [h1, hm, add_sub_cancel_right]
    exact N47_2Fin.abs_θ s

theorem planOf_angles (hp : p.offered D) : ∀ i ∈ planOf p D F, |i.θ| ≤ π / 2 := fun i hi => by
  obtain ⟨j, hj, rfl⟩ := mem_planOf hi
  exact letter_abs hp hj

theorem letters_ne (hp : p.offered D) : p.letters ≠ [] := by
  rcases hp.2 with h | ⟨s, rfl⟩
  · exact h.1
  · simp [HitProgram.extreme, HitProgram.letters]

/-- **The plan of a program is valid.** -/
theorem planOf_valid (hF : ContinuousOn F half) (hp : p.offered D) : (planOf p D F).valid := by
  refine N47_2Fin.plan_valid (fun h => letters_ne hp ?_) (fun i hi => ?_) (planOf_angles hp)
  · rw [← List.length_eq_zero_iff, ← planOf_length (D := D) (F := F), h]; rfl
  · obtain ⟨j, -, rfl⟩ := mem_planOf hi
    exact hitTurn_valid hF _ _

end IGBlueprint.Lib.N47_3Fin
