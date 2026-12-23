import IGBlueprint.Lib.N47_3FinTrf
import IGBlueprint.Lib.N42_3Fin
import IGBlueprint.Lib.N47_4FinDefs

/-!
# Node 47.4: the dictionary of the first hits

`dic L F D`: the own tests which are the first hits of the tests of the book `D`, read behind the log `L`. `sim_run`: a program of this dictionary with
all cuts at interior tips is the run of the plan of a hit program.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin
open IGBlueprint.Lib.N40_1Fin (Al ds tm step_cut run_snoc run_append al_append al_single)

/-- An enumeration of the names of the tests. -/
def nm : ℕ → HitName := (exists_surjective_nat HitName).choose

theorem nm_surj : Function.Surjective nm := (exists_surjective_nat HitName).choose_spec

/-- The event of one entry of a record. -/
def evr (p : ℝ × Stage) : WordEvent := ⟨p.1, some p.2, none, p.2.life, false, true⟩

theorem measurable_evr : Measurable evr := by
  refine measurable_comap_iff.2 ?_
  exact measurable_fst.prodMk ((measurable_some₁ measurable_snd).prodMk (measurable_const.prodMk
    ((PathMeasurable.measurable_life.comp measurable_snd).prodMk (measurable_const.prodMk measurable_const))))

/-- **The dictionary of the first hits.** -/
def dic (L : WordLog) (F : SphereMap) (D : HitBook) : ChordDictionary :=
  fun _ n r a => robT (pt '' D.tests (nm n)) (logG F (L ++ r.map evr)) a.η

theorem dic_valid {F : SphereMap} (hF : ContinuousOn F half) (L : WordLog) (D : HitBook) (θ : ℝ) (n : ℕ) : (dic L F D θ n).valid := by
  have h1 : Measurable fun r : SwitchRecord => L ++ r.map evr :=
    measurable_append measurable_const (measurable_map (f := fun _ => evr) measurable_id (measurable_evr.comp measurable_snd))
  refine ⟨?_, fun r a b t h => robT_congr (continuous_logG hF _) fun s hs => ?_⟩
  · exact measurable_robT (F := fun p : SwitchRecord × Stage => logG F (L ++ p.1.map evr)) (Z := fun p => p.2.η)
      (fun z => (measurable_logG hF z).comp (h1.comp measurable_fst)) (fun p => continuous_logG hF _)
      fun t => (PathMeasurable.measurable_eta_at t).comp measurable_snd
  · have h1 : a.η ∘ min t = b.η ∘ min t := congrArg (fun p => p.2.2.1) h
    have h2 := congrFun h1 s
    simpa [min_eq_right hs] using h2

/-- The angles. -/
def angs : Set ℝ := {ψ | ψ + π ∈ rationalAngles}

/-- The hit program of a list of letters and a last angle. -/
def prg (l : List (angs × ℕ)) (ψ : angs) : HitProgram := ⟨l.map fun i => ((i.1 : ℝ) + π, nm i.2), some (ψ + π)⟩

variable {k : ℝ} {b : Steps} {F : SphereMap} {D : HitBook} {L : WordLog} {l : List (angs × ℕ)} {ψ : angs} {h : HField}

theorem prg_letters : (prg l ψ).letters = (l.map fun i => (i.1 : ℝ) + π) ++ [(ψ : ℝ) + π] := by
  unfold prg HitProgram.letters
  rw [List.map_map]; rfl

theorem prg_length : (prg l ψ).letters.length = l.length + 1 := by rw [prg_letters]; simp

theorem prg_letter {j : ℕ} (hj : j < l.length) : (prg l ψ).letters[j]?.getD 0 - π = (l[j].1 : ℝ) := by
  rw [prg_letters, List.getElem?_append_left (by simpa using hj)]
  simp [hj]

theorem prg_last : (prg l ψ).letters[l.length]?.getD 0 - π = (ψ : ℝ) := by
  rw [prg_letters, List.getElem?_append_right (by simp)]
  simp

theorem prg_aim {j : ℕ} (hj : j < l.length) : (prg l ψ).aim D j = pt '' D.tests (nm l[j].2) := by
  unfold HitProgram.aim prg
  simp [hj]

theorem prg_aim_last : (prg l ψ).aim D l.length = ∅ := by
  unfold HitProgram.aim prg
  simp

/-- The plan of the program behind the log `L`. -/
abbrev PL (l : List (angs × ℕ)) (ψ : angs) (D : HitBook) (F : SphereMap) (L : WordLog) : BoundaryPlan := after (planOf (prg l ψ) D F) L

theorem pl_get {j : ℕ} (hj : j < l.length) :
    (PL l ψ D F L)[j]? = some (shiftT L (hitTurn F (pt '' D.tests (nm l[j].2)) l[j].1)) := by
  rw [after_get, planOf_get (by rw [prg_length]; omega), prg_letter hj, prg_aim hj]; rfl

theorem pl_last : (PL l ψ D F L)[l.length]? = some (shiftT L (hitTurn F ∅ ψ)) := by
  rw [after_get, planOf_get (by rw [prg_length]; omega), prg_last, prg_aim_last]; rfl

theorem pl_length : (PL l ψ D F L).length = l.length + 1 := by rw [after_length, planOf_length, prg_length]

/-- The state at the start. -/
abbrev s0 (k : ℝ) (b : Steps) (h : HField) : SwitchState := SwitchState.start k b 0 h

theorem al_take (ha : Al k (s0 k b h) (ds (dic L F D) l)) {j : ℕ} (hj : j < l.length) :
    ds (dic L F D) (l.take (j + 1)) = ds (dic L F D) (l.take j) ++ [((l[j].1 : ℝ), dic L F D l[j].1 l[j].2)] ∧
      Al k (s0 k b h) (ds (dic L F D) (l.take j)) ∧
        ((s0 k b h).run k (ds (dic L F D) (l.take j))).available k ((l[j].1 : ℝ), dic L F D l[j].1 l[j].2) := by
  have h1 : l.take (j + 1) = l.take j ++ [l[j]] := by rw [List.take_succ_eq_append_getElem hj]
  have h2 : ds (dic L F D) (l.take (j + 1)) = ds (dic L F D) (l.take j) ++ [((l[j].1 : ℝ), dic L F D l[j].1 l[j].2)] := by
    rw [h1]; unfold ds; rw [List.map_append]; rfl
  have h3 : ds (dic L F D) l = ds (dic L F D) (l.take (j + 1)) ++ ds (dic L F D) (l.drop (j + 1)) := by
    unfold ds; rw [← List.map_append, List.take_append_drop]
  rw [h3, al_append, h2, al_append, al_single] at ha
  exact ⟨h2, ha.1.1, ha.1.2⟩

/-- **A program of the dictionary with all cuts at interior tips is the run of the plan.** -/
theorem sim_run (ha : Al k (s0 k b h) (ds (dic L F D) l)) {j : ℕ} (hj : j ≤ l.length) :
    Outward.atStage k b (PL l ψ D F L) h j =
      ⟨(s0 k b h).run k (ds (dic L F D) (l.take j)), ((s0 k b h).run k (ds (dic L F D) (l.take j))).record.map evr, j⟩ ∧
      ((s0 k b h).run k (ds (dic L F D) (l.take j))).done = false := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := al_take ha (Nat.lt_of_succ_le hj)
    obtain ⟨ih, hd⟩ := ih (Nat.le_of_succ_le hj)
    rw [atStage_succ, ih, h1, run_snoc, step_cut h3]
    refine ⟨?_, rfl⟩
    set c := (s0 k b h).run k (ds (dic L F D) (l.take j)) with hc
    set i : Switch := ((l[j].1 : ℝ), dic L F D l[j].1 l[j].2) with hi
    set x : Outward := ⟨c, c.record.map evr, j⟩ with hx
    set i' : BoundaryTurn := shiftT L (hitTurn F (pt '' D.tests (nm l[j].2)) l[j].1) with hi'
    have he : ¬ x.ended (PL l ψ D F L) := by
      rintro (h4 | h4)
      · rw [show x.state.done = false from hd] at h4; exact Bool.noConfusion h4
      · rw [pl_length] at h4
        have : l.length + 1 ≤ j := h4
        omega
    have ht : i'.test x.log (x.state.strand k i'.θ) = i.2 c.record (c.strand k i.1) := rfl
    have hf : ftime x k i' = i.2 c.record (c.strand k i.1) := by
      unfold ftime; rw [ht]; exact min_eq_left h3.2.2.1.le
    have hf' : ftime x k i' < ⊤ := by rw [hf]; exact h3.2.2.1.trans_le le_top
    rw [step_flow (i := i') he (pl_get (Nat.lt_of_succ_le hj)) h3.1, flow_fin hf', hf, ht]
    have e1 : cutStage (c.strand k i.1) (i.2 c.record (c.strand k i.1)) = RootData.stopped (c.strand k i.1) (tm c k i) :=
      ite_eq_right h3.2.2.1.ne_top
    have e2 : (RootData.stopped (c.strand k i.1) (tm c k i)).life = i.2 c.record (c.strand k i.1) := N40_1Fin.tm_coe h3
    have e3 : (N40_1Fin.cut c k i).record.map evr = c.record.map evr ++
        [⟨i.1, some (cutStage (c.strand k i.1) (i.2 c.record (c.strand k i.1))), none, i.2 c.record (c.strand k i.1), false, true⟩] := by
      show (c.record ++ [_]).map evr = _
      rw [List.map_append, e1]
      show _ ++ [evr _] = _
      unfold evr
      rw [e2]
    have d1 : decide ((x.state.strand k i'.θ).life ≤ i.2 c.record (c.strand k i.1)) = false := decide_eq_false (not_le.2 h3.2.2.1)
    have d2 : i.2 c.record (c.strand k i.1) ≤ (x.state.strand k i'.θ).life := h3.2.2.1.le
    rw [e3, d1, decide_eq_true d2, ite_eq_left d2]
    rfl

end IGBlueprint.Lib.N47_4Fin
