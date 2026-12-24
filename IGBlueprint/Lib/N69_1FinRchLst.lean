import IGBlueprint.Lib.N69_1FinRchDef
import IGBlueprint.Lib.N47_4FinVSim

/-!
# Node 69.1 for any alphabet: the programs as lists of letters

The lemmas of `N47_4FinVDic` and `N47_4FinVSim` on `prg l ψ`, for the angles `angA A` of any alphabet `A`; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_1Rch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin
open IGBlueprint.Lib.N40_1Fin (Al ds tm step_cut run_snoc run_append run_cons run_done al_append al_single)
open IGBlueprint.Lib.N47_4Fin (nm evr dic s0 step_long step_stuck)

/-- The angles of the alphabet, shifted. -/
def angA (A : Set ℝ) : Set ℝ := {ψ | ψ + π ∈ A}

variable {A : Set ℝ} {k : ℝ} {b : Steps} {F : SphereMap} {D : HitBook} {L : WordLog} {l : List (angA A × ℕ)} {ψ : angA A} {h : HField}

/-- The hit program of a list of letters and a last angle. -/
def prg (l : List (angA A × ℕ)) (ψ : angA A) : HitProgram := ⟨l.map fun i => ((i.1 : ℝ) + π, nm i.2), some (ψ + π)⟩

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
abbrev PL (l : List (angA A × ℕ)) (ψ : angA A) (D : HitBook) (F : SphereMap) (L : WordLog) : BoundaryPlan := after (planOf (prg l ψ) D F) L

theorem pl_get {j : ℕ} (hj : j < l.length) :
    (PL l ψ D F L)[j]? = some (shiftT L (hitTurn F (pt '' D.tests (nm l[j].2)) l[j].1)) := by
  rw [after_get, planOf_get (by rw [prg_length]; omega), prg_letter hj, prg_aim hj]; rfl

theorem pl_last : (PL l ψ D F L)[l.length]? = some (shiftT L (hitTurn F ∅ ψ)) := by
  rw [after_get, planOf_get (by rw [prg_length]; omega), prg_last, prg_aim_last]; rfl

theorem pl_length : (PL l ψ D F L).length = l.length + 1 := by rw [after_length, planOf_length, prg_length]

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

/-- Cut a program at the first letter whose test does not fire inside. -/
theorem reduce_prog {c₀ : SwitchState} {E : ChordDictionary} {z : Sph} (v : List (angA A × ℕ)) : ∀ (l : List (angA A × ℕ)) (ψ : angA A), Al k c₀ (ds E l) →
    c₀.interior k (ds E l ++ (ds E v ++ [IGBlueprint.hold ψ])) → z ∈ (c₀.run k (ds E l ++ (ds E v ++ [IGBlueprint.hold ψ]))).past.trace →
      ∃ (l' : List (angA A × ℕ)) (ψ' : angA A), Al k c₀ (ds E l') ∧ z ∈ (c₀.run k (ds E l' ++ [IGBlueprint.hold ψ'])).past.trace := by
  induction v with
  | nil => exact fun l ψ ha _ hz => ⟨l, ψ, ha, hz⟩
  | cons i v ih =>
    intro l ψ ha hi hz
    have e : ds E l ++ (ds E (i :: v) ++ [IGBlueprint.hold ψ]) = ds E l ++ ((i.1 : ℝ), E i.1 i.2) :: (ds E v ++ [IGBlueprint.hold ψ]) := rfl
    rw [e] at hi hz
    have e' : ds E (l ++ [i]) = ds E l ++ [((i.1 : ℝ), E i.1 i.2)] := by unfold ds; rw [List.map_append]; rfl
    set c := c₀.run k (ds E l) with hc
    have hcut : (c.step k ((i.1 : ℝ), E i.1 i.2)).done = true → z ∈ (c.step k ((i.1 : ℝ), E i.1 i.2)).past.trace := fun hd => by
      rw [run_append, run_cons, run_done _ hd] at hz; exact hz
    by_cases hr : c.runs k (i.1 : ℝ)
    · by_cases hl : (c.strand k i.1).life ≤ E i.1 i.2 c.record (c.strand k i.1)
      · obtain ⟨h1, h2⟩ := step_long (i := ((i.1 : ℝ), E i.1 i.2)) hr hl
        refine ⟨l, i.1, ha, ?_⟩
        rw [run_snoc]
        have := hcut h2
        rwa [h1] at this
      · have hav : c.available k ((i.1 : ℝ), E i.1 i.2) := hi (ds E l) _ _ rfl (by simp) hr (not_le.1 hl)
        refine ih (l ++ [i]) ψ (by rw [e', al_append, al_single]; exact ⟨ha, hav⟩) ?_ ?_
        · rw [e', List.append_assoc]; exact hi
        · rw [e', List.append_assoc]; exact hz
    · obtain ⟨h1, h2⟩ := step_stuck (i := ((i.1 : ℝ), E i.1 i.2)) hr
      refine ⟨l, i.1, ha, ?_⟩
      rw [run_snoc, (step_stuck (i := IGBlueprint.hold i.1) hr).2]
      have := hcut h1
      rwa [h2] at this

/-- The letters of the dictionary as a list of indices. -/
theorem list_ds {E : ChordDictionary} {u : List Switch} (hu : ∀ i ∈ u, i ∈ E.letters (angA A)) : ∃ l : List (angA A × ℕ), ds E l = u := by
  induction u with
  | nil => exact ⟨[], rfl⟩
  | cons i u ih =>
    obtain ⟨l, hl⟩ := ih fun j hj => hu j (List.mem_cons_of_mem _ hj)
    obtain ⟨a1, m, a2⟩ := hu i List.mem_cons_self
    refine ⟨(⟨i.1, a1⟩, m) :: l, ?_⟩
    show (i.1, E i.1 m) :: ds E l = i :: u
    rw [hl, ← a2]

/-- The last letter is held to its first end. -/
theorem last_run (ha : Al k (s0 k b h) (ds (dic L F D) l)) :
    ∃ m, ((s0 k b h).run k (ds (dic L F D) l ++ [IGBlueprint.hold ψ])).past = (Outward.atStage k b (PL l ψ D F L) h m).state.past := by
  obtain ⟨h1, h2⟩ := sim_run (ψ := ψ) ha le_rfl
  rw [List.take_length] at h1 h2
  rw [run_snoc]
  set c := (s0 k b h).run k (ds (dic L F D) l) with hc
  by_cases hr : c.runs k (ψ : ℝ)
  · refine ⟨l.length + 1, ?_⟩
    rw [atStage_succ, h1]
    set x : Outward := ⟨c, c.record.map evr, l.length⟩ with hx
    have he : ¬ x.ended (PL l ψ D F L) := by
      rintro (h4 | h4)
      · rw [show x.state.done = false from h2] at h4; exact Bool.noConfusion h4
      · rw [pl_length] at h4
        have : l.length + 1 ≤ l.length := h4
        omega
    rw [step_flow (i := shiftT L (hitTurn F ∅ ψ)) he pl_last hr]
    have h3 : (shiftT L (hitTurn F ∅ ψ)).test x.log (x.state.strand k ψ) = ⊤ := robT_empty _ _
    show (c.step k (IGBlueprint.hold ψ)).past = (c.advance k ((ψ : ℝ), fun _ _ => (shiftT L (hitTurn F ∅ ψ)).test x.log (x.state.strand k ψ)) (c.strand k ψ)).past
    rw [h3]
    have h4 : c.step k (IGBlueprint.hold ψ) = c.advance k (IGBlueprint.hold ψ) (c.strand k ψ) := ite_eq_left hr
    rw [h4]; rfl
  · refine ⟨l.length, ?_⟩
    rw [h1, (step_stuck (i := IGBlueprint.hold ψ) hr).2]

/-- The end of the next stage of a good program lies inside. -/
theorem tips_inside (hP : Path k b (PL l ψ D F L) h) (ha : Al k (s0 k b h) (ds (dic L F D) l)) {j : ℕ} (hj : j < l.length) :
    (Outward.atStage k b (PL l ψ D F L) h (j + 1)).insideTip := by
  obtain ⟨h1, h2, h3⟩ := al_take ha hj
  obtain ⟨e1, e2⟩ := sim_run (ψ := ψ) ha hj.le
  obtain ⟨e3, e4⟩ := sim_run (ψ := ψ) ha (Nat.succ_le_of_lt hj)
  have hg := ((hP.st j).live (by rw [e1]; exact e2)).1.geo
  have hg' := ((hP.st (j + 1)).live (by rw [e3]; exact e4)).1.geo
  have hl := hP.launch j _ (by rw [e1]; exact pl_get hj) (by rw [e1]; exact h3.1)
  rw [e1] at hg hl
  rw [e3, h1, run_snoc, step_cut h3] at hg' ⊢
  set c := (s0 k b h).run k (ds (dic L F D) (l.take j)) with hc
  set i : Switch := ((l[j].1 : ℝ), dic L F D l[j].1 l[j].2) with hi
  have hreg : Reg (c.turn k i.1) (c.strand k i.1) := hl.ok.reg
  refine ⟨?_, evr (i.1, RootData.stopped (c.strand k i.1) (tm c k i)), ?_, ?_, rfl, rfl⟩
  · show (N40_1Fin.cut c k i).past.finish ∈ half
    rw [show (N40_1Fin.cut c k i).past.finish = _ from hg'.tip.symm]
    show c.chart ((c.strand k i.1).zipChart (tm c k i) (pt 0)) ∈ half
    rw [(N4_6PostPhys.zipChart_geom hreg.gen hreg.fr.1 hreg.zero (N40_1Fin.tm_pos h3) (N40_1Fin.tm_lt h3)).2.2.2]
    exact (hg.up ⟨_, h3.2.2.2, rfl⟩).1
  · show ((c.record ++ [_]).map evr).getLast? = _
    rw [List.map_append]
    exact List.getLast?_concat
  · show (0 : ℝ≥0∞) < ((tm c k i : ℝ≥0) : ℝ≥0∞)
    exact ENNReal.coe_pos.2 (N40_1Fin.tm_pos h3)

end IGBlueprint.Lib.N69_1Rch
