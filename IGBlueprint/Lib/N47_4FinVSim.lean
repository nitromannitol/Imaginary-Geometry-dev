import IGBlueprint.Lib.N47_4FinVDic
import IGBlueprint.Lib.N47_3FinRet
import IGBlueprint.Lib.N42_4FinStr

/-!
# Node 47.4: the ranges of the dictionary are ranges of hit programs

`range_sub`: a point of the range of an interior program of the dictionary lies on the run of a hit program all of whose tests are met at interior
tips (`tips_inside`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin
open IGBlueprint.Lib.N40_1Fin (Al ds tm step_cut run_snoc run_append run_cons run_done al_append al_single)

variable {k : ℝ} {b : Steps} {F : SphereMap} {D : HitBook} {L : WordLog} {l : List (angs × ℕ)} {ψ : angs} {h : HField}

/-- A letter whose test does not fire is held. -/
theorem step_long {c : SwitchState} {i : Switch} (hr : c.runs k i.1) (hl : (c.strand k i.1).life ≤ i.2 c.record (c.strand k i.1)) :
    c.step k i = c.step k (IGBlueprint.hold i.1) ∧ (c.step k i).done = true := by
  have h1 : c.step k i = c.advance k i (c.strand k i.1) := ite_eq_left hr
  have h2 : c.step k (IGBlueprint.hold i.1) = c.advance k (IGBlueprint.hold i.1) (c.strand k i.1) := ite_eq_left hr
  rw [h1, h2]
  unfold SwitchState.advance
  have e1 : min (i.2 c.record (c.strand k i.1)) (c.strand k i.1).life = (c.strand k i.1).life := min_eq_right hl
  have e2 : min ((IGBlueprint.hold i.1).2 c.record (c.strand k i.1)) (c.strand k i.1).life = (c.strand k i.1).life := min_eq_right le_top
  have e3 : decide ((c.strand k i.1).life ≤ i.2 c.record (c.strand k i.1)) = true := decide_eq_true hl
  have e4 : decide ((c.strand k i.1).life ≤ (IGBlueprint.hold i.1).2 c.record (c.strand k i.1)) = true := decide_eq_true le_top
  simp only [e1, e2, e3, e4]
  refine ⟨rfl, ?_⟩
  split_ifs <;> rfl

theorem step_stuck {c : SwitchState} {i : Switch} (hr : ¬ c.runs k i.1) : (c.step k i).done = true ∧ (c.step k i).past = c.past := by
  have h1 : c.step k i = {c with done := true} := ite_eq_right hr
  rw [h1]; exact ⟨rfl, rfl⟩

/-- Cut a program at the first letter whose test does not fire inside. -/
theorem reduce_prog {c₀ : SwitchState} {E : ChordDictionary} {z : Sph} (v : List (angs × ℕ)) : ∀ (l : List (angs × ℕ)) (ψ : angs), Al k c₀ (ds E l) →
    c₀.interior k (ds E l ++ (ds E v ++ [IGBlueprint.hold ψ])) → z ∈ (c₀.run k (ds E l ++ (ds E v ++ [IGBlueprint.hold ψ]))).past.trace →
      ∃ (l' : List (angs × ℕ)) (ψ' : angs), Al k c₀ (ds E l') ∧ z ∈ (c₀.run k (ds E l' ++ [IGBlueprint.hold ψ'])).past.trace := by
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
theorem list_ds {E : ChordDictionary} {u : List Switch} (hu : ∀ i ∈ u, i ∈ E.letters angs) : ∃ l : List (angs × ℕ), ds E l = u := by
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

/-- **The ranges of the interior programs of the dictionary.** -/
theorem range_sub {p : List Switch} {z : Sph} (hp : p ∈ (dic L F D).programs angs) (hi : (s0 k b h).interior k p) (hz : z ∈ ((s0 k b h).run k p).past.trace) :
    ∃ (l : List (angs × ℕ)) (ψ : angs), Al k (s0 k b h) (ds (dic L F D) l) ∧ ∃ m, z ∈ (Outward.atStage k b (PL l ψ D F L) h m).state.past.trace := by
  obtain ⟨u, hu, θ, hθ, rfl⟩ := hp
  obtain ⟨v, rfl⟩ := list_ds hu
  obtain ⟨l, ψ, h1, h2⟩ := reduce_prog v [] ⟨θ, hθ⟩ trivial hi hz
  obtain ⟨m, hm⟩ := last_run (ψ := ψ) h1
  exact ⟨l, ψ, h1, m, hm ▸ h2⟩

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

end IGBlueprint.Lib.N47_4Fin
