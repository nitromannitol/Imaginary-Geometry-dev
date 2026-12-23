import IGBlueprint.Lib.N47_4FinDefs
import IGBlueprint.Lib.N47_3FinTrf
import IGBlueprint.Lib.N47_3FinHat
import IGBlueprint.Lib.N40_4FinQLoc
import IGBlueprint.Lib.N1_1RestartJoin

/-!
# Node 47.4, `InStep`: stops at rational times

`capP V j i m q`: the first `j` letters of `V`, then the letter `i`, which also stops at the time `q` if its log has `m` entries. `cap_run`: the runs of
the two plans are the same up to the stage with this log. `cap_tip`: the capped run ends at the point of the strand at the time `q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin IGBlueprint.Lib.N47_2Fin

variable {k : ℝ} {b : Steps} {v v' V : BoundaryPlan} {c x : Outward} {i i' : BoundaryTurn} {j m n : ℕ} {q : ℝ≥0} {h : HField}

/-- The letter `i` with one more stop. -/
def cap (m : ℕ) (q : ℝ≥0) (i : BoundaryTurn) : BoundaryTurn :=
  ⟨i.θ, i.atTie, fun l a => if l.length = m then min (i.test l a) q else i.test l a, i.walk⟩

def capP (V : BoundaryPlan) (j : ℕ) (i : BoundaryTurn) (m : ℕ) (q : ℝ≥0) : BoundaryPlan := V.take j ++ [cap m q i]

theorem cap_valid (hi : i.valid) (m : ℕ) (q : ℝ≥0) : (cap m q i).valid := by
  refine ⟨?_, hi.2.1, fun l a b t h => ?_⟩
  · have h1 : MeasurableSet {p : WordLog × Stage | p.1.length = m} := (measurable_length.comp measurable_fst) (measurableSet_singleton m)
    exact Measurable.ite h1 (hi.1.min measurable_const) hi.1
  · show (if _ then _ else _) ≤ _ ↔ (if _ then _ else _) ≤ _
    split_ifs
    · rw [min_le_iff, min_le_iff, hi.2.2 l a b t h]
    · exact hi.2.2 l a b t h

theorem capP_strict (hV : V.strict) (hj : V[j]? = some i) : (capP V j i m q).strict := by
  have hi : i ∈ V := List.mem_of_getElem? hj
  have hm : ∀ a ∈ capP V j i m q, a.valid ∧ ∃ a' ∈ V, a.θ = a'.θ := fun a ha => by
    rcases List.mem_append.1 ha with h | h
    · have := List.mem_of_mem_take h; exact ⟨hV.1.2.1 a this, a, this, rfl⟩
    · rw [List.mem_singleton.1 h]; exact ⟨cap_valid (hV.1.2.1 i hi) m q, i, hi, rfl⟩
  refine ⟨⟨by unfold capP; simp, fun a ha => (hm a ha).1, fun a ha a' ha' => ?_⟩, fun a ha => ?_⟩
  · obtain ⟨-, y, hy, e⟩ := hm a ha
    obtain ⟨-, y', hy', e'⟩ := hm a' ha'
    rw [e, e']; exact hV.1.2.2 y hy y' hy'
  · obtain ⟨-, y, hy, e⟩ := hm a ha
    rw [e]; exact hV.2 y hy

/-- What the runs need to know of two plans which agree until one more stop. -/
structure Caps (v v' : BoundaryPlan) (j : ℕ) (i i' : BoundaryTurn) (n : ℕ) (q : ℝ≥0) : Prop where
  old : v[j]? = some i
  lt : ∀ m < j, v'[m]? = v[m]?
  new : v'[j]? = some i'
  len : v'.length = j + 1
  ang : i'.θ = i.θ
  tie : i'.atTie = i.atTie
  walk : i'.walk = i.walk
  test : ∀ l a, l.length ≠ n → i'.test l a = i.test l a
  stop : ∀ l a, l.length = n → i'.test l a = min (i.test l a) q

theorem capP_caps (hj : V[j]? = some i) (l : WordLog) (n : ℕ) :
    Caps (after V l) (after (capP V j i (l.length + n) q) l) j (shiftT l i) (shiftT l (cap (l.length + n) q i)) n q := by
  have hjl : j < V.length := (List.getElem?_eq_some_iff.1 hj).1
  have hl : (V.take j).length = j := by rw [List.length_take, min_eq_left hjl.le]
  refine ⟨by rw [after_get, hj]; rfl, fun m hm => ?_, ?_, ?_, rfl, rfl, rfl, fun r a hr => ?_, fun r a hr => ?_⟩
  · rw [after_get, after_get]; unfold capP
    rw [List.getElem?_append_left (by rw [hl]; exact hm), List.getElem?_take, ite_eq_left hm]
  · rw [after_get]; unfold capP
    rw [List.getElem?_append_right hl.le, hl, Nat.sub_self]; rfl
  · rw [after_length]; unfold capP; rw [List.length_append, hl]; rfl
  · show (if (l ++ r).length = _ then _ else _) = _
    rw [ite_eq_right (by rw [List.length_append]; omega)]; rfl
  · show (if (l ++ r).length = _ then _ else _) = _
    rw [ite_eq_left (by rw [List.length_append]; omega)]; rfl

theorem len_step (h : ¬ x.ended v) : (x.step k v).log.length = x.log.length + 1 := by
  obtain ⟨-, a, -, ha⟩ := exists_turn h
  by_cases hr : x.state.runs k a.θ
  · rw [step_flow h ha hr]; unfold Outward.flow Outward.push; simp
  · rw [step_walk h ha hr]; unfold Outward.goAlong Outward.push; simp

theorem log_len (h : ¬ (runOf k v c n).ended v) : (runOf k v c n).log.length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : ¬ (runOf k v c n).ended v := fun h1 => h (by
      have e : runOf k v c (n + 1) = runOf k v c n := atStage_ended (Nat.le_succ n) h1
      rw [e]; exact h1)
    rw [Run.succ_eq, len_step h1, ih h1]

/-- **The runs are the same up to the stop.** -/
theorem cap_run (hC : Caps v v' j i i' n q) (hn : ¬ (runOf k v c n).ended v) (hidx : (runOf k v c n).index = j) :
    ∀ m ≤ n, runOf k v' c m = runOf k v c m := by
  have hjl : j < v.length := (List.getElem?_eq_some_iff.1 hC.old).1
  intro m
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih =>
    intro hm
    rw [Run.succ_eq, Run.succ_eq, ih (Nat.le_of_succ_le hm)]
    have he : ¬ (runOf k v c m).ended v := fun h1 => hn (by
      have e : runOf k v c n = runOf k v c m := atStage_ended (Nat.le_of_succ_le hm) h1
      rw [e]; exact h1)
    have hle : (runOf k v c m).index ≤ j := hidx ▸ index_mono (Nat.le_of_succ_le hm)
    have hlen := log_len he
    set x := runOf k v c m
    obtain ⟨hd, a, -, ha⟩ := exists_turn he
    have he' : ¬ x.ended v' := by
      rintro (h | h)
      · rw [hd] at h; exact Bool.noConfusion h
      · rw [hC.len] at h; omega
    rcases hle.lt_or_eq with h2 | h2
    · have ha' : v'[x.index]? = some a := by rw [hC.lt _ h2]; exact ha
      by_cases hr : x.state.runs k a.θ
      · rw [step_flow he ha hr, step_flow he' ha' hr]
      · rw [step_walk he ha hr, step_walk he' ha' hr]
    · obtain rfl : i = a := by have := hC.old; rw [← h2, ha] at this; exact (Option.some_injective _ this).symm
      have ha' : v'[x.index]? = some i' := by rw [h2]; exact hC.new
      have ht : ∀ a, i'.test x.log a = i.test x.log a := fun a => hC.test _ a (by omega)
      by_cases hr : x.state.runs k i.θ
      · rw [step_flow he ha hr, step_flow he' ha' (hC.ang ▸ hr)]
        unfold Outward.flow Outward.push; rw [hC.ang]; simp only [ht]
      · rw [step_walk he ha hr, step_walk he' ha' (hC.ang ▸ hr)]
        unfold Outward.goAlong Outward.push; rw [hC.ang, hC.tie, hC.walk]

/-- **The end of the capped run.** -/
theorem cap_tip (hC : Caps v v' j i i' n q) (hP : N42_1Fin.Path k (c.stepMean k) v c.state.h) (hn : ¬ (runOf k v c n).ended v)
    (hidx : (runOf k v c n).index = j) (hr : (runOf k v c n).state.runs k i.θ) (hq0 : 0 < q) (hq : (q : ℝ≥0∞) < ftime (runOf k v c n) k i)
    (hH : ((runOf k v c n).state.strand k i.θ).η q ∈ H) :
    (runOf k v' c (n + 1)).ended v' ∧ (runOf k v' c (n + 1)).insideTip ∧
      (runOf k v' c (n + 1)).state.past.finish = (runOf k v c n).state.chart (pt (((runOf k v c n).state.strand k i.θ).η q)) := by
  have h1 := cap_run hC hn hidx n le_rfl
  have hlen := log_len hn
  obtain ⟨hd, a, -, ha⟩ := exists_turn hn
  have hv : v[(runOf k v c n).index]? = some i := by rw [hidx]; exact hC.old
  have hg0 := (hP.launch n i hv hr).ok
  have hfit0 := ((hP.st n).live hd).1
  rw [Run.succ_eq, h1]
  set x := runOf k v c n
  have hg : StrandOK k (x.state.turn k i.θ) (x.state.strand k i.θ) := hg0
  have hfit : Fit k (c.stepMean k) v x.state.chart x.state.past x.state.w x.state.last := hfit0
  have he' : ¬ x.ended v' := by
    rintro (h | h)
    · rw [hd] at h; exact Bool.noConfusion h
    · rw [hC.len] at h; omega
  have ha' : v'[x.index]? = some i' := by rw [hidx]; exact hC.new
  have hql : (q : ℝ≥0∞) < (x.state.strand k i.θ).life := hq.trans_le (min_le_right _ _)
  have htest : i'.test x.log (x.state.strand k i'.θ) = q := by
    rw [hC.ang, hC.stop _ _ hlen]; exact min_eq_right (hq.le.trans (min_le_left _ _))
  have hft : ftime x k i' = q := by
    unfold ftime; rw [htest, hC.ang]; exact min_eq_left hql.le
  have hle : i'.test x.log (x.state.strand k i'.θ) ≤ (x.state.strand k i'.θ).life := by rw [htest, hC.ang]; exact hql.le
  rw [step_flow he' ha' (hC.ang.symm ▸ hr), flow_fin (by rw [hft]; exact ENNReal.coe_lt_top)]
  have hfin : (x.state.past.join (((x.state.strand k i'.θ).segment (ftime x k i').toNNReal).map x.state.chart)).finish =
      x.state.chart (pt ((x.state.strand k i.θ).η q)) := by
    rw [hft, hC.ang, ENNReal.toNNReal_coe]
    have hs := N7_3Fin.map_facts (seg_sub hg.reg hql.le) hfit.geo.cont
    rw [N1_1.join_finish _ _ (by rw [hs.1, seg_start hg.reg, hfit.geo.tip]), hs.2.1, N40_4Fin.seg_finish hg.reg]
  refine ⟨Or.inr ?_, ⟨?_, _, List.getLast?_concat, ?_, rfl, ?_⟩, hfin⟩
  · show v'.length ≤ if _ then _ else _
    rw [ite_eq_left hle, hC.len, hidx]
  · show (x.state.past.join _).finish ∈ half
    rw [hfin]; exact (hfit.geo.up ⟨_, hH, rfl⟩).1
  · show 0 < ftime x k i'
    rw [hft]; exact ENNReal.coe_pos.2 hq0
  · show decide _ = false
    rw [decide_eq_false_iff_not, htest, hC.ang, not_le]; exact hql

end IGBlueprint.Lib.N47_4Fin
