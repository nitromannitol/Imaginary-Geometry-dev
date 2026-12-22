import IGBlueprint.Lib.N30_5FinMkDefs
import IGBlueprint.Lib.N30_5FinHelRec

/-!
# Node 30.5, `MarkedOn`: the record after one request is cut earlier

`recut j (t, L)`: from a full record `L` the full record of the schedule whose request `j` is cut at `t`
(`recut_eq`). `del j (t, L)` is the change of the origin (`del_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMk

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3FinAdv

variable {n m : ℕ} (U : Window) (z : Fin n → ℂ)

/-! ### Entries -/

/-- Turn the ray of an entry. -/
def shE (δ : ℤ) (e : Entry n) : Entry n :=
  (e.1, e.2.1, e.2.2.1, if e.2.1 = .seed then default else Ray.addIndex e.2.2.2 δ)

/-- Cut the ray of an entry at `t`. -/
def cutE (t : ℝ) (e : Entry n) : Entry n := (e.1, .cut t, true, fun k => N27_3K2.absR (t, e.2.2.2 k))

theorem measurable_shE : Measurable fun q : ℤ × Entry n => shE q.1 q.2 := by
  have hc : Measurable fun q : ℤ × Entry n => q.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  refine (measurable_fst.comp measurable_snd).prodMk (hc.prodMk
    ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk ?_))
  refine Measurable.ite (hc measurableSet_seed) measurable_const ?_
  exact measurable_rayAddIndex.comp ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    measurable_snd))).prodMk measurable_fst)

theorem measurable_cutE : Measurable fun q : ℝ × Entry n => cutE q.1 q.2 := by
  have hr : Measurable fun q : ℝ × Entry n => q.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  refine (measurable_fst.comp measurable_snd).prodMk ((measurable_cutOf.comp measurable_fst).prodMk
    (measurable_const.prodMk (measurable_pi_iff.2 fun k => ?_)))
  exact N27_3K2.meas_absR.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp hr))

variable {U z}

theorem shE_rep1 (g : Fin n → Ray) (ref δ : ℤ) (r : Request n) :
    shE δ (rep1 U z g .all ref r) = rep1 U z g .all (ref - δ) r := by
  have hs : r.shows .all = true := rfl
  unfold shE rep1
  by_cases h : r.atCut = .seed
  · simp [h]
  · simp only [hs, ite_true, ite_eq_right h]
    rw [ray_addIndex_addIndex]
    congr 4
    ring

theorem cutE_rep1 {p : Seed} {g : Fin n → Ray} (hN : ∀ i, Rg p (around U (z i)) (g i)) (ref : ℤ) {r : Request n}
    {t : ℝ} (b : Bool) (h : (∃ a, r.atCut = .cut a ∧ t ≤ a) ∨ r.atCut = .full) :
    cutE t (rep1 U z g .all ref r) = rep1 U z g .all ref ⟨r.label, .cut t, b⟩ := by
  have hs : ∀ r : Request n, r.shows .all = true := fun _ => rfl
  have h0 : r.atCut ≠ .seed := by rcases h with ⟨a, h, -⟩ | h <;> simp [h]
  unfold cutE rep1
  simp only [hs, ite_true, ite_eq_right h0, reduceCtorEq, ite_false]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun k => ?_)))
  have hg := ((hN r.label).adm k).good
  rcases h with ⟨a, h, hta⟩ | h
  · rw [h]
    show N27_3K2.absR (t, ((g r.label k).absolute a).addIndex (-ref)) = ((g r.label k).absolute t).addIndex (-ref)
    rw [N27_3K2.absR_eq (r := (t, ((g r.label k).absolute a).addIndex (-ref)))
      (good_addIndex (good_absolute hg a) _)]
    show (((g r.label k).absolute a).absolute t).addIndex (-ref) = _
    rw [absolute_absolute _ hta]
  · rw [h]
    exact N27_3K2.absR_eq (r := (t, (g r.label k).addIndex (-ref))) (good_addIndex hg _)

/-! ### The origin of a list of entries -/

/-- The integer of the first entry which is not a seed. -/
def ori (U : Window) (z : Fin n → ℂ) : (k : ℕ) → (Fin k → Entry n) → ℤ
  | 0, _ => 0
  | k + 1, f => if (f 0).2.1 = .seed then ori U z k fun i => f i.succ else ixE U z (f 0)

theorem measurable_ori (k : ℕ) : Measurable (ori U z k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h0 : Measurable fun f : Fin (k + 1) → Entry n => (f 0).2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_pi_apply 0))
    refine Measurable.ite (h0 measurableSet_seed) (ih.comp ?_) ((measurable_ixE U z).comp (measurable_pi_apply 0))
    exact measurable_pi_iff.2 fun i => measurable_pi_apply i.succ

/-- The origin in the plane. -/
theorem ori_rep1 {p : Seed} {g : Fin n → Ray} (hN : ∀ i, Rg p (around U (z i)) (g i)) (hU : U = ⊤) (ref : ℤ) :
    ∀ (k : ℕ) (f : Fin k → Request n), (∃ i, (f i).atCut ≠ .seed) →
      ori U z k (fun i => rep1 U z g .all ref (f i)) = Request.origin U z g (List.ofFn f) - ref := by
  intro k
  induction k with
  | zero => rintro f ⟨i, -⟩; exact i.elim0
  | succ k ih =>
    intro f hf
    have hc : (rep1 U z g .all ref (f 0)).2.1 = (f 0).atCut := rfl
    unfold Request.origin ori
    rw [ite_eq_left hU, List.ofFn_succ, List.find?_cons]
    by_cases h0 : (f 0).atCut = .seed
    · obtain ⟨i, hi⟩ := hf
      have h1 : ∃ i : Fin k, (f i.succ).atCut ≠ .seed := by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · exact absurd h0 hi
        · exact ⟨i, hi⟩
      have h2 := ih (fun i => f i.succ) h1
      unfold Request.origin at h2
      rw [ite_eq_left hU] at h2
      simp only [hc, h0, ite_true, bne_self_eq_false]
      exact h2
    · have h3 : ((f 0).atCut != .seed) = true := by simpa using h0
      simp only [hc, ite_eq_right h0, h3]
      exact ixE_rep1 hN ref (f 0) h0

/-! ### Cutting one request of a record -/

variable [NeZero n]

/-- The entries of a record, with the entry `j` cut at `t`. -/
def pre (j : Fin m) (q : ℝ × Reports n) (k : Fin m) : Entry n :=
  if k = j then cutE q.1 (entry q.2 k) else entry q.2 k

/-- The change of the origin. -/
def del (U : Window) (z : Fin n → ℂ) (j : Fin m) (q : ℝ × Reports n) : ℤ :=
  if U = ⊤ then ori U z m (pre j q) else 0

/-- The record with the request `j` cut at `t`. -/
def recut (U : Window) (z : Fin n → ℂ) (j : Fin m) (q : ℝ × Reports n) : Reports n :=
  List.ofFn fun k => shE (-del U z j q) (pre j q k)

omit [NeZero n] in
theorem measurable_pre [NeZero n] (j k : Fin m) : Measurable fun q : ℝ × Reports n => pre j q k := by
  have h : Measurable fun q : ℝ × Reports n => entry q.2 k := (measurable_entry _).comp measurable_snd
  unfold pre
  split_ifs
  · exact measurable_cutE.comp (measurable_fst.prodMk h)
  · exact h

theorem measurable_del (j : Fin m) : Measurable (del (n := n) U z j) := by
  unfold del
  split_ifs
  · exact (measurable_ori m).comp (measurable_pi_iff.2 fun k => measurable_pre j k)
  · exact measurable_const

theorem measurable_recut (j : Fin m) : Measurable (recut (n := n) U z j) :=
  measurable_ofFn fun k => measurable_shE.comp ((measurable_del j).neg.prodMk (measurable_pre j k))

variable {p : Seed} {g : Fin n → Ray} {s : Schedule n m} {j : Fin m} {t : ℝ}

/-- The schedule with the request `j` cut at `t`. -/
def upd (s : Schedule n m) (j : Fin m) (i : Fin n) (c : RayCut) : Schedule n m := Function.update s j ⟨i, c, true⟩

theorem pre_eq (hN : ∀ i, Rg p (around U (z i)) (g i))
    (h : (∃ a, (s j).atCut = .cut a ∧ t ≤ a) ∨ (s j).atCut = .full) (k : Fin m) :
    pre j (t, Schedule.record U z g s .all) k =
      rep1 U z g .all (Request.origin U z g (List.ofFn s)) (upd s j (s j).label (.cut t) k) := by
  unfold pre upd
  rw [entry_record]
  by_cases hk : k = j
  · subst hk
    rw [ite_eq_left rfl, Function.update_self]
    exact cutE_rep1 hN _ true h
  · rw [ite_eq_right hk, Function.update_of_ne hk]

theorem del_eq (hN : ∀ i, Rg p (around U (z i)) (g i))
    (h : (∃ a, (s j).atCut = .cut a ∧ t ≤ a) ∨ (s j).atCut = .full) :
    del U z j (t, Schedule.record U z g s .all) =
      Request.origin U z g (List.ofFn (upd s j (s j).label (.cut t))) - Request.origin U z g (List.ofFn s) := by
  unfold del
  split_ifs with hU
  · rw [← ori_rep1 hN hU _ m _ ⟨j, by simp [upd]⟩]
    congr 1
    funext k
    exact pre_eq hN h k
  · unfold Request.origin
    rw [ite_eq_right hU, ite_eq_right hU, sub_zero]

/-- **The record after the request `j` is cut earlier.** -/
theorem recut_eq (hN : ∀ i, Rg p (around U (z i)) (g i))
    (h : (∃ a, (s j).atCut = .cut a ∧ t ≤ a) ∨ (s j).atCut = .full) :
    recut U z j (t, Schedule.record U z g s .all) =
      Schedule.record U z g (upd s j (s j).label (.cut t)) .all := by
  unfold recut
  rw [record_eq U z g (upd s j (s j).label (.cut t))]
  congr 1
  funext k
  rw [pre_eq hN h k, shE_rep1, del_eq hN h]
  congr 1
  ring

/-- A request without its mark. -/
def unm (r : Request n) : Request n := ⟨r.label, r.atCut, true⟩

omit [NeZero n] in
theorem origin_unm (L : RequestList n) : Request.origin U z g (L.map unm) = Request.origin U z g L := by
  unfold Request.origin
  split_ifs
  · rw [List.find?_map]
    have e : ((fun r : Request n => r.atCut != .seed) ∘ unm) = fun r => r.atCut != .seed := rfl
    rw [e]
    cases L.find? (fun r => r.atCut != .seed) <;> rfl
  · rfl

omit [NeZero n] in
/-- The marks do not matter for the full record. -/
theorem record_congr {s' : Schedule n m} (h : ∀ k, (s k).label = (s' k).label ∧ (s k).atCut = (s' k).atCut) :
    Schedule.record U z g s .all = Schedule.record U z g s' .all ∧
      Request.origin U z g (List.ofFn s) = Request.origin U z g (List.ofFn s') := by
  have e : (List.ofFn s).map unm = (List.ofFn s').map unm := by
    rw [List.map_ofFn, List.map_ofFn]
    congr 1
    funext k
    simp only [Function.comp, unm, (h k).1, (h k).2]
  have h1 : Request.origin U z g (List.ofFn s) = Request.origin U z g (List.ofFn s') := by
    rw [← origin_unm, e, origin_unm]
  refine ⟨?_, h1⟩
  rw [record_eq, record_eq, h1]
  congr 1
  funext k
  have hs : ∀ r : Request n, r.shows .all = true := fun _ => rfl
  unfold rep1
  simp only [hs, (h k).1, (h k).2, ite_true]

omit [NeZero n] in
theorem outside_congr {s' : Schedule n m} (h : ∀ k, (s k).label = (s' k).label ∧ (s k).atCut = (s' k).atCut) :
    Schedule.outside U z g s = Schedule.outside U z g s' := by
  have e : ∀ k, (s k).seen U z g = (s' k).seen U z g := fun k => by
    unfold Request.seen; rw [(h k).1, (h k).2]
  unfold Schedule.outside Schedule.union
  simp only [e]

end IGBlueprint.Lib.N30_5FinMk
