import IGBlueprint.Lib.N42_4FinPln
import IGBlueprint.Lib.N40_4FinInv

/-!
# Node 42.4: the data at the entry of plans without an early change

`late u`: the set of the data at the entry for which the first stop of `u` has not occurred. `base_iff`, `late_base`, `before_same`:
for the plan without changes and for `u` the data are in this set exactly if `u` has no change up to the entry, and then they agree.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.StrictPlan (line beforeGap)
open IGBlueprint.Lib.N40_4Fin (SameTo Btw)

variable {p : Seed} {u : StrictPlan} {h : PlaneField} {l : Lens} {d : Walls}

abbrev Dat : Type := ℝ × ℤ × PlaneRay × Instructions × (ℝ → N40_2Rep.WL)

def lateIn (T : PlaneStop) : Set Dat := {x | x.2.2.2.1 = [] ∧ ¬ T.byTime [] x.2.2.1 x.1}

/-- The first stop has not occurred at the entry. -/
def late (u : StrictPlan) : Set (Option Dat) := {v | ∀ x, v = some x → ∀ j ∈ u.changes.head?, x ∈ lateIn j.1}

theorem meas_nil {α : Type} [MeasurableSpace α] : MeasurableSet {l : List α | l = []} := by
  have h1 := N42_1Fin.measurable_length (α := α) (measurableSet_singleton 0)
  have e : {l : List α | l = []} = (fun l : List α => l.length) ⁻¹' {0} := by ext l; simp
  rw [e]; exact h1

theorem meas_lateIn {T : PlaneStop} (hT : T.valid) : MeasurableSet (lateIn T) := by
  have h1 : MeasurableSet {x : Dat | x.2.2.2.1 = []} :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))) meas_nil
  have h2 : Measurable fun x : Dat => T [] x.2.2.1 :=
    hT.1.comp (measurable_const.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have h3 : MeasurableSet {x : Dat | T [] x.2.2.1 = none} := h2 N34_5Fin.meas_none
  have h0 : Measurable fun o : Option ℝ => o.getD 0 := N34_5Fin.meas_opt measurable_id
  have h4 : Measurable fun x : Dat => (T [] x.2.2.1).getD 0 := h0.comp h2
  have h5 : MeasurableSet {x : Dat | (T [] x.2.2.1).getD 0 ≤ x.1} := measurableSet_le h4 measurable_fst
  have e : lateIn T = {x : Dat | x.2.2.2.1 = []} ∩ ({x : Dat | T [] x.2.2.1 = none} ∪ {x : Dat | (T [] x.2.2.1).getD 0 ≤ x.1}ᶜ) := by
    ext x
    refine and_congr Iff.rfl ?_
    unfold PlaneStop.byTime
    rcases hx : T [] x.2.2.1 with _ | t
    · simp [hx]
    · simp [hx]
  rw [e]; exact h1.inter (h3.union h5.compl)

theorem meas_late (hu : u.valid) : MeasurableSet (late u) := by
  rcases hc : u.changes with _ | ⟨j, v⟩
  · have e : late u = univ := eq_univ_of_forall fun x y _ j hj => by rw [hc] at hj; exact absurd hj (by simp)
    rw [e]; exact MeasurableSet.univ
  · have hT := (hu.2 j (by rw [hc]; simp)).1
    have e : late u = {none} ∪ some '' lateIn j.1 := by
      ext x
      rcases x with _ | x
      · simp [late]
      · refine Iff.trans ⟨fun h => h x rfl j (by rw [hc]; rfl), fun h y hy i hi => ?_⟩ (by simp : x ∈ lateIn j.1 ↔ _)
        rw [← Option.some.inj hy]
        rw [hc] at hi
        rw [← Option.some.inj hi]; exact h
    rw [e]
    exact MeasurableSet.union (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl))
      (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, meas_lateIn hT, rfl⟩))

/-- The plan without changes. -/
def bas (u : StrictPlan) : StrictPlan := ⟨u.first, []⟩

/-- The plan has no change up to the entry. -/
def NoEarly (u : StrictPlan) (p : Seed) (l : Lens) (h : PlaneField) : Prop :=
  ∀ s, packed ((line (bas u) p h).pos s) = l.entry → ∀ x ∈ (run u p h).stages, s < x.2

theorem past_noLift (e : PlaneRay) (t : ℝ) : (e.noLift t).past t = e.past t := by
  funext r
  have h1 : min (min r t) t = min r t := min_eq_left (min_le_right _ _)
  have h2 : cis (fracTurn (e.U t) + (e.U (min r t) - e.U t)) = cis (e.U (min r t)) := by
    have h3 := N40_2Rep.index_mul e t
    have h4 : fracTurn (e.U t) + (e.U (min r t) - e.U t) = e.U (min r t) + ((-e.index t : ℤ) : ℝ) * fullTurn := by
      push_cast; linarith
    rw [h4]
    unfold cis fullTurn
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-e.index t, ?_⟩
    push_cast; ring
  show (cis (fracTurn (e.U t) + (e.U (min (min r t) t) - e.U t)), e.X (min t (min r t)), e.η (min t (min r t))) = _
  rw [h1, h2, min_eq_right (min_le_right r t)]
  rfl

theorem byTime_noLift {T : PlaneStop} (hT : T.valid) (r : Instructions) (e : PlaneRay) (t : ℝ) :
    T.byTime r (e.noLift t) t ↔ T.byTime r e t := hT.2.2 _ _ _ _ (past_noLift e t)

/-- The data at the entry, if the entry is on the line. -/
theorem before_some (B : Btw u p d h) (hne : l.entry ≠ pt (-1)) {s : ℝ} (hs : packed ((line u p h).pos s) = l.entry) :
    beforeGap u p l h = some (s, (run u p h).e.index s, (run u p h).observedTo s) := by
  unfold beforeGap
  rw [ite_eq_right hne, B.time hs]

theorem not_end {f : ℝ → ℂ} {s : ℝ} (h : packed (f s) = l.entry) : l.entry ≠ pt (-1) := fun h' =>
  absurd (OnePoint.coe_injective (h.trans h')) fun h2 => N29_5Fin.neg_one_notMem_Diam (h2 ▸ N29_5Fin.pk_mem _)

theorem line_same {u v : StrictPlan} (B : Btw u p d h) (B' : Btw v p d h) {s : ℝ} (H : SameTo (run u p h) (run v p h) s) :
    (line v p h).pos s = (line u p h).pos s := by
  rw [B.pos, B'.pos, N29_1.tipLog_congr (H.ray.U self_mem_Iic) H.trace]

/-- **Without an early change the data agree with those of the plan without changes.** -/
theorem before_same (hu : u.valid) (B₀ : Btw (bas u) p d h) (B : Btw u p d h) (hl : l.occupied p d) (hE : NoEarly u p l h) :
    beforeGap u p l h = beforeGap (bas u) p l h := by
  by_cases hne : l.entry = pt (-1)
  · unfold beforeGap; rw [ite_eq_left hne, ite_eq_left hne]
  · obtain ⟨s, h1, -⟩ := B₀.hit hl hne
    have H : SameTo (run (bas u) p h) (run u p h) s := same_start u hu (hE s h1)
    have h2 : packed ((line u p h).pos s) = l.entry := by rw [line_same B₀ B H]; exact h1
    have hi : (run u p h).e.index s = (run (bas u) p h).e.index s := by unfold PlaneRay.index; rw [H.ray.U self_mem_Iic]
    rw [before_some B hne h2, before_some B₀ hne h1, hi, H.observed]

theorem base_iff (hu : u.valid) (B₀ : Btw (bas u) p d h) (hl : l.occupied p d) :
    beforeGap (bas u) p l h ∈ late u ↔ NoEarly u p l h := by
  obtain ⟨θ₀, v⟩ := u
  rcases v with _ | ⟨j, v⟩
  · exact ⟨fun _ s _ x hx => absurd hx List.not_mem_nil, fun _ x _ j hj => absurd hj (by simp)⟩
  · by_cases hne : l.entry = pt (-1)
    · refine ⟨fun _ s hs => absurd hne (not_end hs), fun _ x hx => ?_⟩
      unfold beforeGap at hx
      rw [ite_eq_left hne] at hx
      exact absurd hx (by simp)
    · obtain ⟨s, h1, -⟩ := B₀.hit hl hne
      have h2 := before_some B₀ hne h1
      have h3 := late_iff (p := p) (h := h) (T := j.1) (θ := j.2) (r := s) hu
      have hT := (hu.2 j (by simp)).1
      have h4 : beforeGap (bas ⟨θ₀, j :: v⟩) p l h ∈ late ⟨θ₀, j :: v⟩ ↔ ¬ j.1.byTime [] (HeldRay.start p h θ₀).e s := by
        rw [h2, ← byTime_noLift hT]
        constructor
        · intro h5
          exact (h5 _ rfl j rfl).2
        · intro h5 x hx i hi
          rw [← Option.some.inj hi, ← Option.some.inj hx]
          exact ⟨rfl, h5⟩
      rw [h4, ← h3]
      constructor
      · intro h5 s' hs'
        have : s' = s := B₀.hb.inj (N29_5Fin.pk_injective (OnePoint.coe_injective (hs'.trans h1.symm)))
        rw [this]; exact h5
      · exact fun h5 => h5 s h1

/-- The same for the data of `u`. -/
theorem late_base (hu : u.valid) (B₀ : Btw (bas u) p d h) (B : Btw u p d h) (hl : l.occupied p d)
    (h0 : beforeGap u p l h ∈ late u) : NoEarly u p l h := by
  obtain ⟨θ₀, v⟩ := u
  rcases v with _ | ⟨j, v⟩
  · exact fun s _ x hx => absurd hx List.not_mem_nil
  · intro s hs
    have hne := not_end hs
    obtain ⟨s', h1, -⟩ := B.hit hl hne
    have h2 := before_some B hne h1
    rw [h2] at h0
    have h3 : (run ⟨θ₀, j :: v⟩ p h).stages.filter (fun i => decide (i.2 ≤ s')) = [] := (h0 _ rfl j rfl).1
    have h4 : ∀ x ∈ (run ⟨θ₀, j :: v⟩ p h).stages, s' < x.2 := fun x hx => by
      by_contra h5
      have := (List.filter_eq_nil_iff.1 h3) x hx
      exact this (decide_eq_true (not_lt.1 h5))
    have H : SameTo (run (bas ⟨θ₀, j :: v⟩) p h) (run ⟨θ₀, j :: v⟩ p h) s' := same_start _ hu h4
    have h5 : packed ((line (bas ⟨θ₀, j :: v⟩) p h).pos s') = l.entry := by rw [← line_same B₀ B H]; exact h1
    have : s = s' := B₀.hb.inj (N29_5Fin.pk_injective (OnePoint.coe_injective (hs.trans h5.symm)))
    rw [this]; exact h4

end IGBlueprint.Lib.N42_4Fin
