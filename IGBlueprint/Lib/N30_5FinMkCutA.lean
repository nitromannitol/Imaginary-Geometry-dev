import IGBlueprint.Lib.N30_5FinMkRun

/-!
# Node 30.5, `MarkedOn`: the runs which cut one ray at a constant time

`tr r j i l t`: the ray of the request `j` is the ray `i`, cut at `min t e`, `e` its exit from the stage `l`. The records of
these runs increase with `t` (`low_eq`). On the event `Tru t t'` that the request `j` of `r` is a cut of the ray `i` at a time
in `[t, t')` before `e`, the record of the run at `t` is read from the record of `r` (`low_run`), and the record of `r` is
read from the record of the run at `t'` (`high_run`). The event is seen in both records.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMk

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_2FinG IGBlueprint.Lib.N30_5FinHel
  IGBlueprint.Lib.N30_5Fin

variable {n m : ℕ} {d : Survey n} {Ω : Type}

/-- The run with the ray `i` cut at `t` or at its exit from the stage `l`. -/
def tr (r : SurveyRun d m Ω) (j : Fin m) (i : Fin n) (l : ℕ) (t : ℝ) : SurveyRun d m Ω :=
  chg r j i fun x => .cut (min t (et d.b.U d.z (r.γ x) i l))

/-- The request `j` is a cut of the ray `i` at a time in `[t, t')` before the exit from the stage `l`. -/
def Tru (r : SurveyRun d m Ω) (j : Fin m) (i : Fin n) (l : ℕ) (t t' : ℝ) (x : Ω) (σ : ℝ) : Prop :=
  (r.s x j).label = i ∧ (r.s x j).atCut = .cut σ ∧ t ≤ σ ∧ σ < t' ∧ σ < et d.b.U d.z (r.γ x) i l

variable {r : SurveyRun d m Ω} {j : Fin m} {i : Fin n} {l : ℕ} {t t' σ : ℝ} {x : Ω}

theorem tr_s : (tr r j i l t).s x j = ⟨i, .cut (min t (et d.b.U d.z (r.γ x) i l)), true⟩ := Function.update_self _ _ _

theorem tr_R : (tr r j i l t).R x = Schedule.record d.b.U d.z (r.γ x)
    (upd (r.s x) j i (.cut (min t (et d.b.U d.z (r.γ x) i l)))) .all := rfl

variable [NeZero n]

/-- The time at which the entry `j` is cut. -/
def cutT (j : Fin m) (L : Reports n) : ℝ := tcv (entry L j).2.1

theorem measurable_cutT (j : Fin m) : Measurable (cutT (n := n) j) :=
  measurable_tcv.comp (measurable_fst.comp (measurable_snd.comp (measurable_entry j)))

omit [NeZero n] in
theorem cutT_R [NeZero n] {a : ℝ} (h : (r.s x j).atCut = .cut a) : cutT j (r.R x) = a := by
  unfold cutT SurveyRun.R SurveyRun.record
  rw [entry_record]
  show tcv (r.s x j).atCut = a
  rw [h]; rfl

/-- The record with the cut `j` at `t` if it was later. -/
def low (j : Fin m) (t : ℝ) (L : Reports n) : ℝ × Reports n := (min t (cutT j L), L)

theorem measurable_low (j : Fin m) (t : ℝ) : Measurable (low (n := n) j t) :=
  (measurable_const.min (measurable_cutT j)).prodMk measurable_id

/-- **The records of the cuts increase.** -/
theorem low_eq (hN : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) (h : t ≤ t') :
    recut d.b.U d.z j (low j t ((tr r j i l t').R x)) = (tr r j i l t).R x ∧
      del d.b.U d.z j (low j t ((tr r j i l t').R x)) = (tr r j i l t).origin x - (tr r j i l t').origin x := by
  have h1 : cutT j ((tr r j i l t').R x) = min t' (et d.b.U d.z (r.γ x) i l) := cutT_R (by rw [tr_s])
  have h2 : min t (min t' (et d.b.U d.z (r.γ x) i l)) = min t (et d.b.U d.z (r.γ x) i l) := by
    rw [← min_assoc, min_eq_left h]
  unfold low
  rw [h1, h2]
  exact recut_upd hN (Or.inl ⟨_, rfl, min_le_min_right _ h⟩)

/-- **The earlier end of a cell.** -/
theorem low_run (hN : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) (h : Tru r j i l t t' x σ) {u : ℝ} (hu : u ≤ t) :
    recut d.b.U d.z j (u, r.R x) = (tr r j i l u).R x ∧
      del d.b.U d.z j (u, r.R x) = (tr r j i l u).origin x - r.origin x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hle : u ≤ σ := hu.trans h3
  have a1 := recut_eq (z := d.z) (s := r.s x) (j := j) hN (Or.inl ⟨σ, h2, hle⟩)
  have a2 := del_eq (z := d.z) (s := r.s x) (j := j) hN (Or.inl ⟨σ, h2, hle⟩)
  have e : min u (et d.b.U d.z (r.γ x) i l) = u := min_eq_left (hle.trans h5.le)
  rw [h1] at a1 a2
  constructor
  · rw [tr_R, e]; exact a1
  · refine a2.trans ?_
    unfold SurveyRun.origin
    show _ = Request.origin _ _ _ (List.ofFn (upd (r.s x) j i (.cut (min u _)))) - _
    rw [e]; rfl

/-- The event in the record of `r`. -/
def DrR (U : Window) (z : Fin n → ℂ) (j : Fin m) (i : Fin n) (l : ℕ) (t t' : ℝ) : Set (Reports n) :=
  Lab j i ({c | c = .seed}ᶜ ∩ {c | c = .full}ᶜ ∩ tcv ⁻¹' Ico t t') ∩ (seesExit U z j l)ᶜ

theorem measurableSet_DrR (U : Window) (z : Fin n → ℂ) (j : Fin m) (i : Fin n) (l : ℕ) (t t' : ℝ) :
    MeasurableSet (DrR U z j i l t t') :=
  (measurableSet_Lab j i ((measurableSet_seed.compl.inter measurableSet_fullCut.compl).inter
    (measurable_tcv measurableSet_Ico))).inter (measurableSet_seesExit _ _).compl

theorem sees_run (hN : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) (h : (r.s x j).atCut = .cut σ)
    (hl : (r.s x j).label = i) : r.R x ∈ seesExit d.b.U d.z j l ↔ et d.b.U d.z (r.γ x) i l ≤ σ := by
  have h1 := mem_OutE (W := Wx d.b.U d.z) (i := i) (b := (r.s x j).showMark) hN (fun k i => ((hN i).ex.1 k).1) l σ 0
  rw [ex_Wx hN] at h1
  rw [show et d.b.U d.z (r.γ x) i l ≤ σ ↔ _ from h1.symm]
  unfold seesExit SurveyRun.R SurveyRun.record
  rw [mem_ofPred_eq]
  have e : toGeo d.b.U d.z (Schedule.record d.b.U d.z (r.γ x) (r.s x) .all) =
      Schedule.record d.b.U d.z (r.γ x) (r.s x) .geometric := (report_geo hN _).symm
  rw [e, entry_record, rep1_geo_ref _ 0, ← h, ← hl]

theorem mem_DrR (hN : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) :
    r.R x ∈ DrR d.b.U d.z j i l t t' ↔ ∃ σ, Tru r j i l t t' x σ := by
  unfold DrR Tru
  rw [mem_inter_iff, mem_Lab, mem_compl_iff]
  cases hc : (r.s x j).atCut with
  | seed => simp
  | full => simp
  | cut σ =>
    constructor
    · rintro ⟨⟨h1, -, h2⟩, h3⟩
      rw [sees_run hN hc h1, not_le] at h3
      exact ⟨σ, h1, rfl, h2.1, h2.2, h3⟩
    · rintro ⟨σ', h1, h2, h3, h4, h5⟩
      obtain rfl : σ = σ' := by simpa using h2
      refine ⟨⟨h1, ⟨by simp, by simp⟩, h3, h4⟩, ?_⟩
      rw [sees_run hN hc h1, not_le]; exact h5

/-- The time of the request `j`, from the record of a later cut. -/
def seeT (U : Window) (z : Fin n → ℂ) (j : Fin m) (C : ℚ → Set (Reports n)) (L : Reports n) : ℝ × Reports n :=
  (tim U z j C (cutT j L, L), L)

theorem measurable_seeT {U : Window} {z : Fin n → ℂ} {j : Fin m} {C : ℚ → Set (Reports n)}
    (hC : ∀ q, MeasurableSet (C q)) : Measurable (seeT U z j C) :=
  ((measurable_tim hC).comp ((measurable_cutT j).prodMk measurable_id)).prodMk measurable_id

/-- The event in the record of a later cut. -/
def CelR (U : Window) (z : Fin n → ℂ) (j : Fin m) (i : Fin n) (f : Reports n → Fin n × Bool) (C : ℚ → Set (Reports n))
    (t : ℝ) : Set (Reports n) :=
  {L | f (L.take j) = (i, false)} ∩ ({L | (seeT U z j C L).1 < cutT j L} ∩ {L | t ≤ (seeT U z j C L).1})

variable {f : Reports n → Fin n × Bool} {C : ℚ → Set (Reports n)}

theorem measurableSet_CelR {U : Window} {z : Fin n → ℂ} (hf : Measurable f) (hC : ∀ q, MeasurableSet (C q)) :
    MeasurableSet (CelR U z j i f C t) := by
  have h1 : Measurable fun L => (seeT U z j C L).1 := measurable_fst.comp (measurable_seeT hC)
  exact ((hf.comp (measurable_take _)) (measurableSet_singleton _)).inter
    ((measurableSet_lt h1 (measurable_cutT j)).inter (measurableSet_le measurable_const h1))

theorem seeT_eq (h : At d.b.U d.z d.p j f C (r.γ x) (r.s x)) (hl : (r.s x j).label = i) (h0 : (r.s x j).atCut ≠ .seed) :
    (seeT d.b.U d.z j C ((tr r j i l t').R x)).1 =
      match (r.s x j).atCut with
      | .cut a => min a (min t' (et d.b.U d.z (r.γ x) i l))
      | _ => min t' (et d.b.U d.z (r.γ x) i l) := by
  have h1 : cutT j ((tr r j i l t').R x) = min t' (et d.b.U d.z (r.γ x) i l) := cutT_R (by rw [tr_s])
  unfold seeT
  simp only [h1]
  rw [tr_R, ← hl]
  exact tim_eq h (Or.inl rfl) (fun u hu => ⟨l, (hu.le.trans (min_le_right _ _))⟩) h0

theorem mem_CelR (h : At d.b.U d.z d.p j f C (r.γ x) (r.s x)) :
    (tr r j i l t').R x ∈ CelR d.b.U d.z j i f C t ↔ ∃ σ, Tru r j i l t t' x σ := by
  have h1 : cutT j ((tr r j i l t').R x) = min t' (et d.b.U d.z (r.γ x) i l) := cutT_R (by rw [tr_s])
  have h2 : f (((tr r j i l t').R x).take j) = ((r.s x j).label, decide ((r.s x j).atCut = .seed)) := by
    rw [tr_R, old_eq]; exact h.lab
  unfold CelR Tru
  simp only [mem_inter_iff, mem_ofPred_eq, h1, h2, Prod.mk.injEq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨hl, h0⟩, h3, h4⟩
    rw [seeT_eq h hl h0] at h3 h4
    cases hc : (r.s x j).atCut with
    | seed => exact absurd hc h0
    | full => rw [hc] at h3; exact absurd h3 (lt_irrefl _)
    | cut a =>
      rw [hc] at h3 h4
      have h5 : a < min t' (et d.b.U d.z (r.γ x) i l) := by
        rcases min_lt_iff.1 h3 with h5 | h5
        · exact h5
        · exact absurd h5 (lt_irrefl _)
      exact ⟨a, hl, rfl, h4.trans (min_le_left _ _), h5.trans_le (min_le_left _ _), h5.trans_le (min_le_right _ _)⟩
  · rintro ⟨σ, hl, hc, h3, h4, h5⟩
    have h0 : (r.s x j).atCut ≠ .seed := by rw [hc]; simp
    refine ⟨⟨hl, h0⟩, ?_⟩
    rw [seeT_eq h hl h0, hc]
    have h6 : σ < min t' (et d.b.U d.z (r.γ x) i l) := lt_min h4 h5
    show min σ _ < _ ∧ t ≤ min σ _
    rw [min_eq_left h6.le]
    exact ⟨h6, h3⟩

/-- **The later end of a cell.** -/
theorem high_run (h : At d.b.U d.z d.p j f C (r.γ x) (r.s x)) (hT : Tru r j i l t t' x σ) :
    recut d.b.U d.z j (seeT d.b.U d.z j C ((tr r j i l t').R x)) = r.R x := by
  obtain ⟨hl, hc, h3, h4, h5⟩ := hT
  have h0 : (r.s x j).atCut ≠ .seed := by rw [hc]; simp
  have h6 : σ < min t' (et d.b.U d.z (r.γ x) i l) := lt_min h4 h5
  have e : seeT d.b.U d.z j C ((tr r j i l t').R x) = (σ, (tr r j i l t').R x) := by
    refine Prod.ext ?_ rfl
    rw [seeT_eq h hl h0, hc]
    exact min_eq_left h6.le
  rw [e, tr_R, (recut_upd h.rg (Or.inl ⟨_, rfl, h6.le⟩)).1]
  exact (agr_chg (c := fun _ => .cut σ) hl hc).shown.symm

end IGBlueprint.Lib.N30_5FinMk
