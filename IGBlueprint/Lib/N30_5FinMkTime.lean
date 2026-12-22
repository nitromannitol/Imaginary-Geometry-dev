import IGBlueprint.Lib.N30_5FinMkFix

/-!
# Node 30.5, `MarkedOn`: the time of a request is seen in the record of a later cut

`At`: the facts at one sample which express that the request `j` is decided by the present. `tim`: a measurable function
of a time `a` and of a record. For the record in which the ray of the request `j` is cut at `a`, or complete, it is the
smaller of `a` and the time of the request (`tim_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMk

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_2FinG IGBlueprint.Lib.N30_5FinHel

variable {n m : ℕ} {U : Window} {z : Fin n → ℂ} {p : Seed}

/-- The request `j` is decided by the present, at one sample. -/
structure At (U : Window) (z : Fin n → ℂ) (p : Seed) (j : Fin m) (f : Reports n → Fin n × Bool) (C : ℚ → Set (Reports n))
    (g : Fin n → Ray) (s : Schedule n m) : Prop where
  rg : ∀ i, Rg p (around U (z i)) (g i)
  val : ∀ k, (s k).atCut.valid (around U (z (s k).label)) (g (s k).label)
  lab : f (Request.report U z g ((List.ofFn s).take j) .all) = ((s j).label, decide ((s j).atCut = .seed))
  tim : ∀ q : ℚ, (s j).atCut.byTime (around U (z (s j).label)) (g (s j).label) q ↔
    Request.report U z g ((List.ofFn s).take j ++ [⟨(s j).label, .cut q, true⟩]) .all ∈ C q

theorem exists_at {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m}
    (hrg : ∀ᵐ x ∂P, ∀ i, Rg p (around U (z i)) (γ x i)) (ha : Schedule.adapted U z P γ s .all) (j : Fin m) :
    ∃ (f : Reports n → Fin n × Bool) (C : ℚ → Set (Reports n)), Measurable f ∧ (∀ q, MeasurableSet (C q)) ∧
      ∀ᵐ x ∂P, At U z p j f C (γ x) (s x) := by
  obtain ⟨-, ⟨-, f, hf, hfe⟩, -, h4⟩ := ha.2 j
  choose C hC hCe using fun q : ℚ => known_iff.1 (h4 q)
  refine ⟨f, C, hf, hC, ?_⟩
  filter_upwards [hrg, ae_all_iff.2 fun k => (ha.2 k).1, hfe, ae_all_iff.2 hCe] with x h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

variable {j : Fin m} {f : Reports n → Fin n × Bool} {C : ℚ → Set (Reports n)} {g : Fin n → Ray} {s : Schedule n m}

theorem take_upd (s : Schedule n m) (j : Fin m) (i : Fin n) (c : RayCut) :
    (List.ofFn (upd s j i c)).take j = (List.ofFn s).take j := by
  rw [take_ofFn', take_ofFn']
  congr 1
  funext k
  exact upd_pre (fun _ : Unit => s) j i (fun _ => c) () _ k.2

/-- The older records are the same. -/
theorem old_eq (g : Fin n → Ray) (s : Schedule n m) (j : Fin m) (i : Fin n) (c : RayCut) :
    (Schedule.record U z g (upd s j i c) .all).take j = Request.report U z g ((List.ofFn s).take j) .all := by
  have h := report_take (U := U) (z := z) g ((List.ofFn (upd s j i c)).take j) ((List.ofFn (upd s j i c)).drop j)
  rw [List.take_append_drop, take_upd] at h
  rw [← h]
  unfold Schedule.record
  congr 1
  simp [j.2.le]

theorem now_eq (g : Fin n → Ray) (s : Schedule n m) (j : Fin m) (i : Fin n) (t : ℝ) :
    (Schedule.record U z g (upd s j i (.cut t)) .all).take (j + 1) =
      Request.report U z g ((List.ofFn s).take j ++ [⟨i, .cut t, true⟩]) .all := by
  rw [report_take_ofFn, take_upd]
  unfold upd
  rw [Function.update_self]

theorem upd_upd (s : Schedule n m) (j : Fin m) (i i' : Fin n) (c c' : RayCut) :
    upd (upd s j i c) j i' c' = upd s j i' c' := Function.update_idem _ _ _

variable [NeZero n]

/-- The smaller of `a` and the time of the request `j`. -/
def tim (U : Window) (z : Fin n → ℂ) (j : Fin m) (C : ℚ → Set (Reports n)) (w : ℝ × Reports n) : ℝ :=
  ⨅ q : ℚ, if (q : ℝ) < w.1 ∧ (recut U z j ((q : ℝ), w.2)).take (j + 1) ∈ C q then (q : ℝ) else w.1

theorem measurable_tim (hC : ∀ q, MeasurableSet (C q)) : Measurable (tim U z j C) := by
  refine Measurable.iInf fun q => Measurable.ite (MeasurableSet.inter ?_ ?_) measurable_const measurable_fst
  · exact measurableSet_lt measurable_const measurable_fst
  · exact ((measurable_take _).comp ((measurable_recut j).comp (measurable_const.prodMk measurable_snd))) (hC q)

/-- The record in which the ray of the request `j` is cut at a time `q` before `a`. -/
theorem recut_upd (hN : ∀ i, Rg p (around U (z i)) (g i)) {i : Fin n} {κ : RayCut} {t : ℝ}
    (hκ : (∃ a, κ = .cut a ∧ t ≤ a) ∨ κ = .full) :
    recut U z j (t, Schedule.record U z g (upd s j i κ) .all) = Schedule.record U z g (upd s j i (.cut t)) .all ∧
      del U z j (t, Schedule.record U z g (upd s j i κ) .all) =
        Request.origin U z g (List.ofFn (upd s j i (.cut t))) - Request.origin U z g (List.ofFn (upd s j i κ)) := by
  have hj : upd s j i κ j = ⟨i, κ, true⟩ := Function.update_self _ _ _
  have h : (∃ a, (upd s j i κ j).atCut = .cut a ∧ t ≤ a) ∨ (upd s j i κ j).atCut = .full := by rw [hj]; exact hκ
  have h1 := recut_eq (z := z) hN h
  have h2 := del_eq (z := z) hN h
  rw [hj, upd_upd] at h1 h2
  exact ⟨h1, h2⟩

/-- **The time of the request is seen.** -/
theorem tim_eq (h : At U z p j f C g s) {κ : RayCut} {a : ℝ} (hκ : κ = .cut a ∨ κ = .full)
    (hlive : ∀ t < a, Ray.live (around U (z (s j).label)) (g (s j).label) t) (h0 : (s j).atCut ≠ .seed) :
    tim U z j C (a, Schedule.record U z g (upd s j (s j).label κ) .all) =
      match (s j).atCut with | .cut t => min t a | _ => a := by
  have key : ∀ q : ℚ, (q : ℝ) < a → ((recut U z j ((q : ℝ), Schedule.record U z g (upd s j (s j).label κ) .all)).take
      (j + 1) ∈ C q ↔ (s j).atCut.byTime (around U (z (s j).label)) (g (s j).label) q) := fun q hq => by
    rw [(recut_upd h.rg (t := q) (hκ.imp_left fun e => ⟨a, e, hq.le⟩)).1, now_eq]
    exact (h.tim q).symm
  have e : ∀ q : ℚ, (if (q : ℝ) < a ∧ (recut U z j ((q : ℝ), Schedule.record U z g (upd s j (s j).label κ) .all)).take
      (j + 1) ∈ C q then (q : ℝ) else a) =
      if (q : ℝ) < a ∧ (s j).atCut.byTime (around U (z (s j).label)) (g (s j).label) q then (q : ℝ) else a := fun q => by
    by_cases hq : (q : ℝ) < a
    · simp only [hq, true_and, key q hq]
    · simp only [hq, false_and]
  unfold tim
  simp only [e]
  cases hc : (s j).atCut with
  | seed => exact absurd hc h0
  | full =>
    have e' : ∀ q : ℚ, (if (q : ℝ) < a ∧ RayCut.full.byTime (around U (z (s j).label)) (g (s j).label) q then (q : ℝ)
        else a) = a := fun q => ite_eq_right fun hh => hh.2 (hlive q hh.1)
    simp only [e', ciInf_const]
  | cut t =>
    show ⨅ q : ℚ, (if (q : ℝ) < a ∧ t ≤ (q : ℝ) then (q : ℝ) else a) = min t a
    have hb : ∀ q : ℚ, min t a ≤ if (q : ℝ) < a ∧ t ≤ (q : ℝ) then (q : ℝ) else a := fun q => by
      split_ifs with hh
      · exact (min_le_left _ _).trans hh.2
      · exact min_le_right _ _
    refine le_antisymm ?_ (le_ciInf hb)
    have hbd : BddBelow (range fun q : ℚ => if (q : ℝ) < a ∧ t ≤ (q : ℝ) then (q : ℝ) else a) :=
      ⟨min t a, by rintro _ ⟨q, rfl⟩; exact hb q⟩
    rcases lt_or_ge t a with hta | hta
    · rw [min_eq_left hta.le]
      refine le_of_forall_gt fun u hu => ?_
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_min hu hta)
      refine lt_of_le_of_lt (ciInf_le hbd q) ?_
      rw [ite_eq_left ⟨h2.trans_le (min_le_right _ _), h1.le⟩]
      exact h2.trans_le (min_le_left _ _)
    · rw [min_eq_right hta]
      refine (ciInf_le hbd 0).trans ?_
      split_ifs with hh
      · exact hh.1.le
      · exact le_rfl

end IGBlueprint.Lib.N30_5FinMk
