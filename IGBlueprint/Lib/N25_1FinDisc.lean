import IGBlueprint.Lib.N25_1FinRec

/-!
# Node 25.1: the other disclosures

For a schedule adapted to all integers, the record of every disclosure is a measurable function of
the record with all integers (`record_disc`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N25_1Fin

open N22_1Fin N30_2Rec N30_2Meas

variable {n l : ℕ} {p : Seed} (U : Window) (z : Fin n → ℂ)

/-- The integer of a stored entry. -/
def ixE (e : Entry n) : ℤ :=
  idxv (evalU (e.2.2.2 0, if e.2.1 = .full then
    (if e.2.2.2 0 ∈ Good then (e.2.2.2 0).exitTime (exhauster (around U (z e.1)) 0) else 0)
    else tcv e.2.1))

/-- The entry for a disclosure from the entry with all integers. -/
def geo (q : Entry n × Bool) : Entry n :=
  if q.2 = true then q.1 else (q.1.1, q.1.2.1, false,
    if q.1.2.1 = .seed then default else Ray.addIndex q.1.2.2.2 (-ixE U z q.1))

theorem measurableSet_fullCut : MeasurableSet {c : RayCut | c = .full} := by
  have : {c : RayCut | c = .full} = RayCut.encode ⁻¹' (some '' {none}) := by
    ext c; cases c <;> simp [RayCut.encode]
  rw [this]
  exact comap_measurable RayCut.encode (MeasurableSpace.measurableSet_generateFrom
    (mem_insert_of_mem _ ⟨_, N2_3.measurableSet_none_opt, rfl⟩))

theorem measurable_ixE : Measurable (ixE U z) := by
  have h0 : Measurable fun e : Entry n => e.2.2.2 0 := (measurable_pi_apply 0).comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hc : Measurable fun e : Entry n => e.2.1 := measurable_fst.comp measurable_snd
  refine measurable_idxv.comp (measurable_evalU.comp (h0.prodMk ?_))
  refine Measurable.ite (hc measurableSet_fullCut) ?_ (measurable_tcv.comp hc)
  have h1 : ∀ i : Fin n, Measurable fun a : PlaneRay =>
      if a ∈ Good then a.exitTime (exhauster (around U (z i)) 0) else 0 := fun i =>
    measurable_onGood (N22_1Fin.measurable_exitTime _)
  have h2 : Measurable fun q : PlaneRay × Fin n =>
      if q.1 ∈ Good then q.1.exitTime (exhauster (around U (z q.2)) 0) else 0 :=
    measurable_from_prod_countable_left h1
  exact h2.comp (h0.prodMk measurable_fst)

theorem measurable_geo : Measurable (geo U z) := by
  refine Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_fst ?_
  have hc : Measurable fun q : Entry n × Bool => q.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  refine (measurable_fst.comp measurable_fst).prodMk (hc.prodMk (measurable_const.prodMk ?_))
  refine Measurable.ite (hc measurableSet_seed) measurable_const ?_
  exact measurable_rayAddIndex.comp ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    measurable_fst))).prodMk ((measurable_ixE U z).comp measurable_fst).neg)

variable {U z}

theorem ixE_rep1 {γ : Fin n → Ray} (hN : ∀ i, Rg p (around U (z i)) (γ i)) (ref : ℤ)
    (r : Request n) (hr : r.atCut ≠ .seed) :
    ixE U z (rep1 U z γ .all ref r) = r.index U z γ - ref := by
  have hg := ((hN r.label).adm 0).good
  have hreg : Reg (around U (z r.label)) (γ r.label) :=
    ⟨⟨hg.1, hg.2.1⟩, ((hN r.label).cons 0).1.2.2⟩
  have hg' : ∀ j, (γ r.label 0).addIndex j ∈ Good := fun j =>
    ⟨hg.1.add continuous_const, hg.2.1, hg.2.2⟩
  have e : ∀ u : ℝ, idxv (u + ((-ref : ℤ) : ℝ) * fullTurn) = idxv u - ref := fun u => by
    rw [idxv_add_int]; ring
  unfold ixE rep1
  have hs : r.shows .all = true := rfl
  simp only [hs, ite_true, ite_eq_right hr]
  cases hc : r.atCut with
  | seed => exact absurd hc hr
  | cut t =>
    rw [request_index hc hreg]
    have h1 := good_absolute (hg' (-ref)) t
    show idxv (evalU (((γ r.label 0).addIndex (-ref)).absolute t, tcv (.cut t))) = _
    unfold evalU
    rw [ite_eq_left (show Cont (((γ r.label 0).addIndex (-ref)).absolute t) from ⟨h1.1, h1.2.1⟩),
      ite_eq_left (show Cont (γ r.label 0) from ⟨hg.1, hg.2.1⟩), ← e]
    show idxv ((γ r.label 0).U (min t t) + _) = _
    rw [min_self]
  | full =>
    simp only [ite_true]
    show idxv (evalU ((γ r.label 0).addIndex (-ref), if (γ r.label 0).addIndex (-ref) ∈ Good then
      ((γ r.label 0).addIndex (-ref)).exitTime (exhauster (around U (z r.label)) 0) else 0)) = _
    rw [ite_eq_left (hg' (-ref))]
    unfold evalU
    rw [ite_eq_left (show Cont ((γ r.label 0).addIndex (-ref)) from ⟨(hg' (-ref)).1, hg.2.1⟩)]
    unfold Request.index
    rw [hc]
    show _ = (γ r.label 0).index ((γ r.label 0).exitTime (exhauster (around U (z r.label)) 0)) - ref
    rw [index_eq_idxv, ← e]; rfl

theorem geo_rep1 {γ : Fin n → Ray} (hN : ∀ i, Rg p (around U (z i)) (γ i)) (ref : ℤ)
    (r : Request n) (d : Disclosure) :
    rep1 U z γ d ref r = geo U z (rep1 U z γ .all ref r, r.shows d) := by
  unfold geo
  by_cases hd : r.shows d = true
  · rw [ite_eq_left hd]
    unfold rep1
    have hs : r.shows .all = true := rfl
    simp only [hs, hd, ite_true]
  · rw [ite_eq_right hd]
    have hd' : r.shows d = false := by simpa using hd
    by_cases hs : r.atCut = .seed
    · unfold rep1; simp [hs, hd']
    · simp only
      rw [ixE_rep1 hN ref r hs]
      unfold rep1
      have hs' : r.shows .all = true := rfl
      simp only [hs', hd', ite_true, ite_eq_right hs, Bool.false_eq_true, ite_false]
      rw [ray_addIndex_addIndex]
      congr 4
      ring

theorem report_take (γ : Fin n → Ray) (L L' : RequestList n) :
    (Request.report U z γ (L ++ L') .all).take L.length = Request.report U z γ L .all := by
  induction L' using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    exact List.take_of_length_le (by simp [Request.report])
  | append_singleton L' r ih =>
    rw [← List.append_assoc, report_append]
    unfold upd state
    rw [List.take_append_of_le_length (by simp [Request.report]), ih]

theorem report_take_ofFn (γ : Fin n → Ray) (s : Schedule n l) (j : Fin l) :
    (Schedule.record U z γ s .all).take (j + 1) = Request.report U z γ
      ((List.ofFn s).take j ++ [⟨(s j).label, (s j).atCut, true⟩]) .all := by
  rw [report_all_mark, ← take_succ_ofFn]
  have h := report_take (U := U) (z := z) γ ((List.ofFn s).take (j + 1)) ((List.ofFn s).drop (j + 1))
  rw [List.take_append_drop] at h
  rw [← h]
  unfold Schedule.record
  congr 1
  have := j.2
  rw [List.length_take, List.length_ofFn]; omega

theorem measurable_take {α : Type} [MeasurableSpace α] (k : ℕ) :
    Measurable fun L : List α => L.take k := by
  refine measurable_list_of fun i => ?_
  by_cases h : i < k
  · have : (fun L : List α => (L.take k)[i]?) = fun L => L[i]? := by
      funext L; rw [List.getElem?_take_of_lt h]
    rw [this]; exact measurable_getElem?' i
  · have : (fun L : List α => (L.take k)[i]?) = fun _ => none := by
      funext L; rw [List.getElem?_take_eq_none (not_lt.1 h)]
    rw [this]; exact measurable_const

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {γ : Ω → Fin n → Ray} {s : Ω → Schedule n l}

/-- **Every record is read from the record with all integers.** -/
theorem record_disc (hrg : ∀ᵐ x ∂P, ∀ i, Rg p (around U (z i)) (γ x i))
    (ha : Schedule.adapted U z P γ s .all) (d : Disclosure) :
    ∃ Ψ : Reports n → Reports n, Measurable Ψ ∧ ∀ᵐ x ∂P,
      Schedule.record U z (γ x) (s x) d = Ψ (Schedule.record U z (γ x) (s x) .all) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => [], measurable_const, ae_of_all _ fun x => ?_⟩
    unfold Schedule.record Request.report
    rcases h : List.ofFn (s x) with _ | ⟨r, L⟩
    · rfl
    · exact r.label.elim0
  have : NeZero n := ⟨hn.ne'⟩
  -- the marks
  have hf : ∀ j : Fin l, ∃ f : Reports n → Bool, Measurable f ∧ ∀ᵐ x ∂P,
      (s x j).shows d = f (Schedule.record U z (γ x) (s x) .all) := fun j => by
    cases d with
    | all => exact ⟨fun _ => true, measurable_const, ae_of_all _ fun _ => rfl⟩
    | geometric => exact ⟨fun _ => false, measurable_const, ae_of_all _ fun _ => rfl⟩
    | selected =>
      obtain ⟨-, f, hf, hfx⟩ := (ha.2 j).2.2.1
      refine ⟨fun L => f (L.take (j + 1)), hf.comp (measurable_take _), hfx.mono fun x hx => ?_⟩
      show _ = f ((Schedule.record U z (γ x) (s x) .all).take (j + 1))
      rw [report_take_ofFn]
      exact hx.symm
  choose f hf hfx using hf
  refine ⟨fun L => List.ofFn fun j : Fin l => geo U z (entry L j, f j L),
    measurable_ofFn fun j => (measurable_geo U z).comp ((measurable_entry _).prodMk (hf j)), ?_⟩
  filter_upwards [hrg, ae_all_iff.2 hfx] with x h1 h2
  rw [record_eq U z (γ x) (s x) d]
  congr 1
  funext j
  rw [entry_record, ← h2 j]
  exact geo_rep1 h1 _ _ _

end IGBlueprint.Lib.N25_1Fin
