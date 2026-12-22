import IGBlueprint.Lib.N30_5FinMovCmp
import IGBlueprint.Lib.N30_5FinMovLaw
import IGBlueprint.Lib.N30_3FinState
import IGBlueprint.Lib.N30_2FinJ

/-!
# Node 30.5: the record of a geometric schedule and the record of all complete rays

`tur`: each ray is turned by its own integer; these rays are the entries of the geometric record of the family of all
complete rays (`famZ_entry`). `rd_rec`: the full record of a geometric schedule for these rays is read from that
record. `pick`: the entry of a complete request with a given label. `J_split`: the integers of the run are the integers
for the turned rays plus the image under `Tm` of the integers of the family.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMov

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_5Fin
  IGBlueprint.Lib.N2_3 IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_2FinG

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω} {x : Ω}

/-! ### The reference integer -/

/-- In the plane the reference is the index of the first request with a positive cut. -/
theorem origin_at {U : Window} (hU : U = ⊤) (z : Fin n → ℂ) (g : Fin n → Ray) {s : Schedule n m} {i : Fin m}
    (hi : (s i).atCut ≠ .seed) (hj : ∀ j < i, (s j).atCut = .seed) :
    Request.origin U z g (List.ofFn s) = (s i).index U z g := by
  have h : (List.ofFn s).find? (fun r => r.atCut != .seed) = some (s i) := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simpa using hi, i, by simp, by simp, fun j hj' => ?_⟩
    have := hj ⟨j, by omega⟩ (by simpa [Fin.lt_def] using hj')
    simp [this]
  unfold Request.origin
  rw [ite_eq_left hU, h]

/-! ### Turned rays -/

/-- The index of the complete request with label `l`. -/
def fidx (r : SurveyRun d m Ω) (x : Ω) (l : Fin n) : ℤ := (⟨l, .full, false⟩ : Request n).index d.b.U d.z (r.γ x)

/-- Each ray turned by its own integer. -/
def tur (r : SurveyRun d m Ω) (x : Ω) : Fin n → Ray := spin (r.γ x) fun l => -fidx r x l

/-- The rays of a record. -/
def phi [NeZero n] (w : Reports n) : Fin n → Ray := fun l => (entry w l).2.2.2

theorem measurable_phi [NeZero n] : Measurable (phi (n := n)) := measurable_pi_iff.2 fun l =>
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry (l : ℕ))))

omit [MeasurableSpace Ω] in
/-- The entry of a complete request. -/
theorem entry_full [NeZero n] {i : Fin m} (hi : (r.s x i).atCut = .full) :
    entry (r.Z x) i = ((r.s x i).label, .full, false, tur r x (r.s x i).label) := by
  have h1 : entry (r.Z x) i = _ := entry_record _ _ _ _ _ _
  rw [h1]
  have h2 : (r.s x i).index d.b.U d.z (r.γ x) = fidx r x (r.s x i).label := by unfold fidx Request.index; rw [hi]
  unfold rep1
  rw [h2, hi]
  simp [Request.shows, tur, spin, RayCut.sample]

omit [MeasurableSpace Ω] in
theorem famZ_entry [NeZero n] (l : Fin n) : entry ((fam r).Z x) l = (l, .full, false, tur r x l) :=
  entry_full (r := fam r) (i := l) rfl

omit [MeasurableSpace Ω] in
theorem phi_famZ [NeZero n] : phi ((fam r).Z x) = tur r x := funext fun l => by
  unfold phi; rw [famZ_entry]

omit [MeasurableSpace Ω] in
theorem famZ_eq [NeZero n] : (fam r).Z x = List.ofFn fun l => (l, .full, false, tur r x l) := by
  have h : (fam r).Z x = List.ofFn _ := record_eq _ _ _ _ _
  rw [h]
  congr 1

/-- **The record of the turned rays is read from the record of the family.** -/
theorem rd_rec [NeZero n] (hZ : AEMeasurable (fam r).Z P) (hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i))
    (hz : ∀ i, d.z i ∈ points d.b.U) (hg : r.geometric P) {B : Set (Reports n)} (hB : MeasurableSet B) :
    Rd P (fam r).Z {x | Schedule.record d.b.U d.z (tur r x) (r.s x) .all ∈ B} := by
  have hrg' : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (tur r x i) := hrg.mono fun x hx i => (hx i).addIndex _
  have ht : AEMeasurable (tur r) P := (measurable_phi.comp_aemeasurable hZ).congr (ae_of_all _ fun x => phi_famZ)
  have ha := all_of_geo ht hrg' (adapted_spin hg fun x l => -fidx r x l)
  choose W hW using fun i => exists_wins (hz i)
  have hin : ∀ i k, insideCompactly (W i k) (around d.b.U (d.z i)) := fun i k =>
    inside_around le_rfl ((hW i).cpt k) ((hW i).sub k)
  have h1 := known_wall (P := P) (L := observed (fam r).Z) (N := fun _ => 0) hrg' hz (fun _ _ => rfl)
    (fun i _ => hW i) (fun i _ => hin i) (fun i _ k => ?_) ha hB
  · obtain ⟨C, hC, hCe⟩ := known_iff.1 h1
    refine ⟨C, hC, hCe.mono fun x hx => ?_⟩
    rw [← hx]
    exact ⟨fun h => ⟨sdiff_subset, h⟩, fun h => h.2⟩
  · obtain ⟨F, hF, hFe⟩ := aemeasurable_stop (hrg'.mono fun x hx => hx i) ((hW i).zero k) (hin i k)
    have h2 : Measurable[observed (fam r).Z] fun x => F (phi ((fam r).Z x) i) :=
      (hF.comp ((measurable_pi_apply i).comp measurable_phi)).comp (comap_measurable _)
    refine measurable_com_congr (hFe.mono fun x hx => ?_) (h2.mono le_com le_rfl)
    show (Ray.stop _ _ (tur r x i)).addIndex 0 = F (phi ((fam r).Z x) i)
    rw [phi_famZ, ← hx]
    simp [PlaneRay.addIndex]

/-- The geometric record is read from the record of the family. -/
theorem rd_Z [NeZero n] (hZ : AEMeasurable (fam r).Z P) (hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i))
    (hz : ∀ i, d.z i ∈ points d.b.U) (hg : r.geometric P) {A : Set (Reports n)} (hA : MeasurableSet A) :
    Rd P (fam r).Z (r.Z ⁻¹' A) := by
  refine (rd_rec hZ hrg hz hg (measurable_toGeo d.b.U d.z hA)).congr (hrg.mono fun x hx => ?_)
  have h1 : r.Z x = Request.report d.b.U d.z (tur r x) (List.ofFn (r.s x)) .geometric := (report_spin _ _ _ _ _).symm
  show toGeo d.b.U d.z (Request.report d.b.U d.z (tur r x) (List.ofFn (r.s x)) .all) ∈ A ↔ r.Z x ∈ A
  rw [h1, report_geo (g := tur r x) fun i => (hx i).addIndex _]

/-- The integers for the turned rays are read from the record of the family. -/
theorem rd_Jv [NeZero n] (hZ : AEMeasurable (fam r).Z P) (hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i))
    (hz : ∀ i, d.z i ∈ points d.b.U) (hg : r.geometric P) (c : Charges m) :
    Rd P (fam r).Z {x | Jv d.b.U d.z (tur r x) (r.s x) = c} := by
  have hm : Measurable fun R : Reports n => toJ (m := m) (R, toGeo d.b.U d.z R) :=
    measurable_toJ.comp (measurable_id.prodMk (measurable_toGeo d.b.U d.z))
  refine (rd_rec hZ hrg hz hg (hm (measurableSet_singleton c))).congr (hrg.mono fun x hx => ?_)
  show toJ (Request.report d.b.U d.z (tur r x) (List.ofFn (r.s x)) .all, toGeo d.b.U d.z _) = c ↔ _
  unfold Schedule.record
  rw [← report_geo (g := tur r x) fun i => (hx i).addIndex _]
  exact iff_of_eq (congrArg (· = c) (toJ_eq d.b.U d.z (tur r x) (r.s x)))

/-! ### What is read from the record of the run -/

/-- Labels and activity in a record. -/
def patZ [NeZero n] (m : ℕ) (w : Reports n) : Pat n m := fun i => ((entry w i).1, decide ((entry w i).2.1 ≠ .seed))

/-- Labels and completeness in a record. -/
def fulZ [NeZero n] (m : ℕ) (w : Reports n) : Pat n m := fun i => ((entry w i).1, decide ((entry w i).2.1 = .full))

theorem mdec {α : Type} [MeasurableSpace α] {p : α → Prop} [DecidablePred p] (h : MeasurableSet {a | p a}) : Measurable fun a => decide (p a) := by
  refine measurable_to_bool ?_
  have : (fun a => decide (p a)) ⁻¹' {true} = {a | p a} := by ext a; simp
  rw [this]; exact h

theorem measurableSet_full : MeasurableSet {c : RayCut | c = .full} := by
  have : {c : RayCut | c = .full} = RayCut.encode ⁻¹' {some none} := by
    ext c; cases c <;> simp [RayCut.encode]
  rw [this]
  refine comap_measurable RayCut.encode ?_
  have h2 : ({some none} : Set (Option (Option ℝ))) = (optCode : _ → Bool × Option ℝ) ⁻¹' ({true} ×ˢ {none}) := by
    ext o; rcases o with _ | o <;> simp [optCode]
  rw [h2]
  exact measurable_optCode ((measurableSet_singleton _).prod measurableSet_none_opt)

theorem measurable_patZ [NeZero n] : Measurable (patZ (n := n) m) := measurable_pi_iff.2 fun i =>
  (measurable_fst.comp (measurable_entry (i : ℕ))).prodMk (mdec
    ((measurable_fst.comp (measurable_snd.comp (measurable_entry (i : ℕ)))) measurableSet_seed.compl))

theorem measurable_fulZ [NeZero n] : Measurable (fulZ (n := n) m) := measurable_pi_iff.2 fun i =>
  (measurable_fst.comp (measurable_entry (i : ℕ))).prodMk (mdec
    ((measurable_fst.comp (measurable_snd.comp (measurable_entry (i : ℕ)))) measurableSet_full))

omit [MeasurableSpace Ω] in
theorem entry_Z [NeZero n] (i : Fin m) : (entry (r.Z x) i).1 = (r.s x i).label ∧ (entry (r.Z x) i).2.1 = (r.s x i).atCut := by
  have h1 : entry (r.Z x) i = _ := entry_record _ _ _ _ _ _
  rw [h1]; exact ⟨rfl, rfl⟩

omit [MeasurableSpace Ω] in
theorem patZ_eq [NeZero n] : patZ m (r.Z x) = pat r x := funext fun i => by
  unfold patZ pat SurveyRun.active; rw [(entry_Z i).1, (entry_Z i).2]; congr

/-- Labels and completeness of the requests. -/
def ful (r : SurveyRun d m Ω) (x : Ω) : Pat n m := fun i => ((r.s x i).label, decide ((r.s x i).atCut = .full))

omit [MeasurableSpace Ω] in
theorem fulZ_eq [NeZero n] : fulZ m (r.Z x) = ful r x := funext fun i => by
  unfold fulZ ful; rw [(entry_Z i).1, (entry_Z i).2]

/-- A complete request with label `l`. -/
def sel (σ : Pat n m) (l : Fin n) : ℕ := if h : ∃ i : Fin m, σ i = (l, true) then h.choose else 0

omit [MeasurableSpace Ω] in
theorem sel_spec {l : Fin n} (h : ∃ j, (r.s x j).label = l ∧ (r.s x j).atCut = .full) :
    ∃ j : Fin m, sel (ful r x) l = j ∧ (r.s x j).label = l ∧ (r.s x j).atCut = .full := by
  have h1 : ∃ i : Fin m, ful r x i = (l, true) := by
    obtain ⟨j, h2, h3⟩ := h
    exact ⟨j, by unfold ful; rw [h2, h3]; simp⟩
  refine ⟨h1.choose, dite_eq_left h1, ?_⟩
  have h2 := h1.choose_spec
  unfold ful at h2
  rw [Prod.mk.injEq, decide_eq_true_eq] at h2
  exact h2

/-- **The rays of some labels, read from the record.** -/
def pick [NeZero n] (m : ℕ) {k : ℕ} (e : Fin k → Fin n) (w : Reports n) : Reports k :=
  List.ofFn fun l => (l, .full, false, (entry w (sel (fulZ m w) (e l))).2.2.2)

theorem measurable_pick [NeZero n] {k : ℕ} [NeZero k] (e : Fin k → Fin n) : Measurable (pick (n := n) m e) := by
  refine measurable_ofFn fun l => measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk ?_))
  have h1 : Measurable fun q : ℕ × Reports n => (entry q.2 q.1).2.2.2 := measurable_from_prod_countable_right fun i =>
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry i)))
  exact h1.comp (((measurable_of_countable fun σ : Pat n m => sel σ (e l)).comp measurable_fulZ).prodMk measurable_id)

omit [MeasurableSpace Ω] in
theorem pick_eq [NeZero n] {k : ℕ} {e : Fin k → Fin n}
    (h : ∀ l, ∃ j, (r.s x j).label = e l ∧ (r.s x j).atCut = .full) :
    pick m e (r.Z x) = List.ofFn fun l => (l, .full, false, tur r x (e l)) := by
  unfold pick
  congr 1
  funext l
  obtain ⟨j, h1, h2, h3⟩ := sel_spec (h l)
  rw [fulZ_eq, h1, entry_full h3, h2]

/-! ### The integers -/

omit [MeasurableSpace Ω] in
theorem index_tur (q : Request n) : q.index d.b.U d.z (r.γ x) = q.index d.b.U d.z (tur r x) + fidx r x q.label := by
  unfold tur; rw [index_spin]; ring

omit [MeasurableSpace Ω] in
theorem famJ_eq (l : Fin n) : (fam r).J x l = fidx r x l - (fam r).origin x :=
  ite_eq_left (fam_act l)

omit [MeasurableSpace Ω] in
/-- In the plane a common integer of all labels is not seen. -/
theorem Tm_fam : Tm d.b.U (pat r x) ((fam r).J x) = Tm d.b.U (pat r x) (fidx r x) := by
  funext i
  by_cases hi : r.active x i
  · rw [Tm_on hi, Tm_on hi]
    by_cases hU : d.b.U = ⊤
    · obtain ⟨i₀, h1, h2⟩ := exists_first ⟨i, hi⟩
      obtain ⟨h3, h4⟩ := pat_first ⟨h1, h2⟩
      rw [pinv_eq hU h3 h4, pinv_eq hU h3 h4, famJ_eq, famJ_eq]; ring
    · have h0 : (fam r).origin x = 0 := ite_eq_right hU
      rw [pinv_ne hU, pinv_ne hU, famJ_eq, h0, sub_zero]
  · rw [Tm_off hi, Tm_off hi]

omit [MeasurableSpace Ω] in
/-- **The integers of the run** from those of the family. -/
theorem J_split : r.J x = Jv d.b.U d.z (tur r x) (r.s x) + Tm d.b.U (pat r x) ((fam r).J x) := by
  rw [Tm_fam]
  funext i
  rw [Pi.add_apply]
  by_cases hi : r.active x i
  · have e1 : r.J x i = (r.s x i).index d.b.U d.z (r.γ x) - r.origin x := ite_eq_left hi
    have e2 : Jv d.b.U d.z (tur r x) (r.s x) i = (r.s x i).index d.b.U d.z (tur r x) -
      Request.origin d.b.U d.z (tur r x) (List.ofFn (r.s x)) := ite_eq_left hi
    rw [e1, e2, Tm_on hi, index_tur]
    by_cases hU : d.b.U = ⊤
    · obtain ⟨i₀, h1, h2⟩ := exists_first ⟨i, hi⟩
      obtain ⟨h3, h4⟩ := pat_first ⟨h1, h2⟩
      have h5 : ∀ j < i₀, (r.s x j).atCut = .seed := fun j hj => not_not.1 (h2 j hj)
      rw [pinv_eq hU h3 h4, origin_at hU d.z (tur r x) h1 h5,
        show r.origin x = _ from origin_at hU d.z (r.γ x) h1 h5, index_tur]
      show _ = _ + (_ - fidx r x (r.s x i₀).label)
      ring
    · rw [pinv_ne hU, show r.origin x = 0 from ite_eq_right hU,
        show Request.origin d.b.U d.z (tur r x) (List.ofFn (r.s x)) = 0 from ite_eq_right hU]
      ring
  · rw [show r.J x i = 0 from ite_eq_right hi, show Jv d.b.U d.z (tur r x) (r.s x) i = 0 from ite_eq_right hi,
      Tm_off hi, add_zero]

end IGBlueprint.Lib.N30_5FinMov
