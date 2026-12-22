import IGBlueprint.S30AccessData
import IGBlueprint.Lib.N2_3Obs

/-!
# Node 30.2: recovery maps between the records

`R` is the record with all integers (`Disclosure.all`), `Z` the geometric record, `J` the
vector of integers relative to the origin (`SurveyRun.J`, restated here as `Jv` since the
frozen module cannot be imported). The three are linked by exact identities through
measurable maps:

* `toZ (R, J) = Z`, `toR (Z, J) = R` and `toJ (R, Z) = J` (everywhere, not only a.s.);
* the geometric report of all requests is the adapted `now` report of the last request, so `Z`
  is a.e. measurable for a geometric schedule (`aemeasurable_record_geometric`);
* for two positive requests on the same label the relative integer is a measurable function of
  their geometric pair report (`sameLabel_recovers`), by reading both lifts at a common integer
  time before both cuts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped Classical

namespace IGBlueprint.Lib.N30_2Rec

open IGBlueprint IGBlueprint.Lib.N2_3

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-! ## Measurability on lists and options -/

section Lists

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

lemma measurable_getElem?' (k : ℕ) : Measurable (fun l : List α => l[k]?) :=
  (measurable_pi_apply k).comp (comap_measurable (fun l : List α => fun i : ℕ => l[i]?))

lemma measurable_list_of {F : β → List α} (h : ∀ k : ℕ, Measurable fun b => (F b)[k]?) :
    Measurable F := by
  rintro _ ⟨T, hT, rfl⟩
  exact (Measurable.of_eval h) hT

lemma measurable_some' [Inhabited α] : Measurable (some : α → Option α) := by
  have : (some : α → Option α) = optDec ∘ fun a => (true, a) := by
    funext a; simp [optDec]
  rw [this]
  exact measurable_optDec.comp (measurable_const.prodMk measurable_id)

/-- The entry at a position, with the default value off the list. -/
def entry [Inhabited α] (l : List α) (i : ℕ) : α := l[i]?.getD default

lemma measurable_entry [Inhabited α] (i : ℕ) : Measurable fun l : List α => entry l i := by
  have : (fun o : Option α => o.getD default) = Prod.snd ∘ optCode := by
    funext o; cases o <;> rfl
  show Measurable ((fun o : Option α => o.getD default) ∘ fun l : List α => l[i]?)
  rw [this]
  exact (measurable_snd.comp measurable_optCode).comp (measurable_getElem?' i)

omit [MeasurableSpace α] in
lemma entry_ofFn [Inhabited α] (f : Fin m → α) (i : Fin m) : entry (List.ofFn f) i = f i := by
  simp [entry, i.2]

lemma measurable_ofFn [Inhabited α] {F : β → Fin m → α} (hF : ∀ i, Measurable fun b => F b i) :
    Measurable fun b => List.ofFn (F b) := by
  apply measurable_list_of
  intro k
  by_cases hk : k < m
  · have : (fun b => (List.ofFn (F b))[k]?) = fun b => some (F b ⟨k, hk⟩) := by
      funext b; simp [hk]
    rw [this]
    exact measurable_some'.comp (hF _)
  · have : (fun b => (List.ofFn (F b))[k]?) = fun _ => none := by
      funext b; simp [hk]
    rw [this]
    exact measurable_const

end Lists

/-! ## Rays and cuts -/

/-- The observation defining the σ-field of `PlaneRay`. -/
def obs (a : PlaneRay) :=
  (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X))

lemma measurable_obs : Measurable obs := fun _ hS => ⟨_, hS, rfl⟩

lemma measurable_into_planeRay {α : Type} [MeasurableSpace α] {f : α → PlaneRay}
    (h : Measurable fun a => obs (f a)) : Measurable f := by
  rintro _ ⟨T, hT, rfl⟩
  exact h hT

lemma measurable_rayU (t : ℝ) : Measurable fun a : PlaneRay => a.U t :=
  (measurable_pi_apply t).comp (measurable_fst.comp measurable_obs)

lemma continuous_add_const_iff' (u : ℝ → ℝ) (c : ℝ) :
    Continuous (fun s => u s + c) ↔ Continuous u := by
  refine ⟨fun h => ?_, fun h => h.add continuous_const⟩
  refine (h.add (continuous_const (y := -c))).congr (fun s => ?_)
  simp

lemma measurable_planeAddIndex (j : ℤ) : Measurable fun a : PlaneRay => a.addIndex j := by
  apply measurable_into_planeRay
  have e : (fun a : PlaneRay => obs (a.addIndex j)) =
      (fun o : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) × Bool × Bool =>
        ((fun s => o.1 s + j * fullTurn), o.2.1, o.2.2.1, o.2.2.2.1, o.2.2.2.2)) ∘ obs := by
    funext a
    simp only [obs, PlaneRay.addIndex, Function.comp_apply, continuous_add_const_iff']
    congr
  rw [e]
  refine Measurable.comp ?_ measurable_obs
  refine Measurable.prodMk ?_ (measurable_snd)
  exact Measurable.of_eval fun s => ((measurable_pi_apply s).comp measurable_fst).add_const _

lemma measurable_rayAddIndex : Measurable fun p : Ray × ℤ => Ray.addIndex p.1 p.2 :=
  measurable_from_prod_countable_left fun j =>
    Measurable.of_eval fun k => (measurable_planeAddIndex j).comp (measurable_pi_apply k)

lemma ray_addIndex_addIndex (γ : Ray) (a b : ℤ) :
    Ray.addIndex (Ray.addIndex γ a) b = Ray.addIndex γ (a + b) := by
  funext k
  simp only [Ray.addIndex, PlaneRay.addIndex, PlaneRay.mk.injEq, and_true]
  funext t
  push_cast
  ring

lemma measurableSet_seed : MeasurableSet {c : RayCut | c = .seed} := by
  have : {c : RayCut | c = .seed} = RayCut.encode ⁻¹' {none} := by
    ext c; cases c <;> simp [RayCut.encode]
  rw [this]
  exact comap_measurable RayCut.encode measurableSet_none_opt

/-! ## The recovery maps -/

abbrev Entry (n : ℕ) := Fin n × RayCut × Bool × Ray

/-- Geometric entry from an entry with all integers and its relative integer. -/
def gZ (j : ℤ) (e : Entry n) : Entry n :=
  (e.1, e.2.1, false, if e.2.1 = .seed then default else Ray.addIndex e.2.2.2 (-j))

/-- Entry with all integers from a geometric entry and its relative integer. -/
def gR (j : ℤ) (e : Entry n) : Entry n :=
  (e.1, e.2.1, true, if e.2.1 = .seed then default else Ray.addIndex e.2.2.2 j)

lemma measurable_gZ : Measurable fun p : ℤ × Entry n => gZ p.1 p.2 := by
  unfold gZ
  refine (measurable_fst.comp measurable_snd).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_const.prodMk ?_))
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurable_fst.comp (measurable_snd.comp measurable_snd)) measurableSet_seed
  · exact measurable_rayAddIndex.comp
      ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
        measurable_fst.neg)

lemma measurable_gR : Measurable fun p : ℤ × Entry n => gR p.1 p.2 := by
  unfold gR
  refine (measurable_fst.comp measurable_snd).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_const.prodMk ?_))
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurable_fst.comp (measurable_snd.comp measurable_snd)) measurableSet_seed
  · exact measurable_rayAddIndex.comp
      ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
        measurable_fst)

variable [NeZero n]

/-- The geometric record from the record with all integers and the relative integers. -/
def toZ (p : Reports n × (Fin m → ℤ)) : Reports n :=
  List.ofFn fun i : Fin m => gZ (p.2 i) (entry p.1 i)

/-- The record with all integers from the geometric record and the relative integers. -/
def toR (p : Reports n × (Fin m → ℤ)) : Reports n :=
  List.ofFn fun i : Fin m => gR (p.2 i) (entry p.1 i)

/-- The relative integers from the two records, read at time `0` of the stored lifts. -/
def toJ (p : Reports n × Reports n) : Fin m → ℤ := fun i =>
  ⌊((((entry p.1 i).2.2.2 0).U 0 - ((entry p.2 i).2.2.2 0).U 0) / fullTurn) + 1 / 2⌋

lemma measurable_toZ : Measurable (toZ (n := n) (m := m)) :=
  measurable_ofFn fun i => measurable_gZ.comp (f := fun b : Reports n × (Fin m → ℤ) =>
    (b.2 i, entry b.1 i))
    (((measurable_pi_apply i).comp measurable_snd).prodMk ((measurable_entry i).comp measurable_fst))

lemma measurable_toR : Measurable (toR (n := n) (m := m)) :=
  measurable_ofFn fun i => measurable_gR.comp (f := fun b : Reports n × (Fin m → ℤ) =>
    (b.2 i, entry b.1 i))
    (((measurable_pi_apply i).comp measurable_snd).prodMk ((measurable_entry i).comp measurable_fst))

lemma measurable_toJ : Measurable (toJ (n := n) (m := m)) := by
  refine Measurable.of_eval fun i => ?_
  have hv : ∀ f : Reports n × Reports n → Reports n, Measurable f →
      Measurable fun p => ((entry (f p) i).2.2.2 0).U 0 := fun f hf =>
    (measurable_rayU 0).comp ((measurable_pi_apply 0).comp
      ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp
        ((measurable_entry i).comp hf)))
  exact ((((hv _ measurable_fst).sub (hv _ measurable_snd)).div_const _).add_const _).floor

/-! ## The records of a run -/

/-- The relative integers of a run (identical body to `SurveyRun.J`). -/
def Jv (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m) : Fin m → ℤ :=
  fun i => if (s i).atCut ≠ .seed then
    (s i).index U z γ - Request.origin U z γ (List.ofFn s) else 0

/-- The entry of a report for one request, with the reference integer `ref`. -/
def rep1 (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (e : Disclosure) (ref : ℤ)
    (r : Request n) : Entry n :=
  (r.label, r.atCut, r.shows e, if r.atCut = .seed then default else
    Ray.addIndex (r.atCut.sample (γ r.label)) (-(if r.shows e then ref else r.index U z γ)))

omit [NeZero n] in
lemma record_eq (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m)
    (e : Disclosure) :
    Schedule.record U z γ s e =
      List.ofFn fun i => rep1 U z γ e (Request.origin U z γ (List.ofFn s)) (s i) := by
  unfold Schedule.record Request.report
  rw [List.map_ofFn]
  rfl

lemma entry_record (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m)
    (e : Disclosure) (i : Fin m) :
    entry (Schedule.record U z γ s e) i =
      rep1 U z γ e (Request.origin U z γ (List.ofFn s)) (s i) := by
  rw [record_eq, entry_ofFn]

theorem toZ_eq (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m) :
    toZ (Schedule.record U z γ s .all, Jv U z γ s) = Schedule.record U z γ s .geometric := by
  rw [record_eq U z γ s .geometric]
  unfold toZ
  congr 1
  funext i
  rw [entry_record]
  simp only [gZ, rep1, Request.shows, Jv]
  by_cases hc : (s i).atCut = .seed
  · simp [hc]
  · simp only [hc, ↓reduceIte, Bool.false_eq_true, ne_eq, not_false_eq_true,
      ray_addIndex_addIndex]
    congr 4
    ring

theorem toR_eq (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m) :
    toR (Schedule.record U z γ s .geometric, Jv U z γ s) = Schedule.record U z γ s .all := by
  rw [record_eq U z γ s .all]
  unfold toR
  congr 1
  funext i
  rw [entry_record]
  simp only [gR, rep1, Request.shows, Jv]
  by_cases hc : (s i).atCut = .seed
  · simp [hc]
  · simp only [hc, ↓reduceIte, Bool.false_eq_true, ne_eq, not_false_eq_true,
      ray_addIndex_addIndex]
    congr 4
    ring

lemma floor_int_add_half (k : ℤ) : ⌊(k : ℝ) + 1 / 2⌋ = k := by
  rw [Int.floor_intCast_add]
  have : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [this, add_zero]

lemma fullTurn_ne_zero : fullTurn ≠ 0 := by
  unfold fullTurn; positivity

theorem toJ_eq (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m) :
    toJ (Schedule.record U z γ s .all, Schedule.record U z γ s .geometric) = Jv U z γ s := by
  funext i
  unfold toJ
  rw [entry_record, entry_record]
  simp only [rep1, Request.shows, Jv]
  by_cases hc : (s i).atCut = .seed
  · simp only [hc, ↓reduceIte, sub_self, zero_div, ne_eq, not_true_eq_false]
    exact_mod_cast floor_int_add_half 0
  · simp only [hc, ↓reduceIte, ne_eq, not_false_eq_true, Bool.false_eq_true, Ray.addIndex,
      PlaneRay.addIndex]
    have e : ((s i).atCut.sample (γ (s i).label) 0).U 0 +
          ((-Request.origin U z γ (List.ofFn s) : ℤ) : ℝ) * fullTurn -
        (((s i).atCut.sample (γ (s i).label) 0).U 0 +
          ((-(s i).index U z γ : ℤ) : ℝ) * fullTurn) =
        (((s i).index U z γ - Request.origin U z γ (List.ofFn s) : ℤ) : ℝ) * fullTurn := by
      push_cast; ring
    rw [e, mul_div_cancel_right₀ _ fullTurn_ne_zero]
    exact floor_int_add_half _

/-! ## The four recovery clauses, given the integers are a.e. measurable -/

/-- The full record is recovered from the geometric record and the integers. -/
theorem recovers_R_of {P : Measure Ω} {U : Window} {z : Fin n → ℂ} {γ : Ω → Fin n → Ray}
    {s : Ω → Schedule n m}
    (hZJ : AEMeasurable (fun x => (Schedule.record U z (γ x) (s x) .geometric,
      Jv U z (γ x) (s x))) P) :
    Recovers P (fun x => (Schedule.record U z (γ x) (s x) .geometric, Jv U z (γ x) (s x)))
      (fun x => Schedule.record U z (γ x) (s x) .all) :=
  ⟨hZJ, toR, measurable_toR, Eventually.of_forall fun x => toR_eq U z (γ x) (s x)⟩

/-- The integers are recovered from the two records jointly. -/
theorem recovers_J_of_records {P : Measure Ω} {U : Window} {z : Fin n → ℂ}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m}
    (hRZ : AEMeasurable (fun x => (Schedule.record U z (γ x) (s x) .all,
      Schedule.record U z (γ x) (s x) .geometric)) P) :
    Recovers P (fun x => (Schedule.record U z (γ x) (s x) .all,
      Schedule.record U z (γ x) (s x) .geometric)) (fun x => Jv U z (γ x) (s x)) :=
  ⟨hRZ, toJ, measurable_toJ, Eventually.of_forall fun x => toJ_eq U z (γ x) (s x)⟩

/-- `Z` is a.e. measurable once `R` and the integers are. -/
theorem aemeasurable_Z_of {P : Measure Ω} {U : Window} {z : Fin n → ℂ}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m}
    (hR : AEMeasurable (fun x => Schedule.record U z (γ x) (s x) .all) P)
    (hJ : AEMeasurable (fun x => Jv U z (γ x) (s x)) P) :
    AEMeasurable (fun x => Schedule.record U z (γ x) (s x) .geometric) P := by
  have := measurable_toZ.comp_aemeasurable (hR.prodMk hJ)
  refine this.congr (Eventually.of_forall fun x => ?_)
  exact toZ_eq U z (γ x) (s x)

/-- `R` is a.e. measurable once `Z` and the integers are. -/
theorem aemeasurable_R_of {P : Measure Ω} {U : Window} {z : Fin n → ℂ}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m}
    (hZ : AEMeasurable (fun x => Schedule.record U z (γ x) (s x) .geometric) P)
    (hJ : AEMeasurable (fun x => Jv U z (γ x) (s x)) P) :
    AEMeasurable (fun x => Schedule.record U z (γ x) (s x) .all) P := by
  have := measurable_toR.comp_aemeasurable (hZ.prodMk hJ)
  refine this.congr (Eventually.of_forall fun x => ?_)
  exact toR_eq U z (γ x) (s x)

/-! ## The geometric record is a.e. measurable for a geometric schedule -/

omit [NeZero n] in
lemma report_geometric (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (l : RequestList n) :
    Request.report U z γ l .geometric = l.map (rep1 U z γ .geometric 0) := by
  unfold Request.report
  apply List.map_congr_left
  intro r _
  simp [rep1, Request.shows]

omit [NeZero n] in
lemma rep1_geometric_mark (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (r : Request n)
    (b : Bool) : rep1 U z γ .geometric 0 ⟨r.label, r.atCut, b⟩ = rep1 U z γ .geometric 0 r := by
  simp [rep1, Request.shows, Request.index]

omit [NeZero n] in
/-- For a geometric schedule the geometric record is a.e. measurable: it is the adapted
report of the last request. -/
theorem aemeasurable_record_geometric {P : Measure Ω} {U : Window} {z : Fin n → ℂ}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m}
    (hs : Schedule.adapted U z P γ s .geometric) :
    AEMeasurable (fun x => Schedule.record U z (γ x) (s x) .geometric) P := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : (fun x => Schedule.record U z (γ x) (s x) .geometric) = fun _ => [] := by
      funext x
      simp [Schedule.record, Request.report]
    rw [this]
    exact aemeasurable_const
  obtain ⟨-, -, ⟨hnow, -⟩, -⟩ := hs.2 ⟨m - 1, by omega⟩
  refine hnow.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [report_geometric, Schedule.record, report_geometric, List.map_append]
  have hsplit : List.ofFn (s x) = (List.ofFn (s x)).take (m - 1) ++ [s x ⟨m - 1, by omega⟩] := by
    conv_lhs => rw [← List.take_append_drop (m - 1) (List.ofFn (s x))]
    congr 1
    apply List.ext_getElem
    · simp; omega
    · intro k h1 h2
      simp at h2
      have hk : k = 0 := by omega
      subst hk
      simp
  conv_rhs => rw [hsplit, List.map_append]
  simp only [List.map_cons, List.map_nil]
  rw [rep1_geometric_mark]

/-! ## The relative integer on one label -/

/-- An integer time before a cut (any time for a complete request). -/
def tcut : RayCut → ℤ
  | .cut s => ⌊s⌋ - 1
  | _ => 0

/-- The same through the code of a cut. -/
def tcode (o : Option (Option ℝ)) : ℤ :=
  if (optCode o).1 = true ∧ (optCode (optCode o).2).1 = true then
    ⌊(optCode (optCode o).2).2⌋ - 1 else 0

omit [NeZero n] in
lemma tcut_eq (c : RayCut) : tcut c = tcode (RayCut.encode c) := by
  cases c <;> simp [tcut, tcode, RayCut.encode, optCode]

omit [NeZero n] in
lemma measurable_tcut : Measurable tcut := by
  have e : tcut = tcode ∘ RayCut.encode := funext tcut_eq
  rw [e]
  refine Measurable.comp ?_ (comap_measurable RayCut.encode)
  unfold tcode
  refine Measurable.ite ?_ ?_ measurable_const
  · refine MeasurableSet.inter ?_ ?_
    · exact (measurable_fst.comp measurable_optCode) (measurableSet_singleton true)
    · exact (measurable_fst.comp (measurable_optCode.comp (measurable_snd.comp measurable_optCode)))
        (measurableSet_singleton true)
  · exact ((measurable_snd.comp (measurable_optCode.comp
      (measurable_snd.comp measurable_optCode))).floor).sub_const _

omit [NeZero n] in
lemma measurable_rayU_int : Measurable fun p : PlaneRay × ℤ => p.1.U p.2 :=
  measurable_from_prod_countable_left fun k => measurable_rayU k

/-- The relative integer of the two entries of a pair report on one label. -/
def pairJ (l : Reports n) : ℤ :=
  let e₁ := entry l 0
  let e₂ := entry l 1
  let t : ℤ := min (tcut e₁.2.1) (tcut e₂.2.1)
  if e₁.1 = e₂.1 ∧ e₁.2.1 ≠ .seed ∧ e₂.2.1 ≠ .seed then
    ⌊(((e₂.2.2.2 0).U t - (e₁.2.2.2 0).U t) / fullTurn) + 1 / 2⌋ else 0

lemma measurable_pairJ : Measurable (pairJ (n := n)) := by
  unfold pairJ
  have hE : ∀ k : ℕ, Measurable fun l : Reports n => entry l k := measurable_entry
  have hc : ∀ k : ℕ, Measurable fun l : Reports n => (entry l k).2.1 := fun k =>
    measurable_fst.comp (measurable_snd.comp (hE k))
  have ht : Measurable fun l : Reports n => min (tcut (entry l 0).2.1) (tcut (entry l 1).2.1) :=
    (measurable_tcut.comp (hc 0)).min (measurable_tcut.comp (hc 1))
  have hv : ∀ k : ℕ, Measurable fun l : Reports n =>
      ((entry l k).2.2.2 0).U ((min (tcut (entry l 0).2.1) (tcut (entry l 1).2.1) : ℤ) : ℝ) :=
      fun k =>
    measurable_rayU_int.comp (((measurable_pi_apply 0).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (hE k))))).prodMk ht)
  refine Measurable.ite ?_ ((((hv 1).sub (hv 0)).div_const _).add_const _).floor measurable_const
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · have hl : Measurable fun l : Reports n => ((entry l 0).1, (entry l 1).1) :=
      (measurable_fst.comp (hE 0)).prodMk (measurable_fst.comp (hE 1))
    exact hl (Set.to_countable {p : Fin n × Fin n | p.1 = p.2}).measurableSet
  · exact ((hc 0) measurableSet_seed).compl
  · exact ((hc 1) measurableSet_seed).compl

omit [NeZero n] in
lemma sample_U {γ : Ray} {c : RayCut} (hc : c ≠ .seed) {t : ℤ} (ht : t ≤ tcut c) :
    (c.sample γ 0).U t = (γ 0).U t := by
  cases c with
  | seed => exact absurd rfl hc
  | cut s =>
    simp only [RayCut.sample, PlaneRay.absolute, Function.comp_apply]
    congr 1
    apply min_eq_right
    have h1 : (t : ℝ) ≤ ((⌊s⌋ - 1 : ℤ) : ℝ) := by exact_mod_cast ht
    have h2 : ((⌊s⌋ - 1 : ℤ) : ℝ) ≤ s := by push_cast; linarith [Int.floor_le s]
    linarith
  | full => rfl

/-- For two requests the relative integer, when both are positive on the same label, is the
measurable `pairJ` of their geometric pair report. -/
theorem pairJ_eq (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m)
    (i j : Fin m) :
    pairJ (Request.report U z γ [s i, s j] .geometric) =
      if (s i).atCut ≠ .seed ∧ (s j).atCut ≠ .seed ∧ (s i).label = (s j).label
      then Jv U z γ s i - Jv U z γ s j else 0 := by
  rw [report_geometric]
  unfold pairJ
  simp only [List.map_cons, List.map_nil]
  have e0 : entry [rep1 U z γ .geometric 0 (s i), rep1 U z γ .geometric 0 (s j)] 0 =
      rep1 U z γ .geometric 0 (s i) := rfl
  have e1 : entry [rep1 U z γ .geometric 0 (s i), rep1 U z γ .geometric 0 (s j)] 1 =
      rep1 U z γ .geometric 0 (s j) := rfl
  rw [e0, e1]
  by_cases hi : (s i).atCut = .seed
  · simp [rep1, hi]
  by_cases hj : (s j).atCut = .seed
  · simp [rep1, hj]
  by_cases hl : (s i).label = (s j).label
  · simp only [rep1, hi, hj, hl, ↓reduceIte, ne_eq, not_false_eq_true, and_self,
      Request.shows, Bool.false_eq_true, Jv, Ray.addIndex, PlaneRay.addIndex]
    set t := min (tcut (s i).atCut) (tcut (s j).atCut)
    rw [sample_U hj (min_le_right _ _), ← hl, sample_U hi (min_le_left _ _)]
    have e : ((γ (s i).label 0).U t + ((-(s j).index U z γ : ℤ) : ℝ) * fullTurn -
        ((γ (s i).label 0).U t + ((-(s i).index U z γ : ℤ) : ℝ) * fullTurn)) =
        (((s i).index U z γ - Request.origin U z γ (List.ofFn s) -
          ((s j).index U z γ - Request.origin U z γ (List.ofFn s)) : ℤ) : ℝ) * fullTurn := by
      push_cast; ring
    rw [e, mul_div_cancel_right₀ _ fullTurn_ne_zero]
    exact floor_int_add_half _
  · simp [rep1, hl]

/-- The same-label part of `SurveyRun.commonSeed`. -/
theorem sameLabel_recovers {P : Measure Ω} {U : Window} {z : Fin n → ℂ}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m} (i j : Fin m)
    (hp : AEMeasurable (fun x => Request.report U z (γ x) [s x i, s x j] .geometric) P) :
    Recovers P (fun x => Request.report U z (γ x) [s x i, s x j] .geometric)
      (fun x => if (s x i).atCut ≠ .seed ∧ (s x j).atCut ≠ .seed ∧ (s x i).label = (s x j).label
        then Jv U z (γ x) (s x) i - Jv U z (γ x) (s x) j else 0) :=
  ⟨hp, pairJ, measurable_pairJ, Eventually.of_forall fun x => pairJ_eq U z (γ x) (s x) i j⟩

/-- The pair report is a measurable function of the geometric record. -/
theorem pair_eq_of_record (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m)
    (i j : Fin m) :
    Request.report U z γ [s i, s j] .geometric =
      [entry (Schedule.record U z γ s .geometric) i, entry (Schedule.record U z γ s .geometric) j] := by
  rw [report_geometric, entry_record, entry_record]
  simp [rep1, Request.shows]

lemma measurable_pairOf (i j : ℕ) :
    Measurable fun l : Reports n => [entry l i, entry l j] := by
  apply measurable_list_of
  intro k
  rcases k with _ | _ | k
  · exact measurable_some'.comp (measurable_entry i)
  · exact measurable_some'.comp (measurable_entry j)
  · simp only [List.getElem?_cons_succ, List.getElem?_nil]
    exact measurable_const

/-! ## The full record is a.e. measurable for an integer-dependent schedule -/

omit [NeZero n] in
lemma origin_mark (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (l : RequestList n)
    (r : Request n) (b : Bool) :
    Request.origin U z γ (l ++ [⟨r.label, r.atCut, b⟩]) = Request.origin U z γ (l ++ [r]) := by
  unfold Request.origin
  split_ifs with hU
  · rw [List.find?_append, List.find?_append]
    cases h : l.find? (fun r => r.atCut != .seed) with
    | some a => simp
    | none =>
      by_cases hc : r.atCut = .seed
      · simp [List.find?_cons, hc]
      · simp [List.find?_cons, hc, Request.index]
  · rfl

omit [NeZero n] in
lemma report_all_mark (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (l : RequestList n)
    (r : Request n) (b : Bool) :
    Request.report U z γ (l ++ [⟨r.label, r.atCut, b⟩]) .all =
      Request.report U z γ (l ++ [r]) .all := by
  simp only [Request.report, origin_mark, List.map_append, List.map_cons, List.map_nil]
  simp [Request.shows, Request.index]

omit [NeZero n] in
/-- For an integer-dependent schedule the full record is a.e. measurable: it is the adapted
report of the last request. -/
theorem aemeasurable_record_all {P : Measure Ω} {U : Window} {z : Fin n → ℂ}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m}
    (hs : Schedule.adapted U z P γ s .all) :
    AEMeasurable (fun x => Schedule.record U z (γ x) (s x) .all) P := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : (fun x => Schedule.record U z (γ x) (s x) .all) = fun _ => [] := by
      funext x
      simp [Schedule.record, Request.report]
    rw [this]
    exact aemeasurable_const
  obtain ⟨-, -, ⟨hnow, -⟩, -⟩ := hs.2 ⟨m - 1, by omega⟩
  refine hnow.congr (Eventually.of_forall fun x => ?_)
  simp only
  have hsplit : List.ofFn (s x) = (List.ofFn (s x)).take (m - 1) ++ [s x ⟨m - 1, by omega⟩] := by
    conv_lhs => rw [← List.take_append_drop (m - 1) (List.ofFn (s x))]
    congr 1
    apply List.ext_getElem
    · simp; omega
    · intro k h1 h2
      simp at h2
      have hk : k = 0 := by omega
      subst hk
      simp
  rw [Schedule.record]
  conv_rhs => rw [hsplit]
  exact report_all_mark _ _ _ _ (s x ⟨m - 1, by omega⟩) true

/-- The pair report is a.e. measurable when the geometric record is. -/
theorem aemeasurable_pair {P : Measure Ω} {U : Window} {z : Fin n → ℂ}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m} (i j : Fin m)
    (hZ : AEMeasurable (fun x => Schedule.record U z (γ x) (s x) .geometric) P) :
    AEMeasurable (fun x => Request.report U z (γ x) [s x i, s x j] .geometric) P := by
  refine ((measurable_pairOf (n := n) i j).comp_aemeasurable hZ).congr
    (Eventually.of_forall fun x => ?_)
  exact (pair_eq_of_record U z (γ x) (s x) i j).symm

end IGBlueprint.Lib.N30_2Rec
