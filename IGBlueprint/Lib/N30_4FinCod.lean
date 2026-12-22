import IGBlueprint.Lib.N30_4FinCodEv

/-!
# Node 30.4: `CodeRead`

**The code of all continuations is read from the record and the field.** The labels and the cuts are read from the
record, the stages of the rays from the field up to its period (28.3). The contact with the other observed pieces is
the projection of a Borel set of codes and times, so it is measurable for the completed law (Lusin).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N30_4FinCod
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_4Fin

variable {n m : ℕ} (U : Window) (z : Fin n → ℂ)

/-! ### Borel conditions on codes -/

theorem meas_all {α ι : Type*} [MeasurableSpace α] [Countable ι] {p : ι → α → Prop}
    (h : ∀ i, MeasurableSet {y | p i y}) : MeasurableSet {y | ∀ i, p i y} := by
  have e : {y | ∀ i, p i y} = ⋂ i, {y | p i y} := by ext y; simp
  rw [e]; exact MeasurableSet.iInter h

theorem meas_ex {α ι : Type*} [MeasurableSpace α] [Countable ι] {p : ι → α → Prop}
    (h : ∀ i, MeasurableSet {y | p i y}) : MeasurableSet {y | ∃ i, p i y} := by
  have e : {y | ∃ i, p i y} = ⋃ i, {y | p i y} := by ext y; simp
  rw [e]; exact MeasurableSet.iUnion h

section Meas

variable {α : Type} [MeasurableSpace α] {w : α → Cd n m} {t : α → ℝ}

theorem meas_eval (hw : Measurable w) (ht : Measurable t) (i : Fin n) (a : ℕ) :
    Measurable fun y => (w y).2 i a (t y) := by
  have h1 : Measurable fun y => (w y).2 i a :=
    (measurable_pi_apply a).comp ((measurable_pi_apply i).comp (measurable_snd.comp hw))
  have h2 : Measurable fun y : C(ℝ, ℂ) × ℝ => y.1 y.2 :=
    (ContinuousEval.continuous_eval (F := C(ℝ, ℂ)) (X := ℝ) (Y := ℂ)).measurable
  exact h2.comp (h1.prodMk ht)

theorem meas_req (hw : Measurable w) (j : Fin m) : Measurable fun y => (w y).1 j :=
  (measurable_pi_apply j).comp (measurable_fst.comp hw)

theorem meas_ok (hw : Measurable w) (ht : Measurable t) (i : Fin n) (a : ℕ) :
    MeasurableSet {y | ok U z (w y) i a (t y)} := by
  refine meas_all fun s : ℚ => (measurableSet_lt measurable_const ht).imp ?_
  exact (meas_eval hw measurable_const i a) (exhauster (around U (z i)) a).isOpen.measurableSet

theorem meas_label (hw : Measurable w) (j : Fin m) (l : Fin n) : MeasurableSet {y | ((w y).1 j).1 = l} :=
  (measurable_fst.comp (meas_req hw j)) (measurableSet_singleton l)

theorem meas_kind (hw : Measurable w) (j : Fin m) (l : ℕ) : MeasurableSet {y | ((w y).1 j).2.1 = l} :=
  (measurable_fst.comp (measurable_snd.comp (meas_req hw j))) (measurableSet_singleton l)

theorem meas_time (hw : Measurable w) (j : Fin m) : Measurable fun y => ((w y).1 j).2.2 :=
  measurable_snd.comp (measurable_snd.comp (meas_req hw j))

theorem meas_adv (hw : Measurable w) (ht : Measurable t) (i : Fin n) : MeasurableSet {y | adv (w y) i (t y)} :=
  meas_all fun j => (meas_label hw j i).imp
    ((meas_kind hw j 0).union ((meas_kind hw j 1).inter (measurableSet_le (meas_time hw j) ht)))

theorem meas_hit (i : Fin n) (q : ℝ) : MeasurableSet {y : Cd n m × (ℝ × ℝ) | hit U z y.1 i q y.2} := by
  have hw : Measurable fun y : Cd n m × (ℝ × ℝ) => y.1 := measurable_fst
  have h1 : Measurable fun y : Cd n m × (ℝ × ℝ) => y.2.1 := measurable_fst.comp measurable_snd
  have h2 : Measurable fun y : Cd n m × (ℝ × ℝ) => y.2.2 := measurable_snd.comp measurable_snd
  refine (measurableSet_le h1 measurable_const).inter ((meas_adv hw h1 i).inter (meas_ex fun a =>
    (meas_ok U z hw h1 i a).inter (meas_ex fun j => meas_ex fun l =>
      (meas_label hw j l).inter ((MeasurableSet.const _).inter ?_))))
  have h3 := (meas_eval hw h1 i a).add_const (z i)
  refine (measurableSet_eq_fun h3 measurable_const).union ((meas_kind hw j 1).inter
    ((measurableSet_le h2 (meas_time hw j)).inter (meas_ex fun b =>
      (meas_ok U z hw (meas_time hw j) l b).inter ?_)))
  exact measurableSet_eq_fun h3 ((meas_eval hw h2 l b).add_const (z l))

end Meas

/-! ### The resume code on codes -/

theorem std_cd (n m : ℕ) : StandardBorelSpace (Cd n m) := by
  have h1 : StandardBorelSpace (ℕ → C(ℝ, ℂ)) := inferInstance
  have h2 : StandardBorelSpace (Fin n → ℕ → C(ℝ, ℂ)) :=
    @StandardBorelSpace.pi_countable (Fin n) _ (fun _ => ℕ → C(ℝ, ℂ)) _ fun _ => h1
  have h3 : StandardBorelSpace (Fin m → Fin n × ℕ × ℝ) := inferInstance
  exact inferInstanceAs (StandardBorelSpace ((Fin m → Fin n × ℕ × ℝ) × (Fin n → ℕ → C(ℝ, ℂ))))

/-- The front of the ray `i` at the time `q`, from the stage `a`. -/
def frontOf (i : Fin n) (q : ℝ) (a : ℕ) (w : Cd n m) : Curve :=
  (N26_1Fin.prefCurve (fun _ => q) (rayDecode (0, 0, w.2 i a))).map (translate (z i))

theorem measurable_frontOf (i : Fin n) (q : ℝ) (a : ℕ) : Measurable (frontOf (m := m) z i q a) := by
  have h1 : Measurable fun w : Cd n m => w.2 i a :=
    (measurable_pi_apply a).comp ((measurable_pi_apply i).comp measurable_snd)
  exact (N26_3Fin.measurable_mapCurve (N30_2Trace.continuous_translate (z i))).comp
    ((N26_1Fin.measurable_prefCurve measurable_const).comp
      (measurable_rayDecode.comp (measurable_const.prodMk (measurable_const.prodMk h1))))

theorem exists_level (i : Fin n) (q : ℝ) (w : Cd n m) : ∃ a, ok U z w i a q ∨ ¬∃ b, ok U z w i b q := by
  by_cases h : ∃ b, ok U z w i b q
  · exact h.imp fun _ => Or.inl
  · exact ⟨0, Or.inr h⟩

/-- `resumeCode` on codes. -/
def resume (w : Cd n m) (i : Fin n) (q : ℚ) : Option Curve :=
  if (∃ a, ok U z w i a q) ∧ adv w i q ∧ ¬∃ y, hit U z w i q y then
    some (frontOf z i q (Nat.find (exists_level U z i q w)) w) else none

theorem aemeasurable_resume (μ : Measure (Cd n m)) [IsFiniteMeasure μ] : AEMeasurable (resume (m := m) U z) μ := by
  refine aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun q => ?_
  have hid : Measurable fun w : Cd n m => w := measurable_id
  have hq : Measurable fun _ : Cd n m => (q : ℝ) := measurable_const
  have hex : MeasurableSet {w : Cd n m | ∃ a, ok U z w i a q} := meas_ex fun a => meas_ok U z hid hq i a
  have hstd : StdAe μ := ⟨Cd n m, inferInstance, std_cd n m, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩
  have hN : NullMeasurableSet {w : Cd n m | ∃ y, hit U z w i q y} μ := N27_1Fin.proj_null hstd (meas_hit U z i q)
  obtain ⟨S, hS, hSe⟩ := (hex.nullMeasurableSet.inter ((meas_adv hid hq i).nullMeasurableSet.inter hN.compl))
  have hf : Measurable fun w : Cd n m => frontOf z i q (Nat.find (exists_level U z i q w)) w :=
    Measurable.find (p := fun a w => ok U z w i a q ∨ ¬∃ b, ok U z w i b q) (measurable_frontOf z i q)
      (fun a => (meas_ok U z hid hq i a).union hex.compl) _
  have : Inhabited Curve := ⟨Curve.const pole⟩
  refine ⟨fun w => if w ∈ S then some (frontOf z i q (Nat.find (exists_level U z i q w)) w) else none,
    Measurable.ite hS (N30_2Rec.measurable_some'.comp hf) measurable_const, ?_⟩
  filter_upwards [hSe] with w hw
  exact if_congr (iff_of_eq hw) rfl rfl

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {d : Survey n} {r : SurveyRun d m Ω} {x : Ω}

theorem resume_eq (H : Reg r x) : resume d.b.U d.z (cd r x) = r.resumeCode x := by
  funext i q
  unfold resume SurveyRun.resumeCode
  refine (if_congr (precontact_iff H i q).symm rfl rfl).trans ?_
  by_cases h : r.precontact x i q
  · rw [ite_eq_left h, ite_eq_left h]
    have h1 := (Nat.find_spec (exists_level d.b.U d.z i q (cd r x))).resolve_right
      (not_not.2 ((live_iff H i q).1 h.1))
    generalize Nat.find (exists_level d.b.U d.z i q (cd r x)) = a at h1
    have hA := (H.rg i).adm a
    have e : (rayDecode (0, 0, (cd r x).2 i a)).η = (r.γ x i a).η := funext fun t => cη_apply hA.good t
    have h2 : rayDecode (0, 0, (cd r x).2 i a) ∈ N22_1Fin.Starts :=
      starts_of (rayDecode_good _) (by rw [e]; exact hA.tendsto)
    rw [front_eq (H.rg i) ((ok_iff H i a q).1 h1)]
    unfold frontOf
    rw [N26_1Fin.prefCurve_eq _ h2, N29_6Fin.prefixTo_congr (fun u _ => congrFun e u) le_rfl]
  · rw [ite_eq_right h, ite_eq_right h]

/-! ### The code is read from the record and the field -/

theorem measurable_kind : Measurable kind :=
  Measurable.ite N30_2Rec.measurableSet_seed measurable_const
    (Measurable.ite measurableSet_fullCut measurable_const measurable_const)

theorem recovers_cuts [NeZero n] (hR : AEMeasurable r.R P) : Recovers P r.R fun x => (cd r x).1 := by
  refine ⟨hR, fun L j => ((N30_2Rec.entry L j).1, kind (N30_2Rec.entry L j).2.1, N30_2Meas.tcv (N30_2Rec.entry L j).2.1),
    measurable_pi_iff.2 fun j => ?_, ae_of_all _ fun x => funext fun j => ?_⟩
  · have h1 : Measurable fun L : Reports n => N30_2Rec.entry L j := N30_2Rec.measurable_entry _
    have h2 := measurable_fst.comp (measurable_snd.comp h1)
    exact (measurable_fst.comp h1).prodMk ((measurable_kind.comp h2).prodMk (N30_2Meas.measurable_tcv.comp h2))
  · have h1 : r.R x = List.ofFn fun j => N30_2Rec.rep1 d.b.U d.z (r.γ x) .all (r.origin x) (r.s x j) := by
      show List.map _ (List.ofFn (r.s x)) = _
      rw [List.map_ofFn]; rfl
    have h2 := N30_2Rec.entry_ofFn (fun j => N30_2Rec.rep1 d.b.U d.z (r.γ x) .all (r.origin x) (r.s x j)) j
    rw [h1]; dsimp only; rw [h2]
    rfl

theorem recovers_stages (ho : d.ordinary) (h : Fit P r) : Recovers P r.field fun x => (cd r x).2 := by
  obtain ⟨hs, ha, hc⟩ := h
  have hF : AEMeasurable r.field P := N30_3Fin.aemeasurable_field r hs ha.1 hc
  have hk : flowing d.p.q := ⟨hs.1.1, hs.2.1⟩
  obtain ⟨-, -, -, hfit, hP, hh, hray, -⟩ := hs
  obtain ⟨k, hk', hp⟩ : ∃ k, flowing k ∧ d.p = N28_4Fin.sd k := ⟨_, hk, ho⟩
  rw [hp] at hfit hray
  have hsh : ∀ x, ∃ N : ℤ, r.field x = shift (r.h x) (N * (N28_4Fin.sd k).r) ∧ (d.b.U ≠ ⊤ → N = 0) := fun x =>
    ⟨-r.origin x, by rw [← hp]; exact field_shift r x, fun hU => by
      have : r.origin x = 0 := ite_eq_right hU
      rw [this, neg_zero]⟩
  choose f hf hfe using fun i => (recovers_paths hk' hfit hP hh (hray i) hF hsh).2
  exact ⟨hF, fun g i => f i g, measurable_pi_iff.2 hf, (ae_all_iff.2 hfe).mono fun x hx => funext hx⟩

/-- **The code of all continuations is read from the record and the field.** -/
theorem codeRead (d : Survey n) (m : ℕ) : CodeRead d m := by
  intro ho Ω _ P r h
  have hR : AEMeasurable r.R P := N30_2Rec.aemeasurable_record_all h.2.1
  have h2 := recovers_stages ho h
  have hX : AEMeasurable (fun x => (r.R x, r.field x)) P := hR.prodMk h2.1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨hX, fun _ i => i.elim0, measurable_const, ae_of_all _ fun x => funext fun i => i.elim0⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : IsProbabilityMeasure P := h.1.2.2.2.2.1
  obtain ⟨-, f, hf, hfe⟩ := recovers_cuts hR
  obtain ⟨-, g, hg, hge⟩ := h2
  have hcd : Recovers P (fun x => (r.R x, r.field x)) (cd r) :=
    ⟨hX, fun y => (f y.1, g y.2), (hf.comp measurable_fst).prodMk (hg.comp measurable_snd), by
      filter_upwards [hfe, hge] with x h3 h4 using Prod.ext h3 h4⟩
  have hm : AEMeasurable (cd r) P :=
    (hcd.2.choose_spec.1.comp_aemeasurable hX).congr hcd.2.choose_spec.2
  obtain ⟨G, hG, hGe⟩ := aemeasurable_resume (m := m) d.b.U d.z (P.map (cd r))
  refine Recovers.trans hcd ⟨hm, G, hG, ?_⟩
  filter_upwards [ae_of_ae_map hm hGe, ae_reg h] with x h3 h4
  rw [← h3, resume_eq h4]

end IGBlueprint.Lib.N30_4FinCod
