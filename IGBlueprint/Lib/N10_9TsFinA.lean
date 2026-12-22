import IGBlueprint.Lib.N10_9FinWn
import IGBlueprint.Lib.N9_4FinRdr

/-!
# Node 10.9: the good views are measurable

`Gv P S Q`: four curves without the patterns `P` (middles), `S s` (shields), `Q` (pairs). For open patterns this is a
Borel property (`measurableSet_gv`), it is symmetric in the two middles (`gv_swap`), and it is read off images by a
continuous map of the sphere (`gv_map`). `gd_iff`: the good views are of this form; `measurableSet_gd`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin.Ts

open IGBlueprint IGBlueprint.Lib.N10_7Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### Open patterns of curves are open conditions -/

theorem isOpen_occ {O : Set Tr} (hO : IsOpen O) : IsOpen {c : Curve | Occ c.rep O} := by
  rw [← isClosed_compl_iff]
  refine isClosed_of_closure_subset fun c hc => ?_
  obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 hc
  obtain ⟨e, he⟩ := N9_4Fin.rep_close hl
  have hp : ∀ t : I, Tendsto (fun n => (x n).rep (e n t)) atTop (𝓝 (c.rep t)) := fun t =>
    Metric.tendsto_nhds.2 fun ε hε => (he ε hε).mono fun n hn => hn t
  rintro ⟨s, u, t, hsu, hut, h⟩
  obtain ⟨n, hn⟩ := (((hp s).prodMk_nhds ((hp u).prodMk_nhds (hp t))).eventually (hO.mem_nhds h)).exists
  exact hx n ⟨_, _, _, (e n).monotone hsu, (e n).monotone hut, hn⟩

theorem isOpen_mt {O : Set (Sph × Sph)} (hO : IsOpen O) : IsOpen {c : Curve × Curve | Mt c.1.rep c.2.rep O} := by
  rw [← isClosed_compl_iff]
  refine isClosed_of_closure_subset fun c hc => ?_
  obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 hc
  obtain ⟨e, he⟩ := N9_4Fin.rep_close ((continuous_fst.tendsto c).comp hl)
  obtain ⟨e', he'⟩ := N9_4Fin.rep_close ((continuous_snd.tendsto c).comp hl)
  have hp : ∀ t : I, Tendsto (fun n => (x n).1.rep (e n t)) atTop (𝓝 (c.1.rep t)) := fun t =>
    Metric.tendsto_nhds.2 fun ε hε => (he ε hε).mono fun n hn => hn t
  have hp' : ∀ t : I, Tendsto (fun n => (x n).2.rep (e' n t)) atTop (𝓝 (c.2.rep t)) := fun t =>
    Metric.tendsto_nhds.2 fun ε hε => (he' ε hε).mono fun n hn => hn t
  rintro ⟨s, t, h⟩
  obtain ⟨n, hn⟩ := (((hp s).prodMk_nhds (hp' t)).eventually (hO.mem_nhds h)).exists
  exact hx n ⟨_, _, hn⟩

/-! ### The patterns are open -/

theorem isOpen_near (K : Set Sph) (δ : ℝ) : IsOpen {p : Sph | ∃ y ∈ K, dist p y < δ} := by
  have e : {p : Sph | ∃ y ∈ K, dist p y < δ} = ⋃ y ∈ K, ball y δ := by ext p; simp
  rw [e]
  exact isOpen_biUnion fun y _ => isOpen_ball

theorem isOpen_disks (s : Side) (r : ℕ → ℝ) : IsOpen {p : Sph | ∃ n : ℕ, dist p (logPoint (wp s n)) < r n} := by
  have e : {p : Sph | ∃ n : ℕ, dist p (logPoint (wp s n)) < r n} = ⋃ n, ball (logPoint (wp s n)) (r n) := by
    ext p; simp
  rw [e]
  exact isOpen_iUnion fun n => isOpen_ball

theorem isOpen_NrP (A δ : ℝ) (K : Set Sph) : IsOpen (NrP A δ K) := (isOpen_Wd A).inter (isOpen_near K δ)

theorem isOpen_DkP (A : ℝ) (s : Side) (r : ℕ → ℝ) : IsOpen (DkP A s r) := (isOpen_Wd A).inter (isOpen_disks s r)

theorem isOpen_PrP (A δ : ℝ) : IsOpen (PrP A δ) :=
  ((isOpen_Wd A).preimage continuous_fst).inter (((isOpen_Wd _).preimage continuous_snd).inter
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const))

theorem isOpen_LpP (A A' : ℝ) (ρ : ℕ → ℝ) : IsOpen (LpP A A' ρ) := by
  have c1 : Continuous fun x : Tr => x.1 := continuous_fst
  have c2 : Continuous fun x : Tr => x.2.1 := continuous_fst.comp continuous_snd
  have c3 : Continuous fun x : Tr => x.2.2 := continuous_snd.comp continuous_snd
  refine ((isOpen_Wd A).preimage c1).inter (((isOpen_Wd A).preimage c3).inter (((isOpen_Wd A').preimage c2).inter ?_))
  have e : {x : Tr | ∃ n : ℕ, dist x.1 x.2.2 < ρ n ∧
      (1 / ((n : ℝ) + 1) < dist x.1 x.2.1 ∨ 1 / ((n : ℝ) + 1) < dist x.2.2 x.2.1)} =
      ⋃ n : ℕ, {x : Tr | dist x.1 x.2.2 < ρ n} ∩
        ({x : Tr | 1 / ((n : ℝ) + 1) < dist x.1 x.2.1} ∪ {x : Tr | 1 / ((n : ℝ) + 1) < dist x.2.2 x.2.1}) := by
    ext x; simp
  show IsOpen {x : Tr | ∃ n : ℕ, dist x.1 x.2.2 < ρ n ∧
      (1 / ((n : ℝ) + 1) < dist x.1 x.2.1 ∨ 1 / ((n : ℝ) + 1) < dist x.2.2 x.2.1)}
  rw [e]
  exact isOpen_iUnion fun n => (isOpen_lt (c1.dist c3) continuous_const).inter
    ((isOpen_lt continuous_const (c1.dist c2)).union (isOpen_lt continuous_const (c3.dist c2)))

theorem isOpen_RtP (Λ : Finset ℝ) (g : ℝ) : IsOpen (RtP Λ g) := by
  have e : RtP Λ g = ⋃ ℓ ∈ Λ, Rt ℓ g := by ext x; simp [RtP]
  rw [e]
  exact isOpen_biUnion fun ℓ _ => isOpen_Rt ℓ g

theorem isOpen_PM (q : Pr) : IsOpen (PM q) :=
  ((isOpen_LpP _ _ _).union (isOpen_RtP _ _)).union (isOpen_OnP (isOpen_NrP _ _ _))

theorem isOpen_PS (q : Pr) (z : Side → Prop) (s : Side) : IsOpen (PS q z s) := by
  refine ((isOpen_LpP _ _ _).union (isOpen_RtP _ _)).union (isOpen_OnP ?_)
  split_ifs
  · exact (isOpen_Wd _).sdiff isClosed_closure
  · exact (isOpen_NrP _ _ _).union (isOpen_DkP _ _ _)

/-! ### Views without given patterns -/

/-- No pattern `P` in the middles, no pattern `S s` in the shields, no pair in `Q`. -/
def Gv (P : Set Tr) (S : Side → Set Tr) (Q : Set (Sph × Sph)) (v : Visible) : Prop :=
  (¬ Occ v.1.rep P ∧ ¬ Occ v.2.2.rep P) ∧ (∀ s : Side, ¬ Occ (s.select v.2.1.1 v.2.1.2).rep (S s)) ∧
    ((∀ s : Side, ¬ Mt v.1.rep (s.select v.2.1.1 v.2.1.2).rep Q) ∧
      ∀ s : Side, ¬ Mt v.2.2.rep (s.select v.2.1.1 v.2.1.2).rep Q) ∧ ¬ Mt v.2.1.1.rep v.2.1.2.rep Q

theorem gv_swap {P : Set Tr} {S : Side → Set Tr} {Q : Set (Sph × Sph)} {v : Visible} :
    Gv P S Q v ↔ Gv P S Q v.swap := by
  show (_ ∧ _) ∧ _ ∧ (_ ∧ _) ∧ _ ↔ (_ ∧ _) ∧ _ ∧ (_ ∧ _) ∧ _
  rw [and_comm (a := ¬ Occ v.1.rep P), and_comm (a := ∀ s : Side, ¬ Mt v.1.rep (s.select v.2.1.1 v.2.1.2).rep Q)]
  rfl

/-- **Views without given open patterns are a Borel set.** -/
theorem measurableSet_gv {P : Set Tr} {S : Side → Set Tr} {Q : Set (Sph × Sph)} (hP : IsOpen P)
    (hS : ∀ s, IsOpen (S s)) (hQ : IsOpen Q) : MeasurableSet {v : Visible | Gv P S Q v} := by
  have m1 : Measurable fun v : Visible => v.1 := measurable_fst
  have m2 : Measurable fun v : Visible => v.2.2 := measurable_snd.comp measurable_snd
  have ml : Measurable fun v : Visible => v.2.1.1 := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have mr : Measurable fun v : Visible => v.2.1.2 := measurable_snd.comp (measurable_fst.comp measurable_snd)
  have ms : ∀ s : Side, Measurable fun v : Visible => s.select v.2.1.1 v.2.1.2 := fun s => by
    cases s
    · exact ml
    · exact mr
  have ho : ∀ {f : Visible → Curve}, Measurable f → ∀ {O : Set Tr}, IsOpen O →
      MeasurableSet {v | ¬ Occ (f v).rep O} := fun hf _ hO => (hf (isOpen_occ hO).measurableSet).compl
  have hm : ∀ {f g : Visible → Curve}, Measurable f → Measurable g → MeasurableSet {v | ¬ Mt (f v).rep (g v).rep Q} :=
    fun hf hg => ((hf.prodMk hg) (isOpen_mt hQ).measurableSet).compl
  have hall : ∀ {p : Side → Visible → Prop}, (∀ s, MeasurableSet {v | p s v}) → MeasurableSet {v | ∀ s, p s v} :=
    fun {p} h => by
      rw [show {v | ∀ s, p s v} = ⋂ s, {v | p s v} by ext; simp]
      have : Finite Side := ⟨⟨fun s => if s = .left then (0 : Fin 2) else 1,
        fun i => if i = 0 then .left else .right, fun s => by cases s <;> simp, fun i => by fin_cases i <;> simp⟩⟩
      exact MeasurableSet.iInter h
  refine ((ho m1 hP).inter (ho m2 hP)).inter (MeasurableSet.inter ?_ (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_))
  · exact hall fun s => ho (ms s) (hS s)
  · exact hall fun s => hm m1 (ms s)
  · exact hall fun s => hm m2 (ms s)
  · exact hm ml mr

/-! ### Images -/

theorem occ_image {F : SphereMap} (hF : Continuous F) (c : Curve) (O : Set Tr) :
    Occ (c.map F).rep O ↔ Occ (F ∘ c.rep) O := by
  rw [N61_1.map_eq_ofRaw hF c, occ_raw]; rfl

theorem mt_image {F : SphereMap} (hF : Continuous F) (c c' : Curve) (O : Set (Sph × Sph)) :
    Mt (c.map F).rep (c'.map F).rep O ↔ Mt (F ∘ c.rep) (F ∘ c'.rep) O := by
  rw [N61_1.map_eq_ofRaw hF c, N61_1.map_eq_ofRaw hF c']
  obtain ⟨φ, -, h2, h3⟩ := raw_time ((ContinuousMap.mk F hF).comp c.rep)
  obtain ⟨φ', -, h2', h3'⟩ := raw_time ((ContinuousMap.mk F hF).comp c'.rep)
  constructor
  · rintro ⟨s, t, h⟩
    obtain ⟨s, rfl⟩ := h2 s
    obtain ⟨t, rfl⟩ := h2' t
    rw [h3, h3'] at h
    exact ⟨s, t, h⟩
  · rintro ⟨s, t, h⟩
    refine ⟨φ s, φ' t, ?_⟩
    rw [h3, h3']
    exact h

/-- **Patterns of the images of a view.** -/
theorem gv_map {F : SphereMap} (hF : Continuous F) {P P' : Set Tr} {S S' : Side → Set Tr} {Q Q' : Set (Sph × Sph)}
    (hP : ∀ x : Tr, (F x.1, F x.2.1, F x.2.2) ∈ P' ↔ x ∈ P)
    (hS : ∀ s, ∀ x : Tr, (F x.1, F x.2.1, F x.2.2) ∈ S' s ↔ x ∈ S s)
    (hQ : ∀ x : Sph × Sph, (F x.1, F x.2) ∈ Q' ↔ x ∈ Q) (v : Visible) :
    Gv P' S' Q' (v.map fun c => c.map F) ↔ Gv P S Q v := by
  have e : ∀ s : Side, s.select (v.2.1.1.map F) (v.2.1.2.map F) = (s.select v.2.1.1 v.2.1.2).map F := fun s => by
    cases s <;> rfl
  have ho : ∀ {O O' : Set Tr}, (∀ x : Tr, (F x.1, F x.2.1, F x.2.2) ∈ O' ↔ x ∈ O) → ∀ c : Curve,
      (Occ (c.map F).rep O' ↔ Occ c.rep O) := fun h c => (occ_image hF c _).trans
    (exists_congr fun s => exists_congr fun u => exists_congr fun t =>
      and_congr_right fun _ => and_congr_right fun _ => h (c.rep s, c.rep u, c.rep t))
  have hm : ∀ c c' : Curve, (Mt (c.map F).rep (c'.map F).rep Q' ↔ Mt c.rep c'.rep Q) := fun c c' =>
    (mt_image hF c c' _).trans (exists_congr fun s => exists_congr fun t => hQ (c.rep s, c'.rep t))
  show (¬ Occ (v.1.map F).rep P' ∧ ¬ Occ (v.2.2.map F).rep P') ∧
    (∀ s : Side, ¬ Occ (s.select (v.2.1.1.map F) (v.2.1.2.map F)).rep (S' s)) ∧
    ((∀ s : Side, ¬ Mt (v.1.map F).rep (s.select (v.2.1.1.map F) (v.2.1.2.map F)).rep Q') ∧
      ∀ s : Side, ¬ Mt (v.2.2.map F).rep (s.select (v.2.1.1.map F) (v.2.1.2.map F)).rep Q') ∧
      ¬ Mt (v.2.1.1.map F).rep (v.2.1.2.map F).rep Q' ↔ _
  simp only [e, ho hP, ho (hS _), hm]
  rfl

/-- **The good views at a level** are the views without patterns after the shift. -/
theorem gd_iff {q : Pr} {z : Side → Prop} {h : ℝ} {v : Visible} :
    Gd q z h v ↔ Gv (PM q) (PS q z) (PrP q.A q.δ) (v.map (moveHeight h)) := by
  have hF : Continuous (dl h) := dil_cont h
  refine Iff.trans ?_ (gv_map hF (P := {x | (dl h x.1, dl h x.2.1, dl h x.2.2) ∈ PM q})
    (S := fun s => {x | (dl h x.1, dl h x.2.1, dl h x.2.2) ∈ PS q z s})
    (Q := {x | (dl h x.1, dl h x.2) ∈ PrP q.A q.δ}) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) v).symm
  exact ⟨fun H => ⟨⟨H.old, H.new⟩, H.shl, ⟨H.ps, H.ns⟩, H.lr⟩,
    fun H => ⟨H.1.1, H.1.2, H.2.1, H.2.2.1.1, H.2.2.1.2, H.2.2.2⟩⟩

/-- **S4: the good views are a Borel set.** -/
theorem _root_.IGBlueprint.Lib.N10_9Fin.measurableSet_gd (q : Pr) (z : Side → Prop) (h : ℝ) : MeasurableSet {v : Visible | Gd q z h v} := by
  have hF : Continuous (dl h) := dil_cont h
  have c3 : Continuous fun x : Tr => (dl h x.1, dl h x.2.1, dl h x.2.2) := (hF.comp continuous_fst).prodMk
    ((hF.comp (continuous_fst.comp continuous_snd)).prodMk (hF.comp (continuous_snd.comp continuous_snd)))
  have c2 : Continuous fun x : Sph × Sph => (dl h x.1, dl h x.2) := (hF.comp continuous_fst).prodMk
    (hF.comp continuous_snd)
  have e : {v : Visible | Gd q z h v} = {v | Gv {x | (dl h x.1, dl h x.2.1, dl h x.2.2) ∈ PM q}
      (fun s => {x | (dl h x.1, dl h x.2.1, dl h x.2.2) ∈ PS q z s}) {x | (dl h x.1, dl h x.2) ∈ PrP q.A q.δ} v} :=
    Set.ext fun v => gd_iff.trans (gv_map hF (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) v)
  rw [e]
  exact measurableSet_gv ((isOpen_PM q).preimage c3) (fun s => (isOpen_PS q z s).preimage c3)
    ((isOpen_PrP _ _).preimage c2)

end IGBlueprint.Lib.N10_9Fin.Ts
