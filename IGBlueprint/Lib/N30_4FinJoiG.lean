import IGBlueprint.Lib.N30_4FinJoiF
import IGBlueprint.Lib.N30_4FinJoiStage

/-!
# Node 30.4, `OneMoreJoin`: the step from one contact to the next, measurability

`Kn.geo`: a request with a known cut gives a geometric compact run. `rd_sc`, `rd_oth`: the components, and
whether a window meets the other components, are read from the record. `det`: the relative integers after
the last ray has gone on are determined by those before, the joins, and the difference of the index of the last ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinJoi

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv
  IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_4Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}
  {r : SurveyRun d m Ω} {l : Ω → Fin n} {a b c β : Ω → RayCut} {x : Ω}

/-- A known cut is a measurable function. -/
theorem Kn.aem (hs : d.samples P r.h r.γ) (hr : AEMeasurable r.Z P) (h : Kn P r l a) : AEMeasurable a P := by
  obtain ⟨S, hS, hSe⟩ := h.seed
  let g : Ω → ℝ := fun x => if a x = .seed then 0 else tcv (a x)
  have h0 : NullMeasurableSet {x | a x = .seed} P := h.seed.null hr
  have h1 : ∀ t : ℝ, NullMeasurableSet {x | Bef (a x) t} P := fun t =>
    (h.time t).null (aem_rec hs hr (aem_right h.lab) aemeasurable_const)
  have hg : NullMeasurable g P := by
    refine @measurable_of_Iic ℝ (NullMeasurableSpace Ω P) _ _ _ _ _ _ _ _ fun t => ?_
    show NullMeasurableSet (g ⁻¹' Iic t) P
    have e : g ⁻¹' Iic t = ({x | a x = .seed} ∩ {_x | (0 : ℝ) ≤ t}) ∪ ({x | Bef (a x) t} \ {x | a x = .seed}) := by
      ext x
      by_cases hx : a x = .seed <;> simp [g, hx, Bef]
    rw [e]
    exact (h0.inter (MeasurableSet.const _).nullMeasurableSet).union ((h1 t).diff h0)
  have hF : Measurable fun q : Reports n × ℝ => if q.1 ∈ S then RayCut.seed else RayCut.cut q.2 :=
    Measurable.ite (measurable_fst hS) measurable_const (measurable_cutOf.comp measurable_snd)
  refine (hF.comp_aemeasurable (hr.prodMk hg.aemeasurable)).congr ?_
  filter_upwards [hSe, h.full] with x h2 h3
  show (if r.Z x ∈ S then RayCut.seed else RayCut.cut (g x)) = a x
  by_cases hx : a x = .seed
  · rw [ite_eq_left (h2.1 hx), hx]
  · rw [ite_eq_right fun h => hx (h2.2 h)]
    show RayCut.cut (if a x = .seed then 0 else tcv (a x)) = a x
    rw [ite_eq_right hx, ← cut_of h3 hx]

/-- **A request with a known cut.** -/
theorem Kn.geo (hr : Geo P r) (h : Kn P r l a) : Geo P (snocRun r l a) := by
  refine ⟨hr.1, h.geometric hr.2.1 (aem_rec hr.1 hr.meas (aem_right h.lab) (h.aem hr.1 hr.meas)), ?_⟩
  filter_upwards [hr.2.2, h.full] with x h1 h2
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [snoc_last]; exact h2
  · rw [snoc_s]; exact h1 i

/-- The same request after one more request. -/
theorem Kn.next [NeZero n] (hr : AEMeasurable (snocRun r l b).Z P) (h : Kn P r l a) : Kn P (snocRun r l b) l a :=
  h.mono (r := r) rfl hr (fun L => L.take m) (measurable_take m) (ae_of_all _ fun x => take_snocZ x)

theorem rd_of {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {Z : Ω → X} {f : Ω → Y} (h : Recovers P Z f)
    {S : Set Y} (hS : MeasurableSet S) : Rd P Z (f ⁻¹' S) := by
  obtain ⟨-, g, hg, he⟩ := h
  exact ⟨g ⁻¹' S, hg hS, he.mono fun x hx => by rw [mem_preimage, mem_preimage, hx]⟩

/-- The components are read from the record. -/
theorem rd_sc (h : r.relativeKnown P) (i j : Fin m) : Rd P r.Z {x | r.sameComponent x i j} := by
  have hS : MeasurableSet {M : Fin m → Fin m → Option ℤ | M i j ∈ ({none}ᶜ : Set (Option ℤ))} :=
    ((measurable_pi_apply j).comp (measurable_pi_apply i)) (measurableSet_singleton _).compl
  refine (rd_of h hS).congr (ae_of_all _ fun x => ?_)
  show (if r.sameComponent x i j then some (r.J x i - r.J x j) else none) ∈ ({none}ᶜ : Set (Option ℤ)) ↔ r.sameComponent x i j
  split_ifs with h1 <;> simp [h1]

/-- **Whether a window meets the other components** is read from the record. -/
theorem rd_oth [NeZero n] {r : SurveyRun d (m + 1) Ω} (hG : Geo P r) (h : r.relativeKnown P)
    (hl : Recovers P r.Z l) (V : Fin n → Window) (hV : ∀ i, IsCompact (closure (points (V i)))) :
    Rd P r.Z {x | Disjoint (shut (d.z (l x)) (V (l x))) (Oth r x)} := by
  have h1 : ∀ (a : Fin n) (i : Fin (m + 1)), Rd P r.Z ({x | l x = a} ∩ {x | r.sameComponent x i i} ∩
      {x | r.sameComponent x i (Fin.last m)}ᶜ ∩ {x | Disjoint (shut (d.z a) (V a)) (r.pieces x i)}ᶜ) := fun a i =>
    (((rd_of hl (measurableSet_singleton a)).inter (rd_sc h i i)).inter (rd_sc h i _).compl).inter
      (rd_disj hG ((hV a).image (continuous_id.add continuous_const)) i).compl
  refine (Rd.iUnion fun a => Rd.iUnion (h1 a)).compl.congr ?_
  filter_upwards [ae_reg hG.fit] with x hx
  simp only [mem_compl_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq, sc_self hx, not_exists, Oth, disjoint_iUnion_right]
  constructor
  · intro h2 i hi
    by_contra h3
    exact h2 (l x) i ⟨⟨⟨rfl, hi.1⟩, hi.2⟩, h3⟩
  · rintro h2 a i ⟨⟨⟨rfl, h3⟩, h4⟩, h5⟩
    exact h5 (h2 i ⟨h3, h4⟩)

/-! ### The relative integers after the step -/

section Det

omit [MeasurableSpace Ω]

theorem opt_eq {p q : Prop} {u v : ℤ} (h : (if p then some u else none) = if q then some v else none) :
    (p ↔ q) ∧ (p → u = v) := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

/-- The relative integers inside the components. -/
def Mr (r : SurveyRun d m Ω) (x : Ω) (i j : Fin m) : Option ℤ :=
  if r.sameComponent x i j then some (r.J x i - r.J x j) else none

/-- The relative integers of the joins. -/
def Mj {r : SurveyRun d m Ω} (g : Advances r) (x : Ω) (i j : Fin m) : Option ℤ :=
  if g.joined x i j then some (r.J x i - r.J x j) else none

/-- The requests which are joined to the last one. -/
def Ej {r : SurveyRun d (m + 1) Ω} (g : Advances r) (x : Ω) (i : Fin (m + 1)) : Prop :=
  r.sameComponent x i (Fin.last m) ∨ ∃ i', g.joined x (Fin.last m) i' ∧ r.sameComponent x i i'

/-- **The data before determine the relative integers after.** -/
theorem det {r r' : SurveyRun d (m + 1) Ω} (g : Advances r) {κ : Ω → ℤ} {x y : Ω}
    (h1 : ∀ w ∈ ({x, y} : Set Ω), ∀ i j, r'.sameComponent w i j ↔ r.sameComponent w i j ∨ (Ej g w i ∧ Ej g w j))
    (h2 : ∀ w ∈ ({x, y} : Set Ω), ∀ i, idx r' w i = idx r w i + if i = Fin.last m then κ w else 0)
    (e1 : Mr r x = Mr r y) (e2 : Mj g x = Mj g y) (e3 : κ x = κ y) : Mr r' x = Mr r' y := by
  have hx : x ∈ ({x, y} : Set Ω) := mem_insert _ _
  have hy : y ∈ ({x, y} : Set Ω) := mem_insert_of_mem _ rfl
  have s1 := fun i j => opt_eq (congrFun (congrFun e1 i) j)
  have s2 := fun i j => opt_eq (congrFun (congrFun e2 i) j)
  let D : Fin (m + 1) → ℤ := fun i => idx r x i - idx r y i
  have d1 : ∀ i j, r.sameComponent x i j → D i = D j := fun i j h => by
    have h3 := (s1 i j).2 h
    have h4 := ((s1 i j).1).1 h
    rw [J_sub h.1 h.2.1, J_sub h4.1 h4.2.1] at h3
    show idx r x i - idx r y i = idx r x j - idx r y j
    linarith
  have d2 : ∀ i j, g.joined x i j → D i = D j := fun i j h => by
    have h3 := (s2 i j).2 h
    have h4 := ((s2 i j).1).1 h
    rw [J_sub h.1 h.2.1, J_sub h4.1 h4.2.1] at h3
    show idx r x i - idx r y i = idx r x j - idx r y j
    linarith
  have hE : ∀ i, Ej g x i ↔ Ej g y i := fun i =>
    or_congr (s1 i _).1 (exists_congr fun i' => and_congr (s2 _ i').1 (s1 i i').1)
  have d3 : ∀ i, Ej g x i → D i = D (Fin.last m) := fun i h => by
    rcases h with h | ⟨i', h, h'⟩
    · exact d1 _ _ h
    · exact (d1 _ _ h').trans (d2 _ _ h).symm
  have hS : ∀ i j, r'.sameComponent x i j ↔ r'.sameComponent y i j := fun i j => by
    rw [h1 x hx, h1 y hy, (s1 i j).1, hE i, hE j]
  funext i j
  unfold Mr
  by_cases h : r'.sameComponent x i j
  · have h' := (hS i j).1 h
    rw [ite_eq_left h, ite_eq_left h', J_sub h.1 h.2.1, J_sub h'.1 h'.2.1, h2 x hx, h2 x hx, h2 y hy, h2 y hy, e3]
    have h3 : D i = D j := by
      rcases (h1 x hx i j).1 h with h | h
      · exact d1 _ _ h
      · exact (d3 _ h.1).trans (d3 _ h.2).symm
    have h4 : idx r x i - idx r y i = idx r x j - idx r y j := h3
    congr 1
    linarith
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((hS i j).2 h')]

theorem seen_tcv {U : Window} {z : ℂ} {g : Ray} {a : RayCut} (h : a ≠ .full) (h0 : a ≠ .seed) :
    a.pointsSeen U z g = Sn U z g (tcv a) := congrArg (fun a => RayCut.pointsSeen U z g a) (cut_of h h0)

theorem sn_idx_eq {r r' : SurveyRun d m Ω} (e : r.γ = r'.γ) :
    idx (snocRun r l β) x (Fin.last m) = idx (snocRun r' l β) x (Fin.last m) := by
  unfold idx
  rw [snoc_last, snoc_last]
  show Request.index _ _ _ (r.γ x) = Request.index _ _ _ (r'.γ x)
  rw [e]

end Det

end IGBlueprint.Lib.N30_4FinJoi
