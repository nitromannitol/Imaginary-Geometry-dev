import IGBlueprint.Lib.N46_2FinMeaD
import IGBlueprint.Lib.N46_2FinLocF
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N29_12FinAnal
import IGBlueprint.Lib.N21_3Char

/-!
# Node 46.2: the marks of a ray are measurable

`measurable_bankMark`: jointly in field and curve. `measurable_sample`: the arc of given size is a Borel function of the
ray, by the theorem of Lusin and Souslin. `measurable_mark`: the marks, jointly in ray and field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [-instance] curveTopology
open IGBlueprint.Lib.N29_12Fin (Pt)
open IGBlueprint.Lib.N28_2Fin (LocArc)
open IGBlueprint.Lib.N21_3 (measurable_some_comp)

/-! ### Options -/

section Opt
variable {X A B C : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

theorem measurableSet_isNone : MeasurableSet {o : Option A | o = none} :=
  MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)

theorem measurableSet_someImage {S : Set A} (hS : MeasurableSet S) : MeasurableSet ((some : A → Option A) '' S) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨S, hS, rfl⟩)

theorem measurable_get (a : A) : Measurable fun o : Option A => o.getD a := by
  classical
  intro S hS
  have e : (fun o : Option A => o.getD a) ⁻¹' S = (some '' S) ∪ ({o | o = none} ∩ {o | a ∈ S}) := by
    ext o; cases o <;> simp
  rw [e]
  exact (measurableSet_someImage hS).union (measurableSet_isNone.inter (MeasurableSet.const _))

/-- Two optional values joined by a measurable optional function. -/
theorem measurable_bind₂ [Inhabited A] [Inhabited B] {f : X → Option A} {g : X → Option B} {k : A → B → X → Option C}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable fun q : (A × B) × X => k q.1.1 q.1.2 q.2) :
    Measurable fun x => (f x).bind fun a => (g x).bind fun b => k a b x := by
  classical
  have e : (fun x => (f x).bind fun a => (g x).bind fun b => k a b x) = fun x =>
      if f x = none ∨ g x = none then none else k ((f x).getD default) ((g x).getD default) x := by
    funext x
    cases f x <;> cases g x <;> simp
  rw [e]
  exact Measurable.ite ((hf measurableSet_isNone).union (hg measurableSet_isNone)) measurable_const
    (hk.comp ((((measurable_get _).comp hf).prodMk ((measurable_get _).comp hg)).prodMk measurable_id))

end Opt

/-! ### The bank mark -/

theorem measurable_bankMark (p : Seed) (x r : ℚ) :
    Measurable fun q : PlaneField × Curve => q.2.bankMark p q.1 x r := by
  classical
  let X := PlaneField × {c : Curve | Ready c x r}
  have hs : ∀ n, Measurable fun q : X => bankSeq p q.2 x r q.1 n := fun n =>
    (measurable_pi_apply (bankTest (hCap r) (bumpIn (Ioo (-(r:ℝ)/2) (r/2))) n)).comp
      ((Measurable.of_comap_le le_rfl : Measurable fun k : Fld (hCap r) => (k : Test (hCap r) → ℝ)).comp
        (measurable_slitField p x r))
  have h1 : Measurable fun q : X => if ∃ m, Tendsto (bankSeq p q.2 x r q.1) atTop (𝓝 m) then
      some (limUnder atTop (bankSeq p q.2 x r q.1)) else none :=
    Measurable.ite (measurableSet_exists_tendsto hs)
      (measurable_some_comp (StronglyMeasurable.limUnder fun n => (hs n).stronglyMeasurable).measurable) measurable_const
  have hR : MeasurableSet {q : PlaneField × Curve | Ready q.2 x r} := measurable_snd (measurable_ready x r)
  have e : (fun q : PlaneField × Curve => q.2.bankMark p q.1 x r) = fun q => if h : Ready q.2 x r then
      (fun q : X => if ∃ m, Tendsto (bankSeq p q.2 x r q.1) atTop (𝓝 m) then
        some (limUnder atTop (bankSeq p q.2 x r q.1)) else none) (q.1, ⟨q.2, h⟩) else none := by
    funext q
    rw [bankMark_eq]
    by_cases h : Ready q.2 x r
    · rw [ite_eq_left h, dite_eq_left h]
    · rw [ite_eq_right h, dite_eq_right h]
  rw [e]
  refine Measurable.dite (s := {q : PlaneField × Curve | Ready q.2 x r})
    (f := fun q : {q : PlaneField × Curve | Ready q.2 x r} => (fun q : X => if ∃ m, Tendsto (bankSeq p q.2 x r q.1) atTop (𝓝 m)
      then some (limUnder atTop (bankSeq p q.2 x r q.1)) else none) (q.1.1, ⟨q.1.2, q.2⟩))
    (g := fun _ => none) (h1.comp ?_) measurable_const hR
  exact (measurable_fst.comp measurable_subtype_coe).prodMk ((measurable_snd.comp measurable_subtype_coe).subtype_mk)

/-! ### The arcs of a ray -/

def rayOf (y : Pt) : OffRay := ⟨y⟩

/-- An arc of a ray as a raw curve. -/
def rawArc (q : Pt × ℝ) : RawCurve :=
  ⟨fun v => pt (q.1 (q.2 * v)), OnePoint.continuous_coe.comp (q.1.continuous.comp (by fun_prop))⟩

theorem continuous_rawArc : Continuous rawArc := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun z : (Pt × ℝ) × unitInterval => pt (z.1.1 (z.1.2 * z.2))
  refine OnePoint.continuous_coe.comp ?_
  fun_prop

theorem lifted_raw (y : Pt) (t : ℝ) : (rayOf y).liftedPart t = Curve.ofRaw (rawArc (y, t)) :=
  N17_2Chart.ofFun_eq fun _ => rfl

theorem measurable_lifted : Measurable fun q : Pt × ℝ => (rayOf q.1).liftedPart q.2 := by
  have e : (fun q : Pt × ℝ => (rayOf q.1).liftedPart q.2) = fun q => Curve.ofRaw (rawArc q) :=
    funext fun q => lifted_raw q.1 q.2
  rw [e]
  exact (CurveBorel.continuous_ofRaw.comp continuous_rawArc).measurable

theorem measurable_size : Measurable fun q : Pt × ℝ => (rayOf q.1).size q.2 := by
  have e : (fun q : Pt × ℝ => (rayOf q.1).size q.2) = fun q => Curve.clock (rawArc q) 1 := by
    funext q
    unfold OffRay.size
    rw [lifted_raw, clock_ofRaw]
  rw [e]
  exact (CurveRepMeasurable.measurable_clock 1).comp continuous_rawArc.measurable

theorem measurable_arcy : MeasurableSet {y : Pt | Arcy (rayOf y)} := by
  have e : {y : Pt | Arcy (rayOf y)} = {y : Pt | ∀ s > 0, LocArc (fun r => Complex.exp (y r)) s} := by
    ext y; exact ⟨fun h => h.2, fun h => ⟨y.continuous, h⟩⟩
  rw [e]; exact N29_12Fin.measurableSet_simple

abbrev Good := {y : Pt | Arcy (rayOf y)}

/-- **The arc of a given size is measurable.** -/
theorem measurable_sample (q : ℚ) : Measurable fun y : Good => (rayOf y.1).sample q := by
  let G : Set (Pt × ℝ) := {z | Arcy (rayOf z.1)} ∩ {z | 0 ≤ z.2 ∧ (rayOf z.1).size z.2 = q}
  have hG : MeasurableSet G := (measurable_fst measurable_arcy).inter
    ((measurableSet_le measurable_const measurable_snd).inter (measurableSet_eq_fun measurable_size measurable_const))
  have hi : InjOn Prod.fst G := by
    rintro ⟨y, s⟩ ⟨h1, h2, h3⟩ ⟨y', t⟩ ⟨-, h5, h6⟩ (rfl : y = y')
    have h7 : (rayOf y).size s = (rayOf y).size t := h3.trans h6.symm
    rcases lt_trichotomy s t with h | h | h
    · exact absurd h7 (size_lt h1 h2 h).ne
    · rw [h]
    · exact absurd h7 (size_lt h1 h5 h).ne'
  have hsome : ∀ S : Set Curve, MeasurableSet S →
      MeasurableSet ((fun y : Good => (rayOf y.1).sample q) ⁻¹' (some '' S)) := fun S hS => by
    have h1 : MeasurableSet (Prod.fst '' (G ∩ (fun z : Pt × ℝ => (rayOf z.1).liftedPart z.2) ⁻¹' S)) :=
      (hG.inter (measurable_lifted hS)).image_of_measurable_injOn measurable_fst (hi.mono inter_subset_left)
    have e : ((fun y : Good => (rayOf y.1).sample q) ⁻¹' (some '' S)) =
        Subtype.val ⁻¹' (Prod.fst '' (G ∩ (fun z : Pt × ℝ => (rayOf z.1).liftedPart z.2) ⁻¹' S)) := by
      ext y
      constructor
      · rintro ⟨c, hc, h⟩
        obtain ⟨t, h1, h2, h3⟩ := (sample_iff y.2).1 h.symm
        exact ⟨(y.1, t), ⟨⟨y.2, h1, h2⟩, by show (rayOf y.1).liftedPart t ∈ S; rw [h3]; exact hc⟩, rfl⟩
      · rintro ⟨⟨y', t⟩, ⟨⟨h0, h1, h2⟩, h3⟩, rfl : y' = _⟩
        exact ⟨_, h3, ((sample_iff y.2).2 ⟨t, h1, h2, rfl⟩).symm⟩
    rw [e]
    exact measurable_subtype_coe h1
  refine measurable_generateFrom fun B hB => ?_
  rcases hB with rfl | ⟨S, hS, rfl⟩
  · have h := (hsome univ MeasurableSet.univ).compl
    convert h using 1
    ext y
    show (rayOf y.1).sample q = none ↔ ¬ (rayOf y.1).sample q ∈ (some '' univ : Set (Option Curve))
    cases (rayOf y.1).sample q <;> simp
  · exact hsome S hS

/-- Samples of a ray are prefixes of each other. -/
theorem sample_prefix {a : OffRay} (ha : Arcy a) {u v : ℚ} (huv : u < v) {c d : Curve} (hc : a.sample u = some c)
    (hd : a.sample v = some d) : c.Prefix d := by
  obtain ⟨s, hs, h1, rfl⟩ := (sample_iff ha).1 hc
  obtain ⟨t, ht, h2, rfl⟩ := (sample_iff ha).1 hd
  have hst : s < t := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · have := size_lt ha ht h
      rw [h1, h2] at this
      exact absurd huv (by exact_mod_cast not_lt.2 this.le)
    · rw [h, h1] at h2
      exact huv.ne (by exact_mod_cast h2)
  exact arc_prefix ha hs (hs.trans_lt hst) hst.le

/-- One bank reading of a ray, without the frozen `after`. -/
def bankOf (p : Seed) (u v x r : ℚ) (q : Good × PlaneField) : Option ℝ :=
  ((rayOf q.1.1).sample u).bind fun c => ((rayOf q.1.1).sample v).bind fun d => (N10_9Fin.aft (d, c)).bankMark p q.2 x r

theorem measurable_bankOf (p : Seed) (u v x r : ℚ) : Measurable (bankOf p u v x r) := by
  have hk : Measurable fun z : (Curve × Curve) × (Good × PlaneField) => (z.2.2, N10_9Fin.aft (z.1.2, z.1.1)) :=
    (measurable_snd.comp measurable_snd).prodMk
      (N10_9Fin.measurable_aft.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)))
  have hk' := (measurable_bankMark p x r).comp hk
  have h1 : Measurable fun q : Good × PlaneField => (rayOf q.1.1).sample u := (measurable_sample u).comp measurable_fst
  have h2 : Measurable fun q : Good × PlaneField => (rayOf q.1.1).sample v := (measurable_sample v).comp measurable_fst
  exact measurable_bind₂ (k := fun c d (q : Good × PlaneField) => (N10_9Fin.aft (d, c)).bankMark p q.2 x r) h1 h2 hk'

theorem bankOf_eq (p : Seed) {u v : ℚ} (huv : u < v) (x r : ℚ) (q : Good × PlaneField) :
    ((rayOf q.1.1).mark p q.2).2 u v x r = bankOf p u v x r q := by
  have e0 : ((rayOf q.1.1).mark p q.2).2 u v x r = if u < v then (((rayOf q.1.1).sample u).bind fun c =>
      ((rayOf q.1.1).sample v).bind fun d => (d.after c).bankMark p q.2 x r) else none := rfl
  rw [e0, ite_eq_left huv, bankOf]
  refine Option.bind_congr fun c hc => Option.bind_congr fun d hd => ?_
  rw [N10_9Fin.after_eq (sample_prefix q.1.2 huv hc hd)]

theorem bank_none (p : Seed) {u v : ℚ} (huv : ¬ u < v) (x r : ℚ) (q : Good × PlaneField) :
    ((rayOf q.1.1).mark p q.2).2 u v x r = none := by
  unfold OffRay.mark
  dsimp only
  rw [ite_eq_right huv]

/-- **The marks of a ray are measurable, jointly with the field.** -/
theorem measurable_mark (p : Seed) : Measurable fun q : Good × PlaneField => (rayOf q.1.1).mark p q.2 := by
  have h1 : Measurable fun q : Good × PlaneField => ((rayOf q.1.1).mark p q.2).1 :=
    measurable_pi_iff.2 fun q => (measurable_sample q).comp measurable_fst
  have h2 : Measurable fun q : Good × PlaneField => ((rayOf q.1.1).mark p q.2).2 := by
    refine measurable_pi_iff.2 fun u => measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun x =>
      measurable_pi_iff.2 fun r => ?_
    by_cases huv : u < v
    · simp only [bankOf_eq p huv]; exact measurable_bankOf p u v x r
    · simp only [bank_none p huv]; exact measurable_const
  exact h1.prodMk h2

end IGBlueprint.Lib.N46_2Fin
