import IGBlueprint.Lib.N30_5FinMkEsc
import IGBlueprint.Lib.N30_5FinMkNor
import IGBlueprint.Lib.N30_5FinFldM
import IGBlueprint.Lib.N26_1FinShift

/-!
# Node 30.5, `MarkedOn`: runs which agree on an event

`NorAll P r`: for every test the field of `r` is normal given the record of `r`, on the event that a request is positive
and the completed rays escape. If two runs agree on an event which is seen in both records, the property passes from
one to the other on this event (`nor_transfer`). `Stage j`: the property for all adapted schedules which are fixed from
the position `j` on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMk

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_5Fin

variable {n m : ℕ} {d : Survey n} {Ω : Type}

/-- A request is positive and the completed rays escape. -/
def good (r : SurveyRun d m Ω) : Set Ω := {x | x ∈ r.positive ∧ x ∈ esc r}

def Ys (r : SurveyRun d m Ω) (φ : Test d.b.U) (x : Ω) : ℝ := r.field x φ

def Vs (r : SurveyRun d m Ω) (φ : Test d.b.U) (x : Ω) : ℝ := greenCov (points (r.complement x)) φ φ

/-- The run with the request `j` replaced. -/
def chg (r : SurveyRun d m Ω) (j : Fin m) (i : Fin n) (c : Ω → RayCut) : SurveyRun d m Ω :=
  ⟨r.h, r.γ, fun x => upd (r.s x) j i (c x)⟩

theorem Ys_eq (r : SurveyRun d m Ω) (φ : Test d.b.U) (x : Ω) :
    Ys r φ x = r.h x φ - (r.origin x : ℝ) * (d.p.r * mass φ) := by
  unfold Ys SurveyRun.field
  rw [N21_2Fin.shift_apply]; ring

/-- Two runs which show the same at `x`. -/
structure Agr (r r' : SurveyRun d m Ω) (x : Ω) : Prop where
  shown : r.R x = r'.R x
  ori : r.origin x = r'.origin x
  out : r.complement x = r'.complement x
  goo : x ∈ good r ↔ x ∈ good r'

theorem agr_of {r r' : SurveyRun d m Ω} {x : Ω} (hγ : r.γ = r'.γ)
    (h : ∀ k, (r.s x k).label = (r'.s x k).label ∧ (r.s x k).atCut = (r'.s x k).atCut) : Agr r r' x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold SurveyRun.R SurveyRun.record; rw [hγ]; exact (record_congr h).1
  · unfold SurveyRun.origin; rw [hγ]; exact (record_congr h).2
  · unfold SurveyRun.complement; rw [hγ]; exact outside_congr h
  · unfold good SurveyRun.positive Schedule.positive esc
    simp only [mem_ofPred_eq, (h _).1, (h _).2, hγ]

theorem agr_chg {r : SurveyRun d m Ω} {j : Fin m} {i : Fin n} {c : Ω → RayCut} {x : Ω} (hl : (r.s x j).label = i)
    (hc : (r.s x j).atCut = c x) : Agr r (chg r j i c) x := by
  refine agr_of rfl fun k => ?_
  by_cases hk : k = j
  · subst hk
    have e : (chg r k i c).s x k = ⟨i, c x, true⟩ := Function.update_self _ _ _
    rw [e]; exact ⟨hl, hc⟩
  · have e : (chg r j i c).s x k = r.s x k := Function.update_of_ne hk _ _
    rw [e]; exact ⟨rfl, rfl⟩

variable [MeasurableSpace Ω] {P : Measure Ω}

def NorAll (P : Measure Ω) (r : SurveyRun d m Ω) : Prop :=
  ∀ φ : Test d.b.U, Nor P (readSigma P r.R) (good r) (Ys r φ) (Vs r φ)

/-- The property for all adapted schedules which are fixed from the position `j` on. -/
def Stage (P : Measure Ω) (d : Survey n) (m : ℕ) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray) (j : ℕ) : Prop :=
  ∀ s : Ω → Schedule n m, Schedule.adapted d.b.U d.z P γ s .all → Fixed d.b.U d.z γ s j → NorAll P ⟨h, γ, s⟩

theorem same_trace {X : Type} [MeasurableSpace X] {R R' : Ω → X} {A : Set Ω} {C C' : Set X}
    (hC : MeasurableSet C) (hC' : MeasurableSet C') (h1 : ∀ᵐ x ∂P, x ∈ A ↔ R x ∈ C)
    (h2 : ∀ᵐ x ∂P, x ∈ A ↔ R' x ∈ C') (h : ∀ᵐ x ∂P, x ∈ A → R x = R' x) (T : Set Ω) :
    MeasurableSet[readSigma P R] (A ∩ T) ↔ MeasurableSet[readSigma P R'] (A ∩ T) := by
  have key : ∀ {R R' : Ω → X} {C' : Set X}, MeasurableSet C' → (∀ᵐ x ∂P, x ∈ A ↔ R' x ∈ C') →
      (∀ᵐ x ∂P, x ∈ A → R x = R' x) → MeasurableSet[readSigma P R] (A ∩ T) →
      MeasurableSet[readSigma P R'] (A ∩ T) := by
    intro R R' C' hC' h2 h hT
    obtain ⟨hm, B, hB, hBe⟩ := N22_1Fin.mem_readSigma.1 hT
    refine N22_1Fin.mem_readSigma.2 ⟨hm, C' ∩ B, hC'.inter hB, ?_⟩
    filter_upwards [h2, h, hBe] with x a1 a2 a3
    constructor
    · intro hx
      exact ⟨a1.1 hx.1, by rw [← a2 hx.1]; exact a3.1 hx⟩
    · rintro ⟨hx1, hx2⟩
      have hx := a1.2 hx1
      exact a3.2 (by rw [a2 hx]; exact hx2)
  exact ⟨key hC' h2 h, key hC h1 (h.mono fun x hx hA' => (hx hA').symm)⟩

variable [NeZero n]

omit [NeZero n] in
theorem aemeasurable_Ys {r : SurveyRun d m Ω} (hs : d.samples P r.h r.γ) (ha : AEMeasurable r.s P) (φ : Test d.b.U) :
    AEMeasurable (Ys r φ) P := N26_3Fin.apply_aemeasurable (aemeasurable_field hs ha) φ

omit [NeZero n] in
/-- **Runs which agree on an event** seen in both records. -/
theorem nor_transfer {r r' : SurveyRun d m Ω} (hs : d.samples P r.h r.γ) (hh : r'.h = r.h) (hγ : r'.γ = r.γ)
    (ha : AEMeasurable r.s P) (ha' : AEMeasurable r'.s P) (hN : NorAll P r') {A : Set Ω} {C C' : Set (Reports n)}
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hC' : MeasurableSet C') (h1 : ∀ᵐ x ∂P, x ∈ A ↔ r.R x ∈ C)
    (h2 : ∀ᵐ x ∂P, x ∈ A ↔ r'.R x ∈ C') (h : ∀ᵐ x ∂P, x ∈ A → Agr r r' x) (φ : Test d.b.U) :
    Nor P (readSigma P r.R) (A ∩ good r) (Ys r φ) (Vs r φ) := by
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hs' : d.samples P r'.h r'.γ := by rw [hh, hγ]; exact hs
  have h3 : Nor P (readSigma P r'.R) (A ∩ good r) (Ys r' φ) (Vs r φ) := by
    refine nor_mono (hN φ) ?_
    filter_upwards [h] with x hx hxA
    have := hx hxA.1
    exact ⟨this.goo.1 hxA.2, by unfold Vs; rw [this.out]⟩
  refine nor_local (N30_2Ker.readSigma_le _) (N30_2Ker.readSigma_le _) (E₀ := A)
    (N22_1Fin.mem_readSigma.2 ⟨hA, C', hC', h2⟩)
    (fun T => (same_trace hC hC' h1 h2 (h.mono fun x hx hxA => (hx hxA).shown) T).symm) (aemeasurable_Ys hs' ha' φ)
    (aemeasurable_Ys hs ha φ) (h.mono fun x hx hxA => ?_) h3 (ae_of_all _ fun x hx => hx.1)
  rw [Ys_eq, Ys_eq, (hx hxA).ori, hh]

/-- The schedules with one more fixed request. -/
theorem adapted_chg {r : SurveyRun d m Ω} (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all)
    {j : Fin m} (hf : Fixed d.b.U d.z r.γ r.s (j.val + 1)) {i : Fin n} {c : Ω → RayCut} (hc : FixCut d.b.U d.z r.γ i c) :
    Schedule.adapted d.b.U d.z P r.γ (chg r j i c).s .all ∧ Fixed d.b.U d.z r.γ (chg r j i c).s j.val := by
  obtain ⟨hγ, hrg⟩ := N30_2FinG.ae_rays hs
  have h1 := fixed_upd hf hc
  exact ⟨adapted_fixed hγ hrg ha j.val (fun x k hk => upd_pre r.s j i c x k hk) h1, h1⟩

/-- The entry `j` of a record has the label `i` and a cut with a property. -/
def Lab (j : Fin m) (i : Fin n) (S : Set RayCut) : Set (Reports n) := {L | (entry L j).1 = i ∧ (entry L j).2.1 ∈ S}

theorem measurableSet_Lab (j : Fin m) (i : Fin n) {S : Set RayCut} (hS : MeasurableSet S) : MeasurableSet (Lab j i S) :=
  ((measurable_fst.comp (measurable_entry j)) (measurableSet_singleton i)).inter
    ((measurable_fst.comp (measurable_snd.comp (measurable_entry j))) hS)

omit [MeasurableSpace Ω] in
theorem mem_Lab (r : SurveyRun d m Ω) (x : Ω) (j : Fin m) (i : Fin n) (S : Set RayCut) :
    r.R x ∈ Lab j i S ↔ (r.s x j).label = i ∧ (r.s x j).atCut ∈ S := by
  unfold Lab SurveyRun.R SurveyRun.record
  rw [mem_ofPred_eq, entry_record]
  rfl

/-- **The event that the request `j` is a seed.** -/
theorem nor_seed {r : SurveyRun d m Ω} (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all)
    {j : Fin m} (hf : Fixed d.b.U d.z r.γ r.s (j.val + 1)) (hS : Stage P d m r.h r.γ j.val) (i : Fin n) {A : Set Ω}
    (hA : MeasurableSet A) (h1 : ∀ᵐ x ∂P, x ∈ A ↔ r.R x ∈ Lab j i {c | c = .seed}) (φ : Test d.b.U) :
    Nor P (readSigma P r.R) (A ∩ good r) (Ys r φ) (Vs r φ) := by
  obtain ⟨hγ, hrg⟩ := N30_2FinG.ae_rays hs
  obtain ⟨a1, a2⟩ := adapted_chg hs ha hf (i := i) (c := fun _ => .seed) (Or.inl fun _ => rfl)
  obtain ⟨f, C, hf', -, hat⟩ := exists_at hrg ha j
  have hB : MeasurableSet {L : Reports n | f (L.take j) = (i, true)} :=
    (hf'.comp (measurable_take _)) (measurableSet_singleton _)
  refine nor_transfer (r' := chg r j i fun _ => .seed) hs rfl rfl ha.1 a1.1 (hS _ a1 a2) hA
    (measurableSet_Lab j i measurableSet_seed) hB h1 ?_ ?_ φ
  · filter_upwards [h1, hat] with x h2 h3
    rw [h2, mem_Lab]
    show _ ↔ f ((Schedule.record d.b.U d.z (r.γ x) (upd (r.s x) j i .seed) .all).take j) = _
    rw [old_eq, h3.lab]
    simp
  · filter_upwards [h1] with x h2 hx
    have h3 := (mem_Lab r x j i _).1 (h2.1 hx)
    exact agr_chg h3.1 h3.2

end IGBlueprint.Lib.N30_5FinMk
