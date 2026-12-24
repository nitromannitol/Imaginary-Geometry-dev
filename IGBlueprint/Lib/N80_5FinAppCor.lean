import IGBlueprint.Lib.N80_5FinAppLft

/-! # Node 80.5: the choice of the levels above a record stop

The measure theoretic core of `LevelApproach`. If the ray up to each level is known from the level cut,
and the time of an earlier level is known from a later one, then the first level of a grid which comes
after a record stop is chosen from that level, and so is everything read at the stop. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinApp

open IGBlueprint IGBlueprint.Root80_5
open IGBlueprint.Lib.N20_0 (planeCont planeContinuous measurable_planeContinuous planeContinuous_cont
  measurable_planeEval)

variable {Ω : Type}

/-- The events known from `m`, as a σ-algebra. -/
@[instance_reducible] def kn (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) : MeasurableSpace Ω where
  MeasurableSet' A := Known P m A
  measurableSet_empty := ⟨∅, @MeasurableSet.empty _ m, ae_of_all _ fun _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro A ⟨B, hB, h⟩
    exact ⟨Bᶜ, hB.compl, h.mono fun x hx => not_congr hx⟩
  measurableSet_iUnion := by
    intro f hf
    choose B hB h using hf
    refine ⟨⋃ i, B i, MeasurableSet.iUnion hB, ?_⟩
    filter_upwards [ae_all_iff.2 h] with x hx
    simp only [mem_iUnion, hx]

theorem le_kn (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) : m ≤ kn m P := fun A hA =>
  ⟨A, hA, ae_of_all _ fun _ => Iff.rfl⟩

/-- Events which agree almost surely are known together. -/
theorem kn_congr {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {A B : Set Ω}
    (hB : MeasurableSet[kn m P] B) (h : ∀ᵐ x ∂P, x ∈ A ↔ x ∈ B) : MeasurableSet[kn m P] A := by
  obtain ⟨C, hC, h1⟩ := hB
  exact ⟨C, hC, by filter_upwards [h, h1] with x a b; exact a.trans b⟩

/-- An event of `readSigma` is an event of what is read. -/
theorem readSigma_known [mΩ : MeasurableSpace Ω] {X : Type} [MeasurableSpace X] {P : Measure Ω} {F : Ω → X} {E : Set Ω}
    (hE : MeasurableSet[readSigma P F] E) : Known P (observed F) E := by
  have h : readSigma P F ≤ kn (observed F) P := MeasurableSpace.generateFrom_le fun A hA => hA.2
  exact h E hE

section stop

variable {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {a : Ω → PlaneRay} {τ : PlaneRay → ℝ}
  {T : Ω → ℝ} {r : Ω → PlaneRay}

/-- What is read before the time `T` at a record stop `τ`: the event `τ ≤ t`, for `t < T`. -/
theorem stop_before (hτ : ∀ t, ∃ B : Set PlaneRay, MeasurableSet B ∧ ∀ᵐ x ∂P, τ (a x) ≤ t ↔ (a x).absolute t ∈ B)
    (hT : Measurable[m] T) (hr : Measurable[m] r) (hrc : ∀ x, r x ∈ planeCont)
    (hra : ∀ᵐ x ∂P, (a x).absolute (T x) = r x) (t : ℝ) :
    MeasurableSet[kn m P] {x | τ (a x) ≤ t ∧ t < T x} := by
  obtain ⟨B, hB, h⟩ := hτ t
  have h1 : Measurable[m] fun x => (r x).absolute t :=
    @N22_1.measurable_absolute_cont Ω m r hr hrc (fun _ => t) (@measurable_const _ _ _ m _)
  have h2 : MeasurableSet[m] ({x | (r x).absolute t ∈ B} ∩ {x | t < T x}) :=
    (h1 hB).inter (hT measurableSet_Ioi)
  refine kn_congr (le_kn m P _ h2) ?_
  filter_upwards [h, hra] with x h3 h4
  show (τ (a x) ≤ t ∧ t < T x) ↔ ((r x).absolute t ∈ B ∧ t < T x)
  refine and_congr_left fun h5 => ?_
  rw [h3, ← h4]
  have : ((a x).absolute (T x)).absolute t = (a x).absolute t := by
    show PlaneRay.mk _ _ _ = PlaneRay.mk _ _ _
    simp only [PlaneRay.mk.injEq]
    have h6 : ∀ u, min (T x) (min t u) = min t u := fun u =>
      min_eq_right ((min_le_left _ _).trans h5.le)
    exact ⟨funext fun u => congrArg (a x).U (h6 u), funext fun u => congrArg (a x).X (h6 u),
      funext fun u => congrArg (a x).η (h6 u)⟩
  rw [this]

theorem stop_lt (hτ : ∀ t, ∃ B : Set PlaneRay, MeasurableSet B ∧ ∀ᵐ x ∂P, τ (a x) ≤ t ↔ (a x).absolute t ∈ B)
    (hT : Measurable[m] T) (hr : Measurable[m] r) (hrc : ∀ x, r x ∈ planeCont)
    (hra : ∀ᵐ x ∂P, (a x).absolute (T x) = r x) :
    MeasurableSet[kn m P] {x | τ (a x) < T x} := by
  have e : {x | τ (a x) < T x} = ⋃ q : ℚ, {x | τ (a x) ≤ (q : ℝ) ∧ (q : ℝ) < T x} := by
    ext x
    simp only [mem_iUnion]
    constructor
    · intro h
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show τ (a x) < T x from h)
      exact ⟨q, h1.le, h2⟩
    · rintro ⟨q, h1, h2⟩
      exact h1.trans_lt h2
  rw [e]
  exact MeasurableSet.iUnion fun q => stop_before hτ hT hr hrc hra _

/-- Everything read at the stop is known before `T`. -/
theorem stop_event (hτ : ∀ t, ∃ B : Set PlaneRay, MeasurableSet B ∧ ∀ᵐ x ∂P, τ (a x) ≤ t ↔ (a x).absolute t ∈ B)
    (hT : Measurable[m] T) (hr : Measurable[m] r) (hrc : ∀ x, r x ∈ planeCont)
    (hra : ∀ᵐ x ∂P, (a x).absolute (T x) = r x) {C : Set (ℝ × PlaneRay)} (hC : MeasurableSet C) :
    MeasurableSet[kn m P]
      {x | (τ (a x), (a x).absolute (τ (a x))) ∈ C ∧ τ (a x) < T x} := by
  have hD := stop_lt hτ hT hr hrc hra
  set D : Set Ω := {x | τ (a x) < T x} with hDdef
  set σ : Ω → ℝ := fun x => if x ∈ D then τ (a x) else T x with hσ
  have hT' : Measurable[kn m P] T := hT.mono (le_kn m P) le_rfl
  have hσm : Measurable[kn m P] σ := by
    refine measurable_of_Iic (mδ := kn m P) fun t => ?_
    have e : σ ⁻¹' Iic t = {x | τ (a x) ≤ t ∧ t < T x} ∪ {x | T x ≤ t} := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_union, hσ]
      by_cases h : x ∈ D
      · rw [if_pos h]
        constructor
        · intro h1
          rcases lt_or_ge t (T x) with h2 | h2
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr h2
        · rintro (h1 | h1)
          · exact h1.1
          · exact (show τ (a x) < T x from h).le.trans h1
      · rw [if_neg h]
        constructor
        · exact fun h1 => Or.inr h1
        · rintro (h1 | h1)
          · exact absurd (h1.1.trans_lt h1.2) h
          · exact h1
    rw [e]
    exact (stop_before hτ hT hr hrc hra t).union (hT' measurableSet_Iic)
  have h1 : Measurable[kn m P] fun x => (σ x, (r x).absolute (σ x)) :=
    Measurable.prodMk hσm
      (@N22_1.measurable_absolute_cont Ω (kn m P) r (hr.mono (le_kn m P) le_rfl) hrc σ hσm)
  refine kn_congr ((h1 hC).inter hD) ?_
  filter_upwards [hra] with x h2
  show ((τ (a x), (a x).absolute (τ (a x))) ∈ C ∧ x ∈ D) ↔ ((σ x, (r x).absolute (σ x)) ∈ C ∧ x ∈ D)
  refine and_congr_left fun h3 => ?_
  have h4 : σ x = τ (a x) := if_pos h3
  have h5 : ((a x).absolute (T x)).absolute (τ (a x)) = (a x).absolute (τ (a x)) := by
    show PlaneRay.mk _ _ _ = PlaneRay.mk _ _ _
    simp only [PlaneRay.mk.injEq]
    have h6 : ∀ u, min (T x) (min (τ (a x)) u) = min (τ (a x)) u := fun u =>
      min_eq_right ((min_le_left _ _).trans (show τ (a x) < T x from h3).le)
    exact ⟨funext fun u => congrArg (a x).U (h6 u), funext fun u => congrArg (a x).X (h6 u),
      funext fun u => congrArg (a x).η (h6 u)⟩
  rw [h4, ← h2, h5]

/-- The same for a time `S` which is known: whether the stop comes before `S ≤ T`. -/
theorem stop_lt_of_le (hτ : ∀ t, ∃ B : Set PlaneRay, MeasurableSet B ∧ ∀ᵐ x ∂P, τ (a x) ≤ t ↔ (a x).absolute t ∈ B)
    (hT : Measurable[m] T) (hr : Measurable[m] r) (hrc : ∀ x, r x ∈ planeCont)
    (hra : ∀ᵐ x ∂P, (a x).absolute (T x) = r x) {S : Ω → ℝ} (hS : Measurable[m] S)
    (hST : ∀ᵐ x ∂P, S x ≤ T x) : MeasurableSet[kn m P] {x | τ (a x) < S x} := by
  have e : MeasurableSet[kn m P] (⋃ q : ℚ, ({x | τ (a x) ≤ (q : ℝ) ∧ (q : ℝ) < T x} ∩
      {x | (q : ℝ) < S x})) :=
    MeasurableSet.iUnion fun q => (stop_before hτ hT hr hrc hra _).inter
      (le_kn m P _ (hS measurableSet_Ioi))
  refine kn_congr e ?_
  filter_upwards [hST] with x h
  simp only [mem_iUnion]
  constructor
  · intro h1
    obtain ⟨q, h2, h3⟩ := exists_rat_btwn (show τ (a x) < S x from h1)
    exact ⟨q, ⟨h2.le, h3.trans_le h⟩, h3⟩
  · rintro ⟨q, h1, h2⟩
    exact h1.1.trans_lt h2

end stop

end IGBlueprint.Lib.N80_5FinApp
