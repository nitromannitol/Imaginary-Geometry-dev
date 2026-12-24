import IGBlueprint.Lib.N36_3NullAnalytic

/-! Taken over from the other group: `IGBlueprint/Lib/N79_1ProjNull.lean`, branch `group-a/open-pieces`, commit a7d34a9e, text and names unchanged. -/


/-! Projections along a standard Borel fibre over an arbitrary measurable space are null measurable. -/

open MeasureTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1ProjNull

/-- a measurable set of a product reads its first coordinate through countably many sets -/
theorem exists_code {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {Q : Set (X × Y)}
    (hQ : MeasurableSet Q) : ∃ T : X → (ℕ → Bool), Measurable T ∧
      ∃ Q' : Set ((ℕ → Bool) × Y), MeasurableSet Q' ∧ Q = (fun z => (T z.1, z.2)) ⁻¹' Q' := by
  rw [← generateFrom_prod] at hQ
  induction hQ with
  | basic s hs =>
    obtain ⟨A, hA, C, hC, rfl⟩ := hs
    classical
    refine ⟨fun x _ => decide (x ∈ A), ?_, {w | w.1 0 = true} ∩ Prod.snd ⁻¹' C, ?_, ?_⟩
    · refine measurable_pi_iff.2 fun _ => measurable_to_countable' fun b => ?_
      cases b
      · have : (fun x => decide (x ∈ A)) ⁻¹' {false} = Aᶜ := by ext; simp
        rw [this]; exact hA.compl
      · have : (fun x => decide (x ∈ A)) ⁻¹' {true} = A := by ext; simp
        rw [this]; exact hA
    · exact (measurableSet_eq_fun (f := fun w : (ℕ → Bool) × Y => w.1 0) (g := fun _ => true)
        ((measurable_pi_apply 0).comp measurable_fst) measurable_const).inter (measurable_snd hC)
    · ext ⟨x, y⟩; simp
  | empty => exact ⟨fun _ _ => false, measurable_const, ∅, MeasurableSet.empty, by simp⟩
  | compl s _ ih =>
    obtain ⟨T, hT, Q', hQ', rfl⟩ := ih
    exact ⟨T, hT, Q'ᶜ, hQ'.compl, rfl⟩
  | iUnion f _ ih =>
    choose T hT Q' hQ' h using ih
    refine ⟨fun x n => T n.unpair.1 x n.unpair.2, ?_,
      ⋃ i, (fun w => ((fun m => w.1 (Nat.pair i m)), w.2)) ⁻¹' Q' i, ?_, ?_⟩
    · exact measurable_pi_iff.2 fun n => (measurable_pi_apply _).comp (hT _)
    · exact MeasurableSet.iUnion fun i =>
        ((measurable_pi_iff.2 fun m => (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd) (hQ' i)
    · rw [preimage_iUnion]
      refine iUnion_congr fun i => ?_
      rw [h i]
      ext ⟨x, y⟩
      simp [Nat.unpair_pair]

/-- the projection of a measurable set along a standard Borel fibre is null measurable -/
theorem nullMeasurableSet_fibre {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    {Q : Set (X × Y)} (hQ : MeasurableSet Q) (μ : Measure X) [IsFiniteMeasure μ] :
    NullMeasurableSet {x | ∃ y, (x, y) ∈ Q} μ := by
  obtain ⟨T, hT, Q', hQ', rfl⟩ := exists_code hQ
  have ha : AnalyticSet (Prod.fst '' Q') := hQ'.analyticSet_image measurable_fst
  have h := IGBlueprint.Lib.N36_3.nullMeasurableSet_of_analytic (μ.map T) ha
  have h' := h.preimage (μa := μ) (f := T) ⟨hT, Measure.AbsolutelyContinuous.rfl⟩
  have e : {x | ∃ y, (x, y) ∈ (fun z => (T z.1, z.2)) ⁻¹' Q'} = T ⁻¹' (Prod.fst '' Q') := by
    ext x
    constructor
    · rintro ⟨y, hy⟩; exact ⟨(T x, y), hy, rfl⟩
    · rintro ⟨⟨a, y⟩, hy, rfl⟩; exact ⟨y, hy⟩
  rw [e]; exact h'

/-- the same with countably many null measurable events of the base as further arguments -/
theorem nullMeasurableSet_bits {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [Countable ι] (μ : Measure X) [IsFiniteMeasure μ] (A : ι → Set X) (hA : ∀ i, NullMeasurableSet (A i) μ)
    {R : Set (((ι → Bool) × X) × Y)} (hR : MeasurableSet R) (b : X → ι → Bool) (hb : ∀ x i, b x i = true ↔ x ∈ A i) :
    NullMeasurableSet {x | ∃ y, ((b x, x), y) ∈ R} μ := by
  have hbm : AEMeasurable b μ := by
    refine aemeasurable_pi_iff.2 fun i => NullMeasurable.aemeasurable fun s _ => ?_
    have h1 : (fun x => b x i) ⁻¹' {true} = A i := by ext x; exact hb x i
    have h0 : (fun x => b x i) ⁻¹' {false} = (A i)ᶜ := by
      ext x; simp [← hb x i]
    have : (fun x => b x i) ⁻¹' s = ⋃ c ∈ s, (fun x => b x i) ⁻¹' {c} := by
      ext x; simp
    rw [this]
    refine NullMeasurableSet.biUnion (Set.to_countable s) fun c _ => ?_
    cases c
    · rw [h0]; exact (hA i).compl
    · rw [h1]; exact hA i
  obtain ⟨b', hb'm, hbb'⟩ := hbm
  have hQ : MeasurableSet {w : X × Y | ((b' w.1, w.1), w.2) ∈ R} :=
    (((hb'm.comp measurable_fst).prodMk measurable_fst).prodMk measurable_snd) hR
  refine (nullMeasurableSet_fibre hQ μ).congr ?_
  filter_upwards [hbb'] with x hx
  exact propext (by show (∃ y, ((b' x, x), y) ∈ R) ↔ ∃ y, ((b x, x), y) ∈ R; rw [hx])

end IGBlueprint.Lib.N79_1ProjNull
