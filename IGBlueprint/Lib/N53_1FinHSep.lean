import IGBlueprint.Lib.N8_1FinSb
import IGBlueprint.Lib.N22_1FinCore
import IGBlueprint.Lib.N46_2FinDefs
import IGBlueprint.Lib.N29_7FinCond

/-!
# Node 53.1: one Borel function which reads countably many maps

`Sepb Y`: there is a measurable injection of `Y` into a standard Borel space. **`exists_read`**: events which are told apart by the values of
countably many maps into `Y` are told apart by one Borel function on `Y` (Lusin separation).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib

/-- A measurable injection into a standard Borel space. -/
def Sepb (Y : Type) [MeasurableSpace Y] : Prop :=
  ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (f : Y → Z), Measurable f ∧ Function.Injective f

theorem Sepb.of_std (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] : Sepb Y := ⟨Y, _, inferInstance, id, measurable_id, fun _ _ h => h⟩

theorem Sepb.pi {ι Y : Type} [Countable ι] [MeasurableSpace Y] (h : Sepb Y) : Sepb (ι → Y) := by
  obtain ⟨Z, _, _, f, hf, hi⟩ := h
  exact ⟨ι → Z, inferInstance, inferInstance, fun y i => f (y i), measurable_pi_iff.2 fun i => hf.comp (measurable_pi_apply i),
    fun y y' h => funext fun i => hi (congrFun h i)⟩

theorem Sepb.prod {Y Y' : Type} [MeasurableSpace Y] [MeasurableSpace Y'] (h : Sepb Y) (h' : Sepb Y') : Sepb (Y × Y') := by
  obtain ⟨Z, _, _, f, hf, hi⟩ := h
  obtain ⟨Z', _, _, f', hf', hi'⟩ := h'
  exact ⟨Z × Z', inferInstance, inferInstance, fun y => (f y.1, f' y.2), (hf.comp measurable_fst).prodMk (hf'.comp measurable_snd),
    fun y y' h => Prod.ext (hi (congrArg Prod.fst h)) (hi' (congrArg Prod.snd h))⟩

theorem Sepb.opt {Y : Type} [MeasurableSpace Y] (h : Sepb Y) : Sepb (Option Y) := by
  obtain ⟨Z, _, _, f, hf, hi⟩ := h
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
  · refine ⟨Unit, inferInstance, inferInstance, fun _ => (), measurable_const, fun y y' _ => ?_⟩
    rcases y with _ | y
    · rcases y' with _ | y'
      · rfl
      · exact (hZ.false (f y')).elim
    · exact (hZ.false (f y)).elim
  refine ⟨Bool × Z, inferInstance, inferInstance, fun o => o.elim (false, z₀) fun y => (true, f y), ?_, fun y y' h => ?_⟩
  · intro A hA
    have h1 : MeasurableSet (some '' {y : Y | (true, f y) ∈ A}) :=
      MeasurableSpace.measurableSet_generateFrom (.inr ⟨_, (measurable_const.prodMk hf) hA, rfl⟩)
    have h2 : MeasurableSet ({none} : Set (Option Y)) := MeasurableSpace.measurableSet_generateFrom (.inl rfl)
    by_cases h0 : (false, z₀) ∈ A
    · convert h2.union h1 using 1
      ext o; rcases o with _ | y <;> simp [h0]
    · convert h1 using 1
      ext o; rcases o with _ | y <;> simp [h0]
  · rcases y with _ | y <;> rcases y' with _ | y' <;> simp at h ⊢
    exact hi h

theorem sepb_pair : Sepb RegularPair := by
  have h1 : Sepb Curve := Sepb.of_std _
  have h2 : Sepb ℝ := Sepb.of_std _
  exact ((h1.opt.pi).prod (h2.opt.pi.pi.pi.pi)).prod ((h1.opt.pi).prod (h2.opt.pi.pi.pi.pi))

/-- **Countably many maps are read by one Borel function.** -/
theorem exists_read {X Ω Y ι : Type} [Countable ι] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Ω] [MeasurableSpace Y] (hY : Sepb Y)
    {π : X → Ω} (hπ : Measurable π) (hs : Function.Surjective π) {P : Measure Ω} {E : ι → Ω → Y} (hE : ∀ i, AEMeasurable (E i) P)
    {S T : ι → Set Ω} (hS : ∀ i, NullMeasurableSet (S i) P) (hT : ∀ i, NullMeasurableSet (T i) P) {q : Ω → Prop} (hq : ∀ᵐ x ∂P, q x)
    (h : ∀ x x' i i', q x → q x' → x ∈ S i → x' ∈ T i' → E i x ≠ E i' x') :
    ∃ f : Y → Bool, Measurable f ∧ ∀ᵐ x ∂P, ∀ i, (x ∈ S i → f (E i x) = true) ∧ (x ∈ T i → f (E i x) = false) := by
  obtain ⟨Z, _, _, e, he, hei⟩ := hY
  let _ := upgradeStandardBorel Z
  -- a Borel set of full measure on which all is Borel
  have h0 : ∀ᵐ x ∂P, q x ∧ ∀ i, E i x = (hE i).mk _ x ∧ (x ∈ S i ↔ x ∈ toMeasurable P (S i)) ∧ (x ∈ T i ↔ x ∈ toMeasurable P (T i)) := by
    refine hq.and (ae_all_iff.2 fun i => (hE i).ae_eq_mk.and ?_)
    filter_upwards [(hS i).toMeasurable_ae_eq, (hT i).toMeasurable_ae_eq] with x h1 h2
    exact ⟨(iff_of_eq h1).symm, (iff_of_eq h2).symm⟩
  set N : Set Ω := (toMeasurable P {x | ¬ (q x ∧ ∀ i, E i x = (hE i).mk _ x ∧ (x ∈ S i ↔ x ∈ toMeasurable P (S i)) ∧
    (x ∈ T i ↔ x ∈ toMeasurable P (T i)))})ᶜ with hNd
  have hNm : MeasurableSet N := (measurableSet_toMeasurable _ _).compl
  have hN0 : ∀ᵐ x ∂P, x ∈ N := by
    refine ae_iff.2 ?_
    show P Nᶜ = 0
    rw [hNd, compl_compl, measure_toMeasurable]; exact ae_iff.1 h0
  have hN : ∀ x ∈ N, q x ∧ ∀ i, E i x = (hE i).mk _ x ∧ (x ∈ S i ↔ x ∈ toMeasurable P (S i)) ∧ (x ∈ T i ↔ x ∈ toMeasurable P (T i)) := fun x hx => by
    by_contra h; exact hx (subset_toMeasurable _ _ h)
  have hm : ∀ i, Measurable fun y : X => e ((hE i).mk _ (π y)) := fun i => he.comp ((hE i).measurable_mk.comp hπ)
  have ha : ∀ U : ι → Set Ω, AnalyticSet (⋃ i, (fun y : X => e ((hE i).mk _ (π y))) '' (π ⁻¹' (N ∩ toMeasurable P (U i)))) := fun U =>
    AnalyticSet.iUnion fun i => (hπ (hNm.inter (measurableSet_toMeasurable _ _))).analyticSet_image (hm i)
  obtain ⟨C, h1, h2, hC⟩ := (ha S).measurablySeparable (ha T) (by
    rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨i, y, ⟨a1, a2⟩, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨i', y', ⟨b1, b2⟩, h3⟩ := mem_iUnion.1 hz'
    obtain ⟨c1, c2⟩ := hN _ a1
    obtain ⟨d1, d2⟩ := hN _ b1
    refine h _ _ i i' c1 d1 ((c2 i).2.1.2 a2) ((d2 i').2.2.2 b2) ?_
    rw [(c2 i).1, (d2 i').1]
    exact (hei h3).symm)
  classical
  refine ⟨fun y => decide (e y ∈ C), measurable_to_bool ?_, ?_⟩
  · convert he hC using 1
    ext y; simp
  · filter_upwards [hN0] with x hx i
    obtain ⟨y, rfl⟩ := hs x
    obtain ⟨c1, c2⟩ := hN _ hx
    rw [(c2 i).1]
    refine ⟨fun hxS => decide_eq_true (h1 (mem_iUnion.2 ⟨i, y, ⟨hx, (c2 i).2.1.1 hxS⟩, rfl⟩)), fun hxT => decide_eq_false fun h3 => ?_⟩
    exact Set.disjoint_left.1 h2 (mem_iUnion.2 ⟨i, y, ⟨hx, (c2 i).2.2.1 hxT⟩, rfl⟩) h3

end IGBlueprint.Lib.N53_1Fin
