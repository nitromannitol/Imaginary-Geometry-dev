import IGBlueprint.Lib.N29_8PlaneMeasRel
import IGBlueprint.Lib.N29_12FinSelect

/-!
# Node 77.1, mixtures: projections of Borel relations

`Ana P`: the predicate `P` is the projection of a Borel relation along a standard Borel space. No topology is used. The class is closed
under countable intersections and projections, and its members are measurable up to null sets for each finite measure. A function with
such a graph is a.e. measurable (`Ana.graph`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory TopologicalSpace

namespace IGBlueprint.Lib.N77_1Fin

variable {X X' Z : Type} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Z]

/-- A projection of a Borel relation. -/
def Ana (P : X → Prop) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (B : X × Y → Prop), Measurable B ∧ ∀ x, P x ↔ ∃ y, B (x,y)

theorem Ana.of_meas {P : X → Prop} (h : Measurable P) : Ana P :=
  ⟨Unit,inferInstance,inferInstance,fun z => P z.1,h.comp measurable_fst,fun _ => ⟨fun h => ⟨(),h⟩,fun ⟨_,h⟩ => h⟩⟩

theorem Ana.comp {P : X → Prop} (h : Ana P) {f : X' → X} (hf : Measurable f) : Ana fun x => P (f x) := by
  obtain ⟨Y,i1,i2,B,hB,hP⟩ := h
  exact ⟨Y,i1,i2,fun z => B (f z.1,z.2),hB.comp ((hf.comp measurable_fst).prodMk measurable_snd),fun x => hP _⟩

theorem Ana.and {P Q : X → Prop} (h : Ana P) (h' : Ana Q) : Ana fun x => P x ∧ Q x := by
  obtain ⟨Y,i1,i2,B,hB,hP⟩ := h
  obtain ⟨Y',i1',i2',B',hB',hQ⟩ := h'
  refine ⟨Y × Y',inferInstance,inferInstance,fun z => B (z.1,z.2.1) ∧ B' (z.1,z.2.2),(hB.comp (by fun_prop)).and (hB'.comp (by fun_prop)),
    fun x => ?_⟩
  show P x ∧ Q x ↔ _
  rw [hP,hQ]
  exact ⟨fun ⟨⟨y,h⟩,y',h'⟩ => ⟨(y,y'),h,h'⟩,fun ⟨y,h,h'⟩ => ⟨⟨_,h⟩,_,h'⟩⟩

theorem Ana.forall {ι : Type} [Countable ι] {P : ι → X → Prop} (h : ∀ i, Ana (P i)) : Ana fun x => ∀ i, P i x := by
  choose Y i1 i2 B hB hP using h
  refine ⟨∀ i, Y i,inferInstance,inferInstance,fun z => ∀ i, B i (z.1,z.2 i),
    .forall fun i => (hB i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)),fun x => ?_⟩
  simp only [hP]
  exact ⟨fun h => ⟨fun i => (h i).choose,fun i => (h i).choose_spec⟩,fun ⟨y,h⟩ i => ⟨y i,h i⟩⟩

/-- Projection along a standard space. -/
theorem Ana.ex [StandardBorelSpace Z] {P : X × Z → Prop} (h : Ana P) : Ana fun x => ∃ z, P (x,z) := by
  obtain ⟨Y,i1,i2,B,hB,hP⟩ := h
  refine ⟨Z × Y,inferInstance,inferInstance,fun w => B ((w.1,w.2.1),w.2.2),hB.comp (by fun_prop),fun x => ?_⟩
  simp only [hP]
  exact ⟨fun ⟨z,y,h⟩ => ⟨(z,y),h⟩,fun ⟨w,h⟩ => ⟨_,_,h⟩⟩

theorem Ana.congr {P Q : X → Prop} (h : Ana P) (e : ∀ x, P x ↔ Q x) : Ana Q := by
  rwa [show Q = P from funext fun x => propext (e x).symm]

/-- The space of the projection can be the real line. -/
theorem Ana.real {P : X → Prop} (h : Ana P) : ∃ B : X × ℝ → Prop, Measurable B ∧ ∀ x, P x ↔ ∃ r, B (x,r) := by
  obtain ⟨Y,i1,i2,B,hB,hP⟩ := h
  obtain ⟨f,hf⟩ := MeasureTheory.exists_measurableEmbedding_real Y
  have hF : MeasurableEmbedding (Prod.map (id : X → X) f) := MeasurableEmbedding.id.prodMap hf
  refine ⟨fun w => w ∈ Prod.map (id : X → X) f '' {z | B z},
    measurableSet_setOfPred.1 (hF.measurableSet_image.2 (measurableSet_setOfPred.2 hB)),fun x => ?_⟩
  rw [hP]
  constructor
  · exact fun ⟨y,h⟩ => ⟨f y,(x,y),h,rfl⟩
  · rintro ⟨r,⟨x',y⟩,h,he⟩
    have : x' = x := congrArg Prod.fst he
    exact ⟨y,this ▸ h⟩

theorem Ana.exc {P : ℕ → X → Prop} (h : ∀ n, Ana (P n)) : Ana fun x => ∃ n, P n x := by
  choose B hB hP using fun n => (h n).real
  refine ⟨ℕ × ℝ,inferInstance,inferInstance,fun w => ∃ n, w.2.1 = n ∧ B n (w.1,w.2.2),.exists fun n => .and ?_ ((hB n).comp (by fun_prop)),
    fun x => ?_⟩
  · exact measurableSet_setOfPred.1 (measurableSet_eq_fun (by fun_prop) measurable_const)
  · simp only [hP]
    exact ⟨fun ⟨n,r,h⟩ => ⟨(n,r),n,rfl,h⟩,fun ⟨w,n,_,h⟩ => ⟨n,_,h⟩⟩

/-- **Measurable up to null sets.** -/
theorem Ana.null [StandardBorelSpace X] {P : X → Prop} (h : Ana P) (μ : Measure X) [IsFiniteMeasure μ] : NullMeasurableSet {x | P x} μ := by
  obtain ⟨Y,i1,i2,B,hB,hP⟩ := h
  let _ := upgradeStandardBorel X
  have e : {x | P x} = Prod.fst '' {z : X × Y | B z} := by
    ext x
    rw [mem_ofPred_eq,hP]
    exact ⟨fun ⟨y,h⟩ => ⟨(x,y),h,rfl⟩,by rintro ⟨⟨x',y⟩,h,rfl⟩; exact ⟨y,h⟩⟩
  rw [e]
  exact QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet
    ((measurableSet_setOfPred.2 hB).analyticSet_image measurable_fst) μ

/-- **A function with such a graph is a.e. measurable.** Off the domain of the relation it has a constant value. -/
theorem Ana.graph [StandardBorelSpace X] [StandardBorelSpace Z] {R : X × Z → Prop} (h : Ana R) {T : X → Z} {z₀ : Z}
    (h1 : ∀ x z, R (x,z) → T x = z) (h2 : ∀ x, (¬ ∃ z, R (x,z)) → T x = z₀) (μ : Measure X) [IsFiniteMeasure μ] : AEMeasurable T μ := by
  have hD : NullMeasurableSet {x | ∃ z, R (x,z)} μ := h.ex.null μ
  refine NullMeasurable.aemeasurable fun E hE => ?_
  have h3 : NullMeasurableSet {x | ∃ z, R (x,z) ∧ z ∈ E} μ :=
    (Ana.ex (P := fun w : X × Z => R w ∧ w.2 ∈ E) (h.and (.of_meas (measurableSet_setOfPred.1 (measurable_snd hE))))).null μ
  have e : T ⁻¹' E = {x | ∃ z, R (x,z) ∧ z ∈ E} ∪ ({x | ∃ z, R (x,z)}ᶜ ∩ {_x | z₀ ∈ E}) := by
    ext x
    constructor
    · intro hx
      by_cases hd : ∃ z, R (x,z)
      · obtain ⟨z,hz⟩ := hd
        exact Or.inl ⟨z,hz,h1 x z hz ▸ hx⟩
      · exact Or.inr ⟨hd,(h2 x hd ▸ hx : z₀ ∈ E)⟩
    · rintro (⟨z,hz,hzE⟩ | ⟨hd,hz⟩)
      · show T x ∈ E; rwa [h1 x z hz]
      · show T x ∈ E; rw [h2 x hd]; exact hz
  rw [e]
  exact h3.union (hD.compl.inter (MeasurableSet.const _).nullMeasurableSet)

end IGBlueprint.Lib.N77_1Fin
