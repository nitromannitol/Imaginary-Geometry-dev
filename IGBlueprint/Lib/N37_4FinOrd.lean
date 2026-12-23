import IGBlueprint.Lib.N37_4FinDefs

/-!
# Node 37.4: the order of the faces, independence of the fields

The faces of one ray are countable and strictly ordered. In a fibre with independent fields and local parts, the event that the second
ray visits a face is, up to a null set, read from the fields in the earlier faces (`Fibre.enters_iff`); so it is independent of the
field in this face (`Fibre.indep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint

variable {p : Seed} {U : Window} {a : Ray}

theorem Face.disjoint {C V : Window} (hC : Face U a C) (hV : Face U a V) (h : C ≠ V) : Disjoint (points C) (points V) := by
  obtain ⟨z, hz, h1⟩ := hC
  obtain ⟨w, hw, h2⟩ := hV
  rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx1, hx2⟩
  rw [h1] at hx1
  rw [h2] at hx2
  refine h (SetLike.coe_injective ?_)
  show points C = points V
  rw [h1, h2, connectedComponentIn_eq hx1, connectedComponentIn_eq hx2]

theorem Face.nonempty {C : Window} (hC : Face U a C) : (points C).Nonempty := by
  obtain ⟨z, hz, h1⟩ := hC
  exact ⟨z, h1 ▸ mem_connectedComponentIn hz⟩

theorem Face.le {C : Window} (hC : Face U a C) : C ≤ U := by
  obtain ⟨z, hz, h1⟩ := hC
  intro x hx
  have h2 : x ∈ points C := hx
  rw [h1] at h2
  exact (connectedComponentIn_subset _ _ h2).1

/-- There are countably many faces. -/
theorem faces_countable (U : Window) (a : Ray) : {C : Window | Face U a C}.Countable :=
  Set.PairwiseDisjoint.countable_of_isOpen (s := fun C : Window => points C)
    (fun _ hC _ hV h => Face.disjoint hC hV h) (fun C _ => C.isOpen) fun _ hC => Face.nonempty hC

section Order

theorem not_inOrder_self {d : SlitFace} (hd : d.valid p U a) : ¬ d.inOrder d := by
  rintro ⟨s, t, h1, h2, h3⟩
  obtain ⟨-, h4, -⟩ := hd.2.2.1 s h1
  have h5 := h4 t h2
  rcases h3 with rfl | h3
  · exact lt_irrefl _ h5.1
  · exact lt_asymm h5.1 h3.1

theorem inOrder_trans {d b c : SlitFace} (hb : b.valid p U a) (h1 : d.inOrder b) (h2 : b.inOrder c) : d.inOrder c := by
  obtain ⟨s, t, e1, e2, e3⟩ := h1
  obtain ⟨s', t', e1', e2', e3'⟩ := h2
  obtain ⟨-, h4, -⟩ := hb.2.2.1 s' e1'
  have h5 := h4 t e2
  have h6 : SlitFace.earlier s s' := by
    rcases e3 with rfl | e3
    · exact h5
    · exact ⟨e3.1.trans h5.1, e3.2.trans h5.2⟩
  refine ⟨s, t', e1, e2', Or.inr ?_⟩
  rcases e3' with rfl | e3'
  · exact h6
  · exact ⟨h6.1.trans e3'.1, h6.2.trans e3'.2⟩

variable {D₀ : Window → SlitFace} (hD : SlitFace.decomposition p U a D₀)
include hD

theorem face_C {C : Window} (hC : Face U a C) : (D₀ C).C = C := ((hD.1 C).1 hC).1

theorem face_valid {C : Window} (hC : Face U a C) : (D₀ C).valid p U a := ((hD.1 C).1 hC).2

theorem ord_irrefl {C : Window} (hC : Face U a C) : ¬ (D₀ C).inOrder (D₀ C) := not_inOrder_self (face_valid hD hC)

theorem ord_ne {C V : Window} (hC : Face U a C) (h : (D₀ V).inOrder (D₀ C)) : V ≠ C := by
  rintro rfl; exact ord_irrefl hD hC h

theorem ord_trans {C V W : Window} (hV : Face U a V) (h1 : (D₀ W).inOrder (D₀ V)) (h2 : (D₀ V).inOrder (D₀ C)) :
    (D₀ W).inOrder (D₀ C) := inOrder_trans (face_valid hD hV) h1 h2

/-- A finite nonempty set of faces has a last one. -/
theorem exists_last {S : Set Window} (hS : S.Finite) (hne : S.Nonempty) (hf : ∀ V ∈ S, Face U a V) :
    ∃ V ∈ S, ∀ W ∈ S, W ≠ V → (D₀ W).inOrder (D₀ V) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact absurd hne not_nonempty_empty
  | @insert V S _ _ ih =>
    by_cases h : S.Nonempty
    · obtain ⟨W, hW, h1⟩ := ih h fun X hX => hf X (mem_insert_of_mem _ hX)
      by_cases hVW : V = W
      · exact ⟨W, mem_insert_of_mem _ hW, fun X hX hX' => h1 X (hX.resolve_left (hVW ▸ hX')) hX'⟩
      · rcases hD.2 V W (hf V (mem_insert _ _)) (hf W (mem_insert_of_mem _ hW)) hVW with h2 | h2
        · refine ⟨W, mem_insert_of_mem _ hW, fun X hX hX' => ?_⟩
          rcases hX with rfl | hX
          · exact h2
          · exact h1 X hX hX'
        · refine ⟨V, mem_insert _ _, fun X hX hX' => ?_⟩
          have hX2 := hX.resolve_left hX'
          by_cases hXW : X = W
          · exact hXW ▸ h2
          · exact ord_trans hD (hf W (mem_insert_of_mem _ hW)) (h1 X hX2 hXW) h2
    · rw [Set.not_nonempty_iff_eq_empty] at h
      subst h
      exact ⟨V, mem_insert _ _, fun X hX hX' => absurd (by simpa using hX) hX'⟩

end Order

/-! ### One fibre -/

theorem meas_sup {ι α : Type} {μ : ι → MeasurableSpace α} {S : Set ι} {V : ι} (hV : V ∈ S) {A : Set α}
    (h : MeasurableSet[μ V] A) : MeasurableSet[⨆ V ∈ S, μ V] A :=
  (le_iSup₂ (f := fun V (_ : V ∈ S) => μ V) V hV) A h

/-- What the steps give in one fibre: `J` is the law of the second ray and the field, `G C` reads the part in `C` from the field in `C`. -/
structure Fibre (p : Seed) (U : Window) (a : Ray) (D₀ : Window → SlitFace) (J : Measure (MaxPair U))
    (G : (C : Window) → Fld C → Response) : Prop where
  prob : IsProbabilityMeasure J
  dec : SlitFace.decomposition p U a D₀
  passes : ∀ᵐ y ∂J, Passes U a y.1 D₀
  meas : ∀ C, Face U a C → NullMeasurableSet {y : MaxPair U | Enters U y.1 C} J
  readG : ∀ C, Face U a C → Measurable (G C)
  read : ∀ C, Face U a C → ∀ᵐ y ∂J, Enters U y.1 C → resp U y.1 C = G C (restrictField C y.2)
  indep : ∀ (n : ℕ) (C : Fin n → Window), Function.Injective C → (∀ i, Face U a (C i)) →
    iIndepFun (fun i (y : MaxPair U) => restrictField (C i) y.2) J

namespace Fibre

variable {D₀ : Window → SlitFace} {J : Measure (MaxPair U)} {G : (C : Window) → Fld C → Response} (F : Fibre p U a D₀ J G)
include F

theorem ae_read : ∀ᵐ y ∂J, ∀ C, Face U a C → Enters U y.1 C → resp U y.1 C = G C (restrictField C y.2) :=
  (ae_ball_iff (faces_countable U a)).2 fun C hC => F.read C hC

/-- **The visit is read from the fields in the earlier faces.** -/
theorem enters_iff : ∀ᵐ y ∂J, ∀ C, Face U a C → (Enters U y.1 C ↔
    ∀ V, Face U a V → (D₀ V).inOrder (D₀ C) → (G V (restrictField V y.2)).closed = true) := by
  filter_upwards [F.passes, F.ae_read] with y h1 h2 C hC
  constructor
  · intro h V hV hVC
    obtain ⟨h3, h4⟩ := h1.before C V hC hV hVC h
    rw [← h2 V hV h3]
    exact decide_eq_true h4
  · intro h
    by_contra h3
    obtain ⟨V, hV, hVC, h4, h5⟩ := h1.stuck C hC h3
    have h6 := h V hV hVC
    rw [← h2 V hV h4] at h6
    exact h5 (of_decide_eq_true h6)

theorem indep_all : iIndep (fun (C : {C : Window // Face U a C}) =>
    MeasurableSpace.comap (fun y : MaxPair U => restrictField C.1 y.2) inferInstance) J := by
  rw [iIndep_iff]
  intro s f hf
  have h1 := F.indep s.card (fun i => (s.equivFin.symm i).1.1)
    (fun i j h => s.equivFin.symm.injective (Subtype.ext (Subtype.ext h))) fun i => (s.equivFin.symm i).1.2
  have h2 := (iIndep_iff _ _).1 ((iIndepFun_iff_iIndep ..).1 h1) Finset.univ (f := fun i => f (s.equivFin.symm i).1)
    fun i _ => hf _ (s.equivFin.symm i).2
  have e1 : (⋂ i ∈ (Finset.univ : Finset (Fin s.card)), f (s.equivFin.symm i).1) = ⋂ i ∈ s, f i := by
    ext y
    simp only [Finset.mem_univ, iInter_true, mem_iInter]
    refine ⟨fun h i hi => ?_, fun h i => h _ (s.equivFin.symm i).2⟩
    have := h (s.equivFin ⟨i, hi⟩)
    rwa [Equiv.symm_apply_apply] at this
  have e2 : (∏ i : Fin s.card, J (f (s.equivFin.symm i).1)) = ∏ i ∈ s, J (f i) := by
    rw [← Finset.prod_coe_sort s fun i => J (f i)]
    exact Equiv.prod_comp s.equivFin.symm fun i : s => J (f i.1)
  rw [e1, e2] at h2
  exact h2

/-- **The visit is independent of the field in the face.** -/
theorem indep_enters (hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h) {C : Window} (hC : Face U a C)
    {B : Set (Fld C)} (hB : MeasurableSet B) :
    J ({y | Enters U y.1 C} ∩ {y | restrictField C y.2 ∈ B}) = J {y | Enters U y.1 C} * J {y | restrictField C y.2 ∈ B} := by
  have := F.prob
  let μ : {C : Window // Face U a C} → MeasurableSpace (MaxPair U) := fun V =>
    MeasurableSpace.comap (fun y : MaxPair U => restrictField V.1 y.2) inferInstance
  let S : Set {C : Window // Face U a C} := {V | (D₀ V.1).inOrder (D₀ C)}
  have hle : ∀ V, μ V ≤ (inferInstance : MeasurableSpace (MaxPair U)) := fun V => ((hr V.1 V.2).comp measurable_snd).comap_le
  have hind : iIndep μ J := F.indep_all
  have hdis : Disjoint S {⟨C, hC⟩} := by
    rw [Set.disjoint_singleton_right]
    exact fun h => ord_irrefl F.dec hC h
  have h1 := indep_iSup_of_disjoint hle hind hdis
  let E : Set (MaxPair U) := {y | ∀ V, Face U a V → (D₀ V).inOrder (D₀ C) → (G V (restrictField V y.2)).closed = true}
  have hEe : {y | Enters U y.1 C} =ᵐ[J] E := by
    filter_upwards [F.enters_iff] with y hy
    exact propext (hy C hC)
  have hcl : Measurable fun r : Response => r.closed :=
    measurable_snd.comp (measurable_iff_comap_le.2 le_rfl : Measurable fun f : Response => (f.pieces, f.closed))
  have hEm : MeasurableSet[⨆ V ∈ S, μ V] E := by
    have e : E = ⋂ V ∈ S, {y | (G V.1 (restrictField V.1 y.2)).closed = true} := by
      ext y; simp only [E, S, mem_ofPred_eq, mem_iInter, Subtype.forall]
    rw [e]
    have : Countable {C : Window // Face U a C} := (faces_countable U a).to_subtype
    refine MeasurableSet.biInter (Set.to_countable S) fun V hV => ?_
    exact meas_sup (μ := μ) hV ⟨{h | (G V.1 h).closed = true}, (hcl.comp (F.readG V.1 V.2)) (measurableSet_singleton true), rfl⟩
  have hBm : MeasurableSet[⨆ V ∈ ({⟨C, hC⟩} : Set {C : Window // Face U a C}), μ V] {y | restrictField C y.2 ∈ B} :=
    meas_sup (μ := μ) (mem_singleton _) ⟨B, hB, rfl⟩
  have h2 := (Indep_iff _ _ _).1 h1 E _ hEm hBm
  rw [measure_congr (hEe.inter (ae_eq_refl _)), measure_congr hEe]
  exact h2

end Fibre

end IGBlueprint.Lib.N37_4Fin
