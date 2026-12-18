import IGBlueprint.Lib.N30_1SurveyGeometry

/-! A finite list of common open intervals in the interior of a record
gives a finite frontier of the full common-time interior, including the
constant endpoint extensions of Curve.run. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N30_1CommonFrontier

/-- The frontier of a union is contained in the union of frontiers. -/
theorem finite_frontier_union {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : (frontier A).Finite) (hB : (frontier B).Finite) : (frontier (A ∪ B)).Finite :=
  (hA.union hB).subset ((frontier_union_subset A B).trans (union_subset_union inter_subset_left inter_subset_right))

/-- Every finite union of sets with finite frontiers has finite frontier. -/
theorem finite_frontier_biUnion {X J : Type*} [TopologicalSpace X] (q : Finset J)
    (A : J → Set X) (h : ∀ i ∈ q, (frontier (A i)).Finite) :
    (frontier (⋃ i ∈ q, A i)).Finite := by
  classical
  induction q using Finset.induction_on with
  | empty => simp
  | insert i q hi ih =>
    rw [Finset.set_biUnion_insert]
    exact finite_frontier_union (h i (Finset.mem_insert_self i q)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- A finite set of real times has finite frontier. -/
theorem finite_frontier_of_finite {E : Set ℝ} (h : E.Finite) : (frontier E).Finite :=
  h.subset h.isClosed.frontier_subset

/-- The full common-time interior has finite frontier once its genuine
positive-time interior is a finite union of open intervals. The clamped
constant tails before zero and after one are accounted for exactly. -/
theorem finite_common_frontier {c d : Curve} {k : ℕ} (a b : Fin k → ℝ)
    (hab : ∀ i, a i < b i)
    (hIntervals : interior ((value ∘ c.run) ⁻¹' d.finiteTrace) ∩ Ioo (0 : ℝ) 1 =
      ⋃ i, Ioo (a i) (b i)) :
    (frontier (interior ((value ∘ c.run) ⁻¹' d.finiteTrace))).Finite := by
  let C := (value ∘ c.run) ⁻¹' d.finiteTrace
  let L := if value (c.run 0) ∈ d.finiteTrace then Iio (0 : ℝ) else ∅
  let R := if value (c.run 1) ∈ d.finiteTrace then Ioi (1 : ℝ) else ∅
  have hL : (frontier L).Finite := by
    unfold L
    split_ifs <;> simp
  have hR : (frontier R).Finite := by
    unfold R
    split_ifs <;> simp
  have hI : (frontier (⋃ i, Ioo (a i) (b i))).Finite := by
    simpa using finite_frontier_biUnion (Finset.univ : Finset (Fin k)) (fun i => Ioo (a i) (b i))
      (fun i _ => by rw [frontier_Ioo (hab i)]; exact (finite_insert.mpr (finite_singleton _)))
  let E := interior C ∩ {0,1}
  have hE : E.Finite := (finite_insert.mpr (finite_singleton (1 : ℝ))).subset inter_subset_right
  have hCl (t : ℝ) (ht : t < 0) : c.run t = c.run 0 := by
    rw [N17_2Window.run_eq,N17_2Window.run_eq,projIcc_of_le_left zero_le_one ht.le,
      projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)]
  have hCr (t : ℝ) (ht : 1 < t) : c.run t = c.run 1 := by
    rw [N17_2Window.run_eq,N17_2Window.run_eq,projIcc_of_right_le zero_le_one ht.le,
      projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)]
  have hLC : interior C ∩ Iio 0 = L := by
    ext t
    by_cases h : value (c.run 0) ∈ d.finiteTrace
    · rw [show L = Iio 0 from if_pos h]
      refine ⟨fun ht => ht.2,fun ht => ⟨?_ ,ht⟩⟩
      apply mem_interior_iff_mem_nhds.2
      filter_upwards [isOpen_Iio.mem_nhds ht] with u hu
      change value (c.run u) ∈ d.finiteTrace
      simpa only [hCl u hu] using h
    · rw [show L = ∅ from if_neg h]
      simp only [mem_empty_iff_false,iff_false]
      rintro ⟨ht,ht'⟩
      have hmem : value (c.run t) ∈ d.finiteTrace := interior_subset (s := C) ht
      exact h (hCl t ht' ▸ hmem)
  have hRC : interior C ∩ Ioi 1 = R := by
    ext t
    by_cases h : value (c.run 1) ∈ d.finiteTrace
    · rw [show R = Ioi 1 from if_pos h]
      refine ⟨fun ht => ht.2,fun ht => ⟨?_ ,ht⟩⟩
      apply mem_interior_iff_mem_nhds.2
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
      change value (c.run u) ∈ d.finiteTrace
      simpa only [hCr u hu] using h
    · rw [show R = ∅ from if_neg h]
      simp only [mem_empty_iff_false,iff_false]
      rintro ⟨ht,ht'⟩
      have hmem : value (c.run t) ∈ d.finiteTrace := interior_subset (s := C) ht
      exact h (hCr t ht' ▸ hmem)
  have hdecomp : interior C = (L ∪ R) ∪ ((⋃ i, Ioo (a i) (b i)) ∪ E) := by
    rw [← hLC,← hRC,← hIntervals]
    change interior C = (interior C ∩ Iio 0 ∪ interior C ∩ Ioi 1) ∪
      (interior C ∩ Ioo 0 1 ∪ interior C ∩ {0,1})
    ext t
    constructor
    · intro ht
      rcases lt_trichotomy t 0 with h | rfl | h
      · exact Or.inl (Or.inl ⟨ht,h⟩)
      · exact Or.inr (Or.inr ⟨ht,Or.inl rfl⟩)
      · rcases lt_trichotomy t 1 with h' | rfl | h'
        · exact Or.inr (Or.inl ⟨ht,h,h'⟩)
        · exact Or.inr (Or.inr ⟨ht,Or.inr rfl⟩)
        · exact Or.inl (Or.inr ⟨ht,h'⟩)
    · rintro ((⟨ht,-⟩ | ⟨ht,-⟩) | (⟨ht,-⟩ | ⟨ht,-⟩)) <;> exact ht
  change (frontier (interior C)).Finite
  rw [hdecomp]
  exact finite_frontier_union (finite_frontier_union hL hR) (finite_frontier_union hI (finite_frontier_of_finite hE))

end IGBlueprint.Lib.N30_1CommonFrontier
