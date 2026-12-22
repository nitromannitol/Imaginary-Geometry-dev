import IGBlueprint.Lib.N10_7Defs

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 10.7: the common rate and the finite union bound over the legs. -/

namespace IGBlueprint.Lib.N10_7

theorem rates107 (m : ℕ) {A a B b D c : ℝ} (hA : 0 < A) (ha : 0 < a)
    (hB : 0 < B) (hb : 0 < b) (hD : 0 < D) (hc : 0 < c) :
    ∃ C f : ℝ, 0 < C ∧ 0 < f ∧ ∀ d : ℝ, 0 < d →
      0 ≤ cost107 B b d ∧ 0 ≤ cost107 D c d ∧
      cost107 A a d + (2*m : ℝ)*(cost107 B b d + cost107 D c d) ≤ cost107 C f d := by
  refine ⟨A + (2*m : ℝ)*(B+D), min a (min b c), by positivity, lt_min ha (lt_min hb hc), ?_⟩
  intro d hd
  have hmono : ∀ x : ℝ, min a (min b c) ≤ x →
      Real.exp (-x*d) ≤ Real.exp (-(min a (min b c))*d) := by
    intro x hx
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hx hd.le]
  have h₁ := mul_le_mul_of_nonneg_left (hmono a (min_le_left _ _)) hA.le
  have h₂ := mul_le_mul_of_nonneg_left
    (hmono b ((min_le_right _ _).trans (min_le_left _ _))) hB.le
  have h₃ := mul_le_mul_of_nonneg_left
    (hmono c ((min_le_right _ _).trans (min_le_right _ _))) hD.le
  unfold cost107
  refine ⟨mul_nonneg hB.le (Real.exp_pos _).le, mul_nonneg hD.le (Real.exp_pos _).le, ?_⟩
  have hm : (0:ℝ) ≤ 2*m := by positivity
  have h := mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) hm
  calc A * Real.exp (-a*d) + (2*m : ℝ)*(B * Real.exp (-b*d) + D * Real.exp (-c*d))
      ≤ A * Real.exp (-(min a (min b c))*d) + (2*m : ℝ)*(B * Real.exp (-(min a (min b c))*d)
          + D * Real.exp (-(min a (min b c))*d)) := add_le_add h₁ h
    _ = (A + (2*m : ℝ)*(B+D)) * Real.exp (-(min a (min b c))*d) := by ring

theorem charge107Core (ok : Leg → HField × Curve → Prop) {T : TailPlan} {r : SideRun} {e : End} {m : ℕ}
    {d A B D : ℝ} {P : Measure (HField × (Leg → Curve))}
    (hb : 0 ≤ B) (hd : 0 ≤ D) (hs : T.samples r e m P)
    (ha : r.law.real {h | ¬ Shape107 r e m d h} ≤ A)
    (hp : ∀ i : Leg, i.2 < m →
      Pair107Core T r e i d (ok i) (if i.away e then B else D) (P.map (project107 i))) :
    P.real {p | ¬ Success107Core r e m d ok p} ≤ A + (2*m : ℝ)*(B+D) := by
  letI : IsProbabilityMeasure P := hs.1
  have hfst : P.map Prod.fst = r.law := hs.2.1
  have hlaw : IsProbabilityMeasure r.law := by
    rw [← hfst]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hpull : ∀ {Y : Type} [MeasurableSpace Y] (f : HField × (Leg → Curve) → Y),
      Measurable f → ∀ S : Set Y, IsFiniteMeasure (P.map f) →
      P.real (f ⁻¹' S) ≤ (P.map f).real S := by
    intro Y _ f hf S _
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hf.aemeasurable S)
  set L : Finset Leg := (Finset.univ : Finset Bool) ×ˢ Finset.range m with hL
  set bad : Leg → Set (HField × Curve) := fun i =>
    {q | e.displacement r.u ≠ 0 ∧ r.single e d q.1 i ∧ ¬ ok i q} with hbad
  have hsub : {p | ¬ Success107Core r e m d ok p} ⊆
      Prod.fst ⁻¹' {h | ¬ Shape107 r e m d h} ∪ ⋃ i ∈ L, project107 i ⁻¹' bad i := by
    intro p hf
    by_cases hS : Shape107 r e m d p.1
    swap
    · exact Or.inl hS
    right
    obtain ⟨hn,hS⟩ := hS
    by_cases hz : e.displacement r.u = 0
    · rw [ite_eq_left hz] at hS
      refine (hf ⟨hn,?_⟩).elim
      rw [ite_eq_left hz]
      exact hS
    rw [ite_eq_right hz] at hS
    obtain ⟨i,hm,hi⟩ := hS
    refine mem_iUnion₂.2 ⟨i, ?_, hz, hi, fun hok => hf ⟨hn,?_⟩⟩
    · rw [hL]
      exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hm⟩
    · rw [ite_eq_right hz]
      exact ⟨i,hm,hi,hok⟩
  have hshape : P.real (Prod.fst ⁻¹' {h | ¬ Shape107 r e m d h}) ≤ A := by
    have hfin : IsFiniteMeasure (P.map Prod.fst) := by
      rw [hfst]
      infer_instance
    refine (hpull Prod.fst measurable_fst _ hfin).trans ?_
    rw [hfst]
    exact ha
  have hleg : ∀ i ∈ L, P.real (project107 i ⁻¹' bad i) ≤ B + D := by
    intro i hi
    rw [hL] at hi
    have hm : i.2 < m := Finset.mem_range.1 (Finset.mem_product.1 hi).2
    obtain ⟨_,hJ,_,_,hbnd⟩ := hp i hm
    letI : IsProbabilityMeasure (P.map (project107 i)) := hJ
    have hf : Measurable (project107 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    refine (hpull _ hf _ inferInstance).trans (hbnd.trans ?_)
    split_ifs
    · linarith
    · linarith
  have hcard : L.card = 2*m := by
    rw [hL, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool]
  calc P.real {p | ¬ Success107Core r e m d ok p}
      ≤ P.real (Prod.fst ⁻¹' {h | ¬ Shape107 r e m d h} ∪ ⋃ i ∈ L, project107 i ⁻¹' bad i) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real (Prod.fst ⁻¹' {h | ¬ Shape107 r e m d h})
        + P.real (⋃ i ∈ L, project107 i ⁻¹' bad i) := measureReal_union_le _ _
    _ ≤ A + ∑ i ∈ L, P.real (project107 i ⁻¹' bad i) :=
        add_le_add hshape (measureReal_biUnion_finset_le _ _)
    _ ≤ A + ∑ i ∈ L, (B + D) := add_le_add le_rfl (Finset.sum_le_sum hleg)
    _ = A + (2*m : ℝ)*(B+D) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring

end IGBlueprint.Lib.N10_7
