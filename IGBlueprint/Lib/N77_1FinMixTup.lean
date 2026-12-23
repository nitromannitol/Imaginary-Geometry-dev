import IGBlueprint.Lib.N77_1FinMixAsm

/-!
# Node 77.1, mixtures: the test equations of one fibre

The law of a tuple of traversals in different components is the same product for every parameter. `cell`: so the conditions `Laws` over a
first curve give equations between measures which are linear in the law (`Tests`). `laws_of_tests`: these equations give the conditions
back. Hence a mixture keeps them, although its disintegration mixes different parameters.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N77_2Fin

variable {p : PairParameters} {A : Curve} {M : Measure Curve} [IsProbabilityMeasure M]
  {T : ℕ → DirectedPair → Curve} {D : ℕ → Set DirectedPair} {n : ℕ} {J : Fin n → ℕ}

/-- The product law of `n` traversals. -/
def prodLaw (p : PairParameters) (n : ℕ) : Measure (Fin n → Curve) := Measure.pi fun _ => chordal p.q p.word

/-- All the lenses exist. -/
def allHit (D : ℕ → Set DirectedPair) (J : Fin n → ℕ) : Set DirectedPair := {x | ∀ i, x ∈ D (J i)}

/-- The tuple of traversals. -/
def tup (T : ℕ → DirectedPair → Curve) (J : Fin n → ℕ) (x : DirectedPair) : Fin n → Curve := fun i => T (J i) x

/-- `T` and `D` are versions over `A`. -/
def Vers (M : Measure Curve) (T : ℕ → DirectedPair → Curve) (D : ℕ → Set DirectedPair) (A : Curve) : Prop :=
  ∀ j, ∀ᵐ B ∂M, trav j (A,B) = T j (A,B) ∧ (Hit j (A,B) ↔ (A,B) ∈ D j)

omit [IsProbabilityMeasure M] in
theorem hit_all (ho : ∀ᵐ B ∂M, Ordered (A,B)) (j : ℕ) : (∀ᵐ B ∂M, ¬ Hit j (A,B)) ∨ ∀ᵐ B ∂M, Hit j (A,B) := by
  by_cases hl : ∃ l, Has A j l
  · exact Or.inr (ho.mono fun B hB => (hit_iff hB).2 hl)
  · exact Or.inl (ho.mono fun B hB hj => hl ((hit_iff hB).1 hj))

theorem full {S : Set Curve} (h : ∀ᵐ B ∂M, B ∈ S) : M S = 1 := (measure_congr (eventuallyEqSet_univ.2 h)).trans measure_univ

/-- **The equations of one fibre.** -/
theorem cell (hT : ∀ j, Measurable (T j)) (hv : Vers M T D A) (h : Laws p A M) (hJ : Function.Injective J) {E : Set (Fin n → Curve)}
    (hE : MeasurableSet E) : M {B | (A,B) ∈ allHit D J ∧ tup T J (A,B) ∈ E} = prodLaw p n E * M {B | (A,B) ∈ allHit D J} := by
  by_cases hn : ∃ i, ∀ᵐ B ∂M, ¬ Hit (J i) (A,B)
  · obtain ⟨i,hi⟩ := hn
    have h0 : M {B | (A,B) ∈ allHit D J} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hi,hv (J i)] with B h1 h2 h3
      exact h1 (h2.2.2 (h3 i))
    rw [h0,mul_zero]
    exact measure_mono_null (fun B hB => hB.1) h0
  · push Not at hn
    have h1 : ∀ᵐ B ∂M, (A,B) ∈ allHit D J := ae_all_iff.2 fun i => by
      filter_upwards [(hit_all h.ord (J i)).resolve_left (hn i),hv (J i)] with B h1 h2 using h2.2.1 h1
    have hm (i : Fin n) : Measurable fun B => T (J i) (A,B) := (hT _).comp measurable_prodMk_left
    have ht (j : ℕ) : (fun B => trav j (A,B)) =ᵐ[M] fun B => T j (A,B) := (hv j).mono fun B hB => hB.1
    have h2 : iIndepFun (fun i B => T (J i) (A,B)) M := ((h.ind n J hJ).resolve_left (by push Not; exact hn)).congr fun i => ht (J i)
    have h3 : M.map (fun B => tup T J (A,B)) = prodLaw p n := by
      refine ((iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable).1 h2).trans (congrArg _ (funext fun i => ?_))
      rw [←Measure.map_congr (ht (J i))]
      exact (h.law (J i)).resolve_left (hn i)
    have hmt : Measurable fun B => tup T J (A,B) := Measurable.of_eval hm
    rw [full (S := {B | (A,B) ∈ allHit D J}) h1,mul_one,←h3,Measure.map_apply hmt hE]
    exact measure_congr (h1.mono fun B hB => propext ⟨fun h => h.2,fun h => ⟨hB,h⟩⟩)

/-- **The equations give the conditions back.** The sets `C n q` generate. -/
theorem laws_of_tests (hT : ∀ j, Measurable (T j)) (hv : Vers M T D A) (ho : ∀ᵐ B ∂M, Ordered (A,B))
    {C : ∀ n : ℕ, ℚ → Set (Fin n → Curve)} (hC : ∀ n q, MeasurableSet (C n q)) (hpi : ∀ n, IsPiSystem (range (C n)))
    (hgen : ∀ n, (inferInstance : MeasurableSpace (Fin n → Curve)) = MeasurableSpace.generateFrom (range (C n)))
    (hprob : IsProbabilityMeasure (chordal p.q p.word))
    (h : ∀ (n : ℕ) (J : Fin n → ℕ), Function.Injective J → ∀ q, M {B | (A,B) ∈ allHit D J ∧ tup T J (A,B) ∈ C n q} =
      prodLaw p n (C n q) * M {B | (A,B) ∈ allHit D J}) : Laws p A M := by
  have hm (j : ℕ) : Measurable fun B => T j (A,B) := (hT _).comp measurable_prodMk_left
  have ht (j : ℕ) : (fun B => trav j (A,B)) =ᵐ[M] fun B => T j (A,B) := (hv j).mono fun B hB => hB.1
  have key (n : ℕ) (J : Fin n → ℕ) (hJ : Function.Injective J) (hn : ∀ i, ∀ᵐ B ∂M, Hit (J i) (A,B)) :
      M.map (fun B => tup T J (A,B)) = prodLaw p n := by
    have h1 : ∀ᵐ B ∂M, (A,B) ∈ allHit D J := ae_all_iff.2 fun i => by
      filter_upwards [hn i,hv (J i)] with B h1 h2 using h2.2.1 h1
    have hpm : IsProbabilityMeasure (prodLaw p n) := by unfold prodLaw; infer_instance
    have hmt : Measurable fun B => tup T J (A,B) := Measurable.of_eval fun i => hm (J i)
    have hmp : IsProbabilityMeasure (M.map fun B => tup T J (A,B)) := (Measure.isProbabilityMeasure_map_iff hmt.aemeasurable).2 inferInstance
    refine ext_of_generate_finite (range (C n)) (hgen n) (hpi n) ?_ (by rw [measure_univ,measure_univ])
    rintro _ ⟨q,rfl⟩
    have h2 := h n J hJ q
    rw [full (S := {B | (A,B) ∈ allHit D J}) h1,mul_one] at h2
    rw [←h2,Measure.map_apply hmt (hC n q)]
    exact measure_congr (h1.mono fun B hB => propext ⟨fun h => ⟨hB,h⟩,fun h => h.2⟩)
  have law (j : ℕ) (hj : ∀ᵐ B ∂M, Hit j (A,B)) : M.map (fun B => T j (A,B)) = chordal p.q p.word := by
    have h1 := key 1 (fun _ => j) (fun _ _ _ => Subsingleton.elim _ _) fun _ => hj
    have hmt : Measurable fun B => tup T (fun _ : Fin 1 => j) (A,B) := Measurable.of_eval fun _ => hm j
    have h2 : M.map (fun B => T j (A,B)) = (M.map fun B => tup T (fun _ : Fin 1 => j) (A,B)).map (Function.eval 0) :=
      (Measure.map_map (measurable_pi_apply 0) hmt).symm
    rw [h2,h1]
    exact (measurePreserving_eval (fun _ : Fin 1 => chordal p.q p.word) 0).map_eq
  refine ⟨ho,fun j => (hm j).aemeasurable.congr (ht j).symm,fun j => (hit_all ho j).imp_right fun hj => ?_,fun n J hJ => ?_⟩
  · rw [Measure.map_congr (ht j)]; exact law j hj
  · by_cases hn : ∃ i, ∀ᵐ B ∂M, ¬ Hit (J i) (A,B)
    · exact Or.inl hn
    · push Not at hn
      have hn' := fun i => (hit_all ho (J i)).resolve_left (hn i)
      have h1 : iIndepFun (fun i B => T (J i) (A,B)) M := by
        refine (iIndepFun_iff_map_fun_eq_pi_map fun i => (hm (J i)).aemeasurable).2 ((key n J hJ hn').trans ?_)
        exact congrArg _ (funext fun i => (law (J i) (hn' i)).symm)
      exact Or.inr (h1.congr fun i => (ht (J i)).symm)

end IGBlueprint.Lib.N77_1Fin
