import IGBlueprint.Lib.N77_1FinMixCod
import IGBlueprint.Lib.N77_1FinMixKer
import IGBlueprint.Lib.N77_1FinPair
import IGBlueprint.Lib.N47_2FinLawRstBas

/-!
# Node 77.1, mixtures: the conditions of one fibre

`Laws p A M`: the conditions on the traversals `trav j` over the first curve `A`. `laws_of_comp`, `comp_of_laws`: they are equivalent to
`pairComponents' p A M`. `ae_of_fibre`: a relation which holds in almost every fibre holds almost surely.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N77_1Fin.Lin

variable {p : PairParameters}

/-- An almost sure relation in the fibres holds almost surely. -/
theorem ae_of_fibre {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {P : Measure (X × Y)} [IsProbabilityMeasure P] {K : Kernel X Y}
    [IsMarkovKernel K] (h : Given P Prod.fst Prod.snd K) {q : X × Y → Prop} (hq : NullMeasurableSet {x | q x} P)
    (hK : ∀ᵐ x ∂P, ∀ᵐ B ∂K x.1, q (x.1,B)) : ∀ᵐ x ∂P, q x := by
  have : IsProbabilityMeasure P.fst := inferInstance
  have hP : P = P.fst ⊗ₘ K := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB,Measure.fst,setLIntegral_map hA (K.measurable_coe hB) measurable_fst]
    exact h.2.2.2.2 A B hA hB
  obtain ⟨T,hT,hTm,hTe⟩ := hq.compl.exists_measurable_subset_ae_eq
  have h1 : P T = 0 := by
    rw [hP,Measure.compProd_apply hTm]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hTm)).2 ?_
    refine (ae_map_iff measurable_fst.aemeasurable (Kernel.measurable_kernel_prodMk_left hTm (measurableSet_singleton 0))).2 ?_
    filter_upwards [hK] with x hx
    exact measure_mono_null (fun B hB => hT hB) hx
  show P {x | q x}ᶜ = 0
  rw [←measure_congr hTe,h1]

/-- The conditions on the traversals over the first curve `A`, for the law `M` of the second curve. -/
structure Laws (p : PairParameters) (A : Curve) (M : Measure Curve) : Prop where
  ord : ∀ᵐ B ∂M, Ordered (A,B)
  aem : ∀ j, AEMeasurable (fun B => trav j (A,B)) M
  law : ∀ j, (∀ᵐ B ∂M, ¬ Hit j (A,B)) ∨ M.map (fun B => trav j (A,B)) = chordal p.q p.word
  ind : ∀ (n : ℕ) (J : Fin n → ℕ), Function.Injective J → (∃ i, ∀ᵐ B ∂M, ¬ Hit (J i) (A,B)) ∨ iIndepFun (fun i B => trav (J i) (A,B)) M

theorem laws_of_comp {A : Curve} {M : Measure Curve} [IsProbabilityMeasure M] (h : pairComponents' p A M) : Laws p A M := by
  obtain ⟨-,h2,h3,h4⟩ := h
  have ho : ∀ᵐ B ∂M, Ordered (A,B) := h4.mono fun B hB => (ordered_iff _).2 ⟨_,_,hB.1⟩
  have key (j : ℕ) : (∀ᵐ B ∂M, ¬ Hit j (A,B)) ∨ ∃ l, Has A j l := by
    by_cases hl : ∃ l, Has A j l
    · exact Or.inr hl
    · exact Or.inl (ho.mono fun B hB hj => hl ((hit_iff hB).1 hj))
  have tr {j : ℕ} {l : Lens} (hl : Has A j l) : (fun B => l.traversal (relativeLift (heldLift' A) B).packedLine) =ᵐ[M] fun B => trav j (A,B) :=
    ho.mono fun B hB => (trav_lens hB hl).symm
  refine ⟨ho,fun j => ?_,fun j => ?_,fun n J hJ => ?_⟩
  · rcases key j with h | ⟨l,hl⟩
    · refine (aemeasurable_const (b := Curve.const pole)).congr (h.mono fun B hB => ?_)
      exact (dite_eq_right hB : trav j (A,B) = _).symm
    · exact (h2 l hl.1).1.congr (tr hl)
  · refine (key j).imp_right fun ⟨l,hl⟩ => ?_
    rw [←Measure.map_congr (tr hl)]
    exact (h2 l hl.1).2
  · by_cases hn : ∃ i, ∀ᵐ B ∂M, ¬ Hit (J i) (A,B)
    · exact Or.inl hn
    · push Not at hn
      choose l hl using fun i => (key (J i)).resolve_left (hn i)
      refine Or.inr ((h3 n l (fun i => (hl i).1) fun i k hik => hJ ?_).congr fun i => tr (hl i))
      have h5 : (l i).dom = (l k).dom := hik
      rw [←(hl i).2,←(hl k).2]
      unfold idx Lens.physical
      rw [h5]

theorem comp_of_laws {A : Curve} {M : Measure Curve} [IsProbabilityMeasure M] (h : Laws p A M) : pairComponents' p A M := by
  obtain ⟨B₀,hB₀⟩ := h.ord.exists
  have c0 := core_of_ordered (held_core hB₀)
  have tr {l : Lens} (hl : l.incident (heldLift' A) ((heldLift' A).translate 1) ∧ l.scaled) :
      (fun B => trav (idx l) (A,B)) =ᵐ[M] fun B => l.traversal (relativeLift (heldLift' A) B).packedLine :=
    h.ord.mono fun B hB => trav_lens hB ⟨hl,rfl⟩
  have hit {l : Lens} (hl : l.incident (heldLift' A) ((heldLift' A).translate 1) ∧ l.scaled) : ¬ ∀ᵐ B ∂M, ¬ Hit (idx l) (A,B) := fun hn => by
    obtain ⟨B,h1,h2⟩ := (h.ord.and hn).exists
    exact h2 ((hit_iff h1).2 ⟨l,hl,rfl⟩)
  refine ⟨(clauses (held_core hB₀)).1,fun l hl => ⟨(h.aem _).congr (tr hl),?_⟩,fun n l hl hi => ?_,?_⟩
  · rw [←Measure.map_congr (tr hl)]
    exact (h.law _).resolve_left (hit hl)
  · refine ((h.ind n (fun i => idx (l i)) fun i k hik => hi ?_).resolve_left ?_).congr fun i => tr (hl i)
    · exact (idx_dom c0 (hl i).1 (hl i).2 (hl k).1 (hl k).2 hik).1
    · rintro ⟨i,hn⟩; exact hit (hl i) hn
  · filter_upwards [h.ord] with B hB
    obtain ⟨-,k1,k2,k3⟩ := clauses (held_core hB)
    exact ⟨k1,fun l hl => k2 l hl.1,fun l j hl hj => k3 l j hl.1 hj.1⟩

end IGBlueprint.Lib.N77_1Fin
