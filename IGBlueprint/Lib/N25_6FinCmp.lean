import IGBlueprint.Lib.N22_1FinExist
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N24_2FinKer
import IGBlueprint.Lib.N21_3Pas
import IGBlueprint.S21Entrance

/-!
# Node 25.6: the exit law and the plane law seen from a stop

The exit law of a proper domain is the image of a law `S.Q` of triples (plane ray, plane field,
proper field). `sel_null`: every integer between the plane lift and the proper field is possible, so
`S.Q` on the event of a fixed integer has the same null sets of plane pairs as the plane law.
`ae_equiv`: equivalence of two kernels from the null sets of the joint laws on a set of
observations.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm IGBlueprint.Lib.N22_1Fin
  IGBlueprint.Lib.N21_3
open IGBlueprint.Lib.N21_2Fin (GivenL givenL_of_given)

/-! ### Kernels -/

section Kernel

variable {X C Ω : Type} [MeasurableSpace X] [MeasurableSpace C] [MeasurableSpace Ω]

theorem compProd_inter {μ : Measure X} [SFinite μ] {κ : Kernel X C} [IsMarkovKernel κ] {A : Set X}
    (hA : MeasurableSet A) {S : Set (X × C)} (hS : MeasurableSet S) :
    ((μ.restrict A) ⊗ₘ κ) S = (μ ⊗ₘ κ) (S ∩ A ×ˢ univ) := by
  rw [Measure.compProd_apply hS, Measure.compProd_apply (hS.inter (hA.prod MeasurableSet.univ)),
    ← lintegral_indicator hA]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    congr 1
    ext c; simp [hx]
  · rw [indicator_of_notMem hx]
    symm
    convert measure_empty (μ := κ x)
    ext c; simp [hx]

/-- **Equivalent kernels from the null sets of the joint laws.** -/
theorem ae_equiv [MeasurableSpace.CountablyGenerated C] {μ μ' : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure μ'] {κ κ' : Kernel X C} [IsMarkovKernel κ] [IsMarkovKernel κ'] {A : Set X}
    (hA : MeasurableSet A) (h : ∀ S, MeasurableSet S →
      ((μ ⊗ₘ κ) (S ∩ A ×ˢ univ) = 0 ↔ (μ' ⊗ₘ κ') (S ∩ A ×ˢ univ) = 0)) :
    μ.restrict A ≪ μ'.restrict A ∧ ∀ᵐ y ∂μ, y ∈ A → Equivalent (κ y) (κ' y) := by
  have h1 : (μ.restrict A) ⊗ₘ κ ≪ (μ'.restrict A) ⊗ₘ κ' :=
    Measure.AbsolutelyContinuous.mk fun S hS h0 => by
      rw [compProd_inter hA hS] at h0 ⊢; exact (h S hS).2 h0
  have h2 : (μ'.restrict A) ⊗ₘ κ' ≪ (μ.restrict A) ⊗ₘ κ :=
    Measure.AbsolutelyContinuous.mk fun S hS h0 => by
      rw [compProd_inter hA hS] at h0 ⊢; exact (h S hS).1 h0
  have h3 := Measure.absolutelyContinuous_of_compProd h1
  refine ⟨h3, ?_⟩
  refine (ae_restrict_iff' hA).1 ?_
  filter_upwards [h1.kernel_of_compProd, h3.ae_le h2.kernel_of_compProd] with y a b using ⟨a, b⟩

/-- An almost sure joint event holds on almost every fibre. -/
theorem fibre {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {κ : Kernel X Ω} [IsMarkovKernel κ]
    (h : GivenL P F id κ) {E : Set (X × Ω)} (hE : MeasurableSet E)
    (hP : ∀ᵐ x ∂P, (F x, x) ∈ E) : ∀ᵐ y ∂P.map F, ∀ᵐ x ∂κ y, (y, x) ∈ E := by
  have h1 : ∀ᵐ z ∂P.map (fun x => (F x, id x)), z ∈ E :=
    (ae_map_iff (h.mF.prodMk h.mG) hE).2 hP
  rw [h.map_eq] at h1
  exact Measure.ae_ae_of_ae_compProd h1

/-- An almost sure event holds on almost every fibre. -/
theorem fibre' {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {κ : Kernel X Ω} [IsMarkovKernel κ]
    (h : GivenL P F id κ) {q : Ω → Prop} (hP : ∀ᵐ x ∂P, q x) :
    ∀ᵐ y ∂P.map F, ∀ᵐ x ∂κ y, q x := by
  set N := toMeasurable P {x | ¬ q x}
  have hN : ∀ᵐ x ∂P, (F x, x) ∈ (univ : Set X) ×ˢ Nᶜ := by
    have h0 : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hP
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx using ⟨mem_univ _, hx⟩
  refine (fibre h (MeasurableSet.univ.prod (measurableSet_toMeasurable _ _).compl) hN).mono
    fun y hy => hy.mono fun x hx => ?_
  by_contra hq
  exact hx.2 (subset_toMeasurable _ _ hq)

/-- Regular conditional laws on an almost standard space. -/
theorem exists_kernel [Nonempty Ω] {P : Measure Ω} [IsFiniteMeasure P] (hP : StdAe P)
    {F : Ω → X} (hF : AEMeasurable F P) :
    ∃ κ : Kernel X Ω, IsMarkovKernel κ ∧ GivenL P F id κ := by
  obtain ⟨S, _, _, c, d, hc, hd, hdc⟩ := hP
  have : Nonempty S := ⟨c (Classical.arbitrary Ω)⟩
  obtain ⟨κ, hκ, h⟩ := N24_2Fin.exists_givenL_code (P := P) hF.measurable_mk measurable_id hc hd hdc
  exact ⟨κ, hκ, h.congr hF.ae_eq_mk.symm (ae_eq_refl _)⟩

/-- Laws which agree up to null sets after a code agree up to null sets. -/
theorem equivalent_of_code {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] {l m : Measure Y}
    {c : Y → Z} {d : Z → Y} (hc : Measurable c) (hd : Measurable d) (hl : ∀ᵐ y ∂l, d (c y) = y)
    (hm : ∀ᵐ y ∂m, d (c y) = y) (h : Equivalent (l.map c) (m.map c)) : Equivalent l m := by
  have key : ∀ {n : Measure Y}, (∀ᵐ y ∂n, d (c y) = y) → (n.map c).map d = n := fun {n} hn => by
    rw [Measure.map_map hd hc]
    exact (Measure.map_congr hn).trans Measure.map_id
  have h1 := h.1.map hd
  have h2 := h.2.map hd
  rw [key hl, key hm] at h1 h2
  exact ⟨h1, h2⟩

end Kernel

/-! ### Every integer is possible -/

variable {p : Seed} {ν : Measure (PlanePair p)} {m : ℂ → ℝ} {V O U : Window} {T : ℝ}
  {M₀ : PlanePair p → PlaneField}

/-- **A plane event missed when the integer vanishes is a null event.** -/
theorem sel_null (S : Setup p ν m V O U T M₀) {σ : PlaneRay → ℝ} {M : PlanePair p → PlaneField}
    {b : PlanePair p → ℤ} (h : StopData ν σ M b) {q : PlanePair p → Prop}
    (hq : ∀ᵐ x ∂S.Q, lev M x = 0 → q x.1) : ∀ᵐ x ∂ν, q x := by
  have := S.prob
  have := S.hJ.1
  obtain ⟨ψ, hψ⟩ := N26_1Fin.exists_plateau (U := U) S.hOU.1 S.hOU.2
  obtain ⟨hψ1, hψ2, hψ3, W, -, hW, hψ4⟩ := hψ
  let θ : zsSub (U : Set ℂ) := ⟨ψ, hψ1, hψ2, hψ3⟩
  have hθ : ∀ z ∈ points O, θ.1 z = 1 := fun z hz => hψ4 (hW (subset_closure hz))
  have h2 : ∀ᵐ x ∂S.Q, ∀ i : ℤ, lev M x + i = 0 → q x.1 := by
    refine ae_all_iff.2 fun i => ?_
    have h3 := (paste_shift S.hp S.hJ S.hsnd S.hU S.hOU S.hO θ hθ i).ae_le hq
    have hm : Measurable (Prod.map (id : PlanePair p → PlanePair p)
        fun h : Fld U => h + dirFld U θ (i * p.r)) := by
      have h7 : Measurable fun h : Fld U => h + dirFld U θ (i * p.r) := N25_2.measurable_add_fld _
      exact measurable_id.prodMap h7
    filter_upwards [ae_of_ae_map hm.aemeasurable h3,
      lev_shift S.hp S.hJ S.hsnd S.hU S.hOU S.hO S.h0 h θ hθ i] with x h4 h5 h6
    exact h4 (h5.trans h6)
  have h3 : ∀ᵐ x ∂S.Q, q x.1 := h2.mono fun x hx => hx (-lev M x) (by ring)
  have hg : ∀ᵐ x ∂S.Q.map Prod.fst, x.1 ∈ Good :=
    (ae_map_iff measurable_fst.aemeasurable (measurable_fst measurableSet_good)).2
      (S.ae_of_plane S.ae_good_plane)
  have h4 := ae_map_of_ae' measurable_fst S.std (stdAe_plane S.hp hg) (p := q) h3
  exact (paste_fst' S.hp S.hJ S.hsnd S.hU S.hOU S.hO).ae_le h4

end IGBlueprint.Lib.N25_6Fin
