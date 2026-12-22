import IGBlueprint.Lib.CondKernelAe
import IGBlueprint.Lib.N42_1FinRead
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Node 42.1: factorization through an observation

`factor`: let `D` be a standard Borel valued observation which is almost surely constant given `R`, and let
`W = Ψ ∘ D` almost surely, for an arbitrary function `Ψ`, with `W` almost everywhere measurable. Then `W` is
almost surely a measurable function of `R`. The target of `W` is an arbitrary measurable space: the value is
read at one point of the fiber chosen by a representation of the conditional law.
`known_of_const`: an event almost surely constant given `d` is known by `d`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint

variable {Ω T C I : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace T]
  [MeasurableSpace C] [StandardBorelSpace C] [MeasurableSpace I] {P : Measure Ω} [IsProbabilityMeasure P]

omit [StandardBorelSpace Ω] in
theorem measurable_slice {X : Type} [MeasurableSpace X] {S : X → unitInterval → Ω}
    (hS : Measurable (Function.uncurry S)) (x : unitInterval) : Measurable fun ω => S ω x :=
  hS.comp (measurable_id.prodMk measurable_const)

/-- **Factorization of an observation that is almost surely constant in the fibers of `R`.** -/
theorem factor {R : Ω → T} (hR : Measurable R) {D : Ω → C} (hD : Measurable D) {W : Ω → I}
    (hW : AEMeasurable W P) {Ψ : C → I} (hΨ : ∀ᵐ ω ∂P, W ω = Ψ (D ω))
    (hc : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P (observed R) ω₀, D ω = D ω₀) :
    ∃ f : T → I, Measurable f ∧ ∀ᵐ ω ∂P, f (R ω) = W ω := by
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hm : observed R ≤ mΩ := hR.comap_le
  obtain ⟨N, hN, hNm, hN'⟩ := (hΨ.and hW.ae_eq_mk).exists_measurable_mem
  -- a representation of the conditional law
  obtain ⟨S, hS, hSl⟩ := @Kernel.exists_measurable_map_eq_unitInterval Ω Ω (observed R) hne mΩ _
    (condExpKernel P (observed R)) _
  have hS1 : Measurable fun p : Ω × unitInterval => S p.1 p.2 :=
    hS.mono (sup_le_sup_right (MeasurableSpace.comap_mono hm) _) le_rfl
  have hS2 : ∀ x, Measurable[observed R] fun ω => S ω x := fun x =>
    @measurable_slice Ω mΩ Ω (observed R) S hS x
  have hS3 : ∀ ω, Measurable (S ω) := fun ω => hS1.comp (measurable_const.prodMk measurable_id)
  -- a point of the interval which is good for almost every fiber
  have hG : MeasurableSet {p : Ω × unitInterval | S p.1 p.2 ∈ N ∧ D (S p.1 p.2) = D p.1} :=
    (hS1 hNm).inter (measurableSet_eq_fun (hD.comp hS1) (hD.comp measurable_fst))
  have h1 : ∀ᵐ p ∂P.prod (volume : Measure unitInterval), S p.1 p.2 ∈ N ∧ D (S p.1 p.2) = D p.1 := by
    refine (Measure.ae_prod_iff_ae_ae hG).2 ?_
    filter_upwards [hc, CondKernelAe.ae_ae_condExpKernel (m := observed R) hN] with ω₀ h1 h2
    have h3 : ∀ᵐ ω ∂(volume : Measure unitInterval).map (S ω₀), ω ∈ N ∧ D ω = D ω₀ := by
      rw [hSl ω₀]
      exact h2.and h1
    exact ae_of_ae_map (hS3 ω₀).aemeasurable h3
  have h2 : ∀ᵐ x ∂(volume : Measure unitInterval), ∀ᵐ ω ∂P, S ω x ∈ N ∧ D (S ω x) = D ω :=
    Measure.ae_ae_comm (p := fun ω x => S ω x ∈ N ∧ D (S ω x) = D ω) hG |>.1 (Measure.ae_ae_of_ae_prod h1)
  obtain ⟨x, hx⟩ := h2.exists
  obtain ⟨g, hg, hge⟩ := (hS2 x).exists_eq_measurable_comp
  refine ⟨hW.mk W ∘ g, hW.measurable_mk.comp hg, ?_⟩
  filter_upwards [hx, hΨ] with ω h3 h4
  have h5 : g (R ω) = S ω x := (congrFun hge ω).symm
  show hW.mk W (g (R ω)) = W ω
  rw [h5, ← (hN' _ h3.1).2, (hN' _ h3.1).1, h3.2, h4]

omit [StandardBorelSpace C] in
/-- An event which is almost surely constant in the fibers of `d` is known by `d`. -/
theorem known_of_const {d : Ω → C} {E : Set Ω} (hE : NullMeasurableSet E P)
    (hc : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P (observed d) ω₀, ω ∈ E ↔ ω₀ ∈ E) : Known P (observed d) E := by
  obtain ⟨t, -, ht, he⟩ := hE.exists_measurable_superset_ae_eq
  refine ⟨{ω₀ | condExpKernel P (observed d) ω₀ t = 1},
    (measurable_condExpKernel ht) (measurableSet_singleton 1), ?_⟩
  filter_upwards [hc, CondKernelAe.ae_ae_condExpKernel (m := observed d) he.mem_iff] with ω₀ h1 h2
  constructor
  · intro h3
    have h4 : ∀ᵐ ω ∂condExpKernel P (observed d) ω₀, ω ∈ t := by
      filter_upwards [h1, h2] with ω a1 a2
      exact a2.2 (a1.2 h3)
    exact (prob_compl_eq_zero_iff ht).1 h4
  · intro h3
    by_contra h4
    have h5 : ∀ᵐ ω ∂condExpKernel P (observed d) ω₀, ω ∉ t := by
      filter_upwards [h1, h2] with ω a1 a2 a3
      exact h4 (a1.1 (a2.1 a3))
    have h6 : condExpKernel P (observed d) ω₀ t = 0 := by
      simpa [ae_iff] using h5
    rw [show condExpKernel P (observed d) ω₀ t = 1 from h3] at h6
    exact one_ne_zero h6

end IGBlueprint.Lib.N42_1Fin
