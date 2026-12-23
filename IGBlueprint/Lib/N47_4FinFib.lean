import IGBlueprint.Lib.N47_4FinPul
import IGBlueprint.Lib.N47_2FinLawDis

/-!
# Node 47.4: events known in the fibres

`known_fib`: an event that is known by `R` under almost every conditional law given `X` is known by `(X, R)`. `known_drop`: if `X` is a function
of `R` on a known event, then `(X, R)` can be replaced by `R` below this event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib

variable {Ω C Y : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace C] [StandardBorelSpace C]
  [MeasurableSpace Y] [StandardBorelSpace Y] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → C} {R : Ω → Y} {E : Set Ω}

/-- **An event known in almost every fibre is known.** -/
theorem known_fib (hX : Measurable X) (hR : Measurable R) (hE : NullMeasurableSet E P)
    (h : ∀ᵐ ω₀ ∂P, Known (condDistrib id X P (X ω₀)) (observed R) E) : Known P (observed fun ω => (X ω, R ω)) E := by
  classical
  have : Nonempty Y := ⟨R (Classical.arbitrary Ω)⟩
  obtain ⟨E', hE', heq⟩ := hE
  have h1 : ∀ᵐ ω ∂P, ω ∈ E ↔ ω ∈ E' := heq.mono fun ω e => iff_of_eq e
  set κ : Kernel C Ω := condDistrib id X P with hκ
  have hdis : P.map X ⊗ₘ κ = P.map fun ω => (X ω, ω) := compProd_map_condDistrib hX.aemeasurable aemeasurable_id
  have h2 : ∀ᵐ x ∂P.map X, ∀ᵐ ω ∂κ x, ω ∈ E ↔ ω ∈ E' := by
    have h3 : ∀ᵐ p ∂(P.map X ⊗ₘ κ), p.2 ∈ E ↔ p.2 ∈ E' := by
      rw [hdis]
      exact N47_2FinLaw.ae_map_of_ae' (q := fun ω => (X ω, ω)) (hX.prodMk measurable_id).aemeasurable (p := fun p : C × Ω => p.2 ∈ E ↔ p.2 ∈ E') h1
    exact Measure.ae_ae_of_ae_compProd h3
  have h' : ∀ᵐ x ∂P.map X, Known (κ x) (observed R) E := AeFactor.ae_map_of_ae hX h
  set η : Kernel C (Y × Bool) := κ.map fun ω => (R ω, decide (ω ∈ E')) with hη
  have hm : Measurable fun ω => (R ω, decide (ω ∈ E')) := hR.prodMk (measurable_to_bool (by simpa [preimage] using hE'))
  have : IsMarkovKernel η := Kernel.IsMarkovKernel.map _ hm
  set S : Set (C × Y) := {p | η.condKernel p {true} = 1} with hS
  have hSm : MeasurableSet S := (Kernel.measurable_coe η.condKernel (measurableSet_singleton true)) (measurableSet_singleton 1)
  have key : ∀ᵐ x ∂P.map X, ∀ᵐ ω ∂κ x, ω ∈ E' ↔ (x, R ω) ∈ S := by
    filter_upwards [h2, h'] with x a1 a2
    obtain ⟨_, ⟨B, hB, rfl⟩, a3⟩ := a2
    have a4 : ∀ᵐ p ∂η x, p.2 = decide (p.1 ∈ B) := by
      have hms : MeasurableSet {p : Y × Bool | p.2 = decide (p.1 ∈ B)} :=
        measurableSet_eq_fun measurable_snd (((measurable_to_bool (f := fun r : Y => decide (r ∈ B)) (by simpa [preimage] using hB))).comp measurable_fst)
      rw [hη, Kernel.map_apply _ hm, ae_map_iff hm.aemeasurable hms]
      filter_upwards [a1, a3] with ω b1 b2
      show decide (ω ∈ E') = decide (R ω ∈ B)
      exact decide_eq_decide.2 (b1.symm.trans b2)
    rw [← Kernel.disintegrate η η.condKernel] at a4
    have a5 := Kernel.ae_ae_of_ae_compProd a4
    have a6 : ∀ᵐ r ∂η.fst x, r ∈ B ↔ (x, r) ∈ S := by
      filter_upwards [a5] with r b1
      have b2 : ∀ᵐ c ∂η.condKernel (x, r), c = decide (r ∈ B) := b1
      by_cases hr : r ∈ B
      · refine ⟨fun _ => ?_, fun _ => hr⟩
        show η.condKernel (x, r) {true} = 1
        rw [← measure_univ (μ := η.condKernel (x, r))]
        refine measure_congr ?_
        filter_upwards [b2] with c b3
        rw [decide_eq_true hr] at b3
        exact propext ⟨fun _ => trivial, fun _ => b3⟩
      · refine ⟨fun h => absurd h hr, fun h => ?_⟩
        have b4 : η.condKernel (x, r) {true} = 0 := by
          refine measure_eq_zero_iff_ae_notMem.2 ?_
          filter_upwards [b2] with c b3 b5
          rw [decide_eq_false hr, show c = true from b5] at b3
          exact absurd b3 (by decide)
        have b6 : η.condKernel (x, r) {true} = 1 := h
        rw [b4] at b6
        exact absurd b6 zero_ne_one
    have a7 : η.fst x = (κ x).map R := by
      rw [Kernel.fst_apply, hη, Kernel.map_apply _ hm, Measure.map_map measurable_fst hm]; rfl
    rw [a7] at a6
    filter_upwards [a1, a3, ae_of_ae_map hR.aemeasurable a6] with ω b1 b2 b3
    exact (b1.symm.trans b2).trans b3
  have hms : MeasurableSet {p : C × Ω | p.2 ∈ E' ↔ (p.1, R p.2) ∈ S} := by
    have m1 : MeasurableSet {p : C × Ω | p.2 ∈ E'} := measurable_snd hE'
    have m2 : MeasurableSet {p : C × Ω | (p.1, R p.2) ∈ S} := (measurable_fst.prodMk (hR.comp measurable_snd)) hSm
    exact m1.iff m2
  have h5 := (Measure.ae_compProd_iff hms).2 key
  rw [hdis] at h5
  have h5 := ae_of_ae_map (f := fun ω => (X ω, ω)) (hX.prodMk measurable_id).aemeasurable h5
  refine ⟨(fun ω => (X ω, R ω)) ⁻¹' S, ⟨S, hSm, rfl⟩, ?_⟩
  filter_upwards [h1, h5] with ω b1 b2
  exact b1.trans b2

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace C] [StandardBorelSpace Y] [IsProbabilityMeasure P] in
/-- **Below a known event on which `X` is a function of `R`.** -/
theorem known_drop (hE : Known P (observed fun ω => (X ω, R ω)) E) {S : Set Ω} (hS : Known P (observed R) S) (hES : ∀ᵐ ω ∂P, ω ∈ E → ω ∈ S)
    {ξ : Y → C} (hξ : Measurable ξ) (h : ∀ᵐ ω ∂P, ω ∈ S → X ω = ξ (R ω)) : Known P (observed R) E := by
  obtain ⟨D, hD, h1⟩ := known_iff.1 hE
  obtain ⟨B, hB, h2⟩ := known_iff.1 hS
  refine known_iff.2 ⟨B ∩ (fun r => (ξ r, r)) ⁻¹' D, hB.inter ((hξ.prodMk measurable_id) hD), ?_⟩
  filter_upwards [h1, h2, hES, h] with ω a1 a2 a3 a4
  constructor
  · intro hω
    refine ⟨a2.1 (a3 hω), ?_⟩
    show (ξ (R ω), R ω) ∈ D
    rw [← a4 (a3 hω)]; exact a1.1 hω
  · rintro ⟨h3, h4⟩
    have h5 : (ξ (R ω), R ω) ∈ D := h4
    rw [← a4 (a2.2 h3)] at h5
    exact a1.2 h5

end IGBlueprint.Lib.N47_4Fin
