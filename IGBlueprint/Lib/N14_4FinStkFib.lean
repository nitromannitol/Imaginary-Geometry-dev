import IGBlueprint.Lib.N14_4FinStkGen

/-!
# Node 14.4, step 5: a conditional law given two curves, from the fibres of the first one

`fib_eval`: under the conditional law given `L = c`, almost surely `L = c`. `given_of_fib`: if under almost every fibre of `L` the law of `G`
given `R` is `K (c, ·)`, then the law of `G` given `(L, R)` is `K`. The kernel must be measurable along `(L, R)` only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N14_4FinStk
open IGBlueprint

variable {Ω X Y Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] [StandardBorelSpace X]
  [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  {P : Measure Ω} [IsFiniteMeasure P]

theorem fib_eval {L : Ω → X} (hL : Measurable L) : ∀ᵐ c ∂P.map L, ∀ᵐ ω ∂(condDistrib id L P c), L ω = c := by
  have h2 : condDistrib L L P =ᵐ[P.map L] (condDistrib id L P).map L := condDistrib_comp hL.aemeasurable aemeasurable_id hL
  filter_upwards [h2, condDistrib_self (μ := P) hL.aemeasurable] with c a b
  rw [Kernel.map_apply _ hL] at a
  have h3 : ∀ᵐ x ∂((condDistrib id L P c).map L), x = c := by
    rw [← a, b, Kernel.id_apply]
    exact (ae_dirac_iff (measurableSet_singleton c)).2 rfl
  exact ae_of_ae_map hL.aemeasurable h3

omit [StandardBorelSpace X] [Nonempty X] in
theorem disint' {H : Ω → X} (hH : Measurable H) {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) :
    ∫⁻ ω, f ω ∂P = ∫⁻ z, ∫⁻ ω, f ω ∂(condDistrib id H P z) ∂(P.map H) := by
  rw [lintegral_congr_ae hf.ae_eq_mk, disint hH hf.measurable_mk]
  refine lintegral_congr_ae ((disint_ae hH hf.ae_eq_mk).mono fun z hz => ?_)
  exact lintegral_congr_ae (hz.mono fun ω h => h.symm)

theorem given_of_fib {L : Ω → X} {R : Ω → Y} {G : Ω → Z} (hL : Measurable L) (hR : Measurable R) (hG : Measurable G)
    {K : X × Y → Measure Z} (hK : AEMeasurable (fun ω => K (L ω, R ω)) P)
    (h : ∀ᵐ c ∂P.map L, Given (condDistrib id L P c) R G (fun z => K (c, z))) : Given P (fun ω => (L ω, R ω)) G K := by
  have hLR : Measurable fun ω => (L ω, R ω) := hL.prodMk hR
  have hcond := AeFactor.conditional_of_ae (π := id) (P := P) measurable_id hLR (G := G) hG
    (Eventually.of_forall fun _ => rfl) (Q := hK.mk _) (fun B hB => (Measure.measurable_coe hB).comp hK.measurable_mk)
    (L := K) hK.ae_eq_mk.symm (R := fun z Q => Q = K z) ?_ hK.ae_eq_mk.symm
  · simp only [Measure.map_id] at hcond
    obtain ⟨κ, hκ, hκK⟩ := hcond
    exact N14_1.given_kernel_congr hκ hκK
  intro A B hA hB
  have hA' : MeasurableSet ((fun ω => (L ω, R ω)) ⁻¹' A) := hLR hA
  have hS : MeasurableSet {ω | (L ω, R ω) ∈ A ∧ G ω ∈ B} := hA'.inter (hG hB)
  have hQ : Measurable fun ω => hK.mk _ ω B := (Measure.measurable_coe hB).comp hK.measurable_mk
  show P {ω | (L ω, R ω) ∈ A ∧ G ω ∈ B} = ∫⁻ ω in (fun ω => (L ω, R ω)) ⁻¹' A, hK.mk _ ω B ∂P
  rw [← lintegral_indicator_one hS, ← lintegral_indicator hA', disint hL (measurable_one.indicator hS),
    disint hL (hQ.indicator hA')]
  refine lintegral_congr_ae ?_
  filter_upwards [h, fib_eval (P := P) hL, disint_ae hL hK.ae_eq_mk] with c g e m
  have hAc : MeasurableSet {y | (c, y) ∈ A} := measurable_prodMk_left hA
  have g' := g.2.2.2.2 {y | (c, y) ∈ A} B hAc hB
  rw [lintegral_indicator_one hS, lintegral_indicator hA']
  have e1 : condDistrib id L P c {ω | (L ω, R ω) ∈ A ∧ G ω ∈ B} = condDistrib id L P c {ω | R ω ∈ {y | (c, y) ∈ A} ∧ G ω ∈ B} := by
    refine measure_congr (e.mono fun ω h => ?_)
    show ((L ω, R ω) ∈ A ∧ G ω ∈ B) = ((c, R ω) ∈ A ∧ G ω ∈ B)
    rw [h]
  have e2 : (fun ω => (L ω, R ω)) ⁻¹' A =ᵐ[condDistrib id L P c] R ⁻¹' {y | (c, y) ∈ A} := e.mono fun ω h => by
    show ((L ω, R ω) ∈ A) = ((c, R ω) ∈ A)
    rw [h]
  rw [e1, g', Measure.restrict_congr_set e2]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [e, m] with ω h1 h2
  rw [← h2, h1]

end IGBlueprint.Lib.N14_4FinStk
