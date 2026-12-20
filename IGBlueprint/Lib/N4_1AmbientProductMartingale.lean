import IGBlueprint.Lib.N4_1AmbientBlockIntegral
import InteractingSLE.Spec.Coupling.WholeField5Ext

/-! Adding an independent spatial observation parameter preserves the
stopped innovation martingale and its square compensator. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito

variable {Ω Z : Type} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
  {P : Measure Ω} {Q : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞}

theorem ambient_martingale_prod_fst (hX : Martingale X F P) :
    Martingale (fun t (p : Ω × Z) => X t p.1)
      (WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 mZ)) (P.prod Q) := by
  let G := WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 mZ)
  let Y (t : ℝ≥0) (p : Ω × Z) := X t p.1
  have hadp : StronglyAdapted G Y := by
    intro t
    have hfm : @Measurable (Ω × Z) Ω (G t) (F t) Prod.fst := by
      change @Measurable (Ω × Z) Ω ((F t).prod mZ) (F t) Prod.fst
      exact @measurable_fst Ω Z (F t) mZ
    exact (hX.stronglyAdapted t).comp_measurable hfm
  have hint (t : ℝ≥0) : Integrable (Y t) (P.prod Q) :=
    measurePreserving_fst.integrable_comp_of_integrable (hX.integrable t)
  refine ⟨hadp,fun i j hij => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (G.le i) (hint j)
    (fun s _ _ => (hint i).integrableOn) (fun s hs _ => ?_) (hadp i).aestronglyMeasurable
  have hs' : MeasurableSet s := G.le i s hs
  have hslice (z : Z) : MeasurableSet[F i] {ω | (ω,z) ∈ s} := by
    have hm : @Measurable Ω (Ω × Z) (F i) (G i) (fun ω => (ω,z)) := by
      change @Measurable Ω (Ω × Z) (F i) ((F i).prod mZ) (fun ω => (ω,z))
      exact @measurable_prodMk_right Ω Z (F i) mZ z
    exact hm hs
  rw [← integral_indicator hs',← integral_indicator hs',
    integral_prod_symm _ ((hint i).indicator hs'),integral_prod_symm _ ((hint j).indicator hs')]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    have he (t : ℝ≥0) : (fun ω => s.indicator (Y t) (ω,z)) =
        {ω | (ω,z) ∈ s}.indicator (X t) := by
      funext ω
      by_cases hω : (ω,z) ∈ s <;> simp [Y,Set.indicator,hω]
    change (∫ ω,s.indicator (Y i) (ω,z) ∂P) = ∫ ω,s.indicator (Y j) (ω,z) ∂P
    rw [he i,he j,integral_indicator (F.le i _ (hslice z)),
      integral_indicator (F.le i _ (hslice z))]
    exact hX.setIntegral_eq hij (hslice z)

theorem ambient_sqMart_prod_fst (hX : IsSqMart F P X (clockA τ)) :
    IsSqMart (WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 mZ)) (P.prod Q)
      (fun t (p : Ω × Z) => X t p.1) (clockA (τ ∘ Prod.fst)) := by
  refine ⟨ambient_martingale_prod_fst hX.mart,?_,fun t => ?_⟩
  · exact ambient_martingale_prod_fst hX.sq
  · exact (hX.memLp t).comp_measurePreserving measurePreserving_fst

end IGBlueprint.Lib.N4_1
