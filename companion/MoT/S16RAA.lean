import Mathlib.Probability.Kernel.CondDistrib

/-!
# 16.Ra and 28.J1, part A: the conditional law of a sample given a function of it

`ae_fibre`: `B` is a random variable on the standard Borel space `(X, μ)`. For almost every value `c` of `B`, almost every point `r` for the conditional law of the sample given `B = c` lies in a
given set of full measure and has `J (B r) = J c`, for a Borel map `J` into a standard Borel space. (The values of `B` need not be separated by Borel sets, those of `J` are.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace MoT.S16RA

theorem ae_fibre {X Z Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Z] [MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {B : X → Z} (hB : Measurable B) {J : Z → Y} (hJ : Measurable J) {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ c ∂μ.map B, ∀ᵐ r ∂condDistrib id B μ c, p r ∧ J (B r) = J c := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have hGm := hNm.compl
  have hG0 : ∀ᵐ x ∂μ, x ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 hN0
  have hG : ∀ x ∈ Nᶜ, p x := fun x hx => not_not.1 fun h => hx (hN h)
  generalize Nᶜ = G at hGm hG0 hG
  have hS : MeasurableSet {q : Z × X | q.2 ∈ G ∧ J (B q.2) = J q.1} :=
    (measurable_snd hGm).inter (measurableSet_eq_fun (hJ.comp (hB.comp measurable_snd)) (hJ.comp measurable_fst))
  have hm : Measurable fun x : X => (B x, id x) := hB.prodMk measurable_id
  have h : ∀ᵐ q ∂(μ.map B) ⊗ₘ condDistrib id B μ, q.2 ∈ G ∧ J (B q.2) = J q.1 := by
    rw [compProd_map_condDistrib hB.aemeasurable aemeasurable_id]
    exact (ae_map_iff hm.aemeasurable hS).2 (hG0.mono fun x hx => ⟨hx, rfl⟩)
  exact (Measure.ae_ae_of_ae_compProd h).mono fun c hc => hc.mono fun r hr => ⟨hG r hr.1, hr.2⟩

end MoT.S16RA
