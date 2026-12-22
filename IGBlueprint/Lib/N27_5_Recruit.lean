import IGBlueprint.CommonGate

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem recruit {ι Y : Type} [MeasurableSpace Y]
    {Q : Measure (ι → Y)} [IsProbabilityMeasure Q]
    (hi : iIndepFun (fun i (z : ι → Y) => z i) Q)
    {f : ℕ → ι} (hf : Function.Injective f) {B : Set Y} (hb : MeasurableSet B)
    {p : ℝ≥0∞} (hp : 0 < p) (he : ∀ n, Q {z | z (f n) ∈ B} = p) :
    ∀ᵐ z ∂Q, ∃ n, z (f n) ∈ B := by
  have hi' := hi.precomp hf
  have hm : ∀ n, MeasurableSet {z : ι → Y | z (f n) ∈ B} := fun n =>
    measurable_pi_apply (f n) hb
  have hN : ∀ N, Q {z | ¬ ∃ n, z (f n) ∈ B} ≤ (1-p)^N := by
    intro N
    have h1 : {z : ι → Y | ¬ ∃ n, z (f n) ∈ B} ⊆
        ⋂ n ∈ Finset.range N, (fun z : ι → Y => z (f n)) ⁻¹' Bᶜ := by
      intro z hz
      simp only [mem_iInter, mem_preimage, mem_compl_iff]
      exact fun n _ h => hz ⟨n, h⟩
    refine (measure_mono h1).trans_eq ?_
    rw [hi'.measure_inter_preimage_eq_mul (Finset.range N) (sets := fun _ => Bᶜ)
      (fun _ _ => hb.compl)]
    have h2 : ∀ n, Q ((fun z : ι → Y => z (f n)) ⁻¹' Bᶜ) = 1 - p := by
      intro n
      rw [← he n]
      exact prob_compl_eq_one_sub (hm n)
    rw [Finset.prod_congr rfl (fun n _ => h2 n), Finset.prod_const, Finset.card_range]
  have h1p : 1 - p < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'
  rw [ae_iff]
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h1p) hN)
    bot_le
