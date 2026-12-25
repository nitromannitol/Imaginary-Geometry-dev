import MoT.S15A52I

/-!
# 15.A52, part J: the limit at a fixed contact

The law of the reversed arm is a countable sum of measures, each absolutely continuous on some radius (15.A3). Each has the limit of the model
(`piece_limit`), and the sum passes to the limit by domination.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A52

open MoT.Anc MoT.Sk15

variable {γ w x θ L C : ℝ}

theorem abs_int_le {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {g : X → ℝ} (hg : ∀ x, |g x| ≤ C) :
    |∫ x, g x ∂μ| ≤ C * μ.real univ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := C) (ae_of_all _ fun x => hg x)
  rwa [Real.norm_eq_abs] at h

/-- **The limit at a fixed contact `x < 1`.** -/
theorem arm_limit (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hx : 0 < x) (hx1 : x < 1) (hL : 0 < L) {f : Chain (Bead γ) → ℝ}
    (hf : Measurable f) (hC : 0 < C) (hfC : ∀ x, |f x| ≤ C) :
    Tendsto (fun N => ∫ q, TT γ L f q ∂((Mx γ θ x).prod (lam γ w)).prod (heightLaw N)) atTop (𝓝 (∫ C, f (record γ L C) ∂auxLaw γ w)) := by
  have pM := prob_Mx (γ := γ) (θ := θ) hx
  have pl := prob_lam hγ hw hw'
  obtain ⟨κ, r, hsum, hr⟩ := S15A3.reversed_launch hγ hw (by linarith [gsq_pos hγ])
  have hsum' : lam γ w = Measure.sum κ := hsum
  have hle : ∀ j, κ j ≤ lam γ w := fun j => hsum' ▸ Measure.le_sum κ j
  have hfin : ∀ j, IsFiniteMeasure (κ j) := fun j => ⟨((hle j) univ).trans_lt (measure_lt_top _ _)⟩
  set l := ∫ C, f (record γ L C) ∂auxLaw γ w
  have hm : HasSum (fun j => (κ j).real univ) 1 := by
    have h1 : ∑' j, κ j univ = 1 := by rw [← Measure.sum_apply _ MeasurableSet.univ, ← hsum', measure_univ]
    have h2 := ENNReal.hasSum_toReal (f := fun j => κ j univ) (by rw [h1]; exact ENNReal.one_ne_top)
    have h3 : ∑' j, (κ j univ).toReal = 1 := by rw [← ENNReal.tsum_toReal_eq fun j => measure_ne_top _ _, h1]; rfl
    rw [h3] at h2
    exact h2
  -- one piece
  have h1 : ∀ j, Tendsto (fun N => ∫ q, TT γ L f q ∂((Mx γ θ x).prod (κ j)).prod (heightLaw N)) atTop (𝓝 ((κ j).real univ * l)) := fun j => by
    by_cases h0 : κ j univ = 0
    · have e0 : κ j = 0 := Measure.measure_univ_eq_zero.1 h0
      rw [e0]; simp
    · have ht : κ j univ ≠ ⊤ := measure_ne_top _ _
      set κ' : Measure Curve := (κ j univ)⁻¹ • κ j with hκ'
      have hp : IsProbabilityMeasure κ' := ⟨by rw [hκ', Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 ht]⟩
      have hac : κ' ≪ lam γ w := (Measure.smul_absolutelyContinuous).trans (Measure.absolutelyContinuous_of_le (hle j))
      have h2 := piece_limit (θ := θ) hγ hw hw' hx hx1 hL hf hC hfC (κ := κ') (hac.ae_le (lam_facts hγ hw hw')) (hr j).1 fun N hN hN0 => by
        rw [hκ', Measure.smul_apply, (hr j).2 N hN hN0, smul_zero]
      have h3 := h2.const_mul ((κ j).real univ)
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have := height_prob hN
      have e : κ j = κ j univ • κ' := by rw [hκ', smul_smul, ENNReal.mul_inv_cancel h0 ht, one_smul]
      have e1 : ((Mx γ θ x).prod (κ j)).prod (heightLaw N) = κ j univ • ((Mx γ θ x).prod κ').prod (heightLaw N) := by
        conv_lhs => rw [e]
        rw [Measure.prod_smul_right, Measure.prod_smul_left]
      rw [e1, integral_smul_measure]; rfl
  -- the sum
  have h4 : Tendsto (fun N => ∑' j, ∫ q, TT γ L f q ∂((Mx γ θ x).prod (κ j)).prod (heightLaw N)) atTop (𝓝 (∑' j, (κ j).real univ * l)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => C * (κ j).real univ) (hm.summable.mul_left C) h1 ?_
    filter_upwards [eventually_gt_atTop 0] with N hN j
    have := height_prob hN
    refine (abs_int_le _ (g := TT γ L f) fun q => hfC _).trans (le_of_eq ?_)
    have e : (((Mx γ θ x).prod (κ j)).prod (heightLaw N)) univ = κ j univ := by
      rw [← univ_prod_univ, Measure.prod_prod, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := Mx γ θ x),
        measure_univ (μ := heightLaw N), one_mul, mul_one]
    simp only [Measure.real, e]
  rw [tsum_mul_right, hm.tsum_eq, one_mul] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have := height_prob hN
  have e : ((Mx γ θ x).prod (lam γ w)).prod (heightLaw N) = Measure.sum fun j => ((Mx γ θ x).prod (κ j)).prod (heightLaw N) := by
    rw [hsum', Measure.prod_sum_right, Measure.prod_sum_left]
  have hi : Integrable (TT γ L f) (((Mx γ θ x).prod (lam γ w)).prod (heightLaw N)) :=
    Integrable.of_bound (aem_TT hγ hf ((lam_facts hγ hw hw').mono fun c hc => hc.1) _) C (ae_of_all _ fun q => hfC _)
  rw [e] at hi ⊢
  exact (integral_sum_measure hi).symm

end MoT.S15A52
