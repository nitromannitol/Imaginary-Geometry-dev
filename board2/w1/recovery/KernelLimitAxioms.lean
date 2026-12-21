import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp
import InteractingSLE.Spec.Exist.Param12LimitCanon

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Measurable limits of sequences in probability with a varying measure.
A countable Cauchy-in-probability test selects a common Borel sequence of
indices in the parameter. No measurable choice of the original limits is needed. -/
theorem exists_measurable_kernel_limit {Θ Y : Type} [MeasurableSpace Θ] [MeasurableSpace Y]
    (κ : Kernel Θ Y) [IsSFiniteKernel κ] (F : ℕ → Θ × Y → ℝ) (hF : ∀ n,Measurable (F n))
    (hConv : ∀ θ,∃ g : Y → ℝ,TendstoInMeasure (κ θ) (fun n y => F n (θ,y)) atTop g) :
    ∃ J : Θ × Y → ℝ,Measurable J ∧ ∀ θ (g : Y → ℝ),
      TendstoInMeasure (κ θ) (fun n y => F n (θ,y)) atTop g → (fun y => J (θ,y))=ᵐ[κ θ] g := by
  let e (k : ℕ) : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹ ^ k
  have e_succ (k : ℕ) : e k=e (k+1)+e (k+1) := by
    dsimp [e]; rw [pow_succ,← mul_add]
    rw [← two_mul,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),mul_one]
  let good (k : ℕ) (θ : Θ) (N : ℕ) : Prop := ∀ m n,N≤m → N≤n →
    κ θ {y | e k≤edist (F m (θ,y)) (F n (θ,y))}≤e k
  have hgood (k N : ℕ) : MeasurableSet {θ | good k θ N} := by
    unfold good
    simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
    apply measurableSet_le _ measurable_const
    exact Kernel.measurable_kernel_prodMk_left (κ := κ) (measurableSet_le measurable_const ((hF m).edist (hF n)))
  have hne (θ : Θ) (k : ℕ) : ∃ N,good k θ N := by
    obtain ⟨g,hg⟩ := hConv θ
    obtain ⟨N,hN⟩ := ExistsSeqTendstoAe.exists_nat_measure_lt_two_inv hg (k+1)
    refine ⟨N,fun m n hm hn => ?_⟩
    have hsub : {y | e k≤edist (F m (θ,y)) (F n (θ,y))} ⊆
        {y | e (k+1)≤edist (F m (θ,y)) (g y)} ∪ {y | e (k+1)≤edist (F n (θ,y)) (g y)} := by
      intro y hy
      by_contra hnot
      have h1 : edist (F m (θ,y)) (g y)<e (k+1) := lt_of_not_ge (fun h => hnot (Or.inl h))
      have h2 : edist (F n (θ,y)) (g y)<e (k+1) := lt_of_not_ge (fun h => hnot (Or.inr h))
      have hh := (edist_triangle (F m (θ,y)) (g y) (F n (θ,y))).trans_lt
        (ENNReal.add_lt_add h1 (by rwa [edist_comm] : edist (g y) (F n (θ,y))<e (k+1)))
      exact (not_lt_of_ge (show e k≤edist (F m (θ,y)) (F n (θ,y)) from hy)) (by rwa [← e_succ] at hh)
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (hN m hm) (hN n hn)).trans (e_succ k).ge))
  let N (k : ℕ) (θ : Θ) := Nat.find (hne θ k)
  have hNm (k : ℕ) : Measurable (N k) := measurable_find (fun θ => hne θ k) (hgood k)
  let A (k : ℕ) (p : Θ × Y) := F (N k p.1) p
  have hFm : Measurable (fun p : (Θ × Y) × ℕ => F p.2 p.1) :=
    measurable_from_prod_countable_left hF
  have hAm (k : ℕ) : Measurable (A k) := hFm.comp
    (measurable_id.prodMk ((hNm k).comp measurable_fst))
  let J (p : Θ × Y) := limUnder atTop (fun k => A k p)
  refine ⟨J,(StronglyMeasurable.limUnder (l := atTop) fun k => (hAm k).stronglyMeasurable).measurable,?_⟩
  intro θ g hg
  let m (k : ℕ) := max (N k θ) (ExistsSeqTendstoAe.seqTendstoAeSeq hg (k+1))
  let E (k : ℕ) := {y | 2*e k≤edist (A k (θ,y)) (g y)}
  have hμ (k : ℕ) : κ θ (E k)≤2*e k := by
    have hN := Nat.find_spec (hne θ k) (N k θ) (m k) le_rfl (le_max_left _ _)
    have hm := ExistsSeqTendstoAe.seqTendstoAeSeq_spec hg (k+1) (m k) (le_max_right _ _)
    have hStep : e (k+1)≤e k := by rw [e_succ k]; exact le_self_add
    have hsub : E k⊆{y | e k≤edist (F (N k θ) (θ,y)) (F (m k) (θ,y))} ∪
        {y | e (k+1)≤edist (F (m k) (θ,y)) (g y)} := by
      intro y hy
      by_contra hnot
      have h1 : edist (F (N k θ) (θ,y)) (F (m k) (θ,y))<e k := lt_of_not_ge (fun h => hnot (Or.inl h))
      have h2 : edist (F (m k) (θ,y)) (g y)<e (k+1) := lt_of_not_ge (fun h => hnot (Or.inr h))
      have h3 := (edist_triangle (F (N k θ) (θ,y)) (F (m k) (θ,y)) (g y)).trans_lt
        (ENNReal.add_lt_add h1 h2)
      have h4 : e k+e (k+1)≤2*e k := by rw [two_mul]; exact add_le_add le_rfl hStep
      exact (not_lt_of_ge (show 2*e k≤edist (F (N k θ) (θ,y)) (g y) from hy)) (h3.trans_le h4)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hN hm).trans ?_))
    rw [two_mul]
    exact add_le_add le_rfl hStep
  have hsum : ∑' k,κ θ (E k)≠∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hμ)
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    norm_num [e]
  have hAe := ae_eventually_notMem hsum
  filter_upwards [hAe] with y hy
  apply Tendsto.limUnder_eq
  apply EMetric.tendsto_nhds.2
  intro ε hε
  have hE : Tendsto (fun k => 2*e k) atTop (𝓝 0) := by
    simpa [e] using ENNReal.Tendsto.const_mul (a := (2:ℝ≥0∞)) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2:ℝ≥0∞)⁻¹<1)) (Or.inr (by norm_num))
  filter_upwards [hy, hE.eventually (gt_mem_nhds hε)] with k hk hεk
  exact (lt_of_not_ge hk).trans hεk

end IGBlueprint.Lib.N21_1Pair
#print axioms IGBlueprint.Lib.N21_1Pair.exists_measurable_kernel_limit
