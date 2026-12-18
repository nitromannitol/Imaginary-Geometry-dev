import IGBlueprint.Lib.N21_1PairMarkedSubdivisionLaw
import Mathlib.Topology.ContinuousMap.Compact

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Summable expected consecutive differences imply almost sure
pointwise Cauchy convergence. -/
theorem ae_cauchy_of_summable_integral_dist {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {U : ℕ → Ω → E}
    (hi : ∀ n, Integrable (fun ω => U n ω-U (n+1) ω) P)
    (hs : Summable fun n => ∫ ω, ‖U n ω-U (n+1) ω‖ ∂P) :
    ∀ᵐ ω ∂P, CauchySeq (fun n => U n ω) := by
  let f (n : ℕ) (ω : Ω) := U n ω-U (n+1) ω
  have hm (n : ℕ) : AEMeasurable (fun ω => ‖f n ω‖ₑ) P := (hi n).1.enorm
  have he (n : ℕ) : ∫⁻ ω, ‖f n ω‖ₑ ∂P=‖∫ ω, ‖f n ω‖ ∂P‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hi n).norm,ENNReal.coe_nnreal_eq,coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg (f n ω))]
    simp only [coe_nnnorm]
  have hsum : (∑' n, ∫⁻ ω, ‖f n ω‖ₑ ∂P) ≠ ∞ := by
    rw [funext he]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)
  rw [← lintegral_tsum hm] at hsum
  have hfin := ae_lt_top' (AEMeasurable.tsum hm) hsum
  filter_upwards [hfin] with ω hω
  have hco : Summable (fun n => (‖f n ω‖₊ : ℝ)) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact hω.ne
  exact cauchySeq_of_summable_dist (by simpa only [coe_nnnorm,dist_eq_norm,f] using hco)

/-- A common modulus of continuity and pointwise Cauchy convergence
at a dense set force uniform Cauchy convergence on a compact interval
(or any compact metric space). -/
theorem continuousMap_cauchy_of_dense {E K I : Type*} [MetricSpace K] [CompactSpace K]
    [MetricSpace E] {d : I → K} (hd : DenseRange d) {f : ℕ → C(K,E)}
    (hmod : ∀ ε > (0:ℝ), ∃ δ > 0, ∀ n s t, dist s t<δ → dist (f n s) (f n t)<ε)
    (hC : ∀ i, CauchySeq (fun n => f n (d i))) : CauchySeq f := by
  classical
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨δ,hδ,hmodδ⟩ := hmod (ε/4) (by positivity)
  have hcover : (univ : Set K) ⊆ ⋃ i : I, Metric.ball (d i) δ := by
    intro x _
    obtain ⟨i,hi⟩ := hd.exists_dist_lt x hδ
    exact mem_iUnion.2 ⟨i,by simpa only [Metric.mem_ball,dist_comm] using hi⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover (fun i : I => Metric.ball (d i) δ)
    (fun _ => Metric.isOpen_ball) hcover
  have hN (i : I) := Metric.cauchySeq_iff.1 (hC i) (ε/4) (by positivity)
  choose N hN using hN
  refine ⟨S.sup N,fun n hn m hm => ?_⟩
  have hle : dist (f n) (f m) ≤ 3*ε/4 := (ContinuousMap.dist_le (by positivity)).2 fun x => by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.1 (hS (mem_univ x))
    have hn' := (Finset.le_sup hi : N i ≤ S.sup N).trans hn
    have hm' := (Finset.le_sup hi : N i ≤ S.sup N).trans hm
    have h1 := hmodδ n x (d i) hx
    have h2 := hN i n hn' m hm'
    have h3 := hmodδ m x (d i) hx
    have ht := dist_triangle (f n x) (f n (d i)) (f m x)
    have ht' := dist_triangle (f n (d i)) (f m (d i)) (f m x)
    rw [dist_comm (f m (d i)) (f m x)] at ht'
    linarith
  exact hle.trans_lt (by linarith)

end IGBlueprint.Lib.N21_1Pair
