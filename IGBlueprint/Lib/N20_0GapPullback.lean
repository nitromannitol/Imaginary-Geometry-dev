import IGBlueprint.Lib.GapContraction
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformConvergence

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

/-- A family of gap paths begun at times `-n`, read from any later cut. The first
coordinate is the same noise increment from that cut for all paths. -/
def GapPullbackFamily (q ρ μ : ℝ) (B : ℝ → ℝ) (X : ℕ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ s : ℝ, -(n : ℝ) ≤ s →
    GapEq q ρ μ (fun u : ℝ≥0 => B (s + u) - B s) (fun u : ℝ≥0 => X n (s + u))

/-- Common increments contract the angular distance between any two entrance
approximations after their later starting time. -/
theorem gapPullback_distance {q ρ μ : ℝ} (hρ : -2 ≤ ρ) {B : ℝ → ℝ} {X : ℕ → ℝ → ℝ}
    (hX : GapPullbackFamily q ρ μ B X) {m n : ℕ} {s t : ℝ}
    (hm : -(m : ℝ) ≤ s) (hn : -(n : ℝ) ≤ s) (hst : s ≤ t) :
    |X m t - X n t| ≤ Real.exp (-((ρ + 2) / 4) * (t - s)) * (2 * π) := by
  have hXm := hX m s hm
  have hXn := hX n s hn
  have h := GapContraction.gapContraction q ρ μ hρ _ _ _ hXm hXn 0 (t - s).toNNReal bot_le
  have hmt : X m (s + (0 : ℝ≥0)) ∈ Icc 0 (2 * π) := hXm.2.1
  have hnt : X n (s + (0 : ℝ≥0)) ∈ Icc 0 (2 * π) := hXn.2.1
  simp only [NNReal.coe_zero, add_zero] at hmt hnt
  have hx : |X m s - X n s| ≤ 2 * π := abs_le.2
    ⟨by linarith [hmt.1, hnt.2], by linarith [hnt.1, hmt.2]⟩
  have he : s + (t - s) = t := by ring
  have h' : |X m t - X n t| ≤ Real.exp (-((ρ + 2) / 4) * (t - s)) * |X m s - X n s| := by
    simpa only [he, NNReal.coe_zero, add_zero, Real.coe_toNNReal _ (sub_nonneg.2 hst), sub_zero]
      using h
  exact h'.trans (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)

/-- The gap pullback converges uniformly on each half-line bounded below. In
particular the real-time limit is continuous and preserves the sided-gap range. -/
theorem gapPullback_limit {q ρ μ : ℝ} (hρ : -2 < ρ) {B : ℝ → ℝ} {X : ℕ → ℝ → ℝ}
    (hX : GapPullbackFamily q ρ μ B X) :
    ∃ G : ℝ → ℝ, Continuous G ∧ (∀ t, G t ∈ Icc 0 (2 * π)) ∧
      ∀ s, TendstoUniformlyOn X G atTop (Ici s) := by
  let a : ℝ := (ρ + 2) / 4
  have ha : 0 < a := by dsimp [a]; linarith
  have hC (s : ℝ) : UniformCauchySeqOn X atTop (Ici s) := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    have hl : Tendsto (fun r : ℝ => Real.exp (-a * (s + r)) * (2 * π)) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp
        ((tendsto_atTop_add_const_left atTop s tendsto_id).const_mul_atTop_of_neg (neg_neg_of_pos ha))).mul_const (2 * π)
      simpa only [zero_mul, Function.comp_def, id_eq] using h
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hl.eventually (Iio_mem_nhds hε))
    obtain ⟨N, hN⟩ := exists_nat_ge (max R (-s))
    refine ⟨N, fun m hm n hn t ht => ?_⟩
    have hNs : -(N : ℝ) ≤ s := by linarith [(le_max_right R (-s)).trans hN]
    have hNm : (N : ℝ) ≤ m := Nat.cast_le.2 hm
    have hNn : (N : ℝ) ≤ n := Nat.cast_le.2 hn
    have h := gapPullback_distance hρ.le hX (show -(m : ℝ) ≤ -(N : ℝ) by linarith)
      (show -(n : ℝ) ≤ -(N : ℝ) by linarith) (hNs.trans ht)
    rw [Real.dist_eq]
    refine h.trans_lt ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)).trans_lt
      (hR N ((le_max_left R (-s)).trans hN)))
    have hst : s ≤ t := ht
    have hm' := mul_le_mul_of_nonpos_left (show s + (N : ℝ) ≤ t + N by linarith) (neg_nonpos.2 ha.le)
    simpa only [sub_neg_eq_add, a] using hm'
  have hseq (t : ℝ) : CauchySeq (fun n => X n t) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 (hC t) ε hε
    exact ⟨N, fun m hm n hn => hN m hm n hn t (mem_Ici.2 le_rfl)⟩
  choose G hG using fun t => cauchySeq_tendsto_of_complete (hseq t)
  have hU (s : ℝ) : TendstoUniformlyOn X G atTop (Ici s) :=
    (hC s).tendstoUniformlyOn_of_tendsto fun t _ => hG t
  have hshift (n : ℕ) : ContinuousOn (X n) (Ici (-(n : ℝ))) := by
    have hc := (hX n (-(n : ℝ)) le_rfl).1.comp
      (continuous_real_toNNReal.comp (continuous_id.add continuous_const) :
        Continuous (fun t : ℝ => (t + n).toNNReal))
    refine hc.continuousOn.congr fun t ht => ?_
    have ht' : -(n : ℝ) ≤ t := ht
    change X n t = X n (-(n : ℝ) + (↑(t + (n : ℝ)).toNNReal : ℝ))
    rw [Real.coe_toNNReal _ (by linarith only [ht'])]
    congr 1
    ring
  refine ⟨G, ?_, fun t => ?_, hU⟩
  · refine continuous_iff_continuousAt.2 fun t => ?_
    let s := t - 1
    obtain ⟨N, hN⟩ := exists_nat_ge (-s)
    have hOn : ContinuousOn G (Ici s) := (hU s).continuousOn
      (eventually_atTop.2 ⟨N, fun n hn => (hshift n).mono
        (Ici_subset_Ici.2 (by linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 hn]))⟩).frequently
    have hst : s < t := by dsimp [s]; linarith
    exact (hOn t (mem_Ici.2 hst.le)).continuousAt (Ici_mem_nhds hst)
  · obtain ⟨N, hN⟩ := exists_nat_ge (-t)
    refine isClosed_Icc.mem_of_tendsto (hG t) (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    have h : -(n : ℝ) ≤ t := by linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 hn]
    simpa only [NNReal.coe_zero, add_zero] using (hX n t h).2.1

end IGBlueprint.Lib.N20_0
