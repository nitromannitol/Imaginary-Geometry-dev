import IGBlueprint.Lib.N29_4ACWeightedSum

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open MathFin

/-- Quotient rule in predictable weighted-increment form. Only the two
finite-variation coordinates require a time density. -/
theorem ratio_increment_limit {M D H X θ : ℝ≥0 → ℝ} {d h : ℝ → ℝ}
    (hX : Continuous X) (hθ : Continuous θ) {s t : ℝ≥0} (hst : s ≤ t)
    (hd : IntervalIntegrable d volume s t) (hh : IntervalIntegrable h volume s t)
    (hD : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, u ≤ v → D v-D u = ∫ r in (u:ℝ)..(v:ℝ), d r)
    (hH : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, u ≤ v → H v-H u = ∫ r in (u:ℝ)..(v:ℝ), h r)
    (hrel : ∀ u ∈ Icc s t, D u*X u = M u+H u)
    (hinv : ∀ u ∈ Icc s t, θ u*D u = 1) :
    Tendsto (fun n : ℕ => ∑ k ∈ range n, θ (unifPartIcc s t n k)*
      (M (unifPartIcc s t n (k+1))-M (unifPartIcc s t n k))) atTop
      (𝓝 (X t-X s+(∫ r in (s:ℝ)..(t:ℝ), θ r.toNNReal*X r.toNNReal*d r) -
        ∫ r in (s:ℝ)..(t:ℝ), θ r.toNNReal*h r)) := by
  have h1 := tendsto_weighted_primitive_sum ((hθ.comp continuous_fst).mul (hX.comp continuous_snd)) hst hd
  have h2 := tendsto_weighted_primitive_sum (hθ.comp continuous_fst) hst hh
  apply ((tendsto_const_nhds.add h1).sub h2).congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  let π := unifPartIcc s t n
  have hπ : Monotone π := unifPartIcc_mono s t n
  have h0 : π 0 = s := unifPartIcc_zero s t n
  have hlast : π n = t := unifPartIcc_self hst hn
  have hmem (k : ℕ) (hk : k ≤ n) : π k ∈ Icc s t := ⟨h0 ▸ hπ (Nat.zero_le k),(hπ hk).trans_eq hlast⟩
  have hinc (k : ℕ) (hk : k < n) : θ (π k)*(M (π (k+1))-M (π k)) =
      X (π (k+1))-X (π k)+ θ (π k)*X (π (k+1))*(∫ r in (π k:ℝ)..(π (k+1):ℝ), d r) -
        θ (π k)*(∫ r in (π k:ℝ)..(π (k+1):ℝ), h r) := by
    rw [←hD _ (hmem k hk.le) _ (hmem (k+1) hk) (hπ (Nat.le_succ k)),
      ←hH _ (hmem k hk.le) _ (hmem (k+1) hk) (hπ (Nat.le_succ k))]
    have ha := hrel _ (hmem k hk.le)
    have hb := hrel _ (hmem (k+1) hk)
    have hc := hinv _ (hmem k hk.le)
    calc
      _ = θ (π k)*((D (π (k+1))*X (π (k+1))-H (π (k+1)))-(D (π k)*X (π k)-H (π k))) := by rw [ha,hb]; ring
      _ = (θ (π k)*D (π k))*(X (π (k+1))-X (π k))+
          θ (π k)*X (π (k+1))*(D (π (k+1))-D (π k))-θ (π k)*(H (π (k+1))-H (π k)) := by ring
      _ = _ := by rw [hc,one_mul]
  change X t-X s + (∑ k ∈ range n, θ (π k)*X (π (k+1))*(∫ r in (π k:ℝ)..(π (k+1):ℝ), d r)) -
    (∑ k ∈ range n, θ (π k)*(∫ r in (π k:ℝ)..(π (k+1):ℝ), h r)) = _
  rw [show (∑ k ∈ range n, θ (π k)*(M (π (k+1))-M (π k))) =
      ∑ k ∈ range n, (X (π (k+1))-X (π k)+θ (π k)*X (π (k+1))*(∫ r in (π k:ℝ)..(π (k+1):ℝ), d r)-
        θ (π k)*(∫ r in (π k:ℝ)..(π (k+1):ℝ), h r)) from sum_congr rfl (fun k hk => hinc k (mem_range.1 hk)),
    sum_sub_distrib,sum_add_distrib,sum_range_sub (fun k => X (π k)) n,h0,hlast]

end IGBlueprint.Lib.N29_4
