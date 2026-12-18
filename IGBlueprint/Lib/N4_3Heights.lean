import IGBlueprint.Lib.N4_3Filters

set_option autoImplicit false
noncomputable section
open Set Filter Topology Finset
open scoped Classical

namespace IGBlueprint.Lib.N4_3

theorem heights_right (w : Word) (k : ℝ) {x : ℝ} (hx : 0 < x) :
    limUnder (𝓝[>] x) (w.heights k) =
      lam k * (1 + ∑ i ∈ univ.filter (fun i => w.xR i ≤ x), w.ρR i) ∧
    limUnder (𝓝[<] x) (w.heights k) =
      lam k * (1 + ∑ i ∈ univ.filter (fun i => w.xR i < x), w.ρR i) := by
  exact ⟨Tendsto.limUnder_eq (tendsto_const_nhds.congr' (wall_right_inclusive w k hx.le)),
    Tendsto.limUnder_eq (tendsto_const_nhds.congr' (wall_right_exclusive w k hx))⟩

theorem heights_left (w : Word) (k : ℝ) {x : ℝ} (hx : x < 0) :
    limUnder (𝓝[>] x) (w.heights k) =
      -lam k * (1 + ∑ i ∈ univ.filter (fun i => x < w.xL i), w.ρL i) ∧
    limUnder (𝓝[<] x) (w.heights k) =
      -lam k * (1 + ∑ i ∈ univ.filter (fun i => x ≤ w.xL i), w.ρL i) := by
  exact ⟨Tendsto.limUnder_eq (tendsto_const_nhds.congr' (wall_left_exclusive w k hx)),
    Tendsto.limUnder_eq (tendsto_const_nhds.congr' (wall_left_inclusive w k hx.le))⟩

theorem positive_readings {k x : ℝ} (w : Word) (hk : 0 < k) (hx : 0 < x)
    (h : (∑ i ∈ univ.filter (fun i => w.xR i ≤ x), w.ρR i) ≤ k / 2 - 4 ∧
      k / 2 - 2 ≤ ∑ i ∈ univ.filter (fun i => w.xR i < x), w.ρR i) :
    avoid k ≤ -(limUnder (𝓝[>] x) (w.heights k) + if 0 < x then period k else 0) / lam k - 1 ∧
    avoid k ≤ (limUnder (𝓝[<] x) (w.heights k) - if x < 0 then period k else 0) / lam k - 1 := by
  obtain ⟨hp,hm⟩ := heights_right w k hx
  have hn := (lam_pos hk).ne'
  rw [hp,hm,ite_eq_left hx,ite_eq_right (not_lt.2 hx.le),sub_zero,neg_div,add_div,
    mul_div_cancel_left₀ _ hn,mul_div_cancel_left₀ _ hn,period_div_lam hk]
  unfold avoid
  constructor <;> linarith [h.1,h.2]

theorem negative_readings {k x : ℝ} (w : Word) (hk : 0 < k) (hx : x < 0)
    (h : (∑ i ∈ univ.filter (fun i => x ≤ w.xL i), w.ρL i) ≤ k / 2 - 4 ∧
      k / 2 - 2 ≤ ∑ i ∈ univ.filter (fun i => x < w.xL i), w.ρL i) :
    avoid k ≤ -(limUnder (𝓝[>] x) (w.heights k) + if 0 < x then period k else 0) / lam k - 1 ∧
    avoid k ≤ (limUnder (𝓝[<] x) (w.heights k) - if x < 0 then period k else 0) / lam k - 1 := by
  obtain ⟨hp,hm⟩ := heights_left w k hx
  have hn := (lam_pos hk).ne'
  rw [hp,hm,ite_eq_left hx,ite_eq_right (not_lt.2 hx.le),add_zero,neg_mul,neg_neg,neg_mul,sub_div,
    neg_div,mul_div_cancel_left₀ _ hn,mul_div_cancel_left₀ _ hn,period_div_lam hk]
  unfold avoid
  constructor <;> linarith [h.1,h.2]

end IGBlueprint.Lib.N4_3
