import IGBlueprint.Lib.N4_3

set_option autoImplicit false
noncomputable section
open Set Filter Topology Finset
open scoped Classical

namespace IGBlueprint.Lib.N4_3

private theorem right_filter {ι : Type*} [Fintype ι] (X : ι → ℝ) (x : ℝ) :
    ∀ᶠ t in 𝓝[>] x, univ.filter (fun i => X i ≤ t) = univ.filter (fun i => X i ≤ x) := by
  have h : ∀ i, ∀ᶠ t in 𝓝[>] x, X i ≤ t ↔ X i ≤ x := by
    intro i
    rcases le_or_gt (X i) x with hi|hi
    · filter_upwards [self_mem_nhdsWithin] with t (ht : x < t)
      exact iff_of_true (hi.trans ht.le) hi
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hi)] with t ht
      exact iff_of_false (not_le.2 ht) (not_le.2 hi)
  filter_upwards [Filter.eventually_all.2 h] with t ht
  exact Finset.filter_congr fun i _ => ht i

private theorem left_filter {ι : Type*} [Fintype ι] (X : ι → ℝ) (x : ℝ) :
    ∀ᶠ t in 𝓝[<] x, univ.filter (fun i => X i ≤ t) = univ.filter (fun i => X i < x) := by
  have h : ∀ i, ∀ᶠ t in 𝓝[<] x, X i ≤ t ↔ X i < x := by
    intro i
    rcases lt_or_ge (X i) x with hi|hi
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hi)] with t (ht : X i < t)
      exact iff_of_true ht.le hi
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < x)
      exact iff_of_false (not_le.2 (ht.trans_le hi)) (not_lt.2 hi)
  filter_upwards [Filter.eventually_all.2 h] with t ht
  exact Finset.filter_congr fun i _ => ht i

theorem heights_right (w : Word) (k : ℝ) {x : ℝ} (hx : 0 < x) :
    limUnder (𝓝[>] x) (w.heights k) =
      lam k * (1 + ∑ i ∈ univ.filter (fun i => w.xR i ≤ x), w.ρR i) ∧
    limUnder (𝓝[<] x) (w.heights k) =
      lam k * (1 + ∑ i ∈ univ.filter (fun i => w.xR i < x), w.ρR i) := by
  constructor
  · refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [right_filter w.xR x, self_mem_nhdsWithin] with t he (ht : x < t)
    simp only [Word.heights, InteractingSLE.forceBoundaryData, ite_eq_right (not_lt.2 (hx.trans ht).le), he]
    <;> rfl
  · refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [left_filter w.xR x, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx)]
      with t he (ht : 0 < t)
    simp only [Word.heights, InteractingSLE.forceBoundaryData, ite_eq_right (not_lt.2 ht.le), he]
    <;> rfl

theorem heights_left (w : Word) (k : ℝ) {x : ℝ} (hx : x < 0) :
    limUnder (𝓝[>] x) (w.heights k) =
      -lam k * (1 + ∑ i ∈ univ.filter (fun i => x < w.xL i), w.ρL i) ∧
    limUnder (𝓝[<] x) (w.heights k) =
      -lam k * (1 + ∑ i ∈ univ.filter (fun i => x ≤ w.xL i), w.ρL i) := by
  constructor
  · refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [right_filter w.xL x, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)]
      with t he (ht : t < 0)
    have e : univ.filter (fun i => t < w.xL i) = univ.filter (fun i => x < w.xL i) := by
      apply Finset.filter_congr
      intro i _
      have hi := Finset.ext_iff.1 he i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi
      exact not_le.symm.trans ((not_congr hi).trans not_le)
    simp only [Word.heights, InteractingSLE.forceBoundaryData, ite_eq_left ht, e]
    <;> rfl
  · refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [left_filter w.xL x, self_mem_nhdsWithin] with t he (ht : t < x)
    have e : univ.filter (fun i => t < w.xL i) = univ.filter (fun i => x ≤ w.xL i) := by
      apply Finset.filter_congr
      intro i _
      have hi := Finset.ext_iff.1 he i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi
      exact not_le.symm.trans ((not_congr hi).trans not_lt)
    simp only [Word.heights, InteractingSLE.forceBoundaryData, ite_eq_left (ht.trans hx), e]
    <;> rfl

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
