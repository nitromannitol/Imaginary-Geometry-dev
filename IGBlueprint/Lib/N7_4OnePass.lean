import IGBlueprint.Lib.N7_4ReversalBridge
import IGBlueprint.Lib.N7_4TwoWall
import IGBlueprint.Lib.N6_3Match

/-!
# Node 7.4, Module 8 (board draft): Raywise opening collar for `n5_3` at all `ordinary k` (`0 < k ≤ 4`)
# and `adjLaw` reversal from `n3_2` + `n7_1`

Strict standard-only module proving:
1. **`raywise_adjacent`**: every `Word.adjacent a b` is `Raywise`.
2. **`raywise_opening_collar_left`** & **`raywise_opening_collar_right`**:
   for EVERY `ordinary k` (INCLUDING `k = 4`!), every valid `p : Profile` with `p.endsOK`,
   and required side `s` with `0 < (p.wall s).bottom`:
   - there exists `r₀ > 0` below all nonzero marks of `p.actual k` such that `(p.actual k).heights k`
     agrees on `Ioo (-r₀) r₀ \ {0}` with the `Raywise` legal adjacent word
     `w_loc := Word.adjacent ((p.actual k).cum .left 0) ((p.actual k).cum .right 0)`,
   - the `2 * lp k`-shifted opening word `v_loc` is ALSO `Raywise` and legal,
   - `DiffBy k (2 * lp k) v_loc w_loc` (for `s = .left`) and `DiffBy k (2 * lp k) w_loc v_loc`
     (for `s = .right`) hold with `(2 * lp k) / lam k - 2 = avoid k`!
   Thus `IGBlueprint.n5_3` applies directly to `(v_loc, w_loc)` for ALL `ordinary k` (including
   `k = 4`, discharging `h4 : k = 4 → Raywise ... ∧ Raywise ...` unconditionally!).
3. **`adjLaw_reverse_ordinary`**: combines `n3_2` (for `k < 4`) and `n7_1` (for `k = 4`) to yield
   `reverseLaw (adjLaw k a b) = adjLaw k b a` for ALL `ordinary k` and `-2 < a, -2 < b`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

/-! ### `Raywise` property of adjacent words -/

theorem raywise_adjacent (a b : ℝ) : Raywise (Word.adjacent a b) := fun s r hr => by
  rw [N3_2.cum_adjacent_side a b s hr, N3_2.cum_adjacent_side a b s le_rfl]

theorem two_lp_div_lam_sub_two {k : ℝ} (hk : 0 < k) :
    2 * lp k / lam k - 2 = avoid k := by
  have hlam : 0 < lam k := N5_3.lam_pos hk
  rw [two_lp_eq_half_k_lam hk, mul_div_cancel_right₀ _ hlam.ne']
  rfl

/-! ### Positive opening collar below all nonzero marks of `p.actual k` -/

/-- Positive radius strictly below all nonzero step locations of both walls of `p`. -/
theorem exists_opening_radius {p : Profile} (hp : p.valid) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (s : Side) (i : (p.wall s).Idx), r₀ < (p.wall s).pos i := by
  let S : Finset ℝ :=
    (Finset.univ.image (p.wall .left).pos) ∪ (Finset.univ.image (p.wall .right).pos)
  by_cases hne : S.Nonempty
  · obtain ⟨m, hmS, hm_min⟩ := S.exists_min_image id hne
    have hm_pos : 0 < m := by
      simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hmS
      rcases hmS with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (hp.1 .left).2 i
      · exact (hp.1 .right).2 i
    refine ⟨m / 2, half_pos hm_pos, fun s i => ?_⟩
    have hiS : (p.wall s).pos i ∈ S := by
      cases s <;> simp [S]
    have hle : m ≤ (p.wall s).pos i := hm_min _ hiS
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun s i => ?_⟩
    have hiS : (p.wall s).pos i ∈ S := by cases s <;> simp [S]
    rw [hne] at hiS
    exact (Finset.notMem_empty _ hiS).elim

/-- Inside `(-r₀, r₀)`, the cumulative weights of `p.actual k` are constant and equal to their
values at `0`. -/
theorem actual_cum_eq_zero_on_collar {p : Profile} (hp : p.valid) (k : ℝ)
    {r₀ : ℝ} (hr₀ : ∀ (s : Side) (i : (p.wall s).Idx), r₀ < (p.wall s).pos i)
    (s : Side) {r : ℝ} (hr0 : 0 ≤ r) (hrr : r < r₀) :
    (p.actual k).cum s r = (p.actual k).cum s 0 := by
  by_cases hs : p.required s
  · rw [Profile.actual_cum_required hp k hs hr0, Profile.actual_cum_required hp k hs le_rfl,
      Wall.val_zero (hp.1 s)]
    unfold Wall.val
    have hsum : ∑ i : (p.wall s).Idx, (if (p.wall s).pos i ≤ r then (p.wall s).diff i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (hrr.trans (hr₀ s i)))
    rw [hsum, add_zero]
  · rw [Profile.actual_cum_free k hs hr0, Profile.actual_cum_free k hs le_rfl]

/-- Inside `(-r₀, r₀) \ {0}`, `(p.actual k).heights k` agrees identically with the `Raywise`
adjacent word `Word.adjacent ((p.actual k).cum .left 0) ((p.actual k).cum .right 0)`. -/
theorem actual_heights_eq_opening_on_collar {p : Profile} (hp : p.valid) (k : ℝ)
    {r₀ : ℝ} (hr₀ : ∀ (s : Side) (i : (p.wall s).Idx), r₀ < (p.wall s).pos i)
    {x : ℝ} (hx0 : x ≠ 0) (hxr : |x| < r₀) :
    (p.actual k).heights k x =
      (Word.adjacent ((p.actual k).cum .left 0) ((p.actual k).cum .right 0)).heights k x := by
  have ha_ord := Profile.wordFor_ordered hp k id
  have hx_nm : x ∉ (p.actual k).marks := by
    intro hm
    simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union, mem_range] at hm
    rcases hm with rfl | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact hx0 rfl
    · by_cases hL : p.required .left
      · have hmem : x ∈ ((p.actual k).left).map Prod.fst := by
          rw [← hi]; exact List.mem_map_of_mem (f := Prod.fst) (List.get_mem _ _)
        simp only [Profile.actual, Profile.wordFor, Profile.wallWeights, hL, ↓reduceIte,
          Wall.marks, Wall.change, List.map_cons, List.mem_cons, List.map_map, List.mem_map] at hmem
        rcases hmem with rfl | ⟨⟨pos, diff⟩, hstep_mem, rfl⟩
        · exact hx0 rfl
        · obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 hstep_mem
          have hpos_eq : pos = (p.wall .left).pos idx := by
            change pos = ((p.wall .left).steps.get idx).1; rw [hidx]
          have hpos_pos : 0 < (p.wall .left).pos idx := (hp.1 .left).2 idx
          dsimp only [Function.comp_apply] at hxr
          rw [show (Side.left.sign * pos : ℝ) = -pos by simp [Side.sign], abs_neg, hpos_eq, abs_of_pos hpos_pos] at hxr
          linarith [hr₀ .left idx]
      · have hmem : x ∈ ((p.actual k).left).map Prod.fst := by
          rw [← hi]; exact List.mem_map_of_mem (f := Prod.fst) (List.get_mem _ _)
        simp only [Profile.actual, Profile.wordFor, Profile.wallWeights, hL, ↓reduceIte,
          List.map_cons, List.map_nil, List.mem_singleton] at hmem
        exact hx0 hmem
    · by_cases hR : p.required .right
      · have hmem : x ∈ ((p.actual k).right).map Prod.fst := by
          rw [← hi]; exact List.mem_map_of_mem (f := Prod.fst) (List.get_mem _ _)
        simp only [Profile.actual, Profile.wordFor, Profile.wallWeights, hR, ↓reduceIte,
          Wall.marks, Wall.change, List.map_cons, List.mem_cons, List.map_map, List.mem_map] at hmem
        rcases hmem with rfl | ⟨⟨pos, diff⟩, hstep_mem, rfl⟩
        · exact hx0 rfl
        · obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 hstep_mem
          have hpos_eq : pos = (p.wall .right).pos idx := by
            change pos = ((p.wall .right).steps.get idx).1; rw [hidx]
          have hpos_pos : 0 < (p.wall .right).pos idx := (hp.1 .right).2 idx
          dsimp only [Function.comp_apply] at hxr
          rw [show (Side.right.sign * pos : ℝ) = pos by simp [Side.sign], hpos_eq, abs_of_pos hpos_pos] at hxr
          linarith [hr₀ .right idx]
      · have hmem : x ∈ ((p.actual k).right).map Prod.fst := by
          rw [← hi]; exact List.mem_map_of_mem (f := Prod.fst) (List.get_mem _ _)
        simp only [Profile.actual, Profile.wordFor, Profile.wallWeights, hR, ↓reduceIte,
          List.map_cons, List.map_nil, List.mem_singleton] at hmem
        exact hx0 hmem
  rw [N6_3Nest.adj_heights]
  by_cases hlt : x < 0
  · rw [if_pos hlt]
    have hhl := N5_3.heights_left ha_ord k hlt (fun i hi => hx_nm (Or.inr (Or.inl ⟨i, hi⟩)))
    change (p.wordFor k id).heights k x = _
    rw [hhl]
    change -lam k * (1 + (p.actual k).cum .left |x|) = _
    rw [actual_cum_eq_zero_on_collar hp k hr₀ .left (abs_nonneg x) hxr]
    simp [lam, InteractingSLE.sleLambda]
  · rw [if_neg hlt]
    have hhr := N5_3.heights_right ha_ord k (le_of_not_gt hlt)
    change (p.wordFor k id).heights k x = _
    rw [hhr, show x = |x| from (abs_of_nonneg (le_of_not_gt hlt)).symm]
    change lam k * (1 + (p.actual k).cum .right |x|) = _
    rw [actual_cum_eq_zero_on_collar hp k hr₀ .right (abs_nonneg x) hxr]
    simp [lam, InteractingSLE.sleLambda]

/-! ### `Raywise` two-angle opening pair for `IGBlueprint.n5_3` (all `ordinary k`, including `k = 4`) -/

/-- Left-side opening `Raywise` pair `(v_loc, w_loc)` for `n5_3` with height shift `d = 2 * lp k`:
`v_loc` has left weight `-2 + (p.wall .left).bottom` and right weight `(p.actual k).cum .right 0 + k/2`,
both `Raywise` and legal for every `ordinary k` (including `k = 4`!), with `d / lam k - 2 = avoid k`. -/
theorem raywise_opening_pair_left {k : ℝ} {p : Profile} (hk : ordinary k)
    (hp : p.valid) (he : p.endsOK) (hL : p.required .left) (hb : 0 < (p.wall .left).bottom) :
    let w_loc := Word.adjacent ((p.actual k).cum .left 0) ((p.actual k).cum .right 0)
    let v_loc := Word.adjacent (-2 + (p.wall .left).bottom) ((p.actual k).cum .right 0 + k / 2)
    w_loc.legal ∧ v_loc.legal ∧ Raywise w_loc ∧ Raywise v_loc ∧
    0 < 2 * lp k ∧ DiffBy k (2 * lp k) v_loc w_loc ∧ (2 * lp k) / lam k - 2 = avoid k := by
  intro w_loc v_loc
  have hL0 : -2 < (p.actual k).cum .left 0 := Profile.actual_cum_zero_gt_neg_two hk hp he .left
  have hR0 : -2 < (p.actual k).cum .right 0 := Profile.actual_cum_zero_gt_neg_two hk hp he .right
  have hw_leg : w_loc.legal := legal_adjacent hL0 hR0
  have hv_leg : v_loc.legal := legal_adjacent (by linarith) (by linarith [hk.1])
  have h2lp : 0 < 2 * lp k := by
    rw [two_lp_eq_half_k_lam hk.1]
    exact mul_pos (half_pos hk.1) (N5_3.lam_pos hk.1)
  have hdiff : DiffBy k (2 * lp k) v_loc w_loc := by
    intro x _
    rw [N6_3Nest.adj_heights, N6_3Nest.adj_heights,
      Profile.actual_cum_required hp k hL le_rfl, Wall.val_zero (hp.1 .left)]
    have hlam : lam k = π / √k := by simp [lam, InteractingSLE.sleLambda]
    have h2 : 2 * lp k = (k / 2) * (π / √k) := by rw [two_lp_eq_half_k_lam hk.1, hlam]
    rw [h2]
    unfold avoid
    split_ifs <;> ring
  exact ⟨hw_leg, hv_leg, raywise_adjacent _ _, raywise_adjacent _ _, h2lp, hdiff,
    two_lp_div_lam_sub_two hk.1⟩

/-- Right-side opening `Raywise` pair `(w_loc, v_loc)` for `n5_3` with height shift `d = 2 * lp k`. -/
theorem raywise_opening_pair_right {k : ℝ} {p : Profile} (hk : ordinary k)
    (hp : p.valid) (he : p.endsOK) (hR : p.required .right) (hb : 0 < (p.wall .right).bottom) :
    let w_loc := Word.adjacent ((p.actual k).cum .left 0) ((p.actual k).cum .right 0)
    let v_loc := Word.adjacent ((p.actual k).cum .left 0 + k / 2) (-2 + (p.wall .right).bottom)
    w_loc.legal ∧ v_loc.legal ∧ Raywise w_loc ∧ Raywise v_loc ∧
    0 < 2 * lp k ∧ DiffBy k (2 * lp k) w_loc v_loc ∧ (2 * lp k) / lam k - 2 = avoid k := by
  intro w_loc v_loc
  have hL0 : -2 < (p.actual k).cum .left 0 := Profile.actual_cum_zero_gt_neg_two hk hp he .left
  have hR0 : -2 < (p.actual k).cum .right 0 := Profile.actual_cum_zero_gt_neg_two hk hp he .right
  have hw_leg : w_loc.legal := legal_adjacent hL0 hR0
  have hv_leg : v_loc.legal := legal_adjacent (by linarith [hk.1]) (by linarith)
  have h2lp : 0 < 2 * lp k := by
    rw [two_lp_eq_half_k_lam hk.1]
    exact mul_pos (half_pos hk.1) (N5_3.lam_pos hk.1)
  have hdiff : DiffBy k (2 * lp k) w_loc v_loc := by
    intro x _
    rw [N6_3Nest.adj_heights, N6_3Nest.adj_heights,
      Profile.actual_cum_required hp k hR le_rfl, Wall.val_zero (hp.1 .right)]
    have hlam : lam k = π / √k := by simp [lam, InteractingSLE.sleLambda]
    have h2 : 2 * lp k = (k / 2) * (π / √k) := by rw [two_lp_eq_half_k_lam hk.1, hlam]
    rw [h2]
    unfold avoid
    split_ifs <;> ring
  exact ⟨hw_leg, hv_leg, raywise_adjacent _ _, raywise_adjacent _ _, h2lp, hdiff,
    two_lp_div_lam_sub_two hk.1⟩

/-! ### Uniform adjacent-word reversal for all `ordinary k` (`0 < k ≤ 4`) from `n3_2` + `n7_1` -/

theorem reverseLaw_adjLaw_of_n3_2_n7_1 {k a b : ℝ} (hk : ordinary k) (ha : -2 < a) (hb : -2 < b)
    (h32 : ∀ (q l r : ℝ), flowing q → -2 < l → -2 < r → AdjacentReversal q l r)
    (h71 : ∀ l r : ℝ, -2 < l → -2 < r → AdjacentReversal 4 l r) :
    reverseLaw (adjLaw k a b) = adjLaw k b a := by
  have hrev : (adjLaw k a b).map Curve.rev = inChart exchange (adjLaw k b a) := by
    rcases hk.2.lt_or_eq with hlt | rfl
    · exact (h32 k a b ⟨hk.1, hlt⟩ ha hb).1
    · exact (h71 a b ha hb).1
  have hreq : reverseLaw (adjLaw k a b) = inChart exchange ((adjLaw k a b).map Curve.rev) :=
    (Measure.map_map (N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).measurable
      N17_2Rev.continuous_rev.measurable).symm
  rw [hreq, hrev]
  have htr : ∀ᵐ c ∂adjLaw k b a, c.trace ⊆ closure half := ae_trace hk.1 (ordered_adj b a)
  have h1 := N17_2Comp.inChart_inChart (P := adjLaw k b a) htr N17_2Rev.continuous_exchange.continuousOn
    N17_2Rev.continuous_exchange.continuousOn mapsTo_exchange
  rw [h1]
  have hid : exchange ∘ exchange = id := funext exchange_exchange
  rw [hid]
  unfold inChart
  have hmap_id : (fun c : Curve => c.map id) = id := funext fun c => N1_1.map_id c
  rw [hmap_id, Measure.map_id]

end IGBlueprint.Lib.N7_4
