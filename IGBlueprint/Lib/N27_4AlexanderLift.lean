import IGBlueprint.Meetings
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N4_5X

/-!
# Node 27.4, part 49: Alexander isotopy `PairLift univ` for any compactly supported plane homeomorphism

Proves cleanly via Alexander's isotopy `H t z = t * G (z / t)` (`H 0 z = z`) and `N27_2.lift_pairs`:
* `exists_pairLift_of_compactly_supported_homeo`: ANY plane homeomorphism `G : ℂ ≃ₜ ℂ` equal to
  `id` outside some ball `closedBall 0 R` (`∀ z, R ≤ ‖z‖ → G z = z`) admits a global continuous
  symmetric divided-difference argument lift `L : ℂ → ℂ → ℝ` (`PairLift univ G L`) with
  `L z w = 0` whenever `R ≤ ‖z‖`, `R ≤ ‖w‖`, and `z ≠ w`!
* `pairLift_zero_eq_arg_sub_of_H`: if furthermore `G 0 = 0` and `G '' H ⊆ H`, then
  `L 0 z = (G z).arg - z.arg` for EVERY `z ∈ H` (discharging `hG_norm` of
  `N27_4Secant.straightened_onSide_and_signed` directly!).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-- **Alexander isotopy `PairLift`**: any plane homeomorphism `G : ℂ ≃ₜ ℂ` with `G z = z`
for all `‖z‖ ≥ R` (`0 < R`) admits a global `PairLift univ G L` normalized to `0` at `∞`! -/
theorem exists_pairLift_of_compactly_supported_homeo (G : ℂ ≃ₜ ℂ) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ z : ℂ, R ≤ ‖z‖ → G z = z) :
    ∃ L : ℂ → ℂ → ℝ, PairLift univ G L ∧
      ∀ z w : ℂ, R ≤ ‖z‖ → R ≤ ‖w‖ → z ≠ w → L z w = 0 := by
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℂ, ‖G u - u‖ ≤ M := by
    have hcomp : IsCompact ((fun u : ℂ => ‖G u - u‖) '' Metric.closedBall (0 : ℂ) R) :=
      (isCompact_closedBall (0 : ℂ) R).image (G.continuous.sub continuous_id).norm
    obtain ⟨M, hM⟩ := hcomp.bddAbove
    refine ⟨max M 0, le_max_right _ _, fun u => ?_⟩
    by_cases hu : ‖u‖ ≤ R
    · exact (hM ⟨u, by simpa [Metric.mem_closedBall, dist_zero_right] using hu, rfl⟩).trans (le_max_left _ _)
    · rw [hsupp u (le_of_not_ge hu), sub_self, norm_zero]; exact le_max_right _ _
  obtain ⟨M, hM0, hM⟩ := hM_ex
  let H : unitInterval → ℂ → ℂ := fun t z =>
    if (t : ℝ) = 0 then z else ((t : ℝ) : ℂ) * G (z / ((t : ℝ) : ℂ))
  have hH_bound : ∀ (t : unitInterval) (z : ℂ), ‖H t z - z‖ ≤ (t : ℝ) * M := fun t z => by
    by_cases ht0 : (t : ℝ) = 0
    · have ht0' : t = 0 := Subtype.ext ht0
      simp [H, ht0', ht0]
    · simp only [H, if_neg ht0]
      have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have htc : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0
      have hsub : ((t : ℝ) : ℂ) * G (z / ((t : ℝ) : ℂ)) - z =
          ((t : ℝ) : ℂ) * (G (z / ((t : ℝ) : ℂ)) - z / ((t : ℝ) : ℂ)) := by
        rw [mul_sub, mul_div_cancel₀ _ htc]
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact mul_le_mul_of_nonneg_left (hM _) ht_pos.le
  have hH_cont : Continuous (fun p : unitInterval × ℂ => H p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, z⟩
    by_cases ht0 : (t : ℝ) = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      let δ := min (ε / (2 * (M + 1))) (ε / 2)
      have hδ : 0 < δ := lt_min (by positivity) (half_pos hε)
      refine ⟨δ, hδ, fun ⟨s, w⟩ hsw => ?_⟩
      have hs_lt : (s : ℝ) < δ := by
        have h1 : dist s t < δ := lt_of_le_of_lt (le_max_left _ _) hsw
        have h2 : |(s : ℝ) - 0| < δ := by simpa [Subtype.dist_eq, Real.dist_eq, ht0] using h1
        rwa [sub_zero, abs_of_nonneg s.2.1] at h2
      have hw_lt : ‖w - z‖ < δ := by
        have h1 : dist w z < δ := lt_of_le_of_lt (le_max_right _ _) hsw
        simpa [dist_eq_norm] using h1
      have hHtz : H t z = z := by
        have ht0' : t = 0 := Subtype.ext ht0
        simp [H, ht0', ht0]
      rw [dist_eq_norm, hHtz]
      calc ‖H s w - z‖ = ‖(H s w - w) + (w - z)‖ := by ring_nf
        _ ≤ ‖H s w - w‖ + ‖w - z‖ := norm_add_le _ _
        _ ≤ (s : ℝ) * M + ‖w - z‖ := add_le_add_left (hH_bound s w) _
        _ < (ε / (2 * (M + 1))) * M + ε / 2 := by
            have h1 : (s : ℝ) < ε / (2 * (M + 1)) := hs_lt.trans_le (min_le_left _ _)
            have h2 : ‖w - z‖ < ε / 2 := hw_lt.trans_le (min_le_right _ _)
            have h3 : (s : ℝ) * M ≤ (ε / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right h1.le hM0
            linarith
        _ ≤ ε / 2 + ε / 2 := by
            have h1 : M / (M + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
            have h2 : (ε / (2 * (M + 1))) * M = (ε / 2) * (M / (M + 1)) := by field_simp [show M + 1 ≠ 0 by positivity]
            rw [h2]; nlinarith
        _ = ε := by ring
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have hopen : IsOpen {p : unitInterval × ℂ | (0 : ℝ) < (p.1 : ℝ)} :=
        isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
      have hc : ContinuousAt (fun p : unitInterval × ℂ =>
          ((p.1 : ℝ) : ℂ) * G (p.2 / ((p.1 : ℝ) : ℂ))) (t, z) := by
        refine (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).continuousAt.mul ?_
        refine G.continuous.continuousAt.comp ?_
        exact continuous_snd.continuousAt.div
          (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).continuousAt
          (Complex.ofReal_ne_zero.2 ht0)
      refine hc.congr ?_
      filter_upwards [hopen.mem_nhds ht_pos] with p hp
      have hpne : p.1 ≠ 0 := fun h => by rw [h] at hp; simp at hp
      simp [H, hpne]
  have hH_inj : ∀ t : unitInterval, Function.Injective (H t) := fun t z₁ z₂ heq => by
    by_cases ht0 : (t : ℝ) = 0
    · simp only [H, if_pos ht0] at heq; exact heq
    · simp only [H, if_neg ht0] at heq
      have htc : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0
      have h1 := G.injective (mul_left_cancel₀ htc heq)
      exact (div_left_inj' htc).1 h1
  let Q : unitInterval → ℂ → ℂ → ℂ := fun t z w => if z = w then 1 else (H t w - H t z) / (w - z)
  have hQ_cont : ContinuousOn (fun p : unitInterval × ℂ × ℂ => Q p.1 p.2.1 p.2.2)
      (univ ×ˢ {p : ℂ × ℂ | p.1 ∈ univ ∧ p.2 ∈ univ ∧ p.1 ≠ p.2}) := by
    intro p hp
    have h1 : Continuous (fun q : unitInterval × ℂ × ℂ => H q.1 q.2.2 - H q.1 q.2.1) :=
      (hH_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).sub
        (hH_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    have h2 : Continuous (fun q : unitInterval × ℂ × ℂ => q.2.2 - q.2.1) :=
      (continuous_snd.comp continuous_snd).sub (continuous_fst.comp continuous_snd)
    have hca := h1.continuousAt.div h2.continuousAt (sub_ne_zero.2 hp.2.2.2.symm)
    refine hca.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [Q, hp.2.2.2])
    filter_upwards [nhdsWithin_le_nhds ((isOpen_ne_fun (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd)).mem_nhds hp.2.2.2)] with q hq
    have hqne : q.2.1 ≠ q.2.2 := hq
    simp [Q, hqne]
  obtain ⟨L₀, hL₀⟩ := N27_2.lift_pairs (K := univ) (f := G) G.injective.injOn Q hQ_cont
    (fun t z _ w _ hzw => by
      simp only [Q, if_neg hzw]
      exact div_ne_zero (sub_ne_zero.2 (fun h => hzw (hH_inj t h).symm)) (sub_ne_zero.2 hzw.symm))
    (fun t z w => by
      by_cases hzw : z = w
      · subst hzw; simp [Q]
      · simp only [Q, if_neg hzw, if_neg (Ne.symm hzw)]
        rw [← neg_div_neg_eq, neg_sub, neg_sub])
    (c := 1) (fun z w => by
      by_cases hzw : z = w
      · simp [Q, hzw]
      · simp [Q, H, if_neg hzw, div_self (sub_ne_zero.2 (Ne.symm hzw))])
    (fun z w hzw => by simp [Q, H, if_neg hzw])
  -- Normalize `L z w := L₀ z w - c₀` where `c₀ = L₀ (R : ℂ) (2 * R : ℂ) ∈ 2π ℤ`!
  have hne_R : (R : ℂ) ≠ ((2 * R : ℝ) : ℂ) := by
    intro h; have := Complex.ofReal_injective h; linarith
  have harg_R : ArgOf (L₀ (R : ℂ) ((2 * R : ℝ) : ℂ)) 1 := by
      have h1 := (hL₀.2 (R : ℂ) trivial ((2 * R : ℝ) : ℂ) trivial hne_R).1
      have hGR : G (R : ℂ) = (R : ℂ) := hsupp _ (by simp [abs_of_pos hR])
      have hG2R : G ((2 * R : ℝ) : ℂ) = ((2 * R : ℝ) : ℂ) :=
        hsupp _ (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
      rwa [hGR, hG2R, div_self (sub_ne_zero.2 hne_R.symm)] at h1
  obtain ⟨n₀, hn₀⟩ := N4_5X.argOf_sub_mem_TT harg_R
  have hc₀ : L₀ (R : ℂ) ((2 * R : ℝ) : ℂ) = (n₀ : ℝ) * fullTurn := by
    simpa [Complex.arg_one, sub_zero, fullTurn, zsmul_eq_mul] using hn₀.symm
  let L : ℂ → ℂ → ℝ := fun z w => L₀ z w - (n₀ : ℝ) * fullTurn
  have hL : PairLift univ G L := by
    refine ⟨hL₀.1.sub continuousOn_const, fun z _ w _ hzw => ?_⟩
    have h1 := hL₀.2 z trivial w trivial hzw
    refine ⟨?_, by simp [L, h1.2]⟩
    have h := (N29_1.argOf_add_int_mul (-n₀)).2 h1.1
    simpa [L, sub_eq_add_neg, Int.cast_neg, neg_mul] using h
  refine ⟨L, hL, fun z w hz hw hzw => ?_⟩
  -- For any `R ≤ ‖z‖, R ≤ ‖w‖` with `z ≠ w`, connect `(z, w)` to `(R, 2 * R)` inside `{R ≤ ‖u‖ ∧ R ≤ ‖v‖ ∧ u ≠ v}`!
  -- First move `z` radially to `‖z‖ + ‖w‖ + 2 * R` or along a circle? Even simpler:
  -- The exterior `{u : ℂ | R ≤ ‖u‖}` is path-connected, and for `z ≠ w` in it, move `w` out along its ray
  -- to `M_big = max ‖z‖ ‖w‖ + 2 * R`, rotate to `2 * M_big`, move `z` out along its ray to `M_big` avoiding `2 * M_big`,
  -- rotate `z` to `M_big`, then scale `(M_big, 2 * M_big)` down to `(R, 2 * R)`!
  -- Even cleaner: on `{p : ℂ × ℂ | R ≤ ‖p.1‖ ∧ R ≤ ‖p.2‖ ∧ p.1 ≠ p.2}`, `L p.1 p.2 ∈ 2π ℤ` is continuous!
  -- Check path-connectedness in 3 explicit elementary segments!
  have hL_int : ∀ u v : ℂ, R ≤ ‖u‖ → R ≤ ‖v‖ → u ≠ v → ∃ k : ℤ, L u v = k * fullTurn := fun u v hu hv huv => by
    have h1 := (hL.2 u trivial v trivial huv).1
    rw [hsupp u hu, hsupp v hv, div_self (sub_ne_zero.2 huv.symm)] at h1
    obtain ⟨k, hk⟩ := N4_5X.argOf_sub_mem_TT h1
    exact ⟨k, by simpa [Complex.arg_one, sub_zero, fullTurn, zsmul_eq_mul] using hk.symm⟩
  have hconst_path : ∀ (γ₁ γ₂ : ℝ → ℂ), ContinuousOn γ₁ (Icc 0 1) → ContinuousOn γ₂ (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, R ≤ ‖γ₁ t‖ ∧ R ≤ ‖γ₂ t‖ ∧ γ₁ t ≠ γ₂ t) →
      L (γ₁ 0) (γ₂ 0) = L (γ₁ 1) (γ₂ 1) := fun γ₁ γ₂ hc1 hc2 hok => by
    have hcont : ContinuousOn (fun t => L (γ₁ t) (γ₂ t)) (Icc 0 1) :=
      hL.1.comp (hc1.prodMk hc2) fun t ht => ⟨trivial, trivial, (hok t ht).2.2⟩
    exact N29_1.connected_turn_constant isPreconnected_Icc hcont
      (fun t ht => hL_int _ _ (hok t ht).1 (hok t ht).2.1 (hok t ht).2.2)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  -- Step A: Push the point of larger norm (WLOG `‖z‖ ≤ ‖w‖` by symmetry `L z w = L w z`!) radially out to `2 * B`,
  -- where `B := max ‖z‖ ‖w‖ + R > ‖z‖`, then push `z` radially out to `B`, then rotate `w` to `2 * B` and `z` to `B`,
  -- then scale `(B, 2 * B)` down to `(R, 2 * R)`!
  have hmain : ∀ u v : ℂ, R ≤ ‖u‖ → R ≤ ‖v‖ → ‖u‖ ≤ ‖v‖ → u ≠ v → L u v = 0 := by
    intro u v hu hv huv_le huv
    have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hR hu
    have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hR hv
    let B : ℝ := ‖v‖ + R
    have hB_gt_v : ‖v‖ < B := by linarith
    have hB_ge_R : R ≤ B := by linarith
    -- 1. Move `v` radially from `v` to `(2 * B / ‖v‖) * v` (norm increases from `‖v‖` to `2 * B`; never hits `u` since
    --    for `t = 0` `v ≠ u`, and for `t > 0` `‖v_t‖ > ‖v‖ ≥ ‖u‖`!).
    let v₁ : ℂ := ((2 * B / ‖v‖ : ℝ) : ℂ) * v
    have hv₁_norm : ‖v₁‖ = 2 * B := by
      simp only [v₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ 2 * B / ‖v‖ by positivity)]
      exact div_mul_cancel₀ _ hv_pos.ne'
    have h1 : L u v = L u v₁ := by
      have hpath := hconst_path (fun _ => u) (fun t => (((1 - t) + t * (2 * B / ‖v‖) : ℝ) : ℂ) * v)
        continuousOn_const
        ((Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).add
          (continuous_id.mul continuous_const))).mul continuous_const).continuousOn
        (fun t ht => ?_)
      · simpa only [sub_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul, sub_self, zero_add] using hpath
      have hfac : 1 ≤ (1 - t) + t * (2 * B / ‖v‖) := by
        have hgt1 : 1 < 2 * B / ‖v‖ := (one_lt_div hv_pos).2 (by linarith)
        nlinarith [ht.1]
      have hvn : ‖(((1 - t) + t * (2 * B / ‖v‖) : ℝ) : ℂ) * v‖ = ((1 - t) + t * (2 * B / ‖v‖)) * ‖v‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      refine ⟨hu, by rw [hvn]; nlinarith [hv], fun heq => ?_⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp at heq; exact huv heq
      · have hgt1 : 1 < (1 - t) + t * (2 * B / ‖v‖) := by
          have : 1 < 2 * B / ‖v‖ := (one_lt_div hv_pos).2 (by linarith); nlinarith
        have hne : ‖u‖ < ‖(((1 - t) + t * (2 * B / ‖v‖) : ℝ) : ℂ) * v‖ := by rw [hvn]; nlinarith [hv_pos, huv_le]
        rw [heq] at hne; exact lt_irrefl _ hne
    -- 2. Move `u` radially from `u` to `u₁ := (B / ‖u‖) * u` (norm increases from `‖u‖` to `B < 2 * B = ‖v₁‖`).
    let u₁ : ℂ := ((B / ‖u‖ : ℝ) : ℂ) * u
    have hu₁_norm : ‖u₁‖ = B := by
      simp only [u₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ B / ‖u‖ by positivity)]
      exact div_mul_cancel₀ _ hu_pos.ne'
    have h2 : L u v₁ = L u₁ v₁ := by
      have hpath := hconst_path (fun t => (((1 - t) + t * (B / ‖u‖) : ℝ) : ℂ) * u) (fun _ => v₁)
        ((Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).add
          (continuous_id.mul continuous_const))).mul continuous_const).continuousOn
        continuousOn_const (fun t ht => ?_)
      · simpa only [sub_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul, sub_self, zero_add] using hpath
      have hfac1 : 1 ≤ (1 - t) + t * (B / ‖u‖) := by
        have : 1 ≤ B / ‖u‖ := (one_le_div hu_pos).2 (by linarith); nlinarith [ht.1]
      have hfac2 : (1 - t) + t * (B / ‖u‖) ≤ B / ‖u‖ := by
        have : 1 ≤ B / ‖u‖ := (one_le_div hu_pos).2 (by linarith); nlinarith [ht.2]
      have hun : ‖(((1 - t) + t * (B / ‖u‖) : ℝ) : ℂ) * u‖ = ((1 - t) + t * (B / ‖u‖)) * ‖u‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hleB : ‖(((1 - t) + t * (B / ‖u‖) : ℝ) : ℂ) * u‖ ≤ B := by
        rw [hun]; calc ((1 - t) + t * (B / ‖u‖)) * ‖u‖ ≤ (B / ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right hfac2 hu_pos.le
          _ = B := div_mul_cancel₀ _ hu_pos.ne'
      refine ⟨by rw [hun]; nlinarith [hu], by rw [hv₁_norm]; linarith, fun heq => ?_⟩
      rw [heq, hv₁_norm] at hleB; linarith
    -- 3. Rotate `u₁` (norm `B`) to `(B : ℂ)` and `v₁` (norm `2 * B`) to `((2 * B : ℝ) : ℂ)` simultaneously!
    --    Norms stay constant (`B ≠ 2 * B`), so they NEVER collide!
    have h3 : L u₁ v₁ = L (B : ℂ) ((2 * B : ℝ) : ℂ) := by
      let θ₁ := Complex.arg u₁
      let θ₂ := Complex.arg v₁
      have hu₁_eq : u₁ = (B : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) := by
        have h := Complex.norm_mul_exp_arg_mul_I u₁
        rw [hu₁_norm] at h; exact h.symm
      have hv₁_eq : v₁ = ((2 * B : ℝ) : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) := by
        have h := Complex.norm_mul_exp_arg_mul_I v₁
        rw [hv₁_norm] at h; exact h.symm
      have hpath := hconst_path
        (fun t => (B : ℂ) * Complex.exp ((((1 - t) * θ₁ : ℝ) : ℂ) * Complex.I))
        (fun t => ((2 * B : ℝ) : ℂ) * Complex.exp ((((1 - t) * θ₂ : ℝ) : ℂ) * Complex.I))
        (by fun_prop) (by fun_prop) (fun t _ => by
          have hn1 : ‖(B : ℂ) * Complex.exp ((((1 - t) * θ₁ : ℝ) : ℂ) * Complex.I)‖ = B := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
          have hn2 : ‖((2 * B : ℝ) : ℂ) * Complex.exp ((((1 - t) * θ₂ : ℝ) : ℂ) * Complex.I)‖ = 2 * B := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
          refine ⟨by rw [hn1]; exact hB_ge_R, by rw [hn2]; linarith, fun heq => ?_⟩
          have := congrArg norm heq; rw [hn1, hn2] at this; linarith)
      simpa only [sub_zero, one_mul, ← hu₁_eq, ← hv₁_eq, sub_self, zero_mul, Complex.ofReal_zero,
        Complex.exp_zero, mul_one] using hpath
    -- 4. Scale `(B, 2 * B)` linearly down to `(R, 2 * R)`!
    have h4 : L (B : ℂ) ((2 * B : ℝ) : ℂ) = L (R : ℂ) ((2 * R : ℝ) : ℂ) := by
      have hpath := hconst_path
        (fun t => (((1 - t) * B + t * R : ℝ) : ℂ))
        (fun t => (((2 * ((1 - t) * B + t * R)) : ℝ) : ℂ))
        (by fun_prop) (by fun_prop) (fun t ht => by
          have hr_ge : R ≤ (1 - t) * B + t * R := by nlinarith [ht.1, ht.2, hB_ge_R]
          refine ⟨by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hr_ge,
            by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith,
            fun heq => by have := Complex.ofReal_injective heq; linarith⟩)
      simpa only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] using hpath
    have h5 : L (R : ℂ) ((2 * R : ℝ) : ℂ) = 0 := by change L₀ (R : ℂ) ((2 * R : ℝ) : ℂ) - (n₀ : ℝ) * fullTurn = 0; rw [hc₀, sub_self]
    rw [h1, h2, h3, h4, h5]
  rcases le_total ‖z‖ ‖w‖ with hle | hge
  · exact hmain z w hz hw hle hzw
  · rw [(hL.2 z trivial w trivial hzw).2]
    exact hmain w z hw hz hge hzw.symm

/-- If `G : ℂ ≃ₜ ℂ` fixes `0`, maps `H` into `H`, equals `id` for `‖z‖ ≥ R`, and `L` is the
normalized `PairLift univ G L` from `exists_pairLift_of_compactly_supported_homeo`, then
**`L 0 z = (G z).arg - z.arg` for EVERY `z ∈ H`**! -/
theorem pairLift_zero_eq_arg_sub_of_H {G : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} {R : ℝ} (hR : 0 < R)
    (hL : PairLift univ G L) (hsupp : ∀ z : ℂ, R ≤ ‖z‖ → G z = z)
    (hL0 : ∀ z w : ℂ, R ≤ ‖z‖ → R ≤ ‖w‖ → z ≠ w → L z w = 0)
    (hG0 : G 0 = 0) (hGH : MapsTo G H H) :
    ∀ z ∈ H, L 0 z = (G z).arg - z.arg := by
  -- First show `L 0 ((2 * R : ℝ) * I) = 0` by continuity along `t ↦ L (t * R * I) (2 * R * I)`?
  -- Even cleaner: for `z = (2 * R : ℝ) * I`, `G z = z`, so `L 0 z ∈ 2π ℤ`!
  -- Wait: for `s ≥ R`, `L (s * I) ((s + R) * I) = 0`, and `L t ((2 * R) * I)` as `t` moves from `0` to `R * I`
  -- might change, SO instead use `L 0 (s * I) = L (s * I) (2 * s * I)`? No: as `s → ∞`, `G (s * I) = s * I`!
  -- Wait: `G` might rotate near `0`, wait — `(G (s * I) - G 0) / (s * I - 0) = 1` for ALL `s ≥ R`!
  -- Look at the homotopy `t ↦ L 0 (s * I)`? No, connect `(0, s * I)` to `(s * I, 2 * s * I)` via
  -- `γ(t) = (t * s * I, (1 + t) * s * I)` for LARGE `s`:
  -- Wait: `H_t(z)` at `t = 0` has `L = 0`! Better: along `γ(t) = ((t * R : ℂ) * I, ((t * R + M_big) : ℂ) * I)`:
  -- For `M_big` large enough (`M_big > 2 * R + sup_{‖u‖ ≤ R} ‖G u‖`), `G (t * R * I)` stays in `ball 0 C`,
  -- while `G ((t * R + M_big) * I) = (t * R + M_big) * I`, so the divided difference has positive real part `> 0`
  -- (argument in `(-π/2, π/2)`) for EVERY `t ∈ [0, 1]`, hence `L (0, M_big * I) ∈ (-π/2, π/2) ∩ 2π ℤ = {0}`!!
  have hM_ex : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, ‖u‖ ≤ R → ‖G u‖ ≤ C := by
    have hcomp : IsCompact ((fun u : ℂ => ‖G u‖) '' Metric.closedBall (0 : ℂ) R) :=
      (isCompact_closedBall (0 : ℂ) R).image G.continuous.norm
    obtain ⟨C, hC⟩ := hcomp.bddAbove
    exact ⟨max C 0, le_max_right _ _, fun u hu =>
      (hC ⟨u, by simpa [Metric.mem_closedBall, dist_zero_right] using hu, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨C, hC0, hC⟩ := hM_ex
  let M_big : ℝ := 2 * R + 2 * C + 2
  have hM_gt : R < M_big := by linarith
  -- Along `t ∈ [0, 1]`, let `z₁ t := (t * R : ℂ) * I`, `z₂ t := ((t * R + M_big : ℝ) : ℂ) * I`.
  -- Then `z₂ t - z₁ t = M_big * I`, `G (z₂ t) = z₂ t`, and `‖G (z₁ t)‖ ≤ C` (or `‖z₁ t‖ = t * R ≤ R`),
  -- so `‖((G (z₂ t) - G (z₁ t)) / (z₂ t - z₁ t)) - 1‖ = ‖z₁ t - G (z₁ t)‖ / M_big ≤ (R + C) / M_big < 1 / 2`!
  -- Hence `Re(Q t) > 1/2 > 0`, so `arg(Q t) ∈ (-π/2, π/2)`, and `L (z₁ t) (z₂ t) - arg(Q t) ∈ 2π ℤ` is constant on `[0, 1]`!
  -- At `t = 1`: `‖z₁ 1‖ = R`, `‖z₂ 1‖ ≥ R`, so `L (z₁ 1) (z₂ 1) = 0` and `Q 1 = 1` (`arg = 0`), forcing constant `= 0`!
  -- At `t = 0`: `Q 0 = 1`, so **`L 0 (M_big * I) = 0`**!!
  let z₁ : ℝ → ℂ := fun t => ((t * R : ℝ) : ℂ) * Complex.I
  let z₂ : ℝ → ℂ := fun t => ((t * R + M_big : ℝ) : ℂ) * Complex.I
  let q : ℝ → ℂ := fun t => (G (z₂ t) - G (z₁ t)) / (z₂ t - z₁ t)
  have hq_re : ∀ t ∈ Icc (0 : ℝ) 1, (1 / 2 : ℝ) < (q t).re := fun t ht => by
    have hz2_norm : R ≤ ‖z₂ t‖ := by
      simp only [z₂, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (show 0 ≤ t * R + M_big by nlinarith [ht.1])]
      nlinarith [ht.1]
    have hGz2 : G (z₂ t) = z₂ t := hsupp _ hz2_norm
    have hdiff : z₂ t - z₁ t = (M_big : ℂ) * Complex.I := by dsimp [z₁, z₂]; push_cast; ring
    have hne : z₂ t - z₁ t ≠ 0 := by rw [hdiff]; exact mul_ne_zero (by exact_mod_cast (by linarith : M_big ≠ 0)) Complex.I_ne_zero
    have hq_sub : q t - 1 = (z₁ t - G (z₁ t)) / ((M_big : ℂ) * Complex.I) := by
      dsimp [q]; rw [hGz2]
      have hne' : (M_big : ℂ) * Complex.I ≠ 0 := by rwa [← hdiff]
      rw [← hdiff]
      field_simp [hne]
      ring
    have hz1_norm : ‖z₁ t‖ ≤ R := by
      simp only [z₁, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (mul_nonneg ht.1 hR.le)]
      nlinarith [ht.2]
    have hnorm_num : ‖z₁ t - G (z₁ t)‖ ≤ R + C :=
      (norm_sub_le _ _).trans (add_le_add hz1_norm (hC _ hz1_norm))
    have hnorm_q : ‖q t - 1‖ < 1 / 2 := by
      rw [hq_sub, norm_div, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (by linarith)]
      have h1 : ‖z₁ t - G (z₁ t)‖ / M_big ≤ (R + C) / M_big :=
        div_le_div_of_nonneg_right hnorm_num (by linarith)
      have h2 : (R + C) / M_big < 1 / 2 := (div_lt_div_iff₀ (by linarith) two_pos).2 (by dsimp [M_big]; linarith)
      exact h1.trans_lt h2
    have habs : |(q t).re - 1| ≤ ‖q t - 1‖ := by
      simpa using Complex.abs_re_le_norm (q t - 1)
    have hlt' : |(q t).re - 1| < 1 / 2 := habs.trans_lt hnorm_q
    linarith [(abs_lt.1 hlt').1]
  have hL_Mbig : L 0 ((M_big : ℂ) * Complex.I) = 0 := by
    let d_fn : ℝ → ℝ := fun t => L (z₁ t) (z₂ t) - Complex.arg (q t)
    have hne_z : ∀ t ∈ Icc (0 : ℝ) 1, z₁ t ≠ z₂ t := fun t _ heq => by
      have h1 := congrArg Complex.im heq; simp [z₁, z₂] at h1; linarith
    have hc1 : ContinuousOn (fun t => L (z₁ t) (z₂ t)) (Icc 0 1) :=
      hL.1.comp ((by fun_prop : Continuous z₁).continuousOn.prodMk (by fun_prop : Continuous z₂).continuousOn)
        fun t ht => ⟨trivial, trivial, hne_z t ht⟩
    have hqc : ContinuousOn q (Icc 0 1) := by
      intro t ht
      have hdiff_ne : z₂ t - z₁ t ≠ 0 := sub_ne_zero.2 (hne_z t ht).symm
      exact (((G.continuous.comp (by fun_prop : Continuous z₂)).sub
        (G.continuous.comp (by fun_prop : Continuous z₁))).continuousAt.div
        ((by fun_prop : Continuous z₂).sub (by fun_prop : Continuous z₁)).continuousAt hdiff_ne).continuousWithinAt
    have hc2 : ContinuousOn (fun t => Complex.arg (q t)) (Icc 0 1) :=
      Complex.continuousOn_arg.comp hqc fun t ht =>
        Complex.mem_slitPlane_iff.2 (Or.inl (lt_trans (by norm_num) (hq_re t ht)))
    have hd_int : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, d_fn t = k * fullTurn := fun t ht => by
      obtain ⟨k, hk⟩ := N4_5X.argOf_sub_mem_TT (hL.2 (z₁ t) trivial (z₂ t) trivial (hne_z t ht)).1
      exact ⟨k, by simpa [d_fn, q, fullTurn, zsmul_eq_mul] using hk.symm⟩
    have hconst := N29_1.connected_turn_constant isPreconnected_Icc (hc1.sub hc2) hd_int
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hz1_0 : z₁ 0 = 0 := by simp [z₁]
    have hz2_0 : z₂ 0 = (M_big : ℂ) * Complex.I := by simp [z₂]
    have hq0 : q 0 = 1 := by
      dsimp [q]; rw [hz1_0, hz2_0, hG0, hsupp _ (by
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by linarith)]; linarith)]
      simp only [sub_zero]
      exact div_self (mul_ne_zero (by exact_mod_cast (by linarith : M_big ≠ 0)) Complex.I_ne_zero)
    have hq1 : q 1 = 1 := by
      dsimp [q]
      have hn1 : R ≤ ‖z₁ 1‖ := by simp [z₁, abs_of_pos hR]
      have hn2 : R ≤ ‖z₂ 1‖ := by
        simp only [z₂, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (show 0 ≤ 1 * R + M_big by linarith)]
        linarith
      rw [hsupp _ hn1, hsupp _ hn2, div_self (sub_ne_zero.2 (hne_z 1 ⟨zero_le_one, le_rfl⟩).symm)]
    have hL1 : L (z₁ 1) (z₂ 1) = 0 :=
      hL0 _ _ (by simp [z₁, abs_of_pos hR])
        (by simp only [z₂, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_of_nonneg (show 0 ≤ 1 * R + M_big by linarith)]; linarith)
        (hne_z 1 ⟨zero_le_one, le_rfl⟩)
    dsimp only [d_fn, Pi.sub_apply] at hconst
    rw [hz1_0, hz2_0, hq0, hq1, hL1, Complex.arg_one, sub_zero, sub_zero] at hconst
    exact hconst
  -- Finally, on connected `H`, `z ↦ L 0 z - ((G z).arg - z.arg)` is continuous and takes values in `2π ℤ`,
  -- and equals `0` at `M_big * I ∈ H`!
  let δ_fn : ℂ → ℝ := fun z => L 0 z - ((G z).arg - z.arg)
  have hδ_cont : ContinuousOn δ_fn H := by
    have hc1 : ContinuousOn (fun z => L 0 z) H :=
      hL.1.comp (continuousOn_const.prodMk continuousOn_id) fun z hz =>
        ⟨trivial, trivial, fun h0 => by
          have hz0 : z = 0 := h0.symm
          rw [hz0] at hz; exact lt_irrefl 0 (by simpa [H, QuantumZipper.H] using hz)⟩
    have hc2 : ContinuousOn (fun z => (G z).arg) H :=
      Complex.continuousOn_arg.comp G.continuous.continuousOn fun z hz =>
        Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt (hGH hz)))
    have hc3 : ContinuousOn Complex.arg H :=
      Complex.continuousOn_arg.mono fun z hz => Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt hz))
    exact hc1.sub (hc2.sub hc3)
  have hδ_int : ∀ z ∈ H, ∃ k : ℤ, δ_fn z = k * fullTurn := fun z hz => by
    have hne : (0 : ℂ) ≠ z := fun h0 => by
      have hz0 : z = 0 := h0.symm
      rw [hz0] at hz; exact lt_irrefl 0 (by simpa [H, QuantumZipper.H] using hz)
    have h1 := (hL.2 0 trivial z trivial hne).1
    rw [hG0, sub_zero, sub_zero] at h1
    have harg_div : (G z / z).arg = (G z).arg - z.arg := by
      have hGzH : 0 < (G z).im := hGH hz
      have harg1 : (G z).arg ∈ Ioo 0 Real.pi :=
        ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hGzH.le) (fun h => by
            have := (Complex.arg_eq_zero_iff.1 h.symm).2; linarith),
         lt_of_le_of_ne (Complex.arg_le_pi _) (fun heq => by
            have := (Complex.arg_eq_pi_iff.1 heq).2; linarith)⟩
      have harg2 : z.arg ∈ Ioo 0 Real.pi :=
        ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le) (fun h => by
            have := (Complex.arg_eq_zero_iff.1 h.symm).2; change 0 < z.im at hz; linarith),
         lt_of_le_of_ne (Complex.arg_le_pi _) (fun heq => by
            have := (Complex.arg_eq_pi_iff.1 heq).2; change 0 < z.im at hz; linarith)⟩
      have hdiff_Ioc : (G z).arg - z.arg ∈ Ioc (-Real.pi) Real.pi :=
        ⟨by linarith [harg1.1, harg2.2], by linarith [harg1.2, harg2.1]⟩
      have hGzne : G z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hGzH; exact lt_irrefl 0 hGzH
      rw [div_eq_mul_inv]
      have ha := Complex.arg_mul_coe_angle hGzne (inv_ne_zero hne.symm)
      rw [Complex.arg_inv_coe_angle] at ha
      have ha2 : ((G z * z⁻¹).arg : Real.Angle) = (((G z).arg - z.arg : ℝ) : Real.Angle) := by
        rw [ha, Real.Angle.coe_sub, sub_eq_add_neg]
      have htr1 := Real.Angle.toReal_coe_eq_self_iff.2 (Complex.arg_mem_Ioc (G z * z⁻¹))
      have htr2 := Real.Angle.toReal_coe_eq_self_iff.2 hdiff_Ioc
      rw [← htr1, ← htr2, ha2]
    obtain ⟨k, hk⟩ := N4_5X.argOf_sub_mem_TT h1
    rw [harg_div] at hk
    exact ⟨k, by simpa [δ_fn, fullTurn, zsmul_eq_mul] using hk.symm⟩
  intro z hz
  have hMI_H : (M_big : ℂ) * Complex.I ∈ H := by change 0 < ((M_big : ℂ) * Complex.I).im; simp; linarith
  have h0_MI : δ_fn ((M_big : ℂ) * Complex.I) = 0 := by
    have hMn : R ≤ ‖(M_big : ℂ) * Complex.I‖ := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
    simp only [δ_fn, hL_Mbig, hsupp _ hMn, sub_self]
  have hconst := N29_1.connected_turn_constant (convex_halfSpace_im_gt 0).isPreconnected
    hδ_cont hδ_int hz hMI_H
  exact sub_eq_zero.1 (hconst.trans h0_MI)

/-! ### 2. Global `PairLift univ` for ANY half-plane-preserving homeomorphism `G : ℂ ≃ₜ ℂ` (no compact support needed!) -/

/-- **Unbounded half-plane `PairLift`**: ANY homeomorphism `G : ℂ ≃ₜ ℂ` fixing `0` and preserving
`H`, `-H`, `ℝ_{>0}`, `ℝ_{<0}` admits a global continuous symmetric divided-difference lift
`PairLift univ G L` satisfying **`L 0 z = (G z).arg - z.arg` for EVERY `z ∈ H`**!
Proved via the symmetric midpoint-contraction homotopy to `(G u - G (-u)) / (2 u) ∈ Complex.slitPlane`
and `N27_2.lift_pairs` (zero compact-support or Schoenflies assumptions!). -/
theorem exists_pairLift_of_halfPlane_homeo (G : ℂ ≃ₜ ℂ)
    (hG0 : G 0 = 0)
    (hGH : ∀ z : ℂ, 0 < z.im → 0 < (G z).im)
    (hGL : ∀ z : ℂ, z.im < 0 → (G z).im < 0)
    (hGpos : ∀ x : ℝ, 0 < x → 0 < (G (x : ℂ)).re ∧ (G (x : ℂ)).im = 0)
    (hGneg : ∀ x : ℝ, x < 0 → (G (x : ℂ)).re < 0 ∧ (G (x : ℂ)).im = 0) :
    ∃ L : ℂ → ℂ → ℝ, PairLift univ G L ∧ ∀ z ∈ H, L 0 z = (G z).arg - z.arg := by
  -- Helper: for EVERY `u ≠ 0`, `S u := (G u - G (-u)) / (2 * u)` lies in `Complex.slitPlane`!
  have hS_slit : ∀ u : ℂ, u ≠ 0 → (G u - G (-u)) / (2 * u) ∈ Complex.slitPlane := fun u hu => by
    have hdiv_slit_of_im : ∀ a b : ℂ, (0 < a.im ∧ 0 < b.im) ∨ (a.im < 0 ∧ b.im < 0) →
        a / b ∈ Complex.slitPlane := fun a b hab => by
      -- If `a / b ∉ slitPlane`, then `a / b = -r` for some `r ≥ 0`, so `a = (-r) * b`, making `a.im` and `b.im` opposite signs!
      by_contra hnot
      rw [Complex.mem_slitPlane_iff] at hnot
      push_neg at hnot
      have hre : (a / b).re ≤ 0 := hnot.1
      have him : (a / b).im = 0 := hnot.2
      have hratio : a / b = ((a / b).re : ℂ) := Complex.ext rfl (by simp [him])
      have hbne : b ≠ 0 := by
        rcases hab with ⟨_, h⟩ | ⟨_, h⟩ <;> intro h0 <;> rw [h0, Complex.zero_im] at h <;> exact lt_irrefl 0 h
      have ha_eq : a = ((a / b).re : ℂ) * b := by rw [← hratio, div_mul_cancel₀ _ hbne]
      have haim : a.im = (a / b).re * b.im := by
        conv_lhs => rw [ha_eq]
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have : (a / b).re * b.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hre hb.le
        linarith
      · have : 0 ≤ (a / b).re * b.im := mul_nonneg_of_nonpos_of_nonpos hre hb.le
        linarith
    rcases lt_trichotomy u.im 0 with him_neg | him0 | him_pos
    · refine hdiv_slit_of_im (G u - G (-u)) (2 * u) (Or.inr ⟨?_, by simp; linarith⟩)
      have h1 : (G u).im < 0 := hGL u him_neg
      have h2 : 0 < (G (-u)).im := hGH (-u) (by simp [him_neg])
      simp; linarith
    · have hu_real : u = (u.re : ℂ) := Complex.ext rfl (by simp [him0])
      have hure_ne : u.re ≠ 0 := fun h => hu (Complex.ext h him0)
      rcases lt_or_gt_of_ne hure_ne with hneg | hpos
      · have h1 := hGneg u.re hneg
        have h2 := hGpos (-u.re) (by linarith)
        have hnum_re : (G u - G (-u)).re < 0 := by
          rw [hu_real, Complex.sub_re, ← Complex.ofReal_neg]; linarith [h1.1, h2.1]
        have hnum_im : (G u - G (-u)).im = 0 := by
          rw [hu_real, Complex.sub_im, ← Complex.ofReal_neg, h1.2, h2.2, sub_self]
        have hdiv_re : 0 < ((G u - G (-u)) / (2 * u)).re := by
          have heq : (G u - G (-u)) / (2 * u) = (((G u - G (-u)).re / (2 * u.re) : ℝ) : ℂ) := by
            have hnum : G u - G (-u) = ((G u - G (-u)).re : ℂ) := Complex.ext rfl (by simp [hnum_im])
            rw [hnum, hu_real]; push_cast; rfl
          rw [heq, Complex.ofReal_re]
          exact div_pos_of_neg_of_neg hnum_re (by linarith)
        exact Complex.mem_slitPlane_iff.2 (Or.inl hdiv_re)
      · have h1 := hGpos u.re hpos
        have h2 := hGneg (-u.re) (by linarith)
        have hnum_re : 0 < (G u - G (-u)).re := by
          rw [hu_real, Complex.sub_re, ← Complex.ofReal_neg]; linarith [h1.1, h2.1]
        have hnum_im : (G u - G (-u)).im = 0 := by
          rw [hu_real, Complex.sub_im, ← Complex.ofReal_neg, h1.2, h2.2, sub_self]
        have hdiv_re : 0 < ((G u - G (-u)) / (2 * u)).re := by
          have heq : (G u - G (-u)) / (2 * u) = (((G u - G (-u)).re / (2 * u.re) : ℝ) : ℂ) := by
            have hnum : G u - G (-u) = ((G u - G (-u)).re : ℂ) := Complex.ext rfl (by simp [hnum_im])
            rw [hnum, hu_real]; push_cast; rfl
          rw [heq, Complex.ofReal_re]
          exact div_pos hnum_re (by linarith)
        exact Complex.mem_slitPlane_iff.2 (Or.inl hdiv_re)
    · refine hdiv_slit_of_im (G u - G (-u)) (2 * u) (Or.inl ⟨?_, by simp [him_pos]⟩)
      have h1 : 0 < (G u).im := hGH u him_pos
      have h2 : (G (-u)).im < 0 := hGL (-u) (by simp [him_pos])
      simp; linarith
  -- Symmetric midpoint-contraction homotopy `Q : unitInterval → ℂ → ℂ → ℂ`!
  let Q : unitInterval → ℂ → ℂ → ℂ := fun t z w =>
    if z = w then 1
    else if (t : ℝ) ≤ 1 / 2 then
      Complex.exp (((2 * (t : ℝ) : ℝ) : ℂ) * Complex.log ((G ((w - z) / 2) - G ((z - w) / 2)) / (w - z)))
    else
      let s : ℂ := (((2 * (t : ℝ) - 1 : ℝ) : ℂ))
      (G (w - (1 - s) * ((z + w) / 2)) - G (z - (1 - s) * ((z + w) / 2))) / (w - z)
  have hhalf_eq : ∀ z w : ℂ, z ≠ w →
      Complex.exp (((2 * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.log ((G ((w - z) / 2) - G ((z - w) / 2)) / (w - z))) =
      (G (w - (1 - (((2 * (1 / 2 : ℝ) - 1 : ℝ) : ℂ))) * ((z + w) / 2)) -
       G (z - (1 - (((2 * (1 / 2 : ℝ) - 1 : ℝ) : ℂ))) * ((z + w) / 2))) / (w - z) := fun z w hzw => by
    have h1 : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
    have h2 : (2 * (1 / 2 : ℝ) - 1) = 0 := by norm_num
    have hne : (G ((w - z) / 2) - G ((z - w) / 2)) / (w - z) ≠ 0 := by
      refine div_ne_zero (sub_ne_zero.2 fun h => ?_) (sub_ne_zero.2 hzw.symm)
      have := G.injective h
      have : w - z = 0 := by linear_combination this
      exact hzw.symm (sub_eq_zero.1 this)
    rw [h1, Complex.ofReal_one, one_mul, Complex.exp_log hne,
      show (((1 - 1 : ℝ) : ℂ)) = 0 by norm_num, sub_zero, one_mul]
    have hL : w - (z + w) / 2 = (w - z) / 2 := by ring
    have hR : z - (z + w) / 2 = (z - w) / 2 := by ring
    rw [hL, hR]
  have hQ_cont : ContinuousOn (fun p : unitInterval × ℂ × ℂ => Q p.1 p.2.1 p.2.2)
      (univ ×ˢ {p : ℂ × ℂ | p.1 ∈ univ ∧ p.2 ∈ univ ∧ p.1 ≠ p.2}) := by
    let D : Set (unitInterval × ℂ × ℂ) := univ ×ˢ {p : ℂ × ℂ | p.1 ∈ univ ∧ p.2 ∈ univ ∧ p.1 ≠ p.2}
    let Q₁ : unitInterval × ℂ × ℂ → ℂ := fun p =>
      Complex.exp (((2 * (p.1 : ℝ) : ℝ) : ℂ) *
        Complex.log ((G ((p.2.2 - p.2.1) / 2) - G ((p.2.1 - p.2.2) / 2)) / (p.2.2 - p.2.1)))
    let Q₂ : unitInterval × ℂ × ℂ → ℂ := fun p =>
      let s : ℂ := ((2 * (p.1 : ℝ) - 1 : ℝ) : ℂ)
      (G (p.2.2 - (1 - s) * ((p.2.1 + p.2.2) / 2)) -
       G (p.2.1 - (1 - s) * ((p.2.1 + p.2.2) / 2))) / (p.2.2 - p.2.1)
    have hQ₁_c : ContinuousOn Q₁ D := by
      intro p hp
      have hne : p.2.2 - p.2.1 ≠ 0 := sub_ne_zero.2 hp.2.2.2.symm
      have hslit : (G ((p.2.2 - p.2.1) / 2) - G ((p.2.1 - p.2.2) / 2)) / (p.2.2 - p.2.1) ∈ Complex.slitPlane := by
        have hu : (p.2.2 - p.2.1) / 2 ≠ 0 := div_ne_zero hne two_ne_zero
        have heq : (G ((p.2.2 - p.2.1) / 2) - G ((p.2.1 - p.2.2) / 2)) / (p.2.2 - p.2.1) =
            (G ((p.2.2 - p.2.1) / 2) - G (-((p.2.2 - p.2.1) / 2))) / (2 * ((p.2.2 - p.2.1) / 2)) := by
          have h1 : (p.2.1 - p.2.2) / 2 = -((p.2.2 - p.2.1) / 2) := by ring
          have h2 : p.2.2 - p.2.1 = 2 * ((p.2.2 - p.2.1) / 2) := by ring
          rw [h1, ← h2]
        rw [heq]; exact hS_slit _ hu
      have harg_cont : ContinuousAt (fun q : unitInterval × ℂ × ℂ =>
          (G ((q.2.2 - q.2.1) / 2) - G ((q.2.1 - q.2.2) / 2)) / (q.2.2 - q.2.1)) p := by
        refine (((G.continuous.comp (by fun_prop)).sub (G.continuous.comp (by fun_prop))).continuousAt).div
          ((by fun_prop : Continuous (fun q : unitInterval × ℂ × ℂ => q.2.2 - q.2.1)).continuousAt) hne
      have h1 : ContinuousAt Q₁ p :=
        Complex.continuous_exp.continuousAt.comp
          ((by fun_prop : Continuous (fun q : unitInterval × ℂ × ℂ => ((2 * (q.1 : ℝ) : ℝ) : ℂ))).continuousAt.mul
            (harg_cont.clog hslit))
      exact h1.continuousWithinAt
    have hQ₂_c : ContinuousOn Q₂ D := by
      intro p hp
      have hne : p.2.2 - p.2.1 ≠ 0 := sub_ne_zero.2 hp.2.2.2.symm
      have h1 : ContinuousAt Q₂ p :=
        (((G.continuous.comp (by fun_prop)).sub (G.continuous.comp (by fun_prop))).continuousAt).div
          ((by fun_prop : Continuous (fun q : unitInterval × ℂ × ℂ => q.2.2 - q.2.1)).continuousAt) hne
      exact h1.continuousWithinAt
    have hif_c : ContinuousOn (fun p : unitInterval × ℂ × ℂ => if (p.1 : ℝ) ≤ 1 / 2 then Q₁ p else Q₂ p) D := by
      intro p hp
      rcases lt_trichotomy (p.1 : ℝ) (1 / 2) with hlt | heq | hgt
      · have hnhd : {q : unitInterval × ℂ × ℂ | (q.1 : ℝ) < 1 / 2} ∈ 𝓝 p :=
          (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).mem_nhds hlt
        exact (hQ₁_c p hp).congr_of_eventuallyEq
          (Filter.eventually_of_mem (nhdsWithin_le_nhds hnhd) fun q hq => if_pos hq.le)
          (if_pos hlt.le)
      · have hc1 : ContinuousWithinAt (fun q : unitInterval × ℂ × ℂ => if (q.1 : ℝ) ≤ 1 / 2 then Q₁ q else Q₂ q)
            (D ∩ {q | (q.1 : ℝ) ≤ 1 / 2}) p :=
          ((hQ₁_c.mono inter_subset_left) p ⟨hp, heq.le⟩).congr
            (fun q hq => if_pos hq.2) (if_pos heq.le)
        have hc2 : ContinuousWithinAt (fun q : unitInterval × ℂ × ℂ => if (q.1 : ℝ) ≤ 1 / 2 then Q₁ q else Q₂ q)
            (D ∩ {q | 1 / 2 ≤ (q.1 : ℝ)}) p :=
          ((hQ₂_c.mono inter_subset_left) p ⟨hp, heq.ge⟩).congr
            (fun q hq => by
              by_cases hle : (q.1 : ℝ) ≤ 1 / 2
              · have heq' : (q.1 : ℝ) = 1 / 2 := le_antisymm hle hq.2
                rw [if_pos hle]; dsimp [Q₁, Q₂]
                rw [show (q.1 : ℝ) = 1 / 2 from heq']
                exact (hhalf_eq q.2.1 q.2.2 hq.1.2.2.2)
              · exact if_neg hle)
            (by rw [if_pos heq.le]; dsimp [Q₁, Q₂]; rw [show (p.1 : ℝ) = 1 / 2 from heq]; exact (hhalf_eq p.2.1 p.2.2 hp.2.2.2))
        have hcov : (D ∩ {q | (q.1 : ℝ) ≤ 1 / 2}) ∪ (D ∩ {q | 1 / 2 ≤ (q.1 : ℝ)}) = D := by
          ext q; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
          constructor
          · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
          · intro hq; rcases le_total (q.1 : ℝ) (1 / 2) with h | h <;> [exact Or.inl ⟨hq, h⟩; exact Or.inr ⟨hq, h⟩]
        rw [← hcov]
        exact continuousWithinAt_union.2 ⟨hc1, hc2⟩
      · have hnhd : {q : unitInterval × ℂ × ℂ | 1 / 2 < (q.1 : ℝ)} ∈ 𝓝 p :=
          (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).mem_nhds hgt
        exact (hQ₂_c p hp).congr_of_eventuallyEq
          (Filter.eventually_of_mem (nhdsWithin_le_nhds hnhd) fun q hq => if_neg (not_le_of_gt hq))
          (if_neg (not_le_of_gt hgt))
    exact hif_c.congr fun p hp => by simp [Q, hp.2.2.2, Q₁, Q₂]
  obtain ⟨L₀, hL₀⟩ := N27_2.lift_pairs (K := univ) (f := G) G.injective.injOn Q hQ_cont
    (fun t z _ w _ hzw => by
      simp only [Q, if_neg hzw]
      split_ifs
      · exact Complex.exp_ne_zero _
      · refine div_ne_zero (sub_ne_zero.2 fun h => ?_) (sub_ne_zero.2 hzw.symm)
        have h1 := G.injective h
        exact hzw.symm (sub_eq_zero.1 (by linear_combination h1)))
    (fun t z w => by
      by_cases hzw : z = w
      · subst hzw; simp [Q]
      · simp only [Q, if_neg hzw, if_neg (Ne.symm hzw)]
        split_ifs
        · congr 2; rw [← neg_div_neg_eq, neg_sub, neg_sub]
        · rw [add_comm z w, ← neg_div_neg_eq, neg_sub, neg_sub])
    (c := 1) (fun z w => by
      by_cases hzw : z = w
      · simp [Q, hzw]
      · simp [Q, if_neg hzw])
    (fun z w hzw => by
      have hnot : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
      simp only [Q, if_neg hzw, if_neg hnot]
      have h1 : (2 * (1 : ℝ) - 1) = 1 := by norm_num
      norm_num)
  -- Normalize `L z w := L₀ z w - n₀ * 2π` so `L 0 1 = 0`!
  have hG1 := hGpos 1 zero_lt_one
  have harg1 : ArgOf (L₀ 0 1) (G 1) := by
    have h := (hL₀.2 0 trivial 1 trivial zero_ne_one).1
    simpa [hG0] using h
  have harg_G1 : (G 1).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨hG1.1.le, hG1.2⟩
  obtain ⟨n₀, hn₀⟩ := N4_5X.argOf_sub_mem_TT harg1
  have hc₀ : L₀ 0 1 = (n₀ : ℝ) * fullTurn := by
    simpa [harg_G1, sub_zero, fullTurn, zsmul_eq_mul] using hn₀.symm
  let L : ℂ → ℂ → ℝ := fun z w => L₀ z w - (n₀ : ℝ) * fullTurn
  have hL : PairLift univ G L := by
    refine ⟨hL₀.1.sub continuousOn_const, fun z _ w _ hzw => ?_⟩
    have h1 := hL₀.2 z trivial w trivial hzw
    refine ⟨?_, by simp [L, h1.2]⟩
    have h := (N29_1.argOf_add_int_mul (-n₀)).2 h1.1
    simpa [L, sub_eq_add_neg, Int.cast_neg, neg_mul] using h
  refine ⟨L, hL, fun z hz => ?_⟩
  -- On `H`, `δ(w) := L 0 w - ((G w).arg - w.arg)` is continuous, takes values in `2π ℤ`,
  -- and tends to `L 0 1 - (0 - 0) = 0` as `w → 1` in `H`!
  let δ : ℂ → ℝ := fun w => L 0 w - ((G w).arg - w.arg)
  have hδ_cont : ContinuousOn δ H := by
    have hc1 : ContinuousOn (fun w => L 0 w) H :=
      hL.1.comp (continuousOn_const.prodMk continuousOn_id) fun w hw =>
        ⟨trivial, trivial, fun h0 => by
          have hw0 : w = 0 := h0.symm
          rw [hw0] at hw; exact lt_irrefl 0 (by simpa [H, QuantumZipper.H] using hw)⟩
    have hc2 : ContinuousOn (fun w => (G w).arg) H :=
      Complex.continuousOn_arg.comp G.continuous.continuousOn fun w hw =>
        Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt (hGH w hw)))
    have hc3 : ContinuousOn Complex.arg H :=
      Complex.continuousOn_arg.mono fun w hw => Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt hw))
    exact hc1.sub (hc2.sub hc3)
  have hδ_int : ∀ w ∈ H, ∃ k : ℤ, δ w = k * fullTurn := fun w hw => by
    have hne : (0 : ℂ) ≠ w := fun h0 => by
      have hw0 : w = 0 := h0.symm
      rw [hw0] at hw; exact lt_irrefl 0 (by simpa [H, QuantumZipper.H] using hw)
    have h1 := (hL.2 0 trivial w trivial hne).1
    rw [hG0, sub_zero, sub_zero] at h1
    have hGwH : 0 < (G w).im := hGH w hw
    have harg1' : (G w).arg ∈ Ioo 0 Real.pi :=
      ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hGwH.le) (fun h => by
          have := (Complex.arg_eq_zero_iff.1 h.symm).2; linarith),
       lt_of_le_of_ne (Complex.arg_le_pi _) (fun heq => by
          have := (Complex.arg_eq_pi_iff.1 heq).2; linarith)⟩
    have harg2' : w.arg ∈ Ioo 0 Real.pi :=
      ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hw.le) (fun h => by
          have := (Complex.arg_eq_zero_iff.1 h.symm).2; change 0 < w.im at hw; linarith),
       lt_of_le_of_ne (Complex.arg_le_pi _) (fun heq => by
          have := (Complex.arg_eq_pi_iff.1 heq).2; change 0 < w.im at hw; linarith)⟩
    have hdiff_Ioc : (G w).arg - w.arg ∈ Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [harg1'.1, harg2'.2], by linarith [harg1'.2, harg2'.1]⟩
    have hGwne : G w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hGwH; exact lt_irrefl 0 hGwH
    have harg_div : (G w / w).arg = (G w).arg - w.arg := by
      rw [div_eq_mul_inv]
      have ha := Complex.arg_mul_coe_angle hGwne (inv_ne_zero hne.symm)
      rw [Complex.arg_inv_coe_angle] at ha
      have ha2 : ((G w * w⁻¹).arg : Real.Angle) = (((G w).arg - w.arg : ℝ) : Real.Angle) := by
        rw [ha, Real.Angle.coe_sub, sub_eq_add_neg]
      have htr1 := Real.Angle.toReal_coe_eq_self_iff.2 (Complex.arg_mem_Ioc (G w * w⁻¹))
      have htr2 := Real.Angle.toReal_coe_eq_self_iff.2 hdiff_Ioc
      rw [← htr1, ← htr2, ha2]
    obtain ⟨k, hk⟩ := N4_5X.argOf_sub_mem_TT h1
    rw [harg_div] at hk
    exact ⟨k, by simpa [δ, fullTurn, zsmul_eq_mul] using hk.symm⟩
  have hδ_lim1 : Tendsto δ (𝓝[H] (1 : ℂ)) (𝓝 0) := by
    have h1 : Tendsto (fun w => L 0 w) (𝓝[H] (1 : ℂ)) (𝓝 0) := by
      have hL01 : L 0 1 = 0 := by simp [L, hc₀]
      rw [← hL01]
      have hopen_ne : IsOpen {p : ℂ × ℂ | p.1 ∈ (univ : Set ℂ) ∧ p.2 ∈ (univ : Set ℂ) ∧ p.1 ≠ p.2} := by
        simpa using (isOpen_ne_fun (continuous_fst : Continuous (Prod.fst : ℂ × ℂ → ℂ)) continuous_snd)
      have hca : ContinuousAt (fun w => L 0 w) 1 :=
        (hL.1.continuousAt (hopen_ne.mem_nhds ⟨trivial, trivial, zero_ne_one⟩)).comp
          (continuous_const.prodMk continuous_id).continuousAt
      exact hca.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun w => (G w).arg) (𝓝[H] (1 : ℂ)) (𝓝 0) := by
      rw [← harg_G1]
      have hca : ContinuousAt (fun w => (G w).arg) 1 :=
        (Complex.continuousAt_arg (Or.inl hG1.1)).comp G.continuous.continuousAt
      exact hca.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto Complex.arg (𝓝[H] (1 : ℂ)) (𝓝 0) := by
      rw [← Complex.arg_one]
      exact (Complex.continuousAt_arg (Or.inl zero_lt_one)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using h1.sub (h2.sub h3)
  have hconst_ev : ∀ᶠ w in 𝓝[H] (1 : ℂ), δ w = δ z := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact N29_1.connected_turn_constant (convex_halfSpace_im_gt 0).isPreconnected hδ_cont hδ_int hw hz
  haveI : (𝓝[H] (1 : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot 1
  have h0 : δ z = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst_ev.mono fun _ h => h.symm)) hδ_lim1
  exact sub_eq_zero.1 h0

end IGBlueprint.Lib.N27_4
