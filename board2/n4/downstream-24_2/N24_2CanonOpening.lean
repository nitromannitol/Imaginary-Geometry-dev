import IGBlueprint.Lib.N24_1OpeningGeom
import IGBlueprint.Lib.N29_1S
import IGBlueprint.Lib.RMkStop

/-! # Node 24.2 (Board-only draft): Canonical opening selection and divergence of iterated exit times

For any legal `a : CircleWord`, `canonOpening a` chooses:
- `k ∈ {0, ..., a.data.length}` minimal such that `∀ i : a.Idx, cis (a.v i) ≠ cis a.w * star (k + I) / (k + I)`
  (exists by pigeonhole since `k ↦ star (k + I) / (k + I)` is injective on `ℕ`),
- `R = 1 / 16` (so `8 * R = 1 / 2 < 1 = (k + I).im`),
- `m : ℕ` minimal such that `x = 7 / 64 + 1 / (100 * (m + 1)) ∉ o.word.marks` (exists since `o.word.marks` is finite).

Because `k ≤ a.data.length`, the target `z = k + I` stays in a compact set depending ONLY on
`N = a.data.length`. Consequently, at the exit time `t = (canonOpening a).time r` where
`‖(canonOpening a).inv (r.tip t)‖ = 1 / 16`, we have a uniform displacement lower bound
`‖r.tip t - cis a.w‖ ≥ c_N > 0`. Combined with `N29_1.norm_radialInv_sub_le` (`N29_1S`),
this proves `τ_n → ∞` deterministically for every valid infinite-life continuous `r : Radial`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2

open IGBlueprint IGBlueprint.Lib.N24_1 IGBlueprint.Lib.N29_1

/-! ### Pigeonhole selection of target `k + I` and unmasked anchor `x` -/

/-- The map `k ↦ star (k + I) / (k + I)` is injective on `ℕ`. -/
theorem injective_poleFactor_nat :
    Function.Injective (fun k : ℕ => star ((k : ℂ) + Complex.I) / ((k : ℂ) + Complex.I)) := by
  intro k₁ k₂ h
  have hne (k : ℕ) : (k : ℂ) + Complex.I ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  have hcross := (div_eq_div_iff (hne k₁) (hne k₂)).1 h
  have hstar (k : ℕ) : star ((k : ℂ) + Complex.I) = (k : ℂ) - Complex.I := by
    apply Complex.ext <;> simp
  rw [hstar k₁, hstar k₂] at hcross
  have hdiff : 2 * Complex.I * ((k₁ : ℂ) - (k₂ : ℂ)) = 0 := by linear_combination -hcross
  have h12 : (k₁ : ℂ) = (k₂ : ℂ) := sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_left (by simp [Complex.I_ne_zero]))
  exact Nat.cast_injective h12

/-- For every `a : CircleWord`, some `k ≤ a.data.length` avoids every force image `cis (a.v i)`. -/
theorem exists_poleIdx (a : CircleWord) :
    ∃ k ≤ a.data.length, ∀ i : a.Idx,
      cis (a.v i) ≠ cis a.w * star ((k : ℂ) + Complex.I) / ((k : ℂ) + Complex.I) := by
  by_contra! hall
  let S : Finset ℕ := Finset.range (a.data.length + 1)
  let T : Finset a.Idx := Finset.univ
  have hcard : T.card < S.card := by
    simp only [S, T, Finset.card_range, Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_self _
  choose f hf using fun k (hk : k ∈ S) => hall k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  obtain ⟨k₁, hk₁, k₂, hk₂, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (fun k hk => Finset.mem_univ (f k hk))
  have h1 := hf k₁ hk₁
  have h2 := hf k₂ hk₂
  rw [heq] at h1
  have hmul : cis a.w * (star ((k₁ : ℂ) + Complex.I) / ((k₁ : ℂ) + Complex.I)) =
      cis a.w * (star ((k₂ : ℂ) + Complex.I) / ((k₂ : ℂ) + Complex.I)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← h1, h2]
  exact hne (injective_poleFactor_nat (mul_left_cancel₀ (Complex.exp_ne_zero _) hmul))

/-- Canonical target integer index `k ≤ a.data.length`. -/
def canonPoleIdx (a : CircleWord) : ℕ :=
  Nat.find (exists_poleIdx a)

theorem canonPoleIdx_le (a : CircleWord) : canonPoleIdx a ≤ a.data.length :=
  (Nat.find_spec (exists_poleIdx a)).1

theorem canonPoleIdx_avoid (a : CircleWord) (i : a.Idx) :
    cis (a.v i) ≠ cis a.w * star ((canonPoleIdx a : ℂ) + Complex.I) / ((canonPoleIdx a : ℂ) + Complex.I) :=
  (Nat.find_spec (exists_poleIdx a)).2 i

/-- Auxiliary opening with target `canonPoleIdx a + I` and radius `1 / 16` (word independent of `x`). -/
def canonOpeningBase (a : CircleWord) : Opening :=
  ⟨a, (canonPoleIdx a : ℂ) + Complex.I, 1 / 16, 7 / 64⟩

/-- The word of an opening depends only on `(a, z)`, not on `x`. -/
theorem word_eq_of_same_az (a : CircleWord) (z : ℂ) (R x₁ x₂ : ℝ) :
    (Opening.mk a z R x₁).word = (Opening.mk a z R x₂).word := rfl

/-- Some `m : ℕ` places `x_m = 7/64 + 1/(100*(m+1))` outside `(canonOpeningBase a).word.marks`. -/
theorem exists_anchorIdx (a : CircleWord) :
    ∃ m : ℕ, (7 / 64 : ℝ) + 1 / (100 * ((m : ℝ) + 1)) ∉ (canonOpeningBase a).word.marks := by
  have hfin : (canonOpeningBase a).word.marks.Finite := by
    unfold Word.marks InteractingSLE.forceJumpSet
    exact ((finite_range _).union (finite_range _)).insert 0
  let f : ℕ → ℝ := fun m => (7 / 64 : ℝ) + 1 / (100 * ((m : ℝ) + 1))
  have hinj : Function.Injective f := fun m₁ m₂ h => by
    dsimp only [f] at h
    have h1 : (1 : ℝ) / (100 * ((m₁ : ℝ) + 1)) = 1 / (100 * ((m₂ : ℝ) + 1)) := by linarith
    have hpos₁ : (0 : ℝ) < 100 * ((m₁ : ℝ) + 1) := by positivity
    have hpos₂ : (0 : ℝ) < 100 * ((m₂ : ℝ) + 1) := by positivity
    have h2 : (m₁ : ℝ) + 1 = (m₂ : ℝ) + 1 := by
      have := (div_eq_div_iff hpos₁.ne' hpos₂.ne').1 h1; linarith
    exact Nat.cast_injective (by linarith : (m₁ : ℝ) = m₂)
  by_contra! hall
  exact Set.infinite_range_of_injective hinj (hfin.subset fun y ⟨m, hm⟩ => hm ▸ hall m)

def canonAnchorIdx (a : CircleWord) : ℕ :=
  Nat.find (exists_anchorIdx a)

/-- Canonical valid opening attached to any `a : CircleWord`. -/
def canonOpening (a : CircleWord) : Opening :=
  ⟨a, (canonPoleIdx a : ℂ) + Complex.I, 1 / 16,
    (7 / 64 : ℝ) + 1 / (100 * ((canonAnchorIdx a : ℝ) + 1))⟩

theorem canonOpening_a (a : CircleWord) : (canonOpening a).a = a := rfl
theorem canonOpening_R (a : CircleWord) : (canonOpening a).R = 1 / 16 := rfl
theorem canonOpening_z (a : CircleWord) : (canonOpening a).z = (canonPoleIdx a : ℂ) + Complex.I := rfl

theorem canonOpening_valid {a : CircleWord} (ha : a.legal) : (canonOpening a).valid := by
  refine ⟨ha, by norm_num [canonOpening], ?_, ?_, ?_, ?_⟩
  · change 8 * (1 / 16 : ℝ) < ((canonPoleIdx a : ℂ) + Complex.I).im
    simp; norm_num
  · intro i
    exact canonPoleIdx_avoid a i
  · change |(7 / 64 : ℝ) + 1 / (100 * ((canonAnchorIdx a : ℝ) + 1))| ∈ Ioo (3 * (1 / 16) / 2) (2 * (1 / 16))
    have hpos : (0 : ℝ) < 1 / (100 * ((canonAnchorIdx a : ℝ) + 1)) := by positivity
    have hle : (1 : ℝ) / (100 * ((canonAnchorIdx a : ℝ) + 1)) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [(Nat.cast_nonneg (canonAnchorIdx a) : (0 : ℝ) ≤ _)]
    rw [abs_of_pos (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · exact Nat.find_spec (exists_anchorIdx a)

/-! ### Uniform lower bound on tip displacement at canonical exit -/

/-- Whenever `‖(canonOpening a).inv v‖ = 1 / 16`, `v` is separated from `cis a.w` by a positive
constant depending ONLY on `N = a.data.length`. -/
theorem norm_sub_cis_ge_of_canonExit (a : CircleWord) {v : ℂ}
    (hv_ne : v ≠ (canonOpening a).poleImage)
    (hnorm : ‖(canonOpening a).inv v‖ = 1 / 16) :
    (1 : ℝ) / (32 * (((a.data.length : ℝ) + 2) ^ 2)) ≤ ‖v - cis a.w‖ := by
  let o := canonOpening a
  have hz_im : o.z.im = 1 := by simp [o, canonOpening]
  have hz_pos : 0 < o.z.im := by linarith
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_im; norm_num at hz_im
  have hPnorm : ‖o.poleImage‖ = 1 := by
    unfold Opening.poleImage
    rw [norm_div, norm_mul, show ‖cis o.a.w‖ = 1 from Complex.norm_exp_ofReal_mul_I _, norm_star,
      one_mul, div_self (norm_ne_zero_iff.2 hz0)]
  -- Exact identity: `v - cis a.w = o.poleImage * o.inv v * (star o.z - o.z) / (o.z * (o.inv v - star o.z))`?
  -- Even simpler: let `w := o.inv v`, so `v = o.f w`!
  set w : ℂ := o.inv v
  have hfw : o.f w = v := by
    have hden_w : w - star o.z ≠ 0 := by
      intro h0
      have hsub : w - star o.z = o.poleImage * (star o.z - o.z) / (v - o.poleImage) := by
        dsimp only [w]; unfold Opening.inv; rw [div_sub' (sub_ne_zero.2 hv_ne)]; congr 1; ring
      rw [h0] at hsub
      have h1 : o.poleImage * (star o.z - o.z) = 0 := (div_eq_zero_iff.1 hsub.symm).resolve_right (sub_ne_zero.2 hv_ne)
      have hP0 : o.poleImage ≠ 0 := norm_ne_zero_iff.1 (by rw [hPnorm]; norm_num)
      have hzz : star o.z - o.z ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this; linarith
      exact hzz ((mul_eq_zero.1 h1).resolve_left hP0)
    have hv_eq : v * (w - star o.z) = o.poleImage * (w - o.z) := by
      have h1 : w * (v - o.poleImage) = v * star o.z - o.poleImage * o.z :=
        div_mul_cancel₀ _ (sub_ne_zero.2 hv_ne)
      linear_combination h1
    unfold Opening.f
    exact (div_eq_iff hden_w).2 hv_eq.symm
  have hdiff : v - cis a.w = cis a.w * w * (star o.z - o.z) / (o.z * (w - star o.z)) := by
    have hden_w : w - star o.z ≠ 0 := by
      intro h0
      have h1 : ‖star o.z‖ = ‖w‖ := by rw [← sub_eq_zero.1 h0]
      rw [norm_star] at h1
      have h2 : (1 : ℝ) ≤ ‖o.z‖ := hz_im ▸ Complex.im_le_norm o.z
      linarith [hnorm]
    rw [← hfw]
    change cis a.w * star o.z / o.z * (w - o.z) / (w - star o.z) - cis a.w = _
    field_simp [hz0, hden_w]
    ring
  have hzz_norm : ‖star o.z - o.z‖ = 2 := by
    have he : star o.z - o.z = ((-2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz_im]; ring
    rw [he]; norm_num
  have hz_le : ‖o.z‖ ≤ (a.data.length : ℝ) + 1 := by
    calc ‖o.z‖ = ‖(canonPoleIdx a : ℂ) + Complex.I‖ := rfl
      _ ≤ ‖(canonPoleIdx a : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
      _ = (canonPoleIdx a : ℝ) + 1 := by simp
      _ ≤ (a.data.length : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (canonPoleIdx_le a) 1
  have hden_le : ‖w - star o.z‖ ≤ (a.data.length : ℝ) + 2 := by
    calc ‖w - star o.z‖ ≤ ‖w‖ + ‖star o.z‖ := norm_sub_le _ _
      _ = 1 / 16 + ‖o.z‖ := by rw [hnorm, norm_star]
      _ ≤ (a.data.length : ℝ) + 2 := by linarith
  have hden_pos : 0 < ‖o.z‖ * ‖w - star o.z‖ := by
    have h1 : 0 < ‖o.z‖ := norm_pos_iff.2 hz0
    have h2 : 0 < ‖w - star o.z‖ := by
      have : 1 ≤ ‖o.z‖ := hz_im ▸ Complex.im_le_norm o.z
      have := norm_sub_norm_le (star o.z) w
      rw [norm_star, hnorm, norm_sub_rev] at this
      linarith
    exact mul_pos h1 h2
  rw [hdiff, norm_div, norm_mul, norm_mul, norm_mul,
    show ‖cis a.w‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul, hnorm, hzz_norm]
  have hprod_le : ‖o.z‖ * ‖w - star o.z‖ ≤ ((a.data.length : ℝ) + 2) ^ 2 := by
    have h1 : ‖o.z‖ ≤ (a.data.length : ℝ) + 2 := by linarith
    have h2 : 0 ≤ ‖o.z‖ := norm_nonneg _
    have h3 : 0 ≤ ‖w - star o.z‖ := norm_nonneg _
    nlinarith
  rw [div_le_div_iff₀ (by positivity) hden_pos]
  nlinarith

/-! ### Iterated canonical exit times diverge to `∞` -/

/-- Iterated canonical exit clock `τ_0 = 0`, `τ_{n+1} = τ_n + (canonOpening (r.atCut a (τ_n))).time (r.rest (τ_n))`. -/
def iterTime (a : CircleWord) (r : Radial) : ℕ → ℝ≥0
  | 0 => 0
  | n + 1 =>
    let t := iterTime a r n
    t + (canonOpening (r.atCut a t)).time (r.rest t)

theorem iterTime_mono (a : CircleWord) (r : Radial) : Monotone (iterTime a r) :=
  monotone_nat_of_le_succ fun n => le_add_right le_rfl

theorem atCut_length (a : CircleWord) (r : Radial) (t : ℝ≥0) :
    (r.atCut a t).data.length = a.data.length := by
  simp [Radial.atCut]

/-- Uniform tip displacement bound via `N29_1.norm_radialInv_sub_le`:
for any valid continuous infinite-life radial path, `‖r.tip δ - cis (r.W 0)‖` is controlled
by `δ` and the oscillation of `r.W` on `[0, δ]`. -/
theorem norm_tip_sub_cis_zero_le {r : Radial} (hval : r.valid) (hlife : r.life = ⊤)
    (hWcont : Continuous r.W) {T : ℝ≥0} {m M κ : ℝ}
    (hmM : ∀ s ∈ Icc (0 : ℝ) T, r.W s.toNNReal ∈ Icc m M)
    (hMm : M - m ≤ π / 2) (hκ : 0 < κ) (hκ2 : κ ≤ 1 / 2)
    (hs : (3 / 2 * κ) ^ 2 + 2 * π * T < (π / 2) ^ 2) :
    ‖r.tip T - cis (r.W 0)‖ ≤
      2 / κ * T + 2 * (√(κ ^ 2 + 4 * T) + (M - m) + √((3 / 2 * κ) ^ 2 + 2 * π * T)) + (M - m) := by
  have hW : ContinuousOn (fun s : ℝ => r.W s.toNNReal) (Icc 0 (T : ℝ)) :=
    (hWcont.comp continuous_real_toNNReal).continuousOn
  have hgen := hval.2 T (by simp [hlife])
  have hcis_cl : cis (r.W T) ∈ closure D := by
    rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hcont : ContinuousWithinAt (fun v => ‖r.inv T v - v‖) D (cis (r.W T)) :=
    ((hgen.1 _ hcis_cl).mono subset_closure |>.sub continuousWithinAt_id).norm
  have hne : (𝓝[D] (cis (r.W T))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcis_cl
  have h1 : ‖r.tip T - cis (r.W T)‖ ≤
      2 / κ * T + 2 * (√(κ ^ 2 + 4 * T) + (M - m) + √((3 / 2 * κ) ^ 2 + 2 * π * T)) := by
    refine le_of_tendsto hcont.tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact N29_1.norm_radialInv_sub_le hW hmM hMm hκ hκ2 hs hv
  have h2 : ‖cis (r.W T) - cis (r.W 0)‖ ≤ M - m := by
    have hfac : cis (r.W T) - cis (r.W 0) =
        cis (r.W 0) * (Complex.exp (Complex.I * ((r.W T - r.W 0 : ℝ) : ℂ)) - 1) := by
      unfold cis; rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
    rw [hfac, norm_mul, show ‖cis (r.W 0)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
    have hle := Real.norm_exp_I_mul_ofReal_sub_one_le (x := r.W T - r.W 0)
    rw [Real.norm_eq_abs] at hle
    have h0 := hmM 0 ⟨le_rfl, T.coe_nonneg⟩
    have hT := hmM T ⟨T.coe_nonneg, le_rfl⟩
    simp only [Real.toNNReal_zero, Real.toNNReal_coe] at h0 hT
    exact hle.trans (abs_le.2 ⟨by linarith [h0.2, hT.1], by linarith [h0.1, hT.2]⟩)
  calc ‖r.tip T - cis (r.W 0)‖
      ≤ ‖r.tip T - cis (r.W T)‖ + ‖cis (r.W T) - cis (r.W 0)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add h1 h2

/-- Deterministically, for any valid infinite-life continuous radial path whose restarted steps
all remain valid (e.g. from `Radial.rest`), the iterated canonical exit times diverge to `∞`. -/
theorem tendsto_iterTime_atTop (a : CircleWord) {r : Radial}
    (hlife : r.life = ⊤) (hWcont : Continuous r.W)
    (hrest_val : ∀ n : ℕ, (r.rest (iterTime a r n)).valid) :
    Tendsto (fun n => (iterTime a r n : ℝ)) atTop atTop := by
  by_contra hnot
  -- Since `iterTime a r` is monotone, not tending to `∞` means it is bounded above by some `B`.
  have hbdd : BddAbove (range fun n => (iterTime a r n : ℝ)) := by
    by_contra hunb
    apply hnot
    refine tendsto_atTop.2 fun B => ?_
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := not_bddAbove_iff.1 hunb B
    exact eventually_atTop.2 ⟨N, fun n hn => hN.le.trans (NNReal.coe_le_coe.2 (iterTime_mono a r hn))⟩
  set L : ℝ := sSup (range fun n => (iterTime a r n : ℝ))
  have hconv : Tendsto (fun n => (iterTime a r n : ℝ)) atTop (𝓝 L) :=
    tendsto_atTop_ciSup (fun m n h => NNReal.coe_le_coe.2 (iterTime_mono a r h)) hbdd
  have hle_L : ∀ n, (iterTime a r n : ℝ) ≤ L := fun n => le_ciSup hbdd n
  have hL_nn : 0 ≤ L := (iterTime a r 0).coe_nonneg.trans (hle_L 0)
  -- Step sizes `Δ_n := τ_{n+1} - τ_n → 0`
  let Δ : ℕ → ℝ≥0 := fun n => (canonOpening (r.atCut a (iterTime a r n))).time (r.rest (iterTime a r n))
  have hΔ_eq : ∀ n, (Δ n : ℝ) = (iterTime a r (n + 1) : ℝ) - (iterTime a r n : ℝ) := fun n => by
    change (Δ n : ℝ) = ((iterTime a r n + Δ n : ℝ≥0) : ℝ) - (iterTime a r n : ℝ)
    push_cast; ring
  have hΔ_zero : Tendsto (fun n => (Δ n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (iterTime a r (n + 1) : ℝ) - (iterTime a r n : ℝ)) atTop (𝓝 (L - L)) :=
      (hconv.comp (tendsto_add_atTop_nat 1)).sub hconv
    simpa only [sub_self, ← hΔ_eq] using h1
  -- Uniform continuity of `r.W` on `[0, L + 1]`
  let c₀ : ℝ := 1 / (32 * (((a.data.length : ℝ) + 2) ^ 2))
  have hc₀_pos : 0 < c₀ := by positivity
  -- Choose `κ > 0` small enough that `2 * (√(κ^2 + 0) + 0 + √((3/2*κ)^2 + 0)) < c₀ / 2`
  let κ : ℝ := min (1 / 2) (c₀ / 20)
  have hκ_pos : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ2 : κ ≤ 1 / 2 := min_le_left _ _
  have hκ_small : κ ≤ c₀ / 20 := min_le_right _ _
  have hW_uc : UniformContinuousOn (fun s : ℝ => r.W s.toNNReal) (Icc 0 (L + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hWcont.comp continuous_real_toNNReal).continuousOn
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.1 hW_uc (min (π / 4) (c₀ / 24))
    (lt_min (by positivity) (by positivity))
  -- Pick `n` so large that `Δ n` is tiny
  have hsmall_δ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < min 1 η ∧
      2 / κ * δ₀ < c₀ / 8 ∧ 4 * δ₀ < κ ^ 2 ∧ 2 * π * δ₀ < (κ / 2) ^ 2 ∧
      (3 / 2 * κ) ^ 2 + 2 * π * δ₀ < (π / 2) ^ 2 := by
    have hκ_lt_pi : (3 / 2 * κ) ^ 2 < (π / 2) ^ 2 := by
      have h1 : 3 / 2 * κ ≤ 3 / 4 := by linarith
      have h2 : (3 / 4 : ℝ) < π / 2 := by linarith [Real.pi_gt_three]
      nlinarith
    let δ₀ := min (min (1 / 2) (η / 2)) (min (κ * c₀ / 32) (min (κ ^ 2 / 8)
      (min ((κ / 2) ^ 2 / (4 * π)) (((π / 2) ^ 2 - (3 / 2 * κ) ^ 2) / (4 * π)))))
    refine ⟨δ₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · positivity
    · exact lt_min ((min_le_left _ _).trans_lt (by linarith [min_le_left (1 / 2 : ℝ) (η / 2)]))
        ((min_le_left _ _).trans_lt (by linarith [min_le_right (1 / 2 : ℝ) (η / 2)]))
    · have hle : δ₀ ≤ κ * c₀ / 32 := (min_le_right _ _).trans (min_le_left _ _)
      rw [div_mul_eq_mul_div, div_lt_iff₀ hκ_pos]; linarith
    · have hle : δ₀ ≤ κ ^ 2 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith [sq_pos_of_pos hκ_pos]
    · have hle : δ₀ ≤ (κ / 2) ^ 2 / (4 * π) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hpi : 0 < 4 * π := by positivity
      rw [le_div_iff₀ hpi] at hle
      nlinarith [sq_pos_of_pos (show 0 < κ / 2 by positivity)]
    · have hle : δ₀ ≤ ((π / 2) ^ 2 - (3 / 2 * κ) ^ 2) / (4 * π) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hpi : 0 < 4 * π := by positivity
      rw [le_div_iff₀ hpi] at hle
      linarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀_min, hδ₀_1, hδ₀_2, hδ₀_3, hδ₀_4⟩ := hsmall_δ
  obtain ⟨n, hn⟩ := (hΔ_zero.eventually (eventually_lt_nhds hδ₀_pos)).exists
  -- At step `n`, `o_n = canonOpening (r.atCut a (τ_n))` and `r_n = r.rest (τ_n)`
  let τn := iterTime a r n
  let rn := r.rest τn
  let an := r.atCut a τn
  let on' := canonOpening an
  have hrn_life : rn.life = ⊤ := by simp [rn, Radial.rest, hlife]
  have hrn_Wcont : Continuous rn.W := hWcont.comp (continuous_const.add continuous_id)
  have hrn_W0 : rn.W 0 = an.w := by simp [rn, an, Radial.rest, Radial.atCut]
  have hon_R : 0 < on'.R := by norm_num [on', canonOpening]
  have hon_z : 8 * on'.R < on'.z.im := by simp [on', canonOpening]; norm_num
  have hexit := (opening_exit_norm hon_R hon_z (hrest_val n) hrn_life hrn_Wcont hrn_W0).1
  have hne_pole : rn.tip (Δ n) ≠ on'.poleImage := by
    intro h0
    have h1 : on'.inv (rn.tip (Δ n)) = 0 := by rw [h0]; unfold Opening.inv; simp
    rw [h1, norm_zero] at hexit
    norm_num [on', canonOpening] at hexit
  have hlb : c₀ ≤ ‖rn.tip (Δ n) - cis (rn.W 0)‖ := by
    rw [hrn_W0]
    have h := norm_sub_cis_ge_of_canonExit an hne_pole hexit
    simpa only [atCut_length, c₀] using h
  -- Upper bound from `norm_tip_sub_cis_zero_le`
  let εw : ℝ := min (π / 4) (c₀ / 24)
  have hεw_pos : 0 < εw := lt_min (by positivity) (by positivity)
  have hmM : ∀ s ∈ Icc (0 : ℝ) (Δ n : ℝ), rn.W s.toNNReal ∈ Icc (rn.W 0 - εw) (rn.W 0 + εw) := by
    intro s hs
    have hτs : (τn : ℝ) + s ∈ Icc 0 (L + 1) :=
      ⟨by linarith [τn.coe_nonneg, hs.1], by linarith [hle_L n, hs.2, hn, hδ₀_min.trans_le (min_le_left _ _)]⟩
    have hτ0 : (τn : ℝ) ∈ Icc 0 (L + 1) := ⟨τn.coe_nonneg, by linarith [hle_L n]⟩
    have hdist : dist ((τn : ℝ) + s) (τn : ℝ) < η := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (hn.trans (hδ₀_min.trans_le (min_le_right _ _)))
    have hclose := hη _ hτs _ hτ0 hdist
    rw [Real.dist_eq] at hclose
    have he1 : (τn + s.toNNReal : ℝ≥0) = ((τn : ℝ) + s).toNNReal := by
      apply NNReal.coe_injective; simp [Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ (by linarith [τn.coe_nonneg, hs.1])]
    have he2 : (τn : ℝ).toNNReal = τn := Real.toNNReal_coe τn
    change r.W (τn + s.toNNReal) ∈ Icc (r.W (τn + 0) - εw) (r.W (τn + 0) + εw)
    rw [he1, add_zero, ← he2]
    have habs := abs_lt.1 hclose
    exact ⟨by linarith, by linarith⟩
  have hMm : (rn.W 0 + εw) - (rn.W 0 - εw) ≤ π / 2 := by
    have : εw ≤ π / 4 := min_le_left _ _
    linarith
  have hrad_hs : (3 / 2 * κ) ^ 2 + 2 * π * (Δ n : ℝ) < (π / 2) ^ 2 := by
    nlinarith [Real.pi_pos, hn, hδ₀_4]
  have hub := norm_tip_sub_cis_zero_le (hrest_val n) hrn_life hrn_Wcont hmM hMm hκ_pos hκ2 hrad_hs
  have hosc : (rn.W 0 + εw) - (rn.W 0 - εw) ≤ c₀ / 12 := by
    have : εw ≤ c₀ / 24 := min_le_right _ _; linarith
  have hsq1 : √(κ ^ 2 + 4 * (Δ n : ℝ)) ≤ 2 * κ := by
    apply Real.sqrt_le_iff.2; exact ⟨by positivity, by nlinarith [hn, hδ₀_2]⟩
  have hsq2 : √((3 / 2 * κ) ^ 2 + 2 * π * (Δ n : ℝ)) ≤ 2 * κ := by
    apply Real.sqrt_le_iff.2; exact ⟨by positivity, by nlinarith [Real.pi_pos, hn, hδ₀_3]⟩
  have hterm1 : 2 / κ * (Δ n : ℝ) < c₀ / 8 := by
    have : 2 / κ * (Δ n : ℝ) < 2 / κ * δ₀ := mul_lt_mul_of_pos_left hn (by positivity)
    linarith
  linarith

end IGBlueprint.Lib.N24_2
