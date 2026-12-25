import MoT.S12R1Def

/-!
# 12-R1, part A: dyadic pieces, chains of centre points, square sums of the diameters

`R > 0`, interval `[-R, R]`, dyadic pieces `dyI R k j` of the zipper library.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex MeasureTheory Metric QuantumZipper.JS
open scoped ENNReal

namespace MoT.S12R1

variable {R : ℝ}

/-- The piece `(k, j)` of `[-R, R]` as a subset of the plane. -/
def pc (R : ℝ) (k j : ℕ) : Set ℂ := (fun t : ℝ => (t : ℂ)) '' dyI R k j

lemma len_eq (R : ℝ) (n : ℕ) : (R - -R) / 2 ^ n = dyLen R n := by
  unfold dyLen; ring

lemma cen_eq (R : ℝ) (n j : ℕ) : cen (-R) R n j =
    ((-R + (j + 1 / 2) * dyLen R n : ℝ) : ℂ) + ((dyLen R n : ℝ) : ℂ) * I := by
  rw [cen, len_eq]

lemma isCompact_pc (R : ℝ) (k j : ℕ) : IsCompact (pc R k j) :=
  isCompact_Icc.image continuous_ofReal

lemma pc_subset_base (hR : 0 ≤ R) {k j : ℕ} (hj : j < 2 ^ k) : pc R k j ⊆ base (-R) R :=
  image_mono (dyI_subset_Icc hR hj)

lemma pc_nonempty (hR : 0 ≤ R) (k j : ℕ) : (pc R k j).Nonempty := by
  refine ⟨_, -R + j * dyLen R k, ⟨le_rfl, ?_⟩, rfl⟩
  have := dyLen_nonneg hR k
  nlinarith

/-- A nested chain of pieces around a point. -/
lemma exists_chain (hR : 0 ≤ R) {n j : ℕ} {x : ℝ} (hx : x ∈ dyI R n j) :
    ∃ J : ℕ → ℕ, J 0 = j ∧ (∀ m, J (m + 1) / 2 = J m) ∧ (∀ m, x ∈ dyI R (n + m) (J m)) ∧
      ∀ m, J m / 2 ^ m = j := by
  have step : ∀ m, ∀ p : {i : ℕ // x ∈ dyI R (n + m) i},
      ∃ q : {i : ℕ // x ∈ dyI R (n + (m + 1)) i}, q.1 / 2 = p.1 := by
    intro m p
    obtain ⟨i, hi, hxi⟩ := exists_dyI_desc hR p.2 1
    exact ⟨⟨i, hxi⟩, by simpa using hi⟩
  choose f hf using step
  let J : ∀ m, {i : ℕ // x ∈ dyI R (n + m) i} := fun m => Nat.rec ⟨j, hx⟩ (fun m p => f m p) m
  have h1 : ∀ m, (J (m + 1)).1 / 2 = (J m).1 := fun m => hf m (J m)
  refine ⟨fun m => (J m).1, rfl, h1, fun m => (J m).2, fun m => ?_⟩
  induction m with
  | zero => simp [J]
  | succ m ih => rw [pow_succ', ← Nat.div_div_eq_div_mul]; simp only [h1]; exact ih

/-- The segment `(k + 1, j)` lies in the top box of the parent. -/
lemma seg_subset_topBox (hR : 0 < R) (k j : ℕ) :
    seg (-R) R (k + 1) j ⊆ topBox R k (j / 2) := by
  have hconv : Convex ℝ (topBox R k (j / 2)) :=
    ((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm)
  have hl := dyLen_pos hR k
  refine hconv.segment_subset ?_ ?_
  · rw [cen_eq, topBox, mem_reProdIm, re_ofReal_add_mul_I, im_ofReal_add_mul_I]
    refine ⟨dyI_child_subset hR.le k j ?_, ?_⟩
    · have := dyLen_pos hR (k + 1)
      constructor <;> nlinarith
    · rw [dyLen_succ]; constructor <;> linarith
  · rw [cen_eq, topBox, mem_reProdIm, re_ofReal_add_mul_I, im_ofReal_add_mul_I]
    simp only [Nat.add_sub_cancel]
    refine ⟨?_, ?_⟩
    · constructor <;> nlinarith
    · constructor <;> linarith

lemma topBox_subset_bigBox (hR : 0 < R) (k j : ℕ) : topBox R k j ⊆ bigBox R k j := by
  intro z hz
  have hl := dyLen_pos hR k
  rw [topBox, mem_reProdIm] at hz
  rw [bigBox, mem_reProdIm]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma dist_bigBox (hR : 0 < R) {k j : ℕ} {x : ℝ} (hx : x ∈ dyI R k j) {z : ℂ}
    (hz : z ∈ bigBox R k j) : dist z x ≤ 3 * dyLen R k := by
  have hl := dyLen_pos hR k
  rw [bigBox, mem_reProdIm] at hz
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  obtain ⟨h5, h6⟩ := hx
  rw [dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : |(z - x).re| ≤ 5 * dyLen R k / 4 := by
    rw [sub_re, ofReal_re, abs_le]; constructor <;> linarith
  have e2 : |(z - x).im| ≤ 5 * dyLen R k / 4 := by
    rw [sub_im, ofReal_im, abs_le]; constructor <;> linarith
  linarith

lemma cen_mem_seg (n j : ℕ) : cen (-R) R n j ∈ seg (-R) R n j := left_mem_segment _ _ _

lemma cen_parent_mem_seg (n j : ℕ) : cen (-R) R n (j / 2) ∈ seg (-R) R (n + 1) j :=
  right_mem_segment _ _ _

lemma dist_cen (hR : 0 < R) {k j : ℕ} {x : ℝ} (hx : x ∈ dyI R k j) :
    dist (cen (-R) R k j) x ≤ 3 * dyLen R k := by
  refine dist_bigBox hR hx (topBox_subset_bigBox hR _ _ ?_)
  have hl := dyLen_pos hR k
  rw [cen_eq, topBox, mem_reProdIm, re_ofReal_add_mul_I, im_ofReal_add_mul_I]
  constructor <;> constructor <;> nlinarith

/-- The weights of the descendants (of all levels) of the piece `(n, j)`. -/
def desc (w : ℕ → ℕ → ℝ≥0∞) (n j : ℕ) : ℝ≥0∞ :=
  ∑' m : ℕ, ∑ j' ∈ Finset.range (2 ^ (n + m)) with j' / 2 ^ m = j, w (n + m) j'

lemma sum_fiber (f : ℕ → ℝ≥0∞) (n m : ℕ) :
    ∑ j ∈ Finset.range (2 ^ n), ∑ j' ∈ Finset.range (2 ^ (n + m)) with j' / 2 ^ m = j, f j' =
      ∑ j' ∈ Finset.range (2 ^ (n + m)), f j' := by
  refine Finset.sum_fiberwise_of_maps_to (fun j' hj' => ?_) _
  rw [Finset.mem_range] at hj' ⊢
  rwa [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]

lemma sum_desc (w : ℕ → ℕ → ℝ≥0∞) (n : ℕ) : ∑ j ∈ Finset.range (2 ^ n), desc w n j =
    ∑' m : ℕ, ∑ j ∈ Finset.range (2 ^ (n + m)), w (n + m) j := by
  unfold desc
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  exact tsum_congr fun m => sum_fiber _ n m

lemma le_fiber (f : ℕ → ℝ≥0∞) {n m j i : ℕ} (hj : j < 2 ^ n) (hi : i / 2 ^ m = j) :
    f i ≤ ∑ j' ∈ Finset.range (2 ^ (n + m)) with j' / 2 ^ m = j, f j' :=
  Finset.single_le_sum (f := f) (fun _ _ => zero_le)
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_two_pow_of_div hi hj), hi⟩)

/-- **Chain of centre points**: the distance of the image of the centre point over a piece to the
image of a point of the piece, for a map continuous at this point along the centre points. -/
lemma edist_chain (G : ℂ → ℂ) {n : ℕ} {x : ℝ} {J : ℕ → ℕ} (h1 : ∀ m, J (m + 1) / 2 = J m)
    (hG : Tendsto (fun m => G (cen (-R) R (n + m) (J m))) atTop (𝓝 (G x))) :
    edist (G (cen (-R) R n (J 0))) (G x) ≤
      ∑' m, ediam (G '' seg (-R) R (n + (m + 1)) (J (m + 1))) := by
  refine edist_le_tsum_of_edist_le_of_tendsto₀ _ (fun m => ?_) hG
  refine edist_le_ediam_of_mem (mem_image_of_mem G ?_) (mem_image_of_mem G (cen_mem_seg _ _))
  rw [← h1 m]
  exact cen_parent_mem_seg _ _

lemma tendsto_cen (hR : 0 < R) {n : ℕ} {x : ℝ} {J : ℕ → ℕ}
    (h2 : ∀ m, x ∈ dyI R (n + m) (J m)) :
    Tendsto (fun m => cen (-R) R (n + m) (J m)) atTop (𝓝 (x : ℂ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hl : Tendsto (fun m => 3 * dyLen R (n + m)) atTop (𝓝 0) := by
    have := (((tendsto_add_atTop_iff_nat n).2 (tendsto_dyLen R)).congr
      fun m => by rw [Nat.add_comm]).const_mul 3
    simpa using this
  exact squeeze_zero (fun _ => dist_nonneg) (fun m => dist_cen hR (h2 m)) hl

/-- **Square sums of the diameters of the images of the pieces.** If the square sums of the image
diameters of the segments of level `k ≥ k₀` are at most `C r ^ (2 k)`, `r < 1`, then the square sum
of the image diameters of all pieces of level `≥ k₀` is finite. -/
theorem tsum_ediam_pc_lt_top (hR : 0 < R) {F : ℂ → ℂ} {k₀ : ℕ}
    (hF : ∀ n j x, k₀ ≤ n → j < 2 ^ n → x ∈ dyI R n j → ∀ J : ℕ → ℕ,
      (∀ m, x ∈ dyI R (n + m) (J m)) → (∀ m, J m / 2 ^ m = j) →
      Tendsto (fun m => F (cen (-R) R (n + m) (J m))) atTop (𝓝 (F x)))
    {C r : ℝ≥0∞} (hC : C ≠ ⊤) (hr0 : r ≠ 0) (hr1 : r < 1)
    (hs : ∀ k, k₀ ≤ k →
      ∑ j ∈ Finset.range (2 ^ k), ediam (F '' seg (-R) R k j) ^ 2 ≤ C * r ^ (2 * k)) :
    ∑' n : ℕ, ∑ j ∈ Finset.range (2 ^ (k₀ + n)), ediam (F '' pc R (k₀ + n) j) ^ 2 < ⊤ := by
  have hrt : r ≠ ⊤ := hr1.ne_top
  have hQ : 1 < r⁻¹ := ENNReal.one_lt_inv.2 hr1
  have hQt : r⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hr0
  set D : ℝ≥0∞ := (1 - r⁻¹⁻¹)⁻¹ with hD
  have hDt : D ≠ ⊤ := by
    rw [hD, inv_inv]; exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr1).ne'
  set u : ℕ → ℕ → ℝ≥0∞ := fun k j => ediam (F '' seg (-R) R k j) with hu
  set E : ℕ → ℕ → ℝ≥0∞ := fun n j => (∑' m : ℕ, r⁻¹ ^ m *
    ∑ j' ∈ Finset.range (2 ^ (n + m)) with j' / 2 ^ m = j, u (n + m) j' ^ 2) * D with hE
  -- one piece
  have hone : ∀ n j, k₀ ≤ n → j < 2 ^ n → ediam (F '' pc R n j) ^ 2 ≤ 4 * E n j := by
    intro n j hn hj
    have hpt : ∀ x ∈ dyI R n j, edist (F (cen (-R) R n j)) (F x) ≤ E n j ^ (1 / 2 : ℝ) := by
      intro x hx
      obtain ⟨J, hJ0, hJ1, hJ2, hJ3⟩ := exists_chain hR.le hx
      have h := edist_chain F hJ1 (hF n j x hn hj hx J hJ2 hJ3)
      rw [hJ0] at h
      have h' : edist (F (cen (-R) R n j)) (F x) ≤ ∑' m, u (n + m) (J m) :=
        h.trans (ENNReal.tsum_comp_le_tsum_of_injective (f := fun m : ℕ => m + 1)
          (add_left_injective 1) (fun m => u (n + m) (J m)))
      have h2 : edist (F (cen (-R) R n j)) (F x) ^ 2 ≤ E n j := by
        refine (pow_le_pow_left₀ zero_le h' 2).trans
          ((sq_tsum_le_mul_tsum_sq hQ hQt _).trans ?_)
        rw [hE]
        refine mul_le_mul_left (ENNReal.tsum_le_tsum fun m => mul_le_mul_right ?_ _) _
        exact le_fiber (fun i => u (n + m) i ^ 2) hj (hJ3 m)
      calc edist (F (cen (-R) R n j)) (F x)
          = (edist (F (cen (-R) R n j)) (F x) ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        _ ≤ _ := ENNReal.rpow_le_rpow h2 (by norm_num)
    have hdi : ediam (F '' pc R n j) ≤ 2 * E n j ^ (1 / 2 : ℝ) := by
      refine ediam_le ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine (edist_triangle_left _ _ (F (cen (-R) R n j))).trans ?_
      rw [two_mul]
      exact add_le_add (hpt x hx) (hpt y hy)
    refine (pow_le_pow_left₀ zero_le hdi 2).trans (le_of_eq ?_)
    rw [mul_pow, ← ENNReal.rpow_natCast (E n j ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul]
    norm_num
  -- one level
  have hlev : ∀ n, k₀ ≤ n → ∑ j ∈ Finset.range (2 ^ n), ediam (F '' pc R n j) ^ 2 ≤
      4 * (C * r ^ n * (1 - r)⁻¹ * D) := by
    intro n hn
    calc ∑ j ∈ Finset.range (2 ^ n), ediam (F '' pc R n j) ^ 2
        ≤ ∑ j ∈ Finset.range (2 ^ n), 4 * E n j :=
          Finset.sum_le_sum fun j hj => hone n j hn (Finset.mem_range.1 hj)
      _ = 4 * ((∑' m : ℕ, r⁻¹ ^ m * ∑ j' ∈ Finset.range (2 ^ (n + m)), u (n + m) j' ^ 2) * D) := by
          rw [← Finset.mul_sum, hE, ← Finset.sum_mul,
            ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          congr 2
          refine tsum_congr fun m => ?_
          rw [← Finset.mul_sum, sum_fiber (fun i => u (n + m) i ^ 2) n m]
      _ ≤ 4 * ((∑' m : ℕ, C * r ^ n * r ^ m) * D) := by
          refine mul_le_mul_right (mul_le_mul_left (ENNReal.tsum_le_tsum fun m => ?_) _) _
          calc r⁻¹ ^ m * ∑ j' ∈ Finset.range (2 ^ (n + m)), u (n + m) j' ^ 2
              ≤ r⁻¹ ^ m * (C * r ^ (2 * (n + m))) := by gcongr; exact hs _ (by omega)
            _ = C * r ^ n * r ^ n * r ^ m * (r⁻¹ ^ m * r ^ m) := by ring
            _ = C * r ^ n * r ^ n * r ^ m := by
                rw [← mul_pow, ENNReal.inv_mul_cancel hr0 hrt, one_pow, mul_one]
            _ ≤ C * r ^ n * 1 * r ^ m := by gcongr; exact pow_le_one₀ zero_le hr1.le
            _ = C * r ^ n * r ^ m := by ring
      _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hinv : (1 - r)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr1).ne'
  calc ∑' n : ℕ, ∑ j ∈ Finset.range (2 ^ (k₀ + n)), ediam (F '' pc R (k₀ + n) j) ^ 2
      ≤ ∑' n : ℕ, 4 * (C * (1 - r)⁻¹ * D) * r ^ n := by
        refine ENNReal.tsum_le_tsum fun n => (hlev _ (by omega)).trans ?_
        calc 4 * (C * r ^ (k₀ + n) * (1 - r)⁻¹ * D)
            = 4 * (C * (1 - r)⁻¹ * D) * r ^ n * r ^ k₀ := by ring
          _ ≤ 4 * (C * (1 - r)⁻¹ * D) * r ^ n * 1 := by gcongr; exact pow_le_one₀ zero_le hr1.le
          _ = _ := mul_one _
    _ = 4 * (C * (1 - r)⁻¹ * D) * (1 - r)⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ?_) hinv.lt_top
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top hinv.lt_top) hDt.lt_top

end MoT.S12R1
