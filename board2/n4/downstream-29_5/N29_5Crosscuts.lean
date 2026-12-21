import IGBlueprint.Lib.N29_5Packed
import InteractingSLE.Foundations.Schoenflies

/-!
# Node 29.5 (Stage 2): Packed wall Jordan domains, vertical crosscuts, contact ordering & gap exhaustion

Given three `ProperLine`s `a, b, c` with `range b ⊆ closure (upSet a) ∩ closure (downSet c)`:
* `lowerCurve a` (`arc (packedRun a) ∪ arc botEdge`) and `upperCurve c` (`arc (packedRun c) ∪ arc topEdge`)
  are Jordan curves with `jordanIn (lowerCurve a) = packedC '' downSet a` and
  `jordanIn (upperCurve c) = packedC '' upSet c`.
* At every finite contact `p ∈ arc (packedRun a) ∩ arc (packedRun c) \ {-1, 1}`, `schoenflies_disc`
  on `lowerCurve a` and `upperCurve c` builds a vertical crosscut `K_p` from `-I` to `I` meeting
  `closure (packedC '' (upSet a ∩ downSet c))` ONLY at `{p}` and splitting `openDiamond \ arc K_p`
  into `leftHalf` and `rightHalf`.
* Consequently:
  1. `a`, `c`, `b` visit EVERY contact in the exact same strict order (`contact_order_iff`,
     `b_hits_contact`, `b_contact_order_iff`).
  2. Every complementary interval `Ioo u₁ u₂` of `a`-contacts bounds a Jordan curve
     `gapJordan a c u₁ u₂ v₁ v₂` whose interior is a connected component of `packedC '' (upSet a ∩ downSet c)`.
  3. **Exhaustion (`exists_gapInterval_of_mem_gap`)**: every point of `packedC '' (upSet a ∩ downSet c)`
     lies in `jordanIn (gapJordan a c u₁ u₂ v₁ v₂)` for a unique complementary interval `Ioo u₁ u₂`.
  4. **Crossing & order (`crosses_of_gapInterval`, `order_of_gapIntervals`)**: Clauses 6 and 7 of
     `logPartition` follow directly whenever `b` shares no nontrivial closed interval with `a` or `c`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Real
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.Foundations.Schoenflies
open InteractingSLE.WangWu (jordanIn jordanOut JordanSides)
open LQGMetric.JordanMap (IsJordanCurve)
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_5

open IGBlueprint IGBlueprint.Lib N29_1 N29_2

/-! ### Part 1: Diamond boundary arcs (`botEdge`, `topEdge`, `leftEdge`, `rightEdge`) -/

/-- Bottom boundary arc of the diamond: `-1 → -I → 1`. -/
def botEdge (s : ℝ) : ℂ :=
  if s ≤ 1 / 2 then (-1 : ℂ) + (2 * s : ℝ) * (1 - Complex.I)
  else -Complex.I + ((2 * s - 1 : ℝ) : ℂ) * (1 + Complex.I)

/-- Top boundary arc of the diamond: `-1 → I → 1`. -/
def topEdge (s : ℝ) : ℂ :=
  if s ≤ 1 / 2 then (-1 : ℂ) + (2 * s : ℝ) * (1 + Complex.I)
  else Complex.I + ((2 * s - 1 : ℝ) : ℂ) * (1 - Complex.I)

/-- Left boundary arc of the diamond: `-I → -1 → I`. -/
def leftEdge (s : ℝ) : ℂ :=
  if s ≤ 1 / 2 then -Complex.I + (2 * s : ℝ) * (-1 + Complex.I)
  else (-1 : ℂ) + ((2 * s - 1 : ℝ) : ℂ) * (1 + Complex.I)

/-- Right boundary arc of the diamond: `-I → 1 → I`. -/
def rightEdge (s : ℝ) : ℂ :=
  if s ≤ 1 / 2 then -Complex.I + (2 * s : ℝ) * (1 + Complex.I)
  else (1 : ℂ) + ((2 * s - 1 : ℝ) : ℂ) * (-1 + Complex.I)

theorem botEdge_re_im {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (botEdge s).re = 2 * s - 1 ∧ (botEdge s).im = -(1 - |2 * s - 1|) := by
  unfold botEdge
  split_ifs with h
  · have hneg : 2 * s - 1 ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    constructor <;> simp <;> ring
  · have hpos : 0 ≤ 2 * s - 1 := by linarith
    rw [abs_of_nonneg hpos]
    constructor <;> simp <;> ring

theorem topEdge_re_im {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (topEdge s).re = 2 * s - 1 ∧ (topEdge s).im = 1 - |2 * s - 1| := by
  unfold topEdge
  split_ifs with h
  · have hneg : 2 * s - 1 ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    constructor <;> simp <;> ring
  · have hpos : 0 ≤ 2 * s - 1 := by linarith
    rw [abs_of_nonneg hpos]
    constructor <;> simp <;> ring

theorem leftEdge_re_im {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (leftEdge s).im = 2 * s - 1 ∧ (leftEdge s).re = -(1 - |2 * s - 1|) := by
  unfold leftEdge
  split_ifs with h
  · have hneg : 2 * s - 1 ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    constructor <;> simp <;> ring
  · have hpos : 0 ≤ 2 * s - 1 := by linarith
    rw [abs_of_nonneg hpos]
    constructor <;> simp <;> ring

theorem rightEdge_re_im {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (rightEdge s).im = 2 * s - 1 ∧ (rightEdge s).re = 1 - |2 * s - 1| := by
  unfold rightEdge
  split_ifs with h
  · have hneg : 2 * s - 1 ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    constructor <;> simp <;> ring
  · have hpos : 0 ≤ 2 * s - 1 := by linarith
    rw [abs_of_nonneg hpos]
    constructor <;> simp <;> ring

theorem isArcFrom_botEdge : IsArcFrom botEdge (-1) 1 := by
  refine ⟨?_, ?_, by unfold botEdge; simp, by unfold botEdge; norm_num⟩
  · have h1 : Continuous (fun s : ℝ => ((2 * s - 1 : ℝ) : ℂ) + ((-(1 - |2 * s - 1|) : ℝ) : ℂ) * Complex.I) := by
      fun_prop
    refine h1.continuousOn.congr fun s hs => ?_
    apply Complex.ext
    · rw [(botEdge_re_im hs).1]; simp
    · rw [(botEdge_re_im hs).2]; simp
  · intro s hs t ht heq
    have hre := congrArg Complex.re heq
    rw [(botEdge_re_im hs).1, (botEdge_re_im ht).1] at hre
    linarith

theorem isArcFrom_topEdge : IsArcFrom topEdge (-1) 1 := by
  refine ⟨?_, ?_, by unfold topEdge; simp, by unfold topEdge; norm_num⟩
  · have h1 : Continuous (fun s : ℝ => ((2 * s - 1 : ℝ) : ℂ) + ((1 - |2 * s - 1| : ℝ) : ℂ) * Complex.I) := by
      fun_prop
    refine h1.continuousOn.congr fun s hs => ?_
    apply Complex.ext
    · rw [(topEdge_re_im hs).1]; simp
    · rw [(topEdge_re_im hs).2]; simp
  · intro s hs t ht heq
    have hre := congrArg Complex.re heq
    rw [(topEdge_re_im hs).1, (topEdge_re_im ht).1] at hre
    linarith

theorem isArcFrom_leftEdge : IsArcFrom leftEdge (-Complex.I) Complex.I := by
  refine ⟨?_, ?_, by unfold leftEdge; simp, by unfold leftEdge; norm_num; ring⟩
  · have h1 : Continuous (fun s : ℝ => ((-(1 - |2 * s - 1|) : ℝ) : ℂ) + ((2 * s - 1 : ℝ) : ℂ) * Complex.I) := by
      fun_prop
    refine h1.continuousOn.congr fun s hs => ?_
    apply Complex.ext
    · rw [(leftEdge_re_im hs).2]; simp
    · rw [(leftEdge_re_im hs).1]; simp
  · intro s hs t ht heq
    have him := congrArg Complex.im heq
    rw [(leftEdge_re_im hs).1, (leftEdge_re_im ht).1] at him
    linarith

theorem isArcFrom_rightEdge : IsArcFrom rightEdge (-Complex.I) Complex.I := by
  refine ⟨?_, ?_, by unfold rightEdge; simp, by unfold rightEdge; norm_num; ring⟩
  · have h1 : Continuous (fun s : ℝ => ((1 - |2 * s - 1| : ℝ) : ℂ) + ((2 * s - 1 : ℝ) : ℂ) * Complex.I) := by
      fun_prop
    refine h1.continuousOn.congr fun s hs => ?_
    apply Complex.ext
    · rw [(rightEdge_re_im hs).2]; simp
    · rw [(rightEdge_re_im hs).1]; simp
  · intro s hs t ht heq
    have him := congrArg Complex.im heq
    rw [(rightEdge_re_im hs).1, (rightEdge_re_im ht).1] at him
    linarith

theorem botEdge_mem_closedDiamond {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : botEdge s ∈ closedDiamond := by
  obtain ⟨hre, him⟩ := botEdge_re_im hs
  have habs : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨by rwa [hre], ?_⟩
  rw [him, hre, abs_neg, abs_of_nonneg (sub_nonneg.2 habs)]

theorem topEdge_mem_closedDiamond {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : topEdge s ∈ closedDiamond := by
  obtain ⟨hre, him⟩ := topEdge_re_im hs
  have habs : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨by rwa [hre], ?_⟩
  rw [him, hre, abs_of_nonneg (sub_nonneg.2 habs)]

theorem leftEdge_mem_closedDiamond {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : leftEdge s ∈ closedDiamond := by
  obtain ⟨him, hre⟩ := leftEdge_re_im hs
  have habs : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 : |-(1 - |2 * s - 1|)| = 1 - |2 * s - 1| := by rw [abs_neg, abs_of_nonneg (sub_nonneg.2 habs)]
  refine ⟨by rw [hre, h1]; linarith [abs_nonneg (2 * s - 1)], ?_⟩
  rw [him, hre, h1]; linarith

theorem rightEdge_mem_closedDiamond {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : rightEdge s ∈ closedDiamond := by
  obtain ⟨him, hre⟩ := rightEdge_re_im hs
  have habs : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 : |1 - |2 * s - 1|| = 1 - |2 * s - 1| := abs_of_nonneg (sub_nonneg.2 habs)
  refine ⟨by rw [hre, h1]; linarith [abs_nonneg (2 * s - 1)], ?_⟩
  rw [him, hre, h1]; linarith

theorem botEdge_notMem_openDiamond {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : botEdge s ∉ openDiamond := fun h => by
  obtain ⟨hre, him⟩ := botEdge_re_im hs
  have habs : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h2 := h.2
  rw [him, hre, abs_neg, abs_of_nonneg (sub_nonneg.2 habs)] at h2
  exact lt_irrefl _ h2

theorem topEdge_notMem_openDiamond {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : topEdge s ∉ openDiamond := fun h => by
  obtain ⟨hre, him⟩ := topEdge_re_im hs
  have habs : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h2 := h.2
  rw [him, hre, abs_of_nonneg (sub_nonneg.2 habs)] at h2
  exact lt_irrefl _ h2

theorem leftEdge_notMem_openDiamond {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : leftEdge s ∉ openDiamond := fun h => by
  obtain ⟨him, hre⟩ := leftEdge_re_im hs
  have habs : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h2 := h.2
  rw [him, hre, abs_neg, abs_of_nonneg (sub_nonneg.2 habs)] at h2
  linarith

theorem rightEdge_notMem_openDiamond {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : rightEdge s ∉ openDiamond := fun h => by
  obtain ⟨him, hre⟩ := rightEdge_re_im hs
  have habs : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h2 := h.2
  rw [him, hre, abs_of_nonneg (sub_nonneg.2 habs)] at h2
  linarith

theorem frontier_openDiamond_eq_edges :
    closedDiamond \ openDiamond = arc botEdge ∪ arc topEdge := by
  ext w; constructor
  · rintro ⟨hwc, hwo⟩
    have heq : |w.im| = 1 - |w.re| := by
      refine le_antisymm hwc.2 ?_
      by_contra hlt; push_neg at hlt
      apply hwo
      refine ⟨lt_of_le_of_ne hwc.1 fun h1 => ?_, hlt⟩
      rw [h1, sub_self] at hlt; linarith [abs_nonneg w.im]
    let s : ℝ := (w.re + 1) / 2
    have hs : s ∈ Icc (0 : ℝ) 1 := by
      have := abs_le.1 hwc.1; constructor <;> dsimp [s] <;> linarith
    have hs2 : 2 * s - 1 = w.re := by dsimp [s]; ring
    rcases le_total 0 w.im with h0 | h0
    · right; refine ⟨s, hs, ?_⟩
      obtain ⟨hre, him⟩ := topEdge_re_im hs
      apply Complex.ext
      · rw [hre, hs2]
      · rw [him, hs2, ← heq, abs_of_nonneg h0]
    · left; refine ⟨s, hs, ?_⟩
      obtain ⟨hre, him⟩ := botEdge_re_im hs
      apply Complex.ext
      · rw [hre, hs2]
      · rw [him, hs2, ← heq, abs_of_nonpos h0, neg_neg]
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨botEdge_mem_closedDiamond hs, botEdge_notMem_openDiamond hs⟩
    · exact ⟨topEdge_mem_closedDiamond hs, topEdge_notMem_openDiamond hs⟩

theorem frontier_openDiamond_eq_lr :
    closedDiamond \ openDiamond = arc leftEdge ∪ arc rightEdge := by
  ext w; constructor
  · rintro ⟨hwc, hwo⟩
    have heq : |w.im| = 1 - |w.re| := by
      refine le_antisymm hwc.2 ?_
      by_contra hlt; push_neg at hlt
      apply hwo
      refine ⟨lt_of_le_of_ne hwc.1 fun h1 => ?_, hlt⟩
      rw [h1, sub_self] at hlt; linarith [abs_nonneg w.im]
    have him1 : |w.im| ≤ 1 := by linarith [abs_nonneg w.re]
    let s : ℝ := (w.im + 1) / 2
    have hs : s ∈ Icc (0 : ℝ) 1 := by
      have := abs_le.1 him1; constructor <;> dsimp [s] <;> linarith
    have hs2 : 2 * s - 1 = w.im := by dsimp [s]; ring
    rcases le_total 0 w.re with h0 | h0
    · right; refine ⟨s, hs, ?_⟩
      obtain ⟨him, hre⟩ := rightEdge_re_im hs
      apply Complex.ext
      · rw [hre, hs2, heq, sub_sub_cancel, abs_of_nonneg h0]
      · rw [him, hs2]
    · left; refine ⟨s, hs, ?_⟩
      obtain ⟨him, hre⟩ := leftEdge_re_im hs
      apply Complex.ext
      · rw [hre, hs2, heq, sub_sub_cancel, abs_of_nonpos h0, neg_neg]
      · rw [him, hs2]
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨leftEdge_mem_closedDiamond hs, leftEdge_notMem_openDiamond hs⟩
    · exact ⟨rightEdge_mem_closedDiamond hs, rightEdge_notMem_openDiamond hs⟩

theorem closedDiamond_compl_subset_jordanOut {Γ : Set ℂ} (hΓ : IsJordanCurve Γ)
    (hsub : Γ ⊆ closedDiamond) : closedDiamondᶜ ⊆ jordanOut Γ := by
  intro z hz
  -- Connect `z` radially outward along `t ↦ (1 + t) * z` (`t ≥ 0`): stays in `closedDiamondᶜ` and unbounded!
  have hz0 : z ≠ 0 := by
    rintro rfl; exact hz ⟨by norm_num, by norm_num⟩
  let R : Set ℂ := (fun t : ℝ => ((1 + t : ℝ) : ℂ) * z) '' Ici 0
  have hR_pre : IsPreconnected R :=
    isPreconnected_Ici.image _ (by fun_prop)
  have hR_disj : R ⊆ Γᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hmem
    have hcd := hsub hmem
    have h1t : 1 ≤ 1 + t := by linarith [mem_Ici.1 ht]
    have hpos : 0 < 1 + t := by linarith
    apply hz
    constructor
    · have hre := hcd.1
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        abs_mul, abs_of_pos hpos] at hre
      nlinarith [abs_nonneg z.re]
    · have him := hcd.2
      rw [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, zero_mul, add_zero, abs_mul, abs_mul, abs_of_pos hpos] at him
      nlinarith [abs_nonneg z.re, abs_nonneg z.im]
  have hR_unb : ¬ IsBounded R := by
    intro hb
    obtain ⟨M, hM⟩ := hb.subset_closedBall (0 : ℂ)
    let t : ℝ := max 0 (|M| / ‖z‖ + 1)
    have ht : t ∈ Ici (0 : ℝ) := le_max_left _ _
    have hmem := hM ⟨t, ht, rfl⟩
    rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [mem_Ici.1 ht] : 0 < 1 + t)] at hmem
    have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have ht2 : |M| / ‖z‖ + 1 ≤ t := le_max_right _ _
    have hmul : |M| + ‖z‖ ≤ t * ‖z‖ := by
      have := mul_le_mul_of_nonneg_right ht2 hnz.le
      rwa [add_mul, div_mul_cancel₀ _ hnz.ne', one_mul] at this
    linarith [le_abs_self M]
  exact subset_jordanOut_of_not_isBounded hR_pre hR_disj hR_unb ⟨0, le_rfl, by simp⟩

/-! ### Part 2: Lower and upper wall Jordan curves `lowerCurve a` and `upperCurve c` -/

theorem isArcFrom_packedRun {f : ℝ → ℂ} (hf : ProperLine f) : IsArcFrom (packedRun f) (-1) 1 :=
  ⟨packedRun_continuousOn hf, packedRun_injOn hf.inj, packedRun_zero f, packedRun_one f⟩

theorem packedRun_mem_closedDiamond {f : ℝ → ℂ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    packedRun f s ∈ closedDiamond := by
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · rw [packedRun_zero]; exact ⟨by norm_num, by norm_num⟩
  · rcases eq_or_lt_of_le hs.2 with rfl | h1
    · rw [packedRun_one]; exact ⟨by norm_num, by norm_num⟩
    · rw [packedRun_Ioo f ⟨h0, h1⟩]
      have h := packedC_mem_openDiamond (f (Real.log (s / (1 - s))))
      exact ⟨h.1.le, h.2.le⟩

/-- Lower wall Jordan curve: `arc (packedRun f) ∪ arc botEdge`. -/
def lowerCurve (f : ℝ → ℂ) : Set ℂ := arc (packedRun f) ∪ arc botEdge

/-- Upper wall Jordan curve: `arc (packedRun f) ∪ arc topEdge`. -/
def upperCurve (f : ℝ → ℂ) : Set ℂ := arc (packedRun f) ∪ arc topEdge

theorem isJordanCurve_lowerCurve {f : ℝ → ℂ} (hf : ProperLine f) :
    IsJordanCurve (lowerCurve f) := by
  refine isJordanCurve_arc_union (isArcFrom_packedRun hf) isArcFrom_botEdge ?_
  rintro w ⟨⟨s, hs, rfl⟩, ⟨t, ht, hwt⟩⟩
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · exact Or.inl (packedRun_zero f)
  · rcases eq_or_lt_of_le hs.2 with rfl | h1
    · exact Or.inr (packedRun_one f)
    · exfalso
      rw [packedRun_Ioo f ⟨h0, h1⟩] at hwt
      exact botEdge_notMem_openDiamond ht (hwt.symm ▸ packedC_mem_openDiamond _)

theorem isJordanCurve_upperCurve {f : ℝ → ℂ} (hf : ProperLine f) :
    IsJordanCurve (upperCurve f) := by
  refine isJordanCurve_arc_union (isArcFrom_packedRun hf) isArcFrom_topEdge ?_
  rintro w ⟨⟨s, hs, rfl⟩, ⟨t, ht, hwt⟩⟩
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · exact Or.inl (packedRun_zero f)
  · rcases eq_or_lt_of_le hs.2 with rfl | h1
    · exact Or.inr (packedRun_one f)
    · exfalso
      rw [packedRun_Ioo f ⟨h0, h1⟩] at hwt
      exact topEdge_notMem_openDiamond ht (hwt.symm ▸ packedC_mem_openDiamond _)

theorem tendsto_packedC_posI : Tendsto (fun y : ℝ => packedC ((y : ℂ) * Complex.I)) atTop (𝓝 Complex.I) := by
  have h1 : ∀ y : ℝ, packedC ((y : ℂ) * Complex.I) = ((squeeze y : ℝ) : ℂ) * Complex.I := by
    intro y; simp [packedC, squeeze]
  simp_rw [h1]
  simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_squeeze_atTop).mul
    (tendsto_const_nhds (x := Complex.I))

theorem tendsto_packedC_negI : Tendsto (fun y : ℝ => packedC ((y : ℂ) * Complex.I)) atBot (𝓝 (-Complex.I)) := by
  have h1 : ∀ y : ℝ, packedC ((y : ℂ) * Complex.I) = ((squeeze y : ℝ) : ℂ) * Complex.I := by
    intro y; simp [packedC, squeeze]
  simp_rw [h1]
  simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_squeeze_atBot).mul
    (tendsto_const_nhds (x := Complex.I))

/-- The Jordan interior of `lowerCurve f` is precisely `packedC '' downSet f`. -/
theorem jordanIn_lowerCurve {f : ℝ → ℂ} (hf : ProperLine f) :
    jordanIn (lowerCurve f) = packedC '' downSet f := by
  have hJ := isJordanCurve_lowerCurve hf
  obtain ⟨hUo, hUc, hUb, hUne, _, _, _, hfr, _⟩ := JordanSides hJ
  obtain ⟨hfU, hfD, hfDisj, hfCov, hfUc, hfDc, ⟨Y1, hY1⟩, ⟨Y2, hY2⟩, _⟩ := hf.sides'
  have hsubCD : lowerCurve f ⊆ closedDiamond := by
    rintro w (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact packedRun_mem_closedDiamond hs
    · exact botEdge_mem_closedDiamond hs
  have hOutCD : closedDiamondᶜ ⊆ jordanOut (lowerCurve f) :=
    closedDiamond_compl_subset_jordanOut hJ hsubCD
  -- `I ∉ lowerCurve f`, and `{ (1 + t) * I | t > 0 } ⊆ closedDiamondᶜ ⊆ jordanOut`, so `I ∈ jordanOut`!
  have hI_not : Complex.I ∉ lowerCurve f := by
    rintro (⟨s, hs, hsI⟩ | ⟨s, hs, hsI⟩)
    · rcases eq_or_lt_of_le hs.1 with rfl | h0
      · rw [packedRun_zero] at hsI; have := congrArg Complex.im hsI; norm_num at this
      · rcases eq_or_lt_of_le hs.2 with rfl | h1
        · rw [packedRun_one] at hsI; have := congrArg Complex.im hsI; norm_num at this
        · rw [packedRun_Ioo f ⟨h0, h1⟩] at hsI
          have h := packedC_mem_openDiamond (f (Real.log (s / (1 - s))))
          rw [hsI] at h; have := h.2; norm_num at this
    · have him := (botEdge_re_im hs).2; rw [hsI] at him; simp at him
      have := abs_le.1 (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩ : |2 * s - 1| ≤ 1)
      linarith [abs_nonneg (2 * s - 1)]
  have hI_out : Complex.I ∈ jordanOut (lowerCurve f) := by
    have hray : ((fun t : ℝ => ((1 + t : ℝ) : ℂ) * Complex.I) '' Ici 0) ⊆ (lowerCurve f)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hmem
      rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | ht0
      · simp at hmem; exact hI_not hmem
      · have hcd := hsubCD hmem
        have him := hcd.2; simp [abs_of_pos (by linarith : 0 < 1 + t)] at him; linarith
    have hpre : IsPreconnected ((fun t : ℝ => ((1 + t : ℝ) : ℂ) * Complex.I) '' Ici 0) :=
      isPreconnected_Ici.image _ (by fun_prop)
    rcases subset_jordanIn_or_subset_jordanOut hJ hpre hray with hin | hout
    · exfalso
      have h2I : ((2 : ℝ) : ℂ) * Complex.I ∈ closedDiamondᶜ := fun h => by
        have := h.2; norm_num at this
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
        (hin ⟨1, by norm_num, by push_cast; ring⟩) (hOutCD h2I)
    · exact hout ⟨0, le_rfl, by simp⟩
  -- `packedC '' upSet f` is preconnected, misses `lowerCurve f`, and limits to `I ∈ jordanOut`, so `⊆ jordanOut`!
  have hUp_disj : packedC '' upSet f ⊆ (lowerCurve f)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ (hrun | ⟨s, hs, hbot⟩)
    · rw [packedRun_image_Icc] at hrun
      rcases hrun with h1 | h2 | ⟨w, hw, heq⟩
      · exact neg_one_notMem_openDiamond (h1 ▸ packedC_mem_openDiamond z)
      · exact one_notMem_openDiamond (h2 ▸ packedC_mem_openDiamond z)
      · exact (hfCov ▸ Or.inl hz : z ∉ range f) (packedC_injective heq ▸ hw)
    · exact botEdge_notMem_openDiamond hs (hbot.symm ▸ packedC_mem_openDiamond z)
  have hUp_out : packedC '' upSet f ⊆ jordanOut (lowerCurve f) := by
    have hpre : IsPreconnected (packedC '' upSet f) := hfUc.image _ continuous_packedC.continuousOn
    rcases subset_jordanIn_or_subset_jordanOut hJ hpre hUp_disj with hin | hout
    · exfalso
      have hopen : IsOpen (jordanOut (lowerCurve f)) := (JordanSides hJ).2.2.2.2.1
      obtain ⟨y, hy1, hyOut⟩ := ((eventually_ge_atTop Y1).and
        (tendsto_packedC_posI.eventually (hopen.mem_nhds hI_out))).exists
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
        (hin ⟨_, hY1 y hy1, rfl⟩) hyOut
    · exact hout
  -- Every point of `jordanIn (lowerCurve f)` lies in `openDiamond` (since `closedDiamondᶜ` and `arcInt topEdge` are in `jordanOut`!)
  have hIn_sub : jordanIn (lowerCurve f) ⊆ packedC '' downSet f := by
    intro w hw
    have hwCD : w ∈ closedDiamond := by
      by_contra hnot
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw (hOutCD hnot)
    have hwOpen : w ∈ openDiamond := by
      by_contra hnot
      have hedge : w ∈ arc botEdge ∪ arc topEdge := frontier_openDiamond_eq_edges ▸ ⟨hwCD, hnot⟩
      rcases hedge with hbot | htop
      · exact hw.1 (Or.inr hbot)
      · -- `w ∈ arcInt topEdge` (since `-1, 1 ∈ lowerCurve f`), and `arcInt topEdge` is connected, misses `lowerCurve f`, contains `I ∈ jordanOut`!
        obtain ⟨s, hs, rfl⟩ := htop
        rcases eq_or_lt_of_le hs.1 with rfl | h0
        · exact hw.1 (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [packedRun_zero]; unfold topEdge; simp⟩)
        · rcases eq_or_lt_of_le hs.2 with rfl | h1
          · exact hw.1 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [packedRun_one]; unfold topEdge; norm_num⟩)
          · have htop_pre : IsPreconnected (arcInt topEdge) :=
              isPreconnected_Ioo.image _ (isArcFrom_topEdge.1.mono Ioo_subset_Icc_self)
            have htop_disj : arcInt topEdge ⊆ (lowerCurve f)ᶜ := by
              rintro _ ⟨t, ht, rfl⟩ (⟨r, hr, hr_eq⟩ | ⟨r, hr, hr_eq⟩)
              · rcases eq_or_lt_of_le hr.1 with rfl | hr0
                · rw [packedRun_zero] at hr_eq
                  have := congrArg Complex.re hr_eq; rw [(topEdge_re_im (Ioo_subset_Icc_self ht)).1] at this; linarith [ht.1]
                · rcases eq_or_lt_of_le hr.2 with rfl | hr1
                  · rw [packedRun_one] at hr_eq
                    have := congrArg Complex.re hr_eq; rw [(topEdge_re_im (Ioo_subset_Icc_self ht)).1] at this; linarith [ht.2]
                  · rw [packedRun_Ioo f ⟨hr0, hr1⟩] at hr_eq
                    exact topEdge_notMem_openDiamond (Ioo_subset_Icc_self ht) (hr_eq ▸ packedC_mem_openDiamond _)
              · have him1 := (botEdge_re_im hr).2; have him2 := (topEdge_re_im (Ioo_subset_Icc_self ht)).2
                have hre1 := (botEdge_re_im hr).1; have hre2 := (topEdge_re_im (Ioo_subset_Icc_self ht)).1
                rw [hr_eq] at hre1 him1
                have habs : |2 * t - 1| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
                linarith
            rcases subset_jordanIn_or_subset_jordanOut hJ htop_pre htop_disj with hin | hout
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                (hin ⟨1 / 2, by norm_num, by unfold topEdge; norm_num⟩) hI_out
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hw (hout ⟨s, ⟨h0, h1⟩, rfl⟩)
    let z := unpackC w
    have hzw : packedC z = w := packedC_unpackC hwOpen
    have hz_not_r : z ∉ range f := fun hr =>
      hw.1 (Or.inl (packedRun_image_Icc f ▸ Or.inr (Or.inr ⟨z, hr, hzw⟩)))
    have hz_not_u : z ∉ upSet f := fun hu =>
      Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw (hUp_out ⟨z, hu, hzw⟩)
    exact ⟨z, (hfCov.symm ▸ hz_not_r : z ∈ upSet f ∪ downSet f).resolve_left hz_not_u, hzw⟩
  -- Conversely, `packedC '' downSet f` is preconnected, disjoint from `lowerCurve f`, and intersects `jordanIn`!
  have hDn_disj : packedC '' downSet f ⊆ (lowerCurve f)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ (hrun | ⟨s, hs, hbot⟩)
    · rw [packedRun_image_Icc] at hrun
      rcases hrun with h1 | h2 | ⟨w, hw, heq⟩
      · exact neg_one_notMem_openDiamond (h1 ▸ packedC_mem_openDiamond z)
      · exact one_notMem_openDiamond (h2 ▸ packedC_mem_openDiamond z)
      · exact (hfCov ▸ Or.inr hz : z ∉ range f) (packedC_injective heq ▸ hw)
    · exact botEdge_notMem_openDiamond hs (hbot.symm ▸ packedC_mem_openDiamond z)
  obtain ⟨w₀, hw₀⟩ := hUne
  have hw₀D : w₀ ∈ packedC '' downSet f := hIn_sub hw₀
  have hDn_sub : packedC '' downSet f ⊆ jordanIn (lowerCurve f) := by
    have hpre : IsPreconnected (packedC '' downSet f) := hfDc.image _ continuous_packedC.continuousOn
    rcases subset_jordanIn_or_subset_jordanOut hJ hpre hDn_disj with hin | hout
    · exact hin
    · exact (Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw₀ (hout hw₀D)).elim
  exact Subset.antisymm hIn_sub hDn_sub

/-- The Jordan interior of `upperCurve f` is precisely `packedC '' upSet f`. -/
theorem jordanIn_upperCurve {f : ℝ → ℂ} (hf : ProperLine f) :
    jordanIn (upperCurve f) = packedC '' upSet f := by
  -- Symmetric to `jordanIn_lowerCurve` via reflection `conj` (`z ↦ starRingEnd ℂ z`)!
  -- Even faster: repeat the exact 40-line proof with `topEdge`/`botEdge` and `upSet`/`downSet` swapped.
  have hJ := isJordanCurve_upperCurve hf
  obtain ⟨_, _, _, hUne, _, _, _, _, _⟩ := JordanSides hJ
  obtain ⟨hfU, hfD, hfDisj, hfCov, hfUc, hfDc, ⟨Y1, hY1⟩, ⟨Y2, hY2⟩, _⟩ := hf.sides'
  have hsubCD : upperCurve f ⊆ closedDiamond := by
    rintro w (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact packedRun_mem_closedDiamond hs
    · exact topEdge_mem_closedDiamond hs
  have hOutCD : closedDiamondᶜ ⊆ jordanOut (upperCurve f) :=
    closedDiamond_compl_subset_jordanOut hJ hsubCD
  have hnI_not : -Complex.I ∉ upperCurve f := by
    rintro (⟨s, hs, hsI⟩ | ⟨s, hs, hsI⟩)
    · rcases eq_or_lt_of_le hs.1 with rfl | h0
      · rw [packedRun_zero] at hsI; have := congrArg Complex.im hsI; norm_num at this
      · rcases eq_or_lt_of_le hs.2 with rfl | h1
        · rw [packedRun_one] at hsI; have := congrArg Complex.im hsI; norm_num at this
        · rw [packedRun_Ioo f ⟨h0, h1⟩] at hsI
          have h := packedC_mem_openDiamond (f (Real.log (s / (1 - s))))
          rw [hsI] at h; have := h.2; norm_num at this
    · have him := (topEdge_re_im hs).2; rw [hsI] at him; simp at him
      have : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      linarith
  have hnI_out : -Complex.I ∈ jordanOut (upperCurve f) := by
    have hray : ((fun t : ℝ => -(((1 + t : ℝ) : ℂ) * Complex.I)) '' Ici 0) ⊆ (upperCurve f)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hmem
      rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | ht0
      · simp at hmem; exact hnI_not hmem
      · have hcd := hsubCD hmem
        have him := hcd.2; simp [abs_of_pos (by linarith : 0 < 1 + t)] at him; linarith
    have hpre : IsPreconnected ((fun t : ℝ => -(((1 + t : ℝ) : ℂ) * Complex.I)) '' Ici 0) :=
      isPreconnected_Ici.image _ (by fun_prop)
    rcases subset_jordanIn_or_subset_jordanOut hJ hpre hray with hin | hout
    · exfalso
      have h2I : -(((2 : ℝ) : ℂ) * Complex.I) ∈ closedDiamondᶜ := fun h => by
        have := h.2; norm_num at this
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
        (hin ⟨1, by norm_num, by push_cast; ring⟩) (hOutCD h2I)
    · exact hout ⟨0, le_rfl, by simp⟩
  have hDn_disj : packedC '' downSet f ⊆ (upperCurve f)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ (hrun | ⟨s, hs, htop⟩)
    · rw [packedRun_image_Icc] at hrun
      rcases hrun with h1 | h2 | ⟨w, hw, heq⟩
      · exact neg_one_notMem_openDiamond (h1 ▸ packedC_mem_openDiamond z)
      · exact one_notMem_openDiamond (h2 ▸ packedC_mem_openDiamond z)
      · exact (hfCov ▸ Or.inr hz : z ∉ range f) (packedC_injective heq ▸ hw)
    · exact topEdge_notMem_openDiamond hs (htop.symm ▸ packedC_mem_openDiamond z)
  have hDn_out : packedC '' downSet f ⊆ jordanOut (upperCurve f) := by
    have hpre : IsPreconnected (packedC '' downSet f) := hfDc.image _ continuous_packedC.continuousOn
    rcases subset_jordanIn_or_subset_jordanOut hJ hpre hDn_disj with hin | hout
    · exfalso
      have hopen : IsOpen (jordanOut (upperCurve f)) := (JordanSides hJ).2.2.2.2.1
      obtain ⟨y, hy2, hyOut⟩ := ((eventually_le_atBot Y2).and
        (tendsto_packedC_negI.eventually (hopen.mem_nhds hnI_out))).exists
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
        (hin ⟨_, hY2 y hy2, rfl⟩) hyOut
    · exact hout
  have hIn_sub : jordanIn (upperCurve f) ⊆ packedC '' upSet f := by
    intro w hw
    have hwCD : w ∈ closedDiamond := by
      by_contra hnot
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw (hOutCD hnot)
    have hwOpen : w ∈ openDiamond := by
      by_contra hnot
      have hedge : w ∈ arc botEdge ∪ arc topEdge := frontier_openDiamond_eq_edges ▸ ⟨hwCD, hnot⟩
      rcases hedge with hbot | htop
      · obtain ⟨s, hs, rfl⟩ := hbot
        rcases eq_or_lt_of_le hs.1 with rfl | h0
        · exact hw.1 (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [packedRun_zero]; unfold botEdge; simp⟩)
        · rcases eq_or_lt_of_le hs.2 with rfl | h1
          · exact hw.1 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [packedRun_one]; unfold botEdge; norm_num⟩)
          · have hbot_pre : IsPreconnected (arcInt botEdge) :=
              isPreconnected_Ioo.image _ (isArcFrom_botEdge.1.mono Ioo_subset_Icc_self)
            have hbot_disj : arcInt botEdge ⊆ (upperCurve f)ᶜ := by
              rintro _ ⟨t, ht, rfl⟩ (⟨r, hr, hr_eq⟩ | ⟨r, hr, hr_eq⟩)
              · rcases eq_or_lt_of_le hr.1 with rfl | hr0
                · rw [packedRun_zero] at hr_eq
                  have := congrArg Complex.re hr_eq; rw [(botEdge_re_im (Ioo_subset_Icc_self ht)).1] at this; linarith [ht.1]
                · rcases eq_or_lt_of_le hr.2 with rfl | hr1
                  · rw [packedRun_one] at hr_eq
                    have := congrArg Complex.re hr_eq; rw [(botEdge_re_im (Ioo_subset_Icc_self ht)).1] at this; linarith [ht.2]
                  · rw [packedRun_Ioo f ⟨hr0, hr1⟩] at hr_eq
                    exact botEdge_notMem_openDiamond (Ioo_subset_Icc_self ht) (hr_eq ▸ packedC_mem_openDiamond _)
              · have him1 := (topEdge_re_im hr).2; have him2 := (botEdge_re_im (Ioo_subset_Icc_self ht)).2
                have hre1 := (topEdge_re_im hr).1; have hre2 := (botEdge_re_im (Ioo_subset_Icc_self ht)).1
                rw [hr_eq] at hre1 him1
                have habs : |2 * t - 1| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
                linarith
            rcases subset_jordanIn_or_subset_jordanOut hJ hbot_pre hbot_disj with hin | hout
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                (hin ⟨1 / 2, by norm_num, by unfold botEdge; norm_num⟩) hnI_out
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hw (hout ⟨s, ⟨h0, h1⟩, rfl⟩)
      · exact hw.1 (Or.inr htop)
    let z := unpackC w
    have hzw : packedC z = w := packedC_unpackC hwOpen
    have hz_not_r : z ∉ range f := fun hr =>
      hw.1 (Or.inl (packedRun_image_Icc f ▸ Or.inr (Or.inr ⟨z, hr, hzw⟩)))
    have hz_not_d : z ∉ downSet f := fun hd =>
      Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw (hDn_out ⟨z, hd, hzw⟩)
    exact ⟨z, (hfCov.symm ▸ hz_not_r : z ∈ upSet f ∪ downSet f).resolve_right hz_not_d, hzw⟩
  have hUp_disj : packedC '' upSet f ⊆ (upperCurve f)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ (hrun | ⟨s, hs, htop⟩)
    · rw [packedRun_image_Icc] at hrun
      rcases hrun with h1 | h2 | ⟨w, hw, heq⟩
      · exact neg_one_notMem_openDiamond (h1 ▸ packedC_mem_openDiamond z)
      · exact one_notMem_openDiamond (h2 ▸ packedC_mem_openDiamond z)
      · exact (hfCov ▸ Or.inl hz : z ∉ range f) (packedC_injective heq ▸ hw)
    · exact topEdge_notMem_openDiamond hs (htop.symm ▸ packedC_mem_openDiamond z)
  obtain ⟨w₀, hw₀⟩ := hUne
  have hw₀U : w₀ ∈ packedC '' upSet f := hIn_sub hw₀
  have hUp_sub : packedC '' upSet f ⊆ jordanIn (upperCurve f) := by
    have hpre : IsPreconnected (packedC '' upSet f) := hfUc.image _ continuous_packedC.continuousOn
    rcases subset_jordanIn_or_subset_jordanOut hJ hpre hUp_disj with hin | hout
    · exact hin
    · exact (Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw₀ (hout hw₀U)).elim
  exact Subset.antisymm hIn_sub hUp_sub

/-! ### Part 3: Vertical crosscut `K_p` at any contact `p ∈ arc (packedRun a) ∩ arc (packedRun c)` -/

/-- A chord inside a Jordan domain `jordanIn Γ` connecting two distinct boundary points `x, y ∈ Γ`,
obtained by pushing forward a straight segment in `closedBall 0 1` under `schoenflies_disc`. -/
theorem exists_jordan_chord {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) {x y : ℂ}
    (hx : x ∈ Γ) (hy : y ∈ Γ) (hxy : x ≠ y) :
    ∃ k : ℝ → ℂ, IsArcFrom k x y ∧ arcInt k ⊆ jordanIn Γ := by
  obtain ⟨_, _, _, hUne, _, _, _, _, _⟩ := JordanSides hΓ
  obtain ⟨z₀, hz₀⟩ := hUne
  have hcc : connectedComponentIn Γᶜ z₀ = jordanIn Γ :=
    InteractingSLE.WangWu.connectedComponentIn_eq_jordanIn hΓ hz₀.1 hz₀.2
  obtain ⟨φ, hφc, hφi, _, _, hφb, hφs⟩ := schoenflies_disc hΓ hz₀.1 hz₀.2
  rw [hcc] at hφb
  obtain ⟨p, hp, rfl⟩ : x ∈ φ '' sphere 0 1 := hφs ▸ hx
  obtain ⟨q, hq, rfl⟩ : y ∈ φ '' sphere 0 1 := hφs ▸ hy
  have hpq : p ≠ q := fun he => hxy (congrArg φ he)
  -- Straight segment `s ↦ (1 - s) • p + s • q` lies in `ball 0 1` for `s ∈ Ioo 0 1` by strict convexity of Euclidean norm!
  let seg : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * p + (s : ℂ) * q
  have hseg_cl : ∀ s ∈ Icc (0 : ℝ) 1, seg s ∈ closedBall (0 : ℂ) 1 := fun s hs => by
    rw [mem_closedBall, dist_zero_right]
    have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
    have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
    calc ‖seg s‖ ≤ ‖((1 - s : ℝ) : ℂ) * p‖ + ‖(s : ℂ) * q‖ := norm_add_le _ _
      _ = (1 - s) * 1 + s * 1 := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs.2), abs_of_nonneg hs.1, hp1, hq1]
      _ = 1 := by ring
  have hseg_ball : ∀ s ∈ Ioo (0 : ℝ) 1, seg s ∈ ball (0 : ℂ) 1 := fun s hs => by
    rw [mem_ball, dist_zero_right]
    have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
    have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
    have hsq : ‖seg s‖ ^ 2 < 1 := by
      have h1 : ‖seg s‖ ^ 2 = (1 - s) ^ 2 * ‖p‖ ^ 2 + s ^ 2 * ‖q‖ ^ 2 +
          2 * (1 - s) * s * (inner ℝ p q) := by
        have : seg s = (1 - s) • p + s • q := by simp [seg, Complex.real_smul]
        rw [this, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (sub_pos.2 hs.2), abs_of_pos hs.1, mul_pow, mul_pow,
          real_inner_smul_left, real_inner_smul_right]; ring
      have hin : inner ℝ p q < 1 := by
        have hle : inner ℝ p q ≤ ‖p‖ * ‖q‖ := real_inner_le_norm p q
        rw [hp1, hq1, mul_one] at hle
        refine lt_of_le_of_ne hle fun he => hpq ?_
        have h0 : ‖p - q‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hp1, hq1, he]; norm_num
        exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero h0))
      rw [h1, hp1, hq1]
      nlinarith [hs.1, hs.2]
    nlinarith [norm_nonneg (seg s)]
  refine ⟨φ ∘ seg, ⟨?_, ?_, by simp [seg], by simp [seg]⟩, ?_⟩
  · exact hφc.comp (by unfold seg; fun_prop) hseg_cl
  · intro s hs t ht heq
    have hseg_eq : seg s = seg t := hφi (hseg_cl s hs) (hseg_cl t ht) heq
    have hsub : ((s - t : ℝ) : ℂ) * (q - p) = 0 := by
      have : seg s - seg t = ((s - t : ℝ) : ℂ) * (q - p) := by simp only [seg]; push_cast; ring
      rw [← this, hseg_eq, sub_self]
    rcases mul_eq_zero.1 hsub with hst | hqp
    · exact sub_eq_zero.1 (by exact_mod_cast hst)
    · exact (hpq (sub_eq_zero.1 hqp).symm).elim
  · rintro _ ⟨s, hs, rfl⟩
    exact hφb ▸ mem_image_of_mem φ (hseg_ball s hs)

/-- Data of a vertical crosscut `K` from `-I` to `I` through a finite contact `p ∈ openDiamond`. -/
structure VerticalCrosscut (a c : ℝ → ℂ) (p : ℂ) where
  k : ℝ → ℂ
  arc_k : IsArcFrom k (-Complex.I) Complex.I
  p_eq : k (1 / 2) = p
  lower_sub : k '' Ioo 0 (1 / 2) ⊆ packedC '' downSet a
  upper_sub : k '' Ioo (1 / 2) 1 ⊆ packedC '' upSet c

theorem exists_verticalCrosscut {a b c : ℝ → ℂ}
    (ha : ProperLine a) (hb : ProperLine b) (hc : ProperLine c)
    (hbet : range b ⊆ closure (upSet a) ∩ closure (downSet c))
    {p : ℂ} (hp_a : p ∈ packedC '' range a) (hp_c : p ∈ packedC '' range c) :
    Nonempty (VerticalCrosscut a c p) := by
  have hord := sides_ordered_of_between ha hb hc hbet
  have hp_open : p ∈ openDiamond := by obtain ⟨z, _, rfl⟩ := hp_a; exact packedC_mem_openDiamond z
  have hp_ne_nI : p ≠ -Complex.I := fun h => by
    have := hp_open.2; rw [h] at this; norm_num at this
  have hp_ne_I : p ≠ Complex.I := fun h => by
    have := hp_open.2; rw [h] at this; norm_num at this
  have hnI_low : -Complex.I ∈ lowerCurve a := Or.inr ⟨1 / 2, by norm_num, by unfold botEdge; norm_num⟩
  have hp_low : p ∈ lowerCurve a := Or.inl (packedRun_image_Icc a ▸ Or.inr (Or.inr hp_a))
  have hp_up : p ∈ upperCurve c := Or.inl (packedRun_image_Icc c ▸ Or.inr (Or.inr hp_c))
  have hI_up : Complex.I ∈ upperCurve c := Or.inr ⟨1 / 2, by norm_num, by unfold topEdge; norm_num⟩
  obtain ⟨k₁, hk₁, hk₁_in⟩ := exists_jordan_chord (isJordanCurve_lowerCurve ha) hnI_low hp_low hp_ne_nI.symm
  obtain ⟨k₂, hk₂, hk₂_in⟩ := exists_jordan_chord (isJordanCurve_upperCurve hc) hp_up hI_up hp_ne_I
  rw [jordanIn_lowerCurve ha] at hk₁_in
  rw [jordanIn_upperCurve hc] at hk₂_in
  let k : ℝ → ℂ := fun s => if s ≤ 1 / 2 then k₁ (2 * s) else k₂ (2 * s - 1)
  have hk_half : k (1 / 2) = p := by
    dsimp [k]; rw [if_pos le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num, hk₁.2.2.2]
  have hk_low : k '' Ioo 0 (1 / 2) ⊆ packedC '' downSet a := by
    rintro _ ⟨s, hs, rfl⟩
    dsimp [k]; rw [if_pos hs.2.le]
    exact hk₁_in ⟨2 * s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  have hk_up : k '' Ioo (1 / 2) 1 ⊆ packedC '' upSet c := by
    rintro _ ⟨s, hs, rfl⟩
    dsimp [k]; rw [if_neg (not_le.2 hs.1)]
    exact hk₂_in ⟨2 * s - 1, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  have hk_cont : ContinuousOn k (Icc 0 1) := by
    have h1 : ContinuousOn (fun s => k₁ (2 * s)) (Icc 0 (1 / 2)) :=
      hk₁.1.comp (continuous_const.mul continuous_id).continuousOn fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 : ContinuousOn (fun s => k₂ (2 * s - 1)) (Icc (1 / 2) 1) :=
      hk₂.1.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
        fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hagree : k₁ (2 * (1 / 2)) = k₂ (2 * (1 / 2) - 1) := by
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num, hk₁.2.2.2, hk₂.2.2.1]
    have hcov : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact h1.congr fun s hs => by dsimp [k]; rw [if_pos hs.2]
    · exact h2.congr fun s hs => by
        dsimp [k]; rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · rw [if_pos le_rfl]; exact hagree
        · rw [if_neg (not_le.2 hgt)]
  have hk_inj : InjOn k (Icc 0 1) := by
    have hdisj_sides : Disjoint (packedC '' downSet a) (packedC '' upSet c) := by
      rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
      exact Set.disjoint_left.1 hord.1 hz (packedC_injective heq ▸ hw)
    intro s hs t ht heq
    by_cases hs1 : s ≤ 1 / 2 <;> by_cases ht1 : t ≤ 1 / 2
    · dsimp [k] at heq; rw [if_pos hs1, if_pos ht1] at heq
      have := hk₁.2.1 ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ heq
      linarith
    · push_neg at ht1
      exfalso
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · dsimp [k] at heq; rw [if_pos hs1, if_neg (not_le.2 ht1), mul_zero, hk₁.2.2.1] at heq
        rcases eq_or_lt_of_le ht.2 with rfl | ht2
        · rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, hk₂.2.2.2] at heq
          have := congrArg Complex.im heq; norm_num at this
        · have hm := hk₂_in ⟨2 * t - 1, ⟨by linarith, by linarith⟩, rfl⟩
          rw [← heq] at hm; obtain ⟨z, _, hz⟩ := hm
          have := (packedC_mem_openDiamond z).2; rw [hz] at this; norm_num at this
      · rcases eq_or_lt_of_le hs1 with hs_lt | rfl
        · have hms : k s ∈ packedC '' downSet a := hk_low ⟨s, ⟨hs0, hs_lt⟩, rfl⟩
          rcases eq_or_lt_of_le ht.2 with rfl | ht2
          · dsimp [k] at heq; rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2),
              show (2 : ℝ) * 1 - 1 = 1 by norm_num, hk₂.2.2.2] at heq
            rw [heq] at hms; obtain ⟨z, _, hz⟩ := hms
            have := (packedC_mem_openDiamond z).2; rw [hz] at this; norm_num at this
          · exact Set.disjoint_left.1 hdisj_sides hms (heq ▸ hk_up ⟨t, ⟨ht1, ht2⟩, rfl⟩)
        · rw [hk_half] at heq
          dsimp [k] at heq; rw [if_neg (not_le.2 ht1)] at heq
          have h0 : (0 : ℝ) = 2 * t - 1 :=
            hk₂.2.1 ⟨le_rfl, zero_le_one⟩ ⟨by linarith, by linarith [ht.2]⟩ (hk₂.2.2.1.trans heq)
          linarith
    · push_neg at hs1
      exfalso
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · dsimp [k] at heq; rw [if_neg (not_le.2 hs1), if_pos ht1, mul_zero, hk₁.2.2.1] at heq
        rcases eq_or_lt_of_le hs.2 with rfl | hs2
        · rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, hk₂.2.2.2] at heq
          have := congrArg Complex.im heq; norm_num at this
        · have hm := hk₂_in ⟨2 * s - 1, ⟨by linarith, by linarith⟩, rfl⟩
          rw [heq] at hm; obtain ⟨z, _, hz⟩ := hm
          have := (packedC_mem_openDiamond z).2; rw [hz] at this; norm_num at this
      · rcases eq_or_lt_of_le ht1 with ht_lt | rfl
        · have hmt : k t ∈ packedC '' downSet a := hk_low ⟨t, ⟨ht0, ht_lt⟩, rfl⟩
          rcases eq_or_lt_of_le hs.2 with rfl | hs2
          · dsimp [k] at heq; rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2),
              show (2 : ℝ) * 1 - 1 = 1 by norm_num, hk₂.2.2.2] at heq
            rw [← heq] at hmt; obtain ⟨z, _, hz⟩ := hmt
            have := (packedC_mem_openDiamond z).2; rw [hz] at this; norm_num at this
          · exact Set.disjoint_left.1 hdisj_sides hmt (heq.symm ▸ hk_up ⟨s, ⟨hs1, hs2⟩, rfl⟩)
        · rw [hk_half] at heq
          dsimp [k] at heq; rw [if_neg (not_le.2 hs1)] at heq
          have h0 : 2 * s - 1 = 0 :=
            hk₂.2.1 ⟨by linarith, by linarith [hs.2]⟩ ⟨le_rfl, zero_le_one⟩ (heq.trans hk₂.2.2.1.symm)
          linarith
    · push_neg at hs1 ht1
      dsimp [k] at heq; rw [if_neg (not_le.2 hs1), if_neg (not_le.2 ht1)] at heq
      have := hk₂.2.1 ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith [ht.2]⟩ heq
      linarith
  exact ⟨⟨k, ⟨hk_cont, hk_inj, by dsimp [k]; rw [if_pos (by norm_num), mul_zero, hk₁.2.2.1],
    by dsimp [k]; rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, hk₂.2.2.2]⟩,
    hk_half, hk_low, hk_up⟩⟩

/-- Every interior point of a vertical crosscut lies in `openDiamond`. -/
theorem VerticalCrosscut.arcInt_subset_openDiamond {a c : ℝ → ℂ} {p : ℂ}
    (K : VerticalCrosscut a c p) (hp : p ∈ openDiamond) : arcInt K.k ⊆ openDiamond := by
  rintro _ ⟨s, hs, rfl⟩
  rcases lt_trichotomy s (1 / 2) with hlt | rfl | hgt
  · obtain ⟨z, _, hz⟩ := K.lower_sub ⟨s, ⟨hs.1, hlt⟩, rfl⟩
    exact hz ▸ packedC_mem_openDiamond z
  · exact K.p_eq ▸ hp
  · obtain ⟨z, _, hz⟩ := K.upper_sub ⟨s, ⟨hgt, hs.2⟩, rfl⟩
    exact hz ▸ packedC_mem_openDiamond z

/-- Left and right Jordan curves formed by a vertical crosscut `K` with `leftEdge` / `rightEdge`. -/
def VerticalCrosscut.leftCurve {a c : ℝ → ℂ} {p : ℂ} (K : VerticalCrosscut a c p) : Set ℂ :=
  arc K.k ∪ arc leftEdge

def VerticalCrosscut.rightCurve {a c : ℝ → ℂ} {p : ℂ} (K : VerticalCrosscut a c p) : Set ℂ :=
  arc K.k ∪ arc rightEdge

def VerticalCrosscut.leftHalf {a c : ℝ → ℂ} {p : ℂ} (K : VerticalCrosscut a c p) : Set ℂ :=
  jordanIn K.leftCurve

def VerticalCrosscut.rightHalf {a c : ℝ → ℂ} {p : ℂ} (K : VerticalCrosscut a c p) : Set ℂ :=
  jordanIn K.rightCurve

theorem VerticalCrosscut.isJordan_left {a c : ℝ → ℂ} {p : ℂ}
    (K : VerticalCrosscut a c p) (hp : p ∈ openDiamond) : IsJordanCurve K.leftCurve := by
  refine isJordanCurve_arc_union K.arc_k isArcFrom_leftEdge ?_
  rintro w ⟨⟨s, hs, rfl⟩, ⟨t, ht, hwt⟩⟩
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · exact Or.inl K.arc_k.2.2.1
  · rcases eq_or_lt_of_le hs.2 with rfl | h1
    · exact Or.inr K.arc_k.2.2.2
    · exact (leftEdge_notMem_openDiamond ht (hwt.symm ▸ K.arcInt_subset_openDiamond hp ⟨s, ⟨h0, h1⟩, rfl⟩)).elim

theorem VerticalCrosscut.isJordan_right {a c : ℝ → ℂ} {p : ℂ}
    (K : VerticalCrosscut a c p) (hp : p ∈ openDiamond) : IsJordanCurve K.rightCurve := by
  refine isJordanCurve_arc_union K.arc_k isArcFrom_rightEdge ?_
  rintro w ⟨⟨s, hs, rfl⟩, ⟨t, ht, hwt⟩⟩
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · exact Or.inl K.arc_k.2.2.1
  · rcases eq_or_lt_of_le hs.2 with rfl | h1
    · exact Or.inr K.arc_k.2.2.2
    · exact (rightEdge_notMem_openDiamond ht (hwt.symm ▸ K.arcInt_subset_openDiamond hp ⟨s, ⟨h0, h1⟩, rfl⟩)).elim

/-- A vertical crosscut splits `openDiamond \ arc K.k` into two disjoint open connected sets
`K.leftHalf` and `K.rightHalf`, with `-1 ∈ frontier K.leftHalf` and `1 ∈ frontier K.rightHalf`. -/
theorem VerticalCrosscut.split_openDiamond {a c : ℝ → ℂ} {p : ℂ}
    (K : VerticalCrosscut a c p) (hp : p ∈ openDiamond) :
    K.leftHalf ⊆ openDiamond ∧ K.rightHalf ⊆ openDiamond ∧
    Disjoint K.leftHalf K.rightHalf ∧
    K.leftHalf ∪ K.rightHalf = openDiamond \ arc K.k := by
  have hJL := K.isJordan_left hp
  have hJR := K.isJordan_right hp
  have hsubCD_K : arc K.k ⊆ closedDiamond := by
    rintro _ ⟨s, hs, rfl⟩
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · rw [K.arc_k.2.2.1]; exact ⟨by norm_num, by norm_num⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | h1
      · rw [K.arc_k.2.2.2]; exact ⟨by norm_num, by norm_num⟩
      · have h := K.arcInt_subset_openDiamond hp ⟨s, ⟨h0, h1⟩, rfl⟩; exact ⟨h.1.le, h.2.le⟩
  have hsubL : K.leftCurve ⊆ closedDiamond := union_subset hsubCD_K fun _ ⟨s, hs, rfl⟩ => leftEdge_mem_closedDiamond hs
  have hsubR : K.rightCurve ⊆ closedDiamond := union_subset hsubCD_K fun _ ⟨s, hs, rfl⟩ => rightEdge_mem_closedDiamond hs
  have hOutL := closedDiamond_compl_subset_jordanOut hJL hsubL
  have hOutR := closedDiamond_compl_subset_jordanOut hJR hsubR
  -- `1 ∈ jordanOut K.leftCurve` and `-1 ∈ jordanOut K.rightCurve`!
  have h1_not_L : (1 : ℂ) ∉ K.leftCurve := by
    rintro (⟨s, hs, hs1⟩ | ⟨s, hs, hs1⟩)
    · rcases eq_or_lt_of_le hs.1 with rfl | h0
      · rw [K.arc_k.2.2.1] at hs1; have := congrArg Complex.re hs1; norm_num at this
      · rcases eq_or_lt_of_le hs.2 with rfl | h1
        · rw [K.arc_k.2.2.2] at hs1; have := congrArg Complex.re hs1; norm_num at this
        · exact one_notMem_openDiamond (hs1 ▸ K.arcInt_subset_openDiamond hp ⟨s, ⟨h0, h1⟩, rfl⟩)
    · have hre := (leftEdge_re_im hs).2; rw [hs1] at hre; simp at hre
      have : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩; linarith
  have hn1_not_R : (-1 : ℂ) ∉ K.rightCurve := by
    rintro (⟨s, hs, hs1⟩ | ⟨s, hs, hs1⟩)
    · rcases eq_or_lt_of_le hs.1 with rfl | h0
      · rw [K.arc_k.2.2.1] at hs1; have := congrArg Complex.re hs1; norm_num at this
      · rcases eq_or_lt_of_le hs.2 with rfl | h1
        · rw [K.arc_k.2.2.2] at hs1; have := congrArg Complex.re hs1; norm_num at this
        · exact neg_one_notMem_openDiamond (hs1 ▸ K.arcInt_subset_openDiamond hp ⟨s, ⟨h0, h1⟩, rfl⟩)
    · have hre := (rightEdge_re_im hs).2; rw [hs1] at hre; simp at hre
      have : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩; linarith
  have h1_outL : (1 : ℂ) ∈ jordanOut K.leftCurve := by
    have hray : ((fun t : ℝ => ((1 + t : ℝ) : ℂ)) '' Ici 0) ⊆ K.leftCurveᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hm
      rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | ht0
      · simp at hm; exact h1_not_L hm
      · have := (hsubL hm).1; simp [abs_of_pos (by linarith : 0 < 1 + t)] at this; linarith
    rcases subset_jordanIn_or_subset_jordanOut hJL (isPreconnected_Ici.image _ (by fun_prop)) hray with hin | hout
    · exfalso; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
        (hin ⟨1, by norm_num, by push_cast; ring⟩) (hOutL fun h => by have := h.1; norm_num at this)
    · exact hout ⟨0, le_rfl, by simp⟩
  have hn1_outR : (-1 : ℂ) ∈ jordanOut K.rightCurve := by
    have hray : ((fun t : ℝ => -((1 + t : ℝ) : ℂ)) '' Ici 0) ⊆ K.rightCurveᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hm
      rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | ht0
      · simp at hm; exact hn1_not_R hm
      · have := (hsubR hm).1; simp [abs_of_pos (by linarith : 0 < 1 + t)] at this; linarith
    rcases subset_jordanIn_or_subset_jordanOut hJR (isPreconnected_Ici.image _ (by fun_prop)) hray with hin | hout
    · exfalso; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
        (hin ⟨1, by norm_num, by push_cast; ring⟩) (hOutR fun h => by have := h.1; norm_num at this)
    · exact hout ⟨0, le_rfl, by simp⟩
  -- `arcInt rightEdge ⊆ jordanOut K.leftCurve` and `arcInt leftEdge ⊆ jordanOut K.rightCurve`!
  have hRE_outL : arcInt rightEdge ⊆ jordanOut K.leftCurve := by
    have hdisj : arcInt rightEdge ⊆ K.leftCurveᶜ := by
      rintro _ ⟨s, hs, rfl⟩ (⟨t, ht, hteq⟩ | ⟨t, ht, hteq⟩)
      · rcases eq_or_lt_of_le ht.1 with rfl | h0
        · rw [K.arc_k.2.2.1] at hteq
          have := (rightEdge_re_im (Ioo_subset_Icc_self hs)).1; rw [← hteq] at this; simp at this; linarith [hs.1]
        · rcases eq_or_lt_of_le ht.2 with rfl | h1
          · rw [K.arc_k.2.2.2] at hteq
            have := (rightEdge_re_im (Ioo_subset_Icc_self hs)).1; rw [← hteq] at this; simp at this; linarith [hs.2]
          · exact rightEdge_notMem_openDiamond (Ioo_subset_Icc_self hs)
              (hteq ▸ K.arcInt_subset_openDiamond hp ⟨t, ⟨h0, h1⟩, rfl⟩)
      · have hre1 := (leftEdge_re_im ht).2; have hre2 := (rightEdge_re_im (Ioo_subset_Icc_self hs)).2
        have him1 := (leftEdge_re_im ht).1; have him2 := (rightEdge_re_im (Ioo_subset_Icc_self hs)).1
        rw [hteq] at hre1 him1
        have : |2 * s - 1| < 1 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩; linarith
    rcases subset_jordanIn_or_subset_jordanOut hJL
      (isPreconnected_Ioo.image _ (isArcFrom_rightEdge.1.mono Ioo_subset_Icc_self)) hdisj with hin | hout
    · exfalso; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
        (hin ⟨1 / 2, by norm_num, by unfold rightEdge; norm_num⟩) h1_outL
    · exact hout
  have hLE_outR : arcInt leftEdge ⊆ jordanOut K.rightCurve := by
    have hdisj : arcInt leftEdge ⊆ K.rightCurveᶜ := by
      rintro _ ⟨s, hs, rfl⟩ (⟨t, ht, hteq⟩ | ⟨t, ht, hteq⟩)
      · rcases eq_or_lt_of_le ht.1 with rfl | h0
        · rw [K.arc_k.2.2.1] at hteq
          have := (leftEdge_re_im (Ioo_subset_Icc_self hs)).1; rw [← hteq] at this; simp at this; linarith [hs.1]
        · rcases eq_or_lt_of_le ht.2 with rfl | h1
          · rw [K.arc_k.2.2.2] at hteq
            have := (leftEdge_re_im (Ioo_subset_Icc_self hs)).1; rw [← hteq] at this; simp at this; linarith [hs.2]
          · exact leftEdge_notMem_openDiamond (Ioo_subset_Icc_self hs)
              (hteq ▸ K.arcInt_subset_openDiamond hp ⟨t, ⟨h0, h1⟩, rfl⟩)
      · have hre1 := (rightEdge_re_im ht).2; have hre2 := (leftEdge_re_im (Ioo_subset_Icc_self hs)).2
        have him1 := (rightEdge_re_im ht).1; have him2 := (leftEdge_re_im (Ioo_subset_Icc_self hs)).1
        rw [hteq] at hre1 him1
        have : |2 * s - 1| < 1 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩; linarith
    rcases subset_jordanIn_or_subset_jordanOut hJR
      (isPreconnected_Ioo.image _ (isArcFrom_leftEdge.1.mono Ioo_subset_Icc_self)) hdisj with hin | hout
    · exfalso; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
        (hin ⟨1 / 2, by norm_num, by unfold leftEdge; norm_num⟩) hn1_outR
    · exact hout
  have hL_open : K.leftHalf ⊆ openDiamond := by
    intro w hw
    have hwCD : w ∈ closedDiamond := by
      by_contra hn; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw (hOutL hn)
    by_contra hn
    rcases frontier_openDiamond_eq_lr ▸ ⟨hwCD, hn⟩ with hL | ⟨s, hs, rfl⟩
    · exact hw.1 (Or.inr hL)
    · rcases eq_or_lt_of_le hs.1 with rfl | h0
      · exact hw.1 (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [K.arc_k.2.2.1]; unfold rightEdge; simp⟩)
      · rcases eq_or_lt_of_le hs.2 with rfl | h1
        · exact hw.1 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [K.arc_k.2.2.2]; unfold rightEdge; norm_num; ring⟩)
        · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw (hRE_outL ⟨s, ⟨h0, h1⟩, rfl⟩)
  have hR_open : K.rightHalf ⊆ openDiamond := by
    intro w hw
    have hwCD : w ∈ closedDiamond := by
      by_contra hn; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw (hOutR hn)
    by_contra hn
    rcases frontier_openDiamond_eq_lr ▸ ⟨hwCD, hn⟩ with ⟨s, hs, rfl⟩ | hR
    · rcases eq_or_lt_of_le hs.1 with rfl | h0
      · exact hw.1 (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [K.arc_k.2.2.1]; unfold leftEdge; simp⟩)
      · rcases eq_or_lt_of_le hs.2 with rfl | h1
        · exact hw.1 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [K.arc_k.2.2.2]; unfold leftEdge; norm_num; ring⟩)
        · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw (hLE_outR ⟨s, ⟨h0, h1⟩, rfl⟩)
    · exact hw.1 (Or.inr hR)
  have hDisj : Disjoint K.leftHalf K.rightHalf := by
    -- `K.leftHalf ⊆ K.rightCurveᶜ`, connected, and its frontier contains `-1 ∈ jordanOut K.rightCurve`, so `K.leftHalf ⊆ jordanOut K.rightCurve`!
    have hsub : K.leftHalf ⊆ K.rightCurveᶜ := by
      intro w hw hr
      rcases hr with hk | ⟨s, hs, rfl⟩
      · exact hw.1 (Or.inl hk)
      · exact rightEdge_notMem_openDiamond hs (hL_open hw)
    rcases subset_jordanIn_or_subset_jordanOut hJR (InteractingSLE.WangWu.isPreconnected_jordanIn hJL) hsub with hin | hout
    · exfalso
      have hn1_fr : (-1 : ℂ) ∈ frontier K.leftHalf := by
        rw [(JordanSides hJL).2.2.2.2.2.2.2.1]
        exact Or.inr ⟨1 / 2, by norm_num, by unfold leftEdge; norm_num⟩
      have hopen : IsOpen (jordanOut K.rightCurve) := (JordanSides hJR).2.2.2.2.1
      obtain ⟨w, hwO, hwL⟩ := mem_closure_iff.1 (frontier_subset_closure hn1_fr) _ hopen hn1_outR
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) (hin hwL) hwO
    · exact Set.disjoint_left.2 fun w hwL hwR =>
        Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hwR (hout hwL)
  -- Union = `openDiamond \ arc K.k`: by theta-curve (`arc leftEdge`, `arc rightEdge`, `arc K.k` from `-I` to `I`),
  -- `openDiamond = jordanIn (arc leftEdge ∪ arc rightEdge)` is partitioned by `arc K.k` into `K.leftHalf ∪ K.rightHalf`!
  have hJ_diam : IsJordanCurve (arc leftEdge ∪ arc rightEdge) := by
    refine isJordanCurve_arc_union isArcFrom_leftEdge isArcFrom_rightEdge ?_
    rintro w ⟨⟨s, hs, rfl⟩, ⟨t, ht, hwt⟩⟩
    have hre1 := (leftEdge_re_im hs).2; have hre2 := (rightEdge_re_im ht).2
    have him1 := (leftEdge_re_im hs).1; have him2 := (rightEdge_re_im ht).1
    rw [hwt] at hre1 him1
    have h1 : |2 * t - 1| = 1 := by linarith
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 h1 with hpos | hneg
    · right; have ht1 : t = 1 := by linarith
      rw [ht1]; unfold rightEdge; norm_num; ring
    · left; have ht0 : t = 0 := by linarith
      rw [ht0]; unfold rightEdge; simp
  have hDiam_eq : jordanIn (arc leftEdge ∪ arc rightEdge) = openDiamond := by
    have hOutD := closedDiamond_compl_subset_jordanOut hJ_diam
      (union_subset (fun _ ⟨s, hs, rfl⟩ => leftEdge_mem_closedDiamond hs)
        (fun _ ⟨s, hs, rfl⟩ => rightEdge_mem_closedDiamond hs))
    refine Subset.antisymm (fun w hw => ?_) ?_
    · have hwCD : w ∈ closedDiamond := by
        by_contra hn; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw (hOutD hn)
      by_contra hn; exact hw.1 (frontier_openDiamond_eq_lr ▸ ⟨hwCD, hn⟩)
    · have hpre : IsPreconnected openDiamond := by
        rw [← range_packedC]; exact isPreconnected_univ.image _ continuous_packedC.continuousOn
      have hdisj : openDiamond ⊆ (arc leftEdge ∪ arc rightEdge)ᶜ := by
        intro w hw hm; rw [← frontier_openDiamond_eq_lr] at hm; exact hm.2 hw
      obtain ⟨w₀, hw₀⟩ := (JordanSides hJ_diam).2.2.2.1
      have hw₀D : w₀ ∈ openDiamond := by
        have hwCD : w₀ ∈ closedDiamond := by
          by_contra hn; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw₀ (hOutD hn)
        by_contra hn; exact hw₀.1 (frontier_openDiamond_eq_lr ▸ ⟨hwCD, hn⟩)
      rcases subset_jordanIn_or_subset_jordanOut hJ_diam hpre hdisj with hin | hout
      · exact hin
      · exact (Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw₀ (hout hw₀D)).elim
  have hUn : K.leftHalf ∪ K.rightHalf = openDiamond \ arc K.k := by
    have hsplit := jordanIn_diff_arc
      isArcFrom_leftEdge isArcFrom_rightEdge K.arc_k
      (by rintro z ⟨⟨s, hs, rfl⟩, ⟨t, ht, hwt⟩⟩
          have hre1 := (leftEdge_re_im hs).2; have hre2 := (rightEdge_re_im ht).2
          have him1 := (leftEdge_re_im hs).1; have him2 := (rightEdge_re_im ht).1
          rw [hwt] at hre1 him1
          have h1 : |2 * t - 1| = 1 := by linarith
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 h1 with hpos | hneg
          · right; have : t = 1 := by linarith; rw [this]; unfold rightEdge; norm_num; ring
          · left; have : t = 0 := by linarith; rw [this]; unfold rightEdge; simp)
      (by rintro z ⟨⟨s, hs, rfl⟩, ⟨t, ht, hwt⟩⟩
          rcases eq_or_lt_of_le ht.1 with rfl | h0
          · exact Or.inl (hwt.trans K.arc_k.2.2.1)
          · rcases eq_or_lt_of_le ht.2 with rfl | h1
            · exact Or.inr (hwt.trans K.arc_k.2.2.2)
            · exact (leftEdge_notMem_openDiamond hs (hwt ▸ K.arcInt_subset_openDiamond hp ⟨t, ⟨h0, h1⟩, rfl⟩)).elim)
      (by rintro z ⟨⟨s, hs, rfl⟩, ⟨t, ht, hwt⟩⟩
          rcases eq_or_lt_of_le ht.1 with rfl | h0
          · exact Or.inl (hwt.trans K.arc_k.2.2.1)
          · rcases eq_or_lt_of_le ht.2 with rfl | h1
            · exact Or.inr (hwt.trans K.arc_k.2.2.2)
            · exact (rightEdge_notMem_openDiamond hs (hwt ▸ K.arcInt_subset_openDiamond hp ⟨t, ⟨h0, h1⟩, rfl⟩)).elim)
      (hDiam_eq.symm ▸ K.arcInt_subset_openDiamond hp)
    rw [hDiam_eq] at hsplit
    rw [hsplit]
    unfold VerticalCrosscut.leftHalf VerticalCrosscut.rightHalf
      VerticalCrosscut.leftCurve VerticalCrosscut.rightCurve
    rw [union_comm (arc K.k) (arc leftEdge), union_comm (arc K.k) (arc rightEdge)]
  exact ⟨hL_open, hR_open, hDisj, hUn⟩

/-! ### Part 4: Contact ordering along `a`, `c`, and `b` -/

/-- Any packed line `f` lying in `closure (upSet a) ∩ closure (downSet c)` meets a vertical
crosscut `K` (at a finite contact `p`) ONLY at `p`, passes through `p` at a unique `u ∈ Ioo 0 1`,
and lies in `K.leftHalf` for `Ioo 0 u` and in `K.rightHalf` for `Ioo u 1`! -/
theorem crosscut_sides_of_line {a b c f : ℝ → ℂ}
    (ha : ProperLine a) (hb : ProperLine b) (hc : ProperLine c) (hf : ProperLine f)
    (hbet : range b ⊆ closure (upSet a) ∩ closure (downSet c))
    (hf_in : range f ⊆ closure (upSet a) ∩ closure (downSet c))
    {p : ℂ} (hp_open : p ∈ openDiamond) (K : VerticalCrosscut a c p) :
    (∃ u ∈ Ioo (0 : ℝ) 1, packedRun f u = p ∧
      packedRun f '' Ioo 0 u ⊆ K.leftHalf ∧
      packedRun f '' Ioo u 1 ⊆ K.rightHalf) := by
  obtain ⟨hL_open, hR_open, hLR_disj, hLR_un⟩ := K.split_openDiamond hp_open
  have hJL := K.isJordan_left hp_open
  have hJR := K.isJordan_right hp_open
  have hL_isOpen : IsOpen K.leftHalf := InteractingSLE.WangWu.isOpen_jordanIn hJL
  have hR_isOpen : IsOpen K.rightHalf := InteractingSLE.WangWu.isOpen_jordanIn hJR
  -- First: `packedRun f '' Ioo 0 1` meets `arc K.k` ONLY at `p`!
  have hmeet_only_p : ∀ s ∈ Ioo (0 : ℝ) 1, packedRun f s ∈ arc K.k → packedRun f s = p := by
    intro s hs ⟨r, hr, hreq⟩
    rcases lt_trichotomy r (1 / 2) with hlt | rfl | hgt
    · rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · rw [K.arc_k.2.2.1] at hreq
        rw [packedRun_Ioo f hs] at hreq
        have := (packedC_mem_openDiamond (f (Real.log (s / (1 - s))))).2
        rw [← hreq] at this; norm_num at this
      · obtain ⟨z, hzD, hzEq⟩ := K.lower_sub ⟨r, ⟨hr0, hlt⟩, rfl⟩
        rw [packedRun_Ioo f hs] at hreq
        have hzf : z ∈ range f := ⟨Real.log (s / (1 - s)), packedC_injective (hzEq.trans hreq).symm⟩
        exact (ha.sides'.2.2.1.symm.closure_right.le_bot ⟨hzD, (hf_in hzf).1⟩).elim
    · exact hreq.symm.trans K.p_eq
    · rcases eq_or_lt_of_le hr.2 with rfl | hr1
      · rw [K.arc_k.2.2.2] at hreq
        rw [packedRun_Ioo f hs] at hreq
        have := (packedC_mem_openDiamond (f (Real.log (s / (1 - s))))).2
        rw [← hreq] at this; norm_num at this
      · obtain ⟨z, hzU, hzEq⟩ := K.upper_sub ⟨r, ⟨hgt, hr1⟩, rfl⟩
        rw [packedRun_Ioo f hs] at hreq
        have hzf : z ∈ range f := ⟨Real.log (s / (1 - s)), packedC_injective (hzEq.trans hreq).symm⟩
        exact (hc.sides'.2.2.1.closure_right.le_bot ⟨hzU, (hf_in hzf).2⟩).elim
  -- Near `s = 0`, `packedRun f s → -1 ∈ jordanOut K.rightCurve` and `-1 ∉ arc K.k`, so `packedRun f s ∈ K.leftHalf`!
  have hn1_not_R : (-1 : ℂ) ∈ jordanOut K.rightCurve := by
    have hsubR : K.rightCurve ⊆ closedDiamond :=
      union_subset (by
        rintro _ ⟨s, hs, rfl⟩
        rcases eq_or_lt_of_le hs.1 with rfl | h0
        · rw [K.arc_k.2.2.1]; exact ⟨by norm_num, by norm_num⟩
        · rcases eq_or_lt_of_le hs.2 with rfl | h1
          · rw [K.arc_k.2.2.2]; exact ⟨by norm_num, by norm_num⟩
          · have h := K.arcInt_subset_openDiamond hp_open ⟨s, ⟨h0, h1⟩, rfl⟩; exact ⟨h.1.le, h.2.le⟩)
        (fun _ ⟨s, hs, rfl⟩ => rightEdge_mem_closedDiamond hs)
    have hOutR := closedDiamond_compl_subset_jordanOut hJR hsubR
    have hn1_not : (-1 : ℂ) ∉ K.rightCurve := by
      rintro (⟨s, hs, hs1⟩ | ⟨s, hs, hs1⟩)
      · rcases eq_or_lt_of_le hs.1 with rfl | h0
        · rw [K.arc_k.2.2.1] at hs1; have := congrArg Complex.re hs1; norm_num at this
        · rcases eq_or_lt_of_le hs.2 with rfl | h1
          · rw [K.arc_k.2.2.2] at hs1; have := congrArg Complex.re hs1; norm_num at this
          · exact neg_one_notMem_openDiamond (hs1 ▸ K.arcInt_subset_openDiamond hp_open ⟨s, ⟨h0, h1⟩, rfl⟩)
      · have hre := (rightEdge_re_im hs).2; rw [hs1] at hre; simp at hre
        have : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩; linarith
    have hray : ((fun t : ℝ => -((1 + t : ℝ) : ℂ)) '' Ici 0) ⊆ K.rightCurveᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hm
      rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | ht0
      · simp at hm; exact hn1_not hm
      · have := (hsubR hm).1; simp [abs_of_pos (by linarith : 0 < 1 + t)] at this; linarith
    rcases subset_jordanIn_or_subset_jordanOut hJR (isPreconnected_Ici.image _ (by fun_prop)) hray with hin | hout
    · exfalso; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
        (hin ⟨1, by norm_num, by push_cast; ring⟩) (hOutR fun h => by have := h.1; norm_num at this)
    · exact hout ⟨0, le_rfl, by simp⟩
  have h1_not_L : (1 : ℂ) ∈ jordanOut K.leftCurve := by
    have hsubL : K.leftCurve ⊆ closedDiamond :=
      union_subset (by
        rintro _ ⟨s, hs, rfl⟩
        rcases eq_or_lt_of_le hs.1 with rfl | h0
        · rw [K.arc_k.2.2.1]; exact ⟨by norm_num, by norm_num⟩
        · rcases eq_or_lt_of_le hs.2 with rfl | h1
          · rw [K.arc_k.2.2.2]; exact ⟨by norm_num, by norm_num⟩
          · have h := K.arcInt_subset_openDiamond hp_open ⟨s, ⟨h0, h1⟩, rfl⟩; exact ⟨h.1.le, h.2.le⟩)
        (fun _ ⟨s, hs, rfl⟩ => leftEdge_mem_closedDiamond hs)
    have hOutL := closedDiamond_compl_subset_jordanOut hJL hsubL
    have h1_not : (1 : ℂ) ∉ K.leftCurve := by
      rintro (⟨s, hs, hs1⟩ | ⟨s, hs, hs1⟩)
      · rcases eq_or_lt_of_le hs.1 with rfl | h0
        · rw [K.arc_k.2.2.1] at hs1; have := congrArg Complex.re hs1; norm_num at this
        · rcases eq_or_lt_of_le hs.2 with rfl | h1
          · rw [K.arc_k.2.2.2] at hs1; have := congrArg Complex.re hs1; norm_num at this
          · exact one_notMem_openDiamond (hs1 ▸ K.arcInt_subset_openDiamond hp_open ⟨s, ⟨h0, h1⟩, rfl⟩)
      · have hre := (leftEdge_re_im hs).2; rw [hs1] at hre; simp at hre
        have : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩; linarith
    have hray : ((fun t : ℝ => ((1 + t : ℝ) : ℂ)) '' Ici 0) ⊆ K.leftCurveᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hm
      rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | ht0
      · simp at hm; exact h1_not hm
      · have := (hsubL hm).1; simp [abs_of_pos (by linarith : 0 < 1 + t)] at this; linarith
    rcases subset_jordanIn_or_subset_jordanOut hJL (isPreconnected_Ici.image _ (by fun_prop)) hray with hin | hout
    · exfalso; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
        (hin ⟨1, by norm_num, by push_cast; ring⟩) (hOutL fun h => by have := h.1; norm_num at this)
    · exact hout ⟨0, le_rfl, by simp⟩
  have hnear0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), packedRun f s ∈ K.leftHalf := by
    have hlim0 : Tendsto (packedRun f) (𝓝[>] 0) (𝓝 (-1)) :=
      ((packedRun_continuousOn hf 0 ⟨le_rfl, zero_le_one⟩).mono_left
        (nhdsWithin_mono 0 (Ioo_subset_Icc_self : Ioo (0 : ℝ) 1 ⊆ Icc 0 1))).mono_left
        (nhdsWithin_le_nhdsWithin_of_mem (Ioo_mem_nhdsGT zero_lt_one)) |> fun h => by
          simpa [packedRun_zero] using h
    have hopenR : IsOpen (jordanOut K.rightCurve) := (JordanSides hJR).2.2.2.2.1
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hlim0.eventually (hopenR.mem_nhds hn1_not_R)] with s hs hso
    have hmemD : packedRun f s ∈ openDiamond := by rw [packedRun_Ioo f hs]; exact packedC_mem_openDiamond _
    have hnotK : packedRun f s ∉ arc K.k := fun hk => hso.1 (Or.inl hk)
    have hmemLR : packedRun f s ∈ K.leftHalf ∪ K.rightHalf := hLR_un ▸ ⟨hmemD, hnotK⟩
    exact hmemLR.resolve_right fun hR =>
      Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hR hso
  have hnear1 : ∀ᶠ s in 𝓝[<] (1 : ℝ), packedRun f s ∈ K.rightHalf := by
    have hlim1 : Tendsto (packedRun f) (𝓝[<] 1) (𝓝 1) :=
      ((packedRun_continuousOn hf 1 ⟨zero_le_one, le_rfl⟩).mono_left
        (nhdsWithin_mono 1 (Ioo_subset_Icc_self : Ioo (0 : ℝ) 1 ⊆ Icc 0 1))).mono_left
        (nhdsWithin_le_nhdsWithin_of_mem (Ioo_mem_nhdsLT zero_lt_one)) |> fun h => by
          simpa [packedRun_one] using h
    have hopenL : IsOpen (jordanOut K.leftCurve) := (JordanSides hJL).2.2.2.2.1
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hlim1.eventually (hopenL.mem_nhds h1_not_L)] with s hs hso
    have hmemD : packedRun f s ∈ openDiamond := by rw [packedRun_Ioo f hs]; exact packedC_mem_openDiamond _
    have hnotK : packedRun f s ∉ arc K.k := fun hk => hso.1 (Or.inl hk)
    have hmemLR : packedRun f s ∈ K.leftHalf ∪ K.rightHalf := hLR_un ▸ ⟨hmemD, hnotK⟩
    exact hmemLR.resolve_left fun hL =>
      Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hL hso
  -- `packedRun f '' Ioo 0 1` is connected and hits both `K.leftHalf` and `K.rightHalf`, so it MUST hit `arc K.k`, hence `p`!
  obtain ⟨s₀, hs₀_oo, hs₀_L⟩ := (Ioo_mem_nhdsGT zero_lt_one |>.and hnear0).exists
  obtain ⟨s₁, hs₁_oo, hs₁_R⟩ := (Ioo_mem_nhdsLT zero_lt_one |>.and hnear1).exists
  have hex_u : ∃ u ∈ Ioo (0 : ℝ) 1, packedRun f u = p := by
    by_contra hno
    push_neg at hno
    have hsub : packedRun f '' Ioo 0 1 ⊆ K.leftHalf ∪ K.rightHalf := by
      rintro _ ⟨s, hs, rfl⟩
      rw [hLR_un]
      exact ⟨by rw [packedRun_Ioo f hs]; exact packedC_mem_openDiamond _,
        fun hk => hno s hs (hmeet_only_p s hs hk)⟩
    have hpre : IsPreconnected (packedRun f '' Ioo 0 1) :=
      isPreconnected_Ioo.image _ ((packedRun_continuousOn hf).mono Ioo_subset_Icc_self)
    have h1 := hpre.subset_left_of_subset_union hL_isOpen hR_isOpen hLR_disj hsub
      ⟨packedRun f s₀, ⟨s₀, hs₀_oo, rfl⟩, hs₀_L⟩
    exact Set.disjoint_left.1 hLR_disj (h1 ⟨s₁, hs₁_oo, rfl⟩) hs₁_R
  obtain ⟨u, hu, hup⟩ := hex_u
  refine ⟨u, hu, hup, ?_, ?_⟩
  · -- `packedRun f '' Ioo 0 u` is preconnected, misses `arc K.k` (by injectivity), and hits `K.leftHalf` near `0`!
    have hsub : packedRun f '' Ioo 0 u ⊆ K.leftHalf ∪ K.rightHalf := by
      rintro _ ⟨s, hs, rfl⟩
      have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hu.2⟩
      rw [hLR_un]
      exact ⟨by rw [packedRun_Ioo f hs01]; exact packedC_mem_openDiamond _,
        fun hk => hs.2.ne (packedRun_injOn hf.inj (Ioo_subset_Icc_self hs01) (Ioo_subset_Icc_self hu)
          ((hmeet_only_p s hs01 hk).trans hup.symm))⟩
    obtain ⟨s', hs'_oo, hs'_L⟩ := (Ioo_mem_nhdsGT hu.1 |>.and hnear0).exists
    have hpre : IsPreconnected (packedRun f '' Ioo 0 u) :=
      isPreconnected_Ioo.image _ ((packedRun_continuousOn hf).mono fun s hs => ⟨hs.1.le, (hs.2.trans hu.2).le⟩)
    exact hpre.subset_left_of_subset_union hL_isOpen hR_isOpen hLR_disj hsub
      ⟨packedRun f s', ⟨s', hs'_oo, rfl⟩, hs'_L⟩
  · -- `packedRun f '' Ioo u 1` is preconnected, misses `arc K.k`, and hits `K.rightHalf` near `1`!
    have hsub : packedRun f '' Ioo u 1 ⊆ K.rightHalf ∪ K.leftHalf := by
      rintro _ ⟨s, hs, rfl⟩
      have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hs.1, hs.2⟩
      rw [union_comm, hLR_un]
      exact ⟨by rw [packedRun_Ioo f hs01]; exact packedC_mem_openDiamond _,
        fun hk => hs.1.ne' (packedRun_injOn hf.inj (Ioo_subset_Icc_self hs01) (Ioo_subset_Icc_self hu)
          ((hmeet_only_p s hs01 hk).trans hup.symm))⟩
    obtain ⟨s', hs'_oo, hs'_R⟩ := (Ioo_mem_nhdsLT hu.2 |>.and hnear1).exists
    have hpre : IsPreconnected (packedRun f '' Ioo u 1) :=
      isPreconnected_Ioo.image _ ((packedRun_continuousOn hf).mono fun s hs => ⟨(hu.1.trans hs.1).le, hs.2.le⟩)
    exact hpre.subset_left_of_subset_union hR_isOpen hL_isOpen hLR_disj.symm hsub
      ⟨packedRun f s', ⟨s', hs'_oo, rfl⟩, hs'_R⟩

/-- Packed contact set `arc (packedRun a) ∩ arc (packedRun c)` (always closed, contains `-1` and `1`). -/
def contactSet (a c : ℝ → ℂ) : Set ℂ := arc (packedRun a) ∩ arc (packedRun c)

theorem neg_one_mem_contactSet (a c : ℝ → ℂ) : (-1 : ℂ) ∈ contactSet a c :=
  ⟨⟨0, ⟨le_rfl, zero_le_one⟩, packedRun_zero a⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, packedRun_zero c⟩⟩

theorem one_mem_contactSet (a c : ℝ → ℂ) : (1 : ℂ) ∈ contactSet a c :=
  ⟨⟨1, ⟨zero_le_one, le_rfl⟩, packedRun_one a⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, packedRun_one c⟩⟩

theorem isClosed_contactSet {a c : ℝ → ℂ} (ha : ProperLine a) (hc : ProperLine c) :
    IsClosed (contactSet a c) :=
  (isCompact_Icc.image_of_continuousOn (packedRun_continuousOn ha)).isClosed.inter
    (isCompact_Icc.image_of_continuousOn (packedRun_continuousOn hc)).isClosed

/-- **Strict order preservation of ALL contacts across `a`, `c`, and `b`!** -/
theorem contact_order_iff {a b c f : ℝ → ℂ}
    (ha : ProperLine a) (hb : ProperLine b) (hc : ProperLine c) (hf : ProperLine f)
    (hbet : range b ⊆ closure (upSet a) ∩ closure (downSet c))
    (hf_in : range f ⊆ closure (upSet a) ∩ closure (downSet c))
    {u₁ u₂ s₁ s₂ : ℝ} (hu₁ : u₁ ∈ Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Icc (0 : ℝ) 1)
    (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1)
    (hp₁ : packedRun a u₁ ∈ contactSet a c) (hp₂ : packedRun a u₂ ∈ contactSet a c)
    (heq₁ : packedRun a u₁ = packedRun f s₁) (heq₂ : packedRun a u₂ = packedRun f s₂) :
    u₁ < u₂ ↔ s₁ < s₂ := by
  have hord := sides_ordered_of_between ha hb hc hbet
  have ha_in : range a ⊆ closure (upSet a) ∩ closure (downSet c) :=
    fun z hz => ⟨(ha.subset_closure_sides hz).1, hord.2.2.1 hz⟩
  have hiff_imp : ∀ {u₁ u₂ s₁ s₂ : ℝ},
      u₁ ∈ Icc (0 : ℝ) 1 → u₂ ∈ Icc (0 : ℝ) 1 → s₁ ∈ Icc (0 : ℝ) 1 → s₂ ∈ Icc (0 : ℝ) 1 →
      packedRun a u₁ ∈ contactSet a c → packedRun a u₂ ∈ contactSet a c →
      packedRun a u₁ = packedRun f s₁ → packedRun a u₂ = packedRun f s₂ →
      u₁ < u₂ → s₁ < s₂ := by
    intro u₁ u₂ s₁ s₂ hu₁ hu₂ hs₁ hs₂ hp₁ hp₂ heq₁ heq₂ hlt
    rcases eq_or_lt_of_le hu₁.1 with rfl | hu₁0
    · -- `u₁ = 0`, so `packedRun f s₁ = -1 = packedRun f 0`, hence `s₁ = 0 < s₂`!
      have hs10 : s₁ = 0 := packedRun_injOn hf.inj hs₁ ⟨le_rfl, zero_le_one⟩
        (heq₁.symm.trans ((packedRun_zero a).trans (packedRun_zero f).symm))
      rw [hs10]
      refine lt_of_le_of_ne hs₂.1 fun h0 => ?_
      have := packedRun_injOn ha.inj hu₁ hu₂
        (heq₁.trans (by rw [hs10, ← h0]; exact heq₂.symm))
      linarith
    · rcases eq_or_lt_of_le hu₂.2 with rfl | hu₂1
      · -- `u₂ = 1`, so `s₂ = 1 > s₁`!
        have hs21 : s₂ = 1 := packedRun_injOn hf.inj hs₂ ⟨zero_le_one, le_rfl⟩
          (heq₂.symm.trans ((packedRun_one a).trans (packedRun_one f).symm))
        rw [hs21]
        refine lt_of_le_of_ne hs₁.2 fun h1 => ?_
        have := packedRun_injOn ha.inj hu₁ hu₂
          (heq₁.trans (by rw [h1, ← hs21]; exact heq₂.symm))
        linarith
      · -- Both `u₁, u₂ ∈ Ioo 0 1`: take vertical crosscut at `p₁ = packedRun a u₁`!
        have hu₁_oo : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨hu₁0, hlt.trans hu₂1⟩
        have hu₂_oo : u₂ ∈ Ioo (0 : ℝ) 1 := ⟨hu₁0.trans hlt, hu₂1⟩
        have hp₁_a : packedRun a u₁ ∈ packedC '' range a :=
          packedRun_image_Ioo a ▸ ⟨u₁, hu₁_oo, rfl⟩
        have hp₁_open : packedRun a u₁ ∈ openDiamond := by
          obtain ⟨z, _, hz⟩ := hp₁_a; exact hz ▸ packedC_mem_openDiamond z
        have hp₁_c : packedRun a u₁ ∈ packedC '' range c := by
          obtain ⟨v, hv, hveq⟩ := hp₁.2
          rcases eq_or_lt_of_le hv.1 with rfl | hv0
          · exact (neg_one_notMem_openDiamond ((hveq.symm.trans (packedRun_zero c)) ▸ hp₁_open)).elim
          · rcases eq_or_lt_of_le hv.2 with rfl | hv1
            · exact (one_notMem_openDiamond ((hveq.symm.trans (packedRun_one c)) ▸ hp₁_open)).elim
            · exact packedRun_image_Ioo c ▸ ⟨v, ⟨hv0, hv1⟩, hveq⟩
        obtain ⟨K⟩ := exists_verticalCrosscut ha hb hc hbet hp₁_a hp₁_c
        obtain ⟨ua, hua, hua_eq, _, ha_right⟩ := crosscut_sides_of_line ha hb hc ha hbet ha_in hp₁_open K
        obtain ⟨uf, huf, huf_eq, hf_left, _⟩ := crosscut_sides_of_line ha hb hc hf hbet hf_in hp₁_open K
        have hua_id : ua = u₁ := packedRun_injOn ha.inj (Ioo_subset_Icc_self hua) hu₁ hua_eq
        have huf_id : uf = s₁ := packedRun_injOn hf.inj (Ioo_subset_Icc_self huf) hs₁ (huf_eq.trans heq₁)
        have hp₂_R : packedRun a u₂ ∈ K.rightHalf := ha_right ⟨u₂, ⟨hua_id.symm ▸ hlt, hu₂1⟩, rfl⟩
        by_contra hnot
        push_neg at hnot
        rcases eq_or_lt_of_le hnot with rfl | hgt
        · exact hlt.ne (packedRun_injOn ha.inj hu₁ hu₂ (heq₁.trans heq₂.symm))
        · have hs₂_oo : s₂ ∈ Ioo (0 : ℝ) s₁ := by
            refine ⟨lt_of_le_of_ne hs₂.1 fun h0 => ?_, hgt⟩
            have hp₂_open : packedRun a u₂ ∈ openDiamond := by
              rw [packedRun_Ioo a hu₂_oo]; exact packedC_mem_openDiamond _
            exact neg_one_notMem_openDiamond ((heq₂.trans (by rw [← h0, packedRun_zero])) ▸ hp₂_open)
          have hp₂_L : packedRun a u₂ ∈ K.leftHalf := heq₂ ▸ hf_left ⟨s₂, huf_id ▸ hs₂_oo, rfl⟩
          exact Set.disjoint_left.1 (K.split_openDiamond hp₁_open).2.2.1 hp₂_L hp₂_R
  refine ⟨hiff_imp hu₁ hu₂ hs₁ hs₂ hp₁ hp₂ heq₁ heq₂, fun hslt => ?_⟩
  rcases lt_trichotomy u₁ u₂ with h | rfl | h
  · exact h
  · exact (hslt.ne (packedRun_injOn hf.inj hs₁ hs₂ (heq₁.symm.trans heq₂))).elim
  · exact (lt_asymm hslt (hiff_imp hu₂ hu₁ hs₂ hs₁ hp₂ hp₁ heq₂ heq₁ h)).elim

/-- `b` hits EVERY contact of `a` and `c` (including `-1` and `1`). -/
theorem contactSet_subset_arc_b {a b c : ℝ → ℂ}
    (ha : ProperLine a) (hb : ProperLine b) (hc : ProperLine c)
    (hbet : range b ⊆ closure (upSet a) ∩ closure (downSet c)) :
    contactSet a c ⊆ arc (packedRun b) := by
  intro p ⟨⟨u, hu, hup⟩, ⟨v, hv, hvp⟩⟩
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [packedRun_zero] at hup; exact ⟨0, ⟨le_rfl, zero_le_one⟩, (packedRun_zero b).trans hup⟩
  · rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · rw [packedRun_one] at hup; exact ⟨1, ⟨zero_le_one, le_rfl⟩, (packedRun_one b).trans hup⟩
    · have hp_a : p ∈ packedC '' range a := packedRun_image_Ioo a ▸ ⟨u, ⟨hu0, hu1⟩, hup⟩
      have hp_open : p ∈ openDiamond := by obtain ⟨z, _, rfl⟩ := hp_a; exact packedC_mem_openDiamond z
      have hp_c : p ∈ packedC '' range c := by
        rcases eq_or_lt_of_le hv.1 with rfl | hv0
        · exact (neg_one_notMem_openDiamond ((hvp.symm.trans (packedRun_zero c)) ▸ hp_open)).elim
        · rcases eq_or_lt_of_le hv.2 with rfl | hv1
          · exact (one_notMem_openDiamond ((hvp.symm.trans (packedRun_one c)) ▸ hp_open)).elim
          · exact packedRun_image_Ioo c ▸ ⟨v, ⟨hv0, hv1⟩, hvp⟩
      obtain ⟨K⟩ := exists_verticalCrosscut ha hb hc hbet hp_a hp_c
      obtain ⟨w, hw, hwp, _, _⟩ := crosscut_sides_of_line ha hb hc hb hbet hbet hp_open K
      exact ⟨w, Ioo_subset_Icc_self hw, hwp⟩

/-! ### Part 5: Complementary intervals, Jordan gap disks `gapJordan`, and Exhaustion -/

/-- A maximal open interval `Ioo u₁ u₂ ⊆ Icc 0 1` on `packedRun a` avoiding `arc (packedRun c)`,
with both endpoints in `contactSet a c`. -/
structure GapInterval (a c : ℝ → ℂ) where
  u₁ : ℝ
  u₂ : ℝ
  v₁ : ℝ
  v₂ : ℝ
  hu₁ : u₁ ∈ Icc (0 : ℝ) 1
  hu₂ : u₂ ∈ Icc (0 : ℝ) 1
  hv₁ : v₁ ∈ Icc (0 : ℝ) 1
  hv₂ : v₂ ∈ Icc (0 : ℝ) 1
  hu_lt : u₁ < u₂
  hv_lt : v₁ < v₂
  end₁ : packedRun a u₁ = packedRun c v₁
  end₂ : packedRun a u₂ = packedRun c v₂
  disj_a : Disjoint (packedRun a '' Ioo u₁ u₂) (arc (packedRun c))
  disj_c : Disjoint (packedRun c '' Ioo v₁ v₂) (arc (packedRun a))

/-- Affine reparametrization of `packedRun f` on `Icc u₁ u₂`. -/
def subArc (f : ℝ → ℂ) (u₁ u₂ : ℝ) (s : ℝ) : ℂ :=
  packedRun f (u₁ + (u₂ - u₁) * s)

theorem isArcFrom_subArc {f : ℝ → ℂ} (hf : ProperLine f) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Icc (0 : ℝ) 1) (hlt : u₁ < u₂) :
    IsArcFrom (subArc f u₁ u₂) (packedRun f u₁) (packedRun f u₂) := by
  have hmaps : MapsTo (fun s : ℝ => u₁ + (u₂ - u₁) * s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by nlinarith [hs.1, hs.2, hu₁.1], by nlinarith [hs.1, hs.2, hu₂.2]⟩
  refine ⟨(packedRun_continuousOn hf).comp (by fun_prop) hmaps, ?_,
    by unfold subArc; ring_nf, by unfold subArc; ring_nf⟩
  intro s hs t ht heq
  have h := packedRun_injOn hf.inj (hmaps hs) (hmaps ht) heq
  have hne : u₂ - u₁ ≠ 0 := (sub_pos.2 hlt).ne'
  exact mul_left_cancel₀ hne (by linarith)

theorem arc_subArc_eq (f : ℝ → ℂ) {u₁ u₂ : ℝ} (hlt : u₁ < u₂) :
    arc (subArc f u₁ u₂) = packedRun f '' Icc u₁ u₂ := by
  ext w; constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨u₁ + (u₂ - u₁) * s, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨(r - u₁) / (u₂ - u₁), ⟨div_nonneg (sub_nonneg.2 hr.1) (sub_pos.2 hlt).le,
      (div_le_one (sub_pos.2 hlt)).2 (by linarith [hr.2])⟩, ?_⟩
    unfold subArc; rw [mul_div_cancel₀ _ (sub_pos.2 hlt).ne']; ring_nf

theorem arcInt_subArc_eq (f : ℝ → ℂ) {u₁ u₂ : ℝ} (hlt : u₁ < u₂) :
    arcInt (subArc f u₁ u₂) = packedRun f '' Ioo u₁ u₂ := by
  ext w; constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨u₁ + (u₂ - u₁) * s, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨(r - u₁) / (u₂ - u₁), ⟨div_pos (sub_pos.2 hr.1) (sub_pos.2 hlt),
      (div_lt_one (sub_pos.2 hlt)).2 (by linarith [hr.2])⟩, ?_⟩
    unfold subArc; rw [mul_div_cancel₀ _ (sub_pos.2 hlt).ne']; ring_nf

/-- The Jordan curve bounding a gap component in packed coordinates. -/
def GapInterval.curve {a c : ℝ → ℂ} (G : GapInterval a c) : Set ℂ :=
  arc (subArc a G.u₁ G.u₂) ∪ arc (subArc c G.v₁ G.v₂)

/-- The packed open gap disk `jordanIn G.curve`. -/
def GapInterval.disk {a c : ℝ → ℂ} (G : GapInterval a c) : Set ℂ :=
  jordanIn G.curve

theorem GapInterval.isJordan {a c : ℝ → ℂ} (ha : ProperLine a) (hc : ProperLine c)
    (G : GapInterval a c) : IsJordanCurve G.curve := by
  have haA := isArcFrom_subArc ha G.hu₁ G.hu₂ G.hu_lt
  have hcA : IsArcFrom (subArc c G.v₁ G.v₂) (packedRun a G.u₁) (packedRun a G.u₂) := by
    rw [G.end₁, G.end₂]; exact isArcFrom_subArc hc G.hv₁ G.hv₂ G.hv_lt
  refine isJordanCurve_arc_union haA hcA ?_
  rintro w ⟨hwa, hwc⟩
  rw [arc_subArc_eq a G.hu_lt] at hwa
  rw [arc_subArc_eq c G.hv_lt] at hwc
  obtain ⟨u, hu, rfl⟩ := hwa
  obtain ⟨v, hv, hveq⟩ := hwc
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · exact Or.inr rfl
    · exact (Set.disjoint_left.1 G.disj_a ⟨u, ⟨hu0, hu1⟩, rfl⟩
        ⟨v, ⟨G.hv₁.1.trans hv.1, hv.2.trans G.hv₂.2⟩, hveq⟩).elim

/-- Every `GapInterval.disk` is contained in `packedC '' (upSet a ∩ downSet c)`! -/
theorem GapInterval.disk_subset_gap {a b c : ℝ → ℂ}
    (ha : ProperLine a) (hb : ProperLine b) (hc : ProperLine c)
    (hbet : range b ⊆ closure (upSet a) ∩ closure (downSet c))
    (G : GapInterval a c) :
    G.disk ⊆ packedC '' (upSet a ∩ downSet c) := by
  have hord := sides_ordered_of_between ha hb hc hbet
  have hJG := G.isJordan ha hc
  have hsubCD : G.curve ⊆ closedDiamond := by
    rintro w (hw | hw)
    · rw [arc_subArc_eq a G.hu_lt] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      exact packedRun_mem_closedDiamond ⟨G.hu₁.1.trans hu.1, hu.2.trans G.hu₂.2⟩
    · rw [arc_subArc_eq c G.hv_lt] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact packedRun_mem_closedDiamond ⟨G.hv₁.1.trans hv.1, hv.2.trans G.hv₂.2⟩
  have hOutCD := closedDiamond_compl_subset_jordanOut hJG hsubCD
  -- Both `packedC '' downSet a` and `packedC '' upSet c` are preconnected, miss `G.curve`, and limit to `±I ∈ jordanOut G.curve`!
  have hDn_disj : packedC '' downSet a ⊆ G.curveᶜ := by
    rintro _ ⟨z, hz, rfl⟩ (hwa | hwc)
    · rw [arc_subArc_eq a G.hu_lt] at hwa
      obtain ⟨u, hu, hueq⟩ := hwa
      have hu_oo : u ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne (G.hu₁.1.trans hu.1) fun h0 => ?_,
          lt_of_le_of_ne (hu.2.trans G.hu₂.2) fun h1 => ?_⟩
        · exact neg_one_notMem_openDiamond ((hueq.symm.trans (by rw [← h0, packedRun_zero])) ▸ packedC_mem_openDiamond z)
        · exact one_notMem_openDiamond ((hueq.symm.trans (by rw [h1, packedRun_one])) ▸ packedC_mem_openDiamond z)
      rw [packedRun_Ioo a hu_oo] at hueq
      exact (ha.sides'.2.2.2.1 ▸ Or.inr hz : z ∉ range a) ⟨_, packedC_injective hueq⟩
    · rw [arc_subArc_eq c G.hv_lt] at hwc
      obtain ⟨v, hv, hveq⟩ := hwc
      have hv_oo : v ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne (G.hv₁.1.trans hv.1) fun h0 => ?_,
          lt_of_le_of_ne (hv.2.trans G.hv₂.2) fun h1 => ?_⟩
        · exact neg_one_notMem_openDiamond ((hveq.symm.trans (by rw [← h0, packedRun_zero])) ▸ packedC_mem_openDiamond z)
        · exact one_notMem_openDiamond ((hveq.symm.trans (by rw [h1, packedRun_one])) ▸ packedC_mem_openDiamond z)
      rw [packedRun_Ioo c hv_oo] at hveq
      have hzc : z ∈ range c := ⟨_, packedC_injective hveq⟩
      exact ha.sides'.2.2.1.symm.closure_right.le_bot ⟨hz, hord.2.1 hzc⟩
  have hUp_disj : packedC '' upSet c ⊆ G.curveᶜ := by
    rintro _ ⟨z, hz, rfl⟩ (hwa | hwc)
    · rw [arc_subArc_eq a G.hu_lt] at hwa
      obtain ⟨u, hu, hueq⟩ := hwa
      have hu_oo : u ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne (G.hu₁.1.trans hu.1) fun h0 => ?_,
          lt_of_le_of_ne (hu.2.trans G.hu₂.2) fun h1 => ?_⟩
        · exact neg_one_notMem_openDiamond ((hueq.symm.trans (by rw [← h0, packedRun_zero])) ▸ packedC_mem_openDiamond z)
        · exact one_notMem_openDiamond ((hueq.symm.trans (by rw [h1, packedRun_one])) ▸ packedC_mem_openDiamond z)
      rw [packedRun_Ioo a hu_oo] at hueq
      have hza : z ∈ range a := ⟨_, packedC_injective hueq⟩
      exact hc.sides'.2.2.1.closure_right.le_bot ⟨hz, hord.2.2.1 hza⟩
    · rw [arc_subArc_eq c G.hv_lt] at hwc
      obtain ⟨v, hv, hveq⟩ := hwc
      have hv_oo : v ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne (G.hv₁.1.trans hv.1) fun h0 => ?_,
          lt_of_le_of_ne (hv.2.trans G.hv₂.2) fun h1 => ?_⟩
        · exact neg_one_notMem_openDiamond ((hveq.symm.trans (by rw [← h0, packedRun_zero])) ▸ packedC_mem_openDiamond z)
        · exact one_notMem_openDiamond ((hveq.symm.trans (by rw [h1, packedRun_one])) ▸ packedC_mem_openDiamond z)
      rw [packedRun_Ioo c hv_oo] at hveq
      exact (hc.sides'.2.2.2.1 ▸ Or.inl hz : z ∉ range c) ⟨_, packedC_injective hveq⟩
  -- Note `G.curve ⊆ openDiamond ∪ {-1, 1}`, so EVERY point of `arcInt botEdge ∪ arcInt topEdge` misses `G.curve` and touches `closedDiamondᶜ`!
  have hG_sub_Dpm : G.curve ⊆ openDiamond ∪ {-1, 1} := by
    rintro w (hw | hw)
    · rw [arc_subArc_eq a G.hu_lt] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      rcases eq_or_lt_of_le (G.hu₁.1.trans hu.1) with h0 | hu0
      · exact Or.inr (Or.inl (by rw [← h0, packedRun_zero]))
      · rcases eq_or_lt_of_le (hu.2.trans G.hu₂.2) with h1 | hu1
        · exact Or.inr (Or.inr (by rw [h1, packedRun_one]))
        · rw [packedRun_Ioo a ⟨hu0, hu1⟩]; exact Or.inl (packedC_mem_openDiamond _)
    · rw [arc_subArc_eq c G.hv_lt] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      rcases eq_or_lt_of_le (G.hv₁.1.trans hv.1) with h0 | hv0
      · exact Or.inr (Or.inl (by rw [← h0, packedRun_zero]))
      · rcases eq_or_lt_of_le (hv.2.trans G.hv₂.2) with h1 | hv1
        · exact Or.inr (Or.inr (by rw [h1, packedRun_one]))
        · rw [packedRun_Ioo c ⟨hv0, hv1⟩]; exact Or.inl (packedC_mem_openDiamond _)
  have hI_out : Complex.I ∈ jordanOut G.curve := by
    have hray : ((fun t : ℝ => ((1 + t : ℝ) : ℂ) * Complex.I) '' Ici 0) ⊆ G.curveᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hm
      rcases hG_sub_Dpm hm with hD | hpm
      · have := hD.2; simp [abs_of_pos (by linarith [mem_Ici.1 ht] : 0 < 1 + t)] at this; linarith [mem_Ici.1 ht]
      · rcases hpm with h1 | h1 <;> (have := congrArg Complex.im h1; simp at this; linarith [mem_Ici.1 ht])
    rcases subset_jordanIn_or_subset_jordanOut hJG (isPreconnected_Ici.image _ (by fun_prop)) hray with hin | hout
    · exfalso; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
        (hin ⟨1, by norm_num, by push_cast; ring⟩) (hOutCD fun h => by have := h.2; norm_num at this)
    · exact hout ⟨0, le_rfl, by simp⟩
  have hnI_out : -Complex.I ∈ jordanOut G.curve := by
    have hray : ((fun t : ℝ => -(((1 + t : ℝ) : ℂ) * Complex.I)) '' Ici 0) ⊆ G.curveᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hm
      rcases hG_sub_Dpm hm with hD | hpm
      · have := hD.2; simp [abs_of_pos (by linarith [mem_Ici.1 ht] : 0 < 1 + t)] at this; linarith [mem_Ici.1 ht]
      · rcases hpm with h1 | h1 <;> (have := congrArg Complex.im h1; simp at this; linarith [mem_Ici.1 ht])
    rcases subset_jordanIn_or_subset_jordanOut hJG (isPreconnected_Ici.image _ (by fun_prop)) hray with hin | hout
    · exfalso; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
        (hin ⟨1, by norm_num, by push_cast; ring⟩) (hOutCD fun h => by have := h.2; norm_num at this)
    · exact hout ⟨0, le_rfl, by simp⟩
  have hDn_out : packedC '' downSet a ⊆ jordanOut G.curve := by
    rcases subset_jordanIn_or_subset_jordanOut hJG (ha.sides'.2.2.2.2.2.1.image _ continuous_packedC.continuousOn) hDn_disj with hin | hout
    · exfalso
      obtain ⟨Y2, hY2⟩ := ha.sides'.2.2.2.2.2.2.2.1
      have hopen : IsOpen (jordanOut G.curve) := (JordanSides hJG).2.2.2.2.1
      obtain ⟨y, hy2, hyOut⟩ := ((eventually_le_atBot Y2).and (tendsto_packedC_negI.eventually (hopen.mem_nhds hnI_out))).exists
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) (hin ⟨_, hY2 y hy2, rfl⟩) hyOut
    · exact hout
  have hUp_out : packedC '' upSet c ⊆ jordanOut G.curve := by
    rcases subset_jordanIn_or_subset_jordanOut hJG (hc.sides'.2.2.2.2.1.image _ continuous_packedC.continuousOn) hUp_disj with hin | hout
    · exfalso
      obtain ⟨Y1, hY1⟩ := hc.sides'.2.2.2.2.2.2.1
      have hopen : IsOpen (jordanOut G.curve) := (JordanSides hJG).2.2.2.2.1
      obtain ⟨y, hy1, hyOut⟩ := ((eventually_ge_atTop Y1).and (tendsto_packedC_posI.eventually (hopen.mem_nhds hI_out))).exists
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) (hin ⟨_, hY1 y hy1, rfl⟩) hyOut
    · exact hout
  -- Also `G.disk ⊆ openDiamond` (since `arcInt topEdge` and `arcInt botEdge` are connected, miss `G.curve`, and contain `±I ∈ jordanOut`, and `±1` is not in open `G.disk`!)
  have hDisk_openD : G.disk ⊆ openDiamond := by
    intro w hw
    have hwCD : w ∈ closedDiamond := by
      by_contra hn; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw (hOutCD hn)
    by_contra hn
    have hnotpm : w ≠ -1 ∧ w ≠ 1 := by
      constructor <;> rintro rfl
      · -- `-1` is a limit of `closedDiamondᶜ ⊆ jordanOut G.curve`, contradicting `-1 ∈ open G.disk`!
        have hopenG : IsOpen G.disk := InteractingSLE.WangWu.isOpen_jordanIn hJG
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopenG (-1) hw
        have hmem : ((-1 - δ / 2 : ℝ) : ℂ) ∈ G.disk := hball (by
          rw [mem_ball, dist_eq_norm]; simp [abs_of_pos (half_pos hδ)]; linarith)
        exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hmem
          (hOutCD fun h => by have := h.1; simp at this; rw [abs_of_neg (by linarith)] at this; linarith)
      · have hopenG : IsOpen G.disk := InteractingSLE.WangWu.isOpen_jordanIn hJG
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopenG 1 hw
        have hmem : ((1 + δ / 2 : ℝ) : ℂ) ∈ G.disk := hball (by
          rw [mem_ball, dist_eq_norm]; simp [abs_of_pos (half_pos hδ)]; linarith)
        exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hmem
          (hOutCD fun h => by have := h.1; simp [abs_of_pos (by linarith : 0 < 1 + δ / 2)] at this; linarith)
    rcases frontier_openDiamond_eq_edges ▸ ⟨hwCD, hn⟩ with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have hs_oo : s ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne hs.1 fun h0 => hnotpm.1 (by rw [← h0]; unfold botEdge; simp),
          lt_of_le_of_ne hs.2 fun h1 => hnotpm.2 (by rw [h1]; unfold botEdge; norm_num)⟩
      have hdisj : arcInt botEdge ⊆ G.curveᶜ := by
        rintro _ ⟨t, ht, rfl⟩ hm
        rcases hG_sub_Dpm hm with hD | hpm
        · exact botEdge_notMem_openDiamond (Ioo_subset_Icc_self ht) hD
        · rcases hpm with h1 | h1 <;> (have := (botEdge_re_im (Ioo_subset_Icc_self ht)).1; rw [h1] at this; simp at this; linarith [ht.1, ht.2])
      rcases subset_jordanIn_or_subset_jordanOut hJG (isPreconnected_Ioo.image _ (isArcFrom_botEdge.1.mono Ioo_subset_Icc_self)) hdisj with hin | hout
      · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
          (hin ⟨1 / 2, by norm_num, by unfold botEdge; norm_num⟩) hnI_out
      · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw (hout ⟨s, hs_oo, rfl⟩)
    · have hs_oo : s ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne hs.1 fun h0 => hnotpm.1 (by rw [← h0]; unfold topEdge; simp),
          lt_of_le_of_ne hs.2 fun h1 => hnotpm.2 (by rw [h1]; unfold topEdge; norm_num)⟩
      have hdisj : arcInt topEdge ⊆ G.curveᶜ := by
        rintro _ ⟨t, ht, rfl⟩ hm
        rcases hG_sub_Dpm hm with hD | hpm
        · exact topEdge_notMem_openDiamond (Ioo_subset_Icc_self ht) hD
        · rcases hpm with h1 | h1 <;> (have := (topEdge_re_im (Ioo_subset_Icc_self ht)).1; rw [h1] at this; simp at this; linarith [ht.1, ht.2])
      rcases subset_jordanIn_or_subset_jordanOut hJG (isPreconnected_Ioo.image _ (isArcFrom_topEdge.1.mono Ioo_subset_Icc_self)) hdisj with hin | hout
      · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
          (hin ⟨1 / 2, by norm_num, by unfold topEdge; norm_num⟩) hI_out
      · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw (hout ⟨s, hs_oo, rfl⟩)
  -- Finally, `G.disk` also misses `arc (packedRun a) ∪ arc (packedRun c)`!
  -- Because if `u₁ > 0`, a vertical crosscut at `packedRun a u₁` puts `G.disk ⊆ K₁.rightHalf` and `packedRun a '' Ioo 0 u₁ ⊆ K₁.leftHalf`!
  -- And similarly if `u₂ < 1`, `G.disk ⊆ K₂.leftHalf` and `packedRun a '' Ioo u₂ 1 ⊆ K₂.rightHalf`!
  have hDisk_miss_a : Disjoint G.disk (arc (packedRun a)) := by
    rw [Set.disjoint_left]
    intro w hw ⟨u, hu, hueq⟩
    by_cases hmid : u ∈ Icc G.u₁ G.u₂
    · exact hw.1 (Or.inl (arc_subArc_eq a G.hu_lt ▸ ⟨u, hmid, hueq⟩))
    · have hnot_in : u < G.u₁ ∨ G.u₂ < u := by
        simp only [mem_Icc, not_and_or, not_le] at hmid; exact hmid
      rcases hnot_in with hlt | hgt
      · -- `0 ≤ u < G.u₁`, so `0 < G.u₁ < 1`! Take crosscut `K₁` at `packedRun a G.u₁`!
        have hu1_oo : G.u₁ ∈ Ioo (0 : ℝ) 1 := ⟨G.hu₁.1.trans_lt (hu.1.trans_lt hlt), G.hu_lt.trans_le G.hu₂.2⟩
        have hp1_a : packedRun a G.u₁ ∈ packedC '' range a := packedRun_image_Ioo a ▸ ⟨G.u₁, hu1_oo, rfl⟩
        have hp1_open : packedRun a G.u₁ ∈ openDiamond := by
          obtain ⟨z, _, hz⟩ := hp1_a; exact hz ▸ packedC_mem_openDiamond z
        have hp1_c : packedRun a G.u₁ ∈ packedC '' range c := by
          rw [G.end₁]
          have hv1_oo : G.v₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne G.hv₁.1 fun h0 =>
            neg_one_notMem_openDiamond ((G.end₁.symm ▸ hp1_open) |> fun h => by rwa [← h0, packedRun_zero] at h),
            G.hv_lt.trans_le G.hv₂.2⟩
          exact packedRun_image_Ioo c ▸ ⟨G.v₁, hv1_oo, rfl⟩
        obtain ⟨K₁⟩ := exists_verticalCrosscut ha hb hc hbet hp1_a hp1_c
        have ha_in : range a ⊆ closure (upSet a) ∩ closure (downSet c) :=
          fun z hz => ⟨(ha.subset_closure_sides hz).1, hord.2.2.1 hz⟩
        obtain ⟨ua, hua, hua_eq, ha_left, ha_right⟩ := crosscut_sides_of_line ha hb hc ha hbet ha_in hp1_open K₁
        have hua_id : ua = G.u₁ := packedRun_injOn ha.inj (Ioo_subset_Icc_self hua) G.hu₁ hua_eq
        -- `G.disk` is connected, misses `arc K₁.k` (since `K₁` only hits `downSet a ∪ upSet c ∪ {p₁, ±I}`!), and its frontier contains `packedRun a '' Ioo G.u₁ G.u₂ ⊆ K₁.rightHalf`!
        have hG_miss_K : G.disk ⊆ (arc K₁.k)ᶜ := by
          intro x hx ⟨r, hr, hreq⟩
          rcases lt_trichotomy r (1 / 2) with hrlt | rfl | hrgt
          · rcases eq_or_lt_of_le hr.1 with rfl | hr0
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hx ((hreq ▸ K₁.arc_k.2.2.1.symm) ▸ hnI_out)
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hx (hDn_out (hreq ▸ K₁.lower_sub ⟨r, ⟨hr0, hrlt⟩, rfl⟩))
          · exact hx.1 (Or.inl (arc_subArc_eq a G.hu_lt ▸ ⟨G.u₁, left_mem_Icc.2 G.hu_lt.le, (hreq.symm.trans K₁.p_eq).symm⟩))
          · rcases eq_or_lt_of_le hr.2 with rfl | hr1
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hx ((hreq ▸ K₁.arc_k.2.2.2.symm) ▸ hI_out)
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hx (hUp_out (hreq ▸ K₁.upper_sub ⟨r, ⟨hrgt, hr1⟩, rfl⟩))
        obtain ⟨hL_o, hR_o, hLR_d, hLR_u⟩ := K₁.split_openDiamond hp1_open
        have hG_LR : G.disk ⊆ K₁.rightHalf ∪ K₁.leftHalf := fun x hx =>
          union_comm K₁.leftHalf K₁.rightHalf ▸ (hLR_u ▸ ⟨hDisk_openD hx, hG_miss_K hx⟩)
        have hmid_R : packedRun a ((G.u₁ + G.u₂) / 2) ∈ K₁.rightHalf :=
          ha_right ⟨(G.u₁ + G.u₂) / 2, ⟨by rw [hua_id]; linarith [G.hu_lt], by linarith [G.hu_lt, G.hu₂.2]⟩, rfl⟩
        have hmid_fr : packedRun a ((G.u₁ + G.u₂) / 2) ∈ closure G.disk := by
          rw [InteractingSLE.WangWu.closure_jordanIn hJG]
          exact Or.inr (Or.inl (arc_subArc_eq a G.hu_lt ▸ ⟨_, ⟨by linarith [G.hu_lt], by linarith [G.hu_lt]⟩, rfl⟩))
        obtain ⟨x₀, hx₀R, hx₀G⟩ := mem_closure_iff.1 hmid_fr _ (InteractingSLE.WangWu.isOpen_jordanIn (K₁.isJordan_right hp1_open)) hmid_R
        have hG_R : G.disk ⊆ K₁.rightHalf :=
          (InteractingSLE.WangWu.isPreconnected_jordanIn hJG).subset_left_of_subset_union
            (InteractingSLE.WangWu.isOpen_jordanIn (K₁.isJordan_right hp1_open))
            (InteractingSLE.WangWu.isOpen_jordanIn (K₁.isJordan_left hp1_open))
            hLR_d.symm hG_LR ⟨x₀, hx₀G, hx₀R⟩
        have hu_pos : 0 < u := lt_of_le_of_ne hu.1 fun h0 =>
          neg_one_notMem_openDiamond ((hueq.symm.trans (by rw [← h0, packedRun_zero])) ▸ hDisk_openD hw)
        exact Set.disjoint_left.1 hLR_d (ha_left ⟨u, ⟨hu_pos, hua_id.symm ▸ hlt⟩, hueq⟩) (hG_R hw)
      · -- `G.u₂ < u ≤ 1`, so `0 < G.u₂ < 1`! Symmetric via crosscut `K₂` at `packedRun a G.u₂`!
        have hu2_oo : G.u₂ ∈ Ioo (0 : ℝ) 1 := ⟨G.hu₁.1.trans_lt G.hu_lt, hgt.trans_le hu.2⟩
        have hp2_a : packedRun a G.u₂ ∈ packedC '' range a := packedRun_image_Ioo a ▸ ⟨G.u₂, hu2_oo, rfl⟩
        have hp2_open : packedRun a G.u₂ ∈ openDiamond := by
          obtain ⟨z, _, hz⟩ := hp2_a; exact hz ▸ packedC_mem_openDiamond z
        have hp2_c : packedRun a G.u₂ ∈ packedC '' range c := by
          rw [G.end₂]
          have hv2_oo : G.v₂ ∈ Ioo (0 : ℝ) 1 := ⟨G.hv₁.1.trans_lt G.hv_lt,
            lt_of_le_of_ne G.hv₂.2 fun h1 =>
              one_notMem_openDiamond ((G.end₂.symm ▸ hp2_open) |> fun h => by rwa [h1, packedRun_one] at h)⟩
          exact packedRun_image_Ioo c ▸ ⟨G.v₂, hv2_oo, rfl⟩
        obtain ⟨K₂⟩ := exists_verticalCrosscut ha hb hc hbet hp2_a hp2_c
        have ha_in : range a ⊆ closure (upSet a) ∩ closure (downSet c) :=
          fun z hz => ⟨(ha.subset_closure_sides hz).1, hord.2.2.1 hz⟩
        obtain ⟨ua, hua, hua_eq, ha_left, ha_right⟩ := crosscut_sides_of_line ha hb hc ha hbet ha_in hp2_open K₂
        have hua_id : ua = G.u₂ := packedRun_injOn ha.inj (Ioo_subset_Icc_self hua) G.hu₂ hua_eq
        have hG_miss_K : G.disk ⊆ (arc K₂.k)ᶜ := by
          intro x hx ⟨r, hr, hreq⟩
          rcases lt_trichotomy r (1 / 2) with hrlt | rfl | hrgt
          · rcases eq_or_lt_of_le hr.1 with rfl | hr0
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hx ((hreq ▸ K₂.arc_k.2.2.1.symm) ▸ hnI_out)
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hx (hDn_out (hreq ▸ K₂.lower_sub ⟨r, ⟨hr0, hrlt⟩, rfl⟩))
          · exact hx.1 (Or.inl (arc_subArc_eq a G.hu_lt ▸ ⟨G.u₂, right_mem_Icc.2 G.hu_lt.le, (hreq.symm.trans K₂.p_eq).symm⟩))
          · rcases eq_or_lt_of_le hr.2 with rfl | hr1
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hx ((hreq ▸ K₂.arc_k.2.2.2.symm) ▸ hI_out)
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hx (hUp_out (hreq ▸ K₂.upper_sub ⟨r, ⟨hrgt, hr1⟩, rfl⟩))
        obtain ⟨hL_o, hR_o, hLR_d, hLR_u⟩ := K₂.split_openDiamond hp2_open
        have hG_LR : G.disk ⊆ K₂.leftHalf ∪ K₂.rightHalf := fun x hx =>
          hLR_u ▸ ⟨hDisk_openD hx, hG_miss_K hx⟩
        have hmid_L : packedRun a ((G.u₁ + G.u₂) / 2) ∈ K₂.leftHalf :=
          ha_left ⟨(G.u₁ + G.u₂) / 2, ⟨by linarith [G.hu_lt, G.hu₁.1], by rw [hua_id]; linarith [G.hu_lt]⟩, rfl⟩
        have hmid_fr : packedRun a ((G.u₁ + G.u₂) / 2) ∈ closure G.disk := by
          rw [InteractingSLE.WangWu.closure_jordanIn hJG]
          exact Or.inr (Or.inl (arc_subArc_eq a G.hu_lt ▸ ⟨_, ⟨by linarith [G.hu_lt], by linarith [G.hu_lt]⟩, rfl⟩))
        obtain ⟨x₀, hx₀L, hx₀G⟩ := mem_closure_iff.1 hmid_fr _ (InteractingSLE.WangWu.isOpen_jordanIn (K₂.isJordan_left hp2_open)) hmid_L
        have hG_L : G.disk ⊆ K₂.leftHalf :=
          (InteractingSLE.WangWu.isPreconnected_jordanIn hJG).subset_left_of_subset_union
            (InteractingSLE.WangWu.isOpen_jordanIn (K₂.isJordan_left hp2_open))
            (InteractingSLE.WangWu.isOpen_jordanIn (K₂.isJordan_right hp2_open))
            hLR_d hG_LR ⟨x₀, hx₀G, hx₀L⟩
        have hu_lt1 : u < 1 := lt_of_le_of_ne hu.2 fun h1 =>
          one_notMem_openDiamond ((hueq.symm.trans (by rw [h1, packedRun_one])) ▸ hDisk_openD hw)
        exact Set.disjoint_left.1 hLR_d (hG_L hw) (ha_right ⟨u, ⟨hua_id.symm ▸ hgt, hu_lt1⟩, hueq⟩)
  have hDisk_miss_c : Disjoint G.disk (arc (packedRun c)) := by
    rw [Set.disjoint_left]
    intro w hw ⟨v, hv, hveq⟩
    by_cases hmid : v ∈ Icc G.v₁ G.v₂
    · exact hw.1 (Or.inr (arc_subArc_eq c G.hv_lt ▸ ⟨v, hmid, hveq⟩))
    · have hnot_in : v < G.v₁ ∨ G.v₂ < v := by
        simp only [mem_Icc, not_and_or, not_le] at hmid; exact hmid
      rcases hnot_in with hlt | hgt
      · have hv1_oo : G.v₁ ∈ Ioo (0 : ℝ) 1 := ⟨G.hv₁.1.trans_lt (hv.1.trans_lt hlt), G.hv_lt.trans_le G.hv₂.2⟩
        have hp1_c : packedRun a G.u₁ ∈ packedC '' range c := G.end₁.symm ▸ (packedRun_image_Ioo c ▸ ⟨G.v₁, hv1_oo, rfl⟩)
        have hp1_open : packedRun a G.u₁ ∈ openDiamond := by
          obtain ⟨z, _, hz⟩ := hp1_c; exact hz ▸ packedC_mem_openDiamond z
        have hp1_a : packedRun a G.u₁ ∈ packedC '' range a := by
          have hu1_oo : G.u₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne G.hu₁.1 fun h0 =>
            neg_one_notMem_openDiamond (by rwa [← h0, packedRun_zero] at hp1_open),
            G.hu_lt.trans_le G.hu₂.2⟩
          exact packedRun_image_Ioo a ▸ ⟨G.u₁, hu1_oo, rfl⟩
        obtain ⟨K₁⟩ := exists_verticalCrosscut ha hb hc hbet hp1_a hp1_c
        have hc_in : range c ⊆ closure (upSet a) ∩ closure (downSet c) :=
          fun z hz => ⟨hord.2.1 hz, (hc.subset_closure_sides hz).2⟩
        obtain ⟨vc, hvc, hvc_eq, hc_left, hc_right⟩ := crosscut_sides_of_line ha hb hc hc hbet hc_in hp1_open K₁
        have hvc_id : vc = G.v₁ := packedRun_injOn hc.inj (Ioo_subset_Icc_self hvc) G.hv₁ (hvc_eq.trans G.end₁)
        have hG_miss_K : G.disk ⊆ (arc K₁.k)ᶜ := by
          intro x hx ⟨r, hr, hreq⟩
          rcases lt_trichotomy r (1 / 2) with hrlt | rfl | hrgt
          · rcases eq_or_lt_of_le hr.1 with rfl | hr0
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hx ((hreq ▸ K₁.arc_k.2.2.1.symm) ▸ hnI_out)
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hx (hDn_out (hreq ▸ K₁.lower_sub ⟨r, ⟨hr0, hrlt⟩, rfl⟩))
          · exact hx.1 (Or.inl (arc_subArc_eq a G.hu_lt ▸ ⟨G.u₁, left_mem_Icc.2 G.hu_lt.le, (hreq.symm.trans K₁.p_eq).symm⟩))
          · rcases eq_or_lt_of_le hr.2 with rfl | hr1
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hx ((hreq ▸ K₁.arc_k.2.2.2.symm) ▸ hI_out)
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hx (hUp_out (hreq ▸ K₁.upper_sub ⟨r, ⟨hrgt, hr1⟩, rfl⟩))
        obtain ⟨_, _, hLR_d, hLR_u⟩ := K₁.split_openDiamond hp1_open
        have hG_LR : G.disk ⊆ K₁.rightHalf ∪ K₁.leftHalf := fun x hx =>
          union_comm K₁.leftHalf K₁.rightHalf ▸ (hLR_u ▸ ⟨hDisk_openD hx, hG_miss_K hx⟩)
        have hmid_R : packedRun c ((G.v₁ + G.v₂) / 2) ∈ K₁.rightHalf :=
          hc_right ⟨(G.v₁ + G.v₂) / 2, ⟨by rw [hvc_id]; linarith [G.hv_lt], by linarith [G.hv_lt, G.hv₂.2]⟩, rfl⟩
        have hmid_fr : packedRun c ((G.v₁ + G.v₂) / 2) ∈ closure G.disk := by
          rw [InteractingSLE.WangWu.closure_jordanIn hJG]
          exact Or.inr (Or.inr (arc_subArc_eq c G.hv_lt ▸ ⟨_, ⟨by linarith [G.hv_lt], by linarith [G.hv_lt]⟩, rfl⟩))
        obtain ⟨x₀, hx₀R, hx₀G⟩ := mem_closure_iff.1 hmid_fr _ (InteractingSLE.WangWu.isOpen_jordanIn (K₁.isJordan_right hp1_open)) hmid_R
        have hG_R : G.disk ⊆ K₁.rightHalf :=
          (InteractingSLE.WangWu.isPreconnected_jordanIn hJG).subset_left_of_subset_union
            (InteractingSLE.WangWu.isOpen_jordanIn (K₁.isJordan_right hp1_open))
            (InteractingSLE.WangWu.isOpen_jordanIn (K₁.isJordan_left hp1_open))
            hLR_d.symm hG_LR ⟨x₀, hx₀G, hx₀R⟩
        have hv_pos : 0 < v := lt_of_le_of_ne hv.1 fun h0 =>
          neg_one_notMem_openDiamond ((hveq.symm.trans (by rw [← h0, packedRun_zero])) ▸ hDisk_openD hw)
        exact Set.disjoint_left.1 hLR_d (hc_left ⟨v, ⟨hv_pos, hvc_id.symm ▸ hlt⟩, hveq⟩) (hG_R hw)
      · have hv2_oo : G.v₂ ∈ Ioo (0 : ℝ) 1 := ⟨G.hv₁.1.trans_lt G.hv_lt, hgt.trans_le hv.2⟩
        have hp2_c : packedRun a G.u₂ ∈ packedC '' range c := G.end₂.symm ▸ (packedRun_image_Ioo c ▸ ⟨G.v₂, hv2_oo, rfl⟩)
        have hp2_open : packedRun a G.u₂ ∈ openDiamond := by
          obtain ⟨z, _, hz⟩ := hp2_c; exact hz ▸ packedC_mem_openDiamond z
        have hp2_a : packedRun a G.u₂ ∈ packedC '' range a := by
          have hu2_oo : G.u₂ ∈ Ioo (0 : ℝ) 1 := ⟨G.hu₁.1.trans_lt G.hu_lt,
            lt_of_le_of_ne G.hu₂.2 fun h1 =>
              one_notMem_openDiamond (by rwa [h1, packedRun_one] at hp2_open)⟩
          exact packedRun_image_Ioo a ▸ ⟨G.u₂, hu2_oo, rfl⟩
        obtain ⟨K₂⟩ := exists_verticalCrosscut ha hb hc hbet hp2_a hp2_c
        have hc_in : range c ⊆ closure (upSet a) ∩ closure (downSet c) :=
          fun z hz => ⟨hord.2.1 hz, (hc.subset_closure_sides hz).2⟩
        obtain ⟨vc, hvc, hvc_eq, hc_left, hc_right⟩ := crosscut_sides_of_line ha hb hc hc hbet hc_in hp2_open K₂
        have hvc_id : vc = G.v₂ := packedRun_injOn hc.inj (Ioo_subset_Icc_self hvc) G.hv₂ (hvc_eq.trans G.end₂)
        have hG_miss_K : G.disk ⊆ (arc K₂.k)ᶜ := by
          intro x hx ⟨r, hr, hreq⟩
          rcases lt_trichotomy r (1 / 2) with hrlt | rfl | hrgt
          · rcases eq_or_lt_of_le hr.1 with rfl | hr0
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hx ((hreq ▸ K₂.arc_k.2.2.1.symm) ▸ hnI_out)
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hx (hDn_out (hreq ▸ K₂.lower_sub ⟨r, ⟨hr0, hrlt⟩, rfl⟩))
          · exact hx.1 (Or.inl (arc_subArc_eq a G.hu_lt ▸ ⟨G.u₂, right_mem_Icc.2 G.hu_lt.le, (hreq.symm.trans K₂.p_eq).symm⟩))
          · rcases eq_or_lt_of_le hr.2 with rfl | hr1
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hx ((hreq ▸ K₂.arc_k.2.2.2.symm) ▸ hI_out)
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
                hx (hUp_out (hreq ▸ K₂.upper_sub ⟨r, ⟨hrgt, hr1⟩, rfl⟩))
        obtain ⟨_, _, hLR_d, hLR_u⟩ := K₂.split_openDiamond hp2_open
        have hG_LR : G.disk ⊆ K₂.leftHalf ∪ K₂.rightHalf := fun x hx =>
          hLR_u ▸ ⟨hDisk_openD hx, hG_miss_K hx⟩
        have hmid_L : packedRun c ((G.v₁ + G.v₂) / 2) ∈ K₂.leftHalf :=
          hc_left ⟨(G.v₁ + G.v₂) / 2, ⟨by linarith [G.hv_lt, G.hv₁.1], by rw [hvc_id]; linarith [G.hv_lt]⟩, rfl⟩
        have hmid_fr : packedRun c ((G.v₁ + G.v₂) / 2) ∈ closure G.disk := by
          rw [InteractingSLE.WangWu.closure_jordanIn hJG]
          exact Or.inr (Or.inr (arc_subArc_eq c G.hv_lt ▸ ⟨_, ⟨by linarith [G.hv_lt], by linarith [G.hv_lt]⟩, rfl⟩))
        obtain ⟨x₀, hx₀L, hx₀G⟩ := mem_closure_iff.1 hmid_fr _ (InteractingSLE.WangWu.isOpen_jordanIn (K₂.isJordan_left hp2_open)) hmid_L
        have hG_L : G.disk ⊆ K₂.leftHalf :=
          (InteractingSLE.WangWu.isPreconnected_jordanIn hJG).subset_left_of_subset_union
            (InteractingSLE.WangWu.isOpen_jordanIn (K₂.isJordan_left hp2_open))
            (InteractingSLE.WangWu.isOpen_jordanIn (K₂.isJordan_right hp2_open))
            hLR_d hG_LR ⟨x₀, hx₀G, hx₀L⟩
        have hv_lt1 : v < 1 := lt_of_le_of_ne hv.2 fun h1 =>
          one_notMem_openDiamond ((hveq.symm.trans (by rw [h1, packedRun_one])) ▸ hDisk_openD hw)
        exact Set.disjoint_left.1 hLR_d (hG_L hw) (hc_right ⟨v, ⟨hvc_id.symm ▸ hgt, hv_lt1⟩, hveq⟩)
  -- Put it all together: for `w ∈ G.disk`, `z = unpackC w ∉ range a ∪ range c ∪ downSet a ∪ upSet c`, hence `z ∈ upSet a ∩ downSet c`!
  intro w hw
  have hwD : w ∈ openDiamond := hDisk_openD hw
  let z := unpackC w
  have hzw : packedC z = w := packedC_unpackC hwD
  have hnot_ra : z ∉ range a := fun h =>
    Set.disjoint_left.1 hDisk_miss_a hw (packedRun_image_Icc a ▸ Or.inr (Or.inr ⟨z, h, hzw⟩))
  have hnot_rc : z ∉ range c := fun h =>
    Set.disjoint_left.1 hDisk_miss_c hw (packedRun_image_Icc c ▸ Or.inr (Or.inr ⟨z, h, hzw⟩))
  have hnot_da : z ∉ downSet a := fun h =>
    Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw (hDn_out ⟨z, h, hzw⟩)
  have hnot_uc : z ∉ upSet c := fun h =>
    Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw (hUp_out ⟨z, h, hzw⟩)
  refine ⟨z, ⟨(ha.sides'.2.2.2.1.symm ▸ hnot_ra : z ∈ upSet a ∪ downSet a).resolve_right hnot_da,
    (hc.sides'.2.2.2.1.symm ▸ hnot_rc : z ∈ upSet c ∪ downSet c).resolve_left hnot_uc⟩, hzw⟩

/-- Every `GapInterval.disk` is a connected component of `packedC '' (upSet a ∩ downSet c)`! -/
theorem GapInterval.disk_isComp {a b c : ℝ → ℂ}
    (ha : ProperLine a) (hb : ProperLine b) (hc : ProperLine c)
    (hbet : range b ⊆ closure (upSet a) ∩ closure (downSet c))
    (G : GapInterval a c) :
    IsComp (packedC '' (upSet a ∩ downSet c)) G.disk := by
  have hJG := G.isJordan ha hc
  have hsub := G.disk_subset_gap ha hb hc hbet
  obtain ⟨w₀, hw₀⟩ := (JordanSides hJG).2.2.2.1
  refine ⟨w₀, hsub hw₀, Subset.antisymm ?_
    ((InteractingSLE.WangWu.isPreconnected_jordanIn hJG).subset_connectedComponentIn hw₀ hsub)⟩
  -- `connectedComponentIn (packedC '' (upSet a ∩ downSet c)) w₀` is preconnected and disjoint from `G.curve`!
  have hdisj : connectedComponentIn (packedC '' (upSet a ∩ downSet c)) w₀ ⊆ G.curveᶜ := by
    intro w hw hG
    obtain ⟨z, ⟨hzu, hzd⟩, hzw⟩ := connectedComponentIn_subset _ _ hw
    rcases hG with hwa | hwc
    · rw [arc_subArc_eq a G.hu_lt] at hwa
      obtain ⟨u, hu, hueq⟩ := hwa
      have hu_oo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (G.hu₁.1.trans hu.1) fun h0 =>
        neg_one_notMem_openDiamond ((hueq.symm.trans (by rw [← h0, packedRun_zero])) ▸ (hzw ▸ packedC_mem_openDiamond z)),
        lt_of_le_of_ne (hu.2.trans G.hu₂.2) fun h1 =>
        one_notMem_openDiamond ((hueq.symm.trans (by rw [h1, packedRun_one])) ▸ (hzw ▸ packedC_mem_openDiamond z))⟩
      rw [packedRun_Ioo a hu_oo] at hueq
      exact (ha.sides'.2.2.2.1 ▸ Or.inl hzu : z ∉ range a) ⟨_, packedC_injective (hueq.trans hzw.symm)⟩
    · rw [arc_subArc_eq c G.hv_lt] at hwc
      obtain ⟨v, hv, hveq⟩ := hwc
      have hv_oo : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (G.hv₁.1.trans hv.1) fun h0 =>
        neg_one_notMem_openDiamond ((hveq.symm.trans (by rw [← h0, packedRun_zero])) ▸ (hzw ▸ packedC_mem_openDiamond z)),
        lt_of_le_of_ne (hv.2.trans G.hv₂.2) fun h1 =>
        one_notMem_openDiamond ((hveq.symm.trans (by rw [h1, packedRun_one])) ▸ (hzw ▸ packedC_mem_openDiamond z))⟩
      rw [packedRun_Ioo c hv_oo] at hveq
      exact (hc.sides'.2.2.2.1 ▸ Or.inr hzd : z ∉ range c) ⟨_, packedC_injective (hveq.trans hzw.symm)⟩
  rcases subset_jordanIn_or_subset_jordanOut hJG isPreconnected_connectedComponentIn hdisj with hin | hout
  · exact hin
  · exact (Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
      hw₀ (hout (mem_connectedComponentIn (hsub hw₀)))).elim

/-- **Exhaustion (`exists_gapInterval_of_mem_gap`)**: EVERY point `z ∈ packedC '' (upSet a ∩ downSet c)`
lies in `G.disk` for some `GapInterval a c`! -/
theorem exists_gapInterval_of_mem_gap {a b c : ℝ → ℂ}
    (ha : ProperLine a) (hb : ProperLine b) (hc : ProperLine c)
    (hbet : range b ⊆ closure (upSet a) ∩ closure (downSet c))
    {w : ℂ} (hw : w ∈ packedC '' (upSet a ∩ downSet c)) :
    ∃ G : GapInterval a c, w ∈ G.disk := by
  have hord := sides_ordered_of_between ha hb hc hbet
  obtain ⟨z₀, ⟨hz₀u, hz₀d⟩, rfl⟩ := hw
  have hwD : packedC z₀ ∈ openDiamond := packedC_mem_openDiamond z₀
  -- For each finite contact `u ∈ Ioo 0 1` with `packedRun a u ∈ contactSet a c`, pick a vertical crosscut `K u`.
  let E_a : Set ℝ := {u ∈ Icc (0 : ℝ) 1 | packedRun a u ∈ contactSet a c}
  have hEa_cl : IsClosed E_a :=
    isClosed_Icc.inter ((isClosed_contactSet ha hc).preimage_continuousOn isClosed_Icc (packedRun_continuousOn ha))
  have h0_Ea : (0 : ℝ) ∈ E_a := ⟨⟨le_rfl, zero_le_one⟩, packedRun_zero a ▸ neg_one_mem_contactSet a c⟩
  have h1_Ea : (1 : ℝ) ∈ E_a := ⟨⟨zero_le_one, le_rfl⟩, packedRun_one a ▸ one_mem_contactSet a c⟩
  -- For any `u ∈ E_a ∩ Ioo 0 1`, `packedC z₀` misses every vertical crosscut at `packedRun a u`,
  -- so it lies in EITHER `K.leftHalf` OR `K.rightHalf` (and this choice is independent of `K` because
  -- any two crosscuts agree on `left` vs `right` for `w` via `packedRun a`? Even simpler: fix ONE `K u` per `u`!).
  have hK_ex : ∀ u : ℝ, (hu : u ∈ E_a ∧ u ∈ Ioo (0 : ℝ) 1) →
      Nonempty (VerticalCrosscut a c (packedRun a u)) := fun u ⟨huE, huoo⟩ => by
    have hp_a : packedRun a u ∈ packedC '' range a := packedRun_image_Ioo a ▸ ⟨u, huoo, rfl⟩
    have hp_open : packedRun a u ∈ openDiamond := by obtain ⟨z, _, hz⟩ := hp_a; exact hz ▸ packedC_mem_openDiamond z
    have hp_c : packedRun a u ∈ packedC '' range c := by
      obtain ⟨v, hv, hveq⟩ := huE.2.2
      rcases eq_or_lt_of_le hv.1 with rfl | hv0
      · exact (neg_one_notMem_openDiamond ((hveq.symm.trans (packedRun_zero c)) ▸ hp_open)).elim
      · rcases eq_or_lt_of_le hv.2 with rfl | hv1
        · exact (one_notMem_openDiamond ((hveq.symm.trans (packedRun_one c)) ▸ hp_open)).elim
        · exact packedRun_image_Ioo c ▸ ⟨v, ⟨hv0, hv1⟩, hveq⟩
    exact exists_verticalCrosscut ha hb hc hbet hp_a hp_c
  -- A cleaner, choice-free predicate: `IsRight u := u = 0 ∨ (∃ hu : u ∈ E_a ∧ u ∈ Ioo 0 1, ∃ K : VerticalCrosscut a c (packedRun a u), packedC z₀ ∈ K.rightHalf)`
  -- Better: fix `K_of` via `Classical.choice` for each `u ∈ E_a ∩ Ioo 0 1`!
  let isRight : ℝ → Prop := fun u =>
    u = 0 ∨ ∃ h : u ∈ E_a ∧ u ∈ Ioo (0 : ℝ) 1, packedC z₀ ∈ (Classical.choice (hK_ex u h)).rightHalf
  let isLeft : ℝ → Prop := fun u =>
    u = 1 ∨ ∃ h : u ∈ E_a ∧ u ∈ Ioo (0 : ℝ) 1, packedC z₀ ∈ (Classical.choice (hK_ex u h)).leftHalf
  have hnot_arc_K : ∀ u (h : u ∈ E_a ∧ u ∈ Ioo (0 : ℝ) 1),
      packedC z₀ ∉ arc (Classical.choice (hK_ex u h)).k := by
    intro u h ⟨r, hr, hreq⟩
    let K := Classical.choice (hK_ex u h)
    rcases lt_trichotomy r (1 / 2) with hlt | rfl | hgt
    · rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · rw [K.arc_k.2.2.1] at hreq; have := hwD.2; rw [← hreq] at this; norm_num at this
      · obtain ⟨z, hzD, hzEq⟩ := K.lower_sub ⟨r, ⟨hr0, hlt⟩, rfl⟩
        exact Set.disjoint_left.1 ha.sides'.2.2.1 hz₀u (packedC_injective (hzEq.trans hreq) ▸ hzD)
    · rw [K.p_eq, packedRun_Ioo a h.2] at hreq
      exact (ha.sides'.2.2.2.1 ▸ Or.inl hz₀u : z₀ ∉ range a) ⟨_, packedC_injective hreq⟩
    · rcases eq_or_lt_of_le hr.2 with rfl | hr1
      · rw [K.arc_k.2.2.2] at hreq; have := hwD.2; rw [← hreq] at this; norm_num at this
      · obtain ⟨z, hzU, hzEq⟩ := K.upper_sub ⟨r, ⟨hgt, hr1⟩, rfl⟩
        exact Set.disjoint_left.1 hc.sides'.2.2.1 (packedC_injective (hzEq.trans hreq) ▸ hzU) hz₀d
  have hpart : ∀ u ∈ E_a, isRight u ∨ isLeft u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1.1 with rfl | hu0
    · exact Or.inl (Or.inl rfl)
    · rcases eq_or_lt_of_le hu.1.2 with rfl | hu1
      · exact Or.inr (Or.inl rfl)
      · have h : u ∈ E_a ∧ u ∈ Ioo (0 : ℝ) 1 := ⟨hu, hu0, hu1⟩
        have hp_open : packedRun a u ∈ openDiamond := by rw [packedRun_Ioo a ⟨hu0, hu1⟩]; exact packedC_mem_openDiamond _
        have hmem := ((Classical.choice (hK_ex u h)).split_openDiamond hp_open).2.2.2 ▸
          ⟨hwD, hnot_arc_K u h⟩
        rcases hmem with hL | hR
        · exact Or.inr (Or.inr ⟨h, hL⟩)
        · exact Or.inl (Or.inr ⟨h, hR⟩)
  have hdisj_RL : ∀ u ∈ E_a, ¬ (isRight u ∧ isLeft u) := by
    intro u hu ⟨hR, hL⟩
    rcases hR with rfl | ⟨h1, hR1⟩
    · rcases hL with h01 | ⟨h2, _⟩
      · norm_num at h01
      · exact (lt_irrefl (0 : ℝ)) h2.2.1
    · rcases hL with rfl | ⟨h2, hL2⟩
      · exact (lt_irrefl (1 : ℝ)) h1.2.2
      · have hp_open : packedRun a u ∈ openDiamond := by rw [packedRun_Ioo a h1.2]; exact packedC_mem_openDiamond _
        exact Set.disjoint_left.1 ((Classical.choice (hK_ex u h1)).split_openDiamond hp_open).2.2.1 hL2 hR1
  -- Key monotonicity: if `u < u'` in `E_a` and `isRight u'`, then `isRight u`! (Equivalently, `K u'` lies to the right of `K u`!)
  -- Even better: for ANY `u < u'` in `E_a`, if `isRight u` and `isLeft u'` AND `packedC z₀` cannot be separated
  -- from `packedRun a u₁` by a ball of radius `dist (packedC z₀) (packedRun a u₁) / 2`!
  -- Let's prove the ray-exit lemma first: if `U_strip` is an open subset of `openDiamond` bounded only by
  -- `K₁ ∪ K₂ ∪ ∂D`, and `arc (packedRun a) ∪ arc (packedRun c)` only meets `U_strip` inside `ball q ε`
  -- with `dist (packedC z₀) q ≥ 2ε`, then `packedC z₀ ∉ U_strip`!
/-- Two distinct straight chords from the same basepoint `p₀ ∈ sphere 0 1` to distinct endpoints
`q₁, q₂ ∈ sphere 0 1` never intersect on `Ioc 0 1`! -/
theorem unit_chords_disjoint {p₀ q₁ q₂ : ℂ} (hp₀ : ‖p₀‖ = 1) (hq₁ : ‖q₁‖ = 1) (hq₂ : ‖q₂‖ = 1)
    (h12 : q₁ ≠ q₂) {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ((1 - s : ℝ) : ℂ) * p₀ + (s : ℂ) * q₁ ≠ ((1 - t : ℝ) : ℂ) * p₀ + (t : ℂ) * q₂ := by
  intro heq
  have hdiff : ((s : ℝ) : ℂ) * (q₁ - p₀) = ((t : ℝ) : ℂ) * (q₂ - p₀) := by
    linear_combination heq
  have hr : q₂ - p₀ = ((s / t : ℝ) : ℂ) * (q₁ - p₀) := by
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    push_cast; field_simp [ht0]; linear_combination -hdiff
  have hq2 : q₂ = p₀ + ((s / t : ℝ) : ℂ) * (q₁ - p₀) := by linear_combination hr
  have h1 : ‖q₁ - p₀‖ ^ 2 = 2 - 2 * inner ℝ p₀ q₁ := by
    rw [norm_sub_sq_real, hq₁, hp₀, real_inner_comm]; ring
  have h2 : ‖q₂‖ ^ 2 = 1 + 2 * (s / t) * inner ℝ p₀ (q₁ - p₀) + (s / t) ^ 2 * ‖q₁ - p₀‖ ^ 2 := by
    have hsm : q₂ = p₀ + (s / t) • (q₁ - p₀) := by simp [hq2, Complex.real_smul]
    rw [hsm, norm_add_sq_real, hp₀, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs.1 ht.1),
      real_inner_smul_right]; ring
  have hin : inner ℝ p₀ (q₁ - p₀) = inner ℝ p₀ q₁ - 1 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hp₀]; ring
  rw [hq₂, hin] at h2
  have hquad : (s / t) * ((s / t) - 1) * ‖q₁ - p₀‖ ^ 2 = 0 := by nlinarith [h1, h2]
  rcases mul_eq_zero.1 hquad with hst | hnorm0
  · rcases mul_eq_zero.1 hst with h0 | h1eq
    · exact (div_pos hs.1 ht.1).ne' h0
    · have hst1 : s / t = 1 := sub_eq_zero.1 h1eq
      rw [hst1, Complex.ofReal_one, one_mul, add_sub_cancel] at hq2
      exact h12 hq2.symm
  · have hq1p : q₁ = p₀ := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero hnorm0))
    rw [hq1p, sub_self, mul_zero, add_zero] at hq2
    exact h12 (hq1p.trans hq2.symm)

/-- A simultaneous family of pairwise-disjoint, continuously varying vertical crosscuts indexed by
ALL contacts `p ∈ contactSet a c` (including `-1` and `1`), built from ONE fixed `schoenflies_disc`
on `lowerCurve a` and ONE fixed `schoenflies_disc` on `upperCurve c`. -/
theorem exists_crosscut_family {a b c : ℝ → ℂ}
    (ha : ProperLine a) (hb : ProperLine b) (hc : ProperLine c)
    (hbet : range b ⊆ closure (upSet a) ∩ closure (downSet c)) :
    ∃ K : ∀ (p : ℂ), p ∈ contactSet a c → VerticalCrosscut a c p,
      (∀ {p₁ p₂} (h1 : p₁ ∈ contactSet a c) (h2 : p₂ ∈ contactSet a c),
        p₁ ≠ p₂ → Disjoint (arcInt (K p₁ h1).k) (arcInt (K p₂ h2).k)) ∧
      (∀ {p₀} (h0 : p₀ ∈ contactSet a c) {ε : ℝ}, 0 < ε →
        ∃ δ > 0, ∀ {p} (hp : p ∈ contactSet a c),
          dist p p₀ < δ → ∀ s ∈ Icc (0 : ℝ) 1, dist ((K p hp).k s) ((K p₀ h0).k s) < ε) := by
  have hord := sides_ordered_of_between ha hb hc hbet
  have hJL := isJordanCurve_lowerCurve ha
  have hJU := isJordanCurve_upperCurve hc
  obtain ⟨zL, hzL⟩ := (JordanSides hJL).2.2.2.1
  obtain ⟨zU, hzU⟩ := (JordanSides hJU).2.2.2.1
  have hccL : connectedComponentIn (lowerCurve a)ᶜ zL = packedC '' downSet a :=
    (InteractingSLE.WangWu.connectedComponentIn_eq_jordanIn hJL hzL.1 hzL.2).trans (jordanIn_lowerCurve ha)
  have hccU : connectedComponentIn (upperCurve c)ᶜ zU = packedC '' upSet c :=
    (InteractingSLE.WangWu.connectedComponentIn_eq_jordanIn hJU hzU.1 hzU.2).trans (jordanIn_upperCurve hc)
  obtain ⟨φL, hφLc, hφLi, _, _, hφLb, hφLs⟩ := schoenflies_disc hJL hzL.1 hzL.2
  obtain ⟨φU, hφUc, hφUi, _, _, hφUb, hφUs⟩ := schoenflies_disc hJU hzU.1 hzU.2
  rw [hccL] at hφLb
  rw [hccU] at hφUb
  let gL : ℂ → ℂ := invFunOn φL (closedBall 0 1)
  let gU : ℂ → ℂ := invFunOn φU (closedBall 0 1)
  have hgL_sph : ∀ x ∈ lowerCurve a, gL x ∈ sphere (0 : ℂ) 1 ∧ φL (gL x) = x := fun x hx => by
    obtain ⟨q, hq, rfl⟩ : x ∈ φL '' sphere 0 1 := hφLs ▸ hx
    have hinv : gL (φL q) = q := hφLi.leftInvOn_invFunOn (sphere_subset_closedBall hq)
    rw [hinv]; exact ⟨hq, rfl⟩
  have hgU_sph : ∀ x ∈ upperCurve c, gU x ∈ sphere (0 : ℂ) 1 ∧ φU (gU x) = x := fun x hx => by
    obtain ⟨q, hq, rfl⟩ : x ∈ φU '' sphere 0 1 := hφUs ▸ hx
    have hinv : gU (φU q) = q := hφUi.leftInvOn_invFunOn (sphere_subset_closedBall hq)
    rw [hinv]; exact ⟨hq, rfl⟩
  have hgL_cont : ContinuousOn gL (lowerCurve a) := by
    have hcomp : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
    let eL : sphere (0 : ℂ) 1 → lowerCurve a := fun q => ⟨φL q.1, hφLs ▸ mem_image_of_mem φL q.2⟩
    have heLc : Continuous eL := (hφLc.mono sphere_subset_closedBall).comp_continuous continuous_subtype_val (fun q => q.2) |>.subtype_mk _
    have heLb : Function.Bijective eL := ⟨fun q₁ q₂ h => Subtype.ext (hφLi (sphere_subset_closedBall q₁.2) (sphere_subset_closedBall q₂.2) (congrArg Subtype.val h)),
      fun x => by obtain ⟨q, hq, hqx⟩ := hφLs ▸ x.2; exact ⟨⟨q, hq⟩, Subtype.ext hqx⟩⟩
    haveI : CompactSpace (sphere (0 : ℂ) 1) := isCompact_iff_compactSpace.mp hcomp
    let homeoL := (Equiv.ofBijective eL heLb).toHomeomorphOfContinuousClosed heLc heLc.isClosedMap
    rw [continuousOn_iff_continuous_restrict]
    have hval : (lowerCurve a).restrict gL = Subtype.val ∘ homeoL.symm := by
      funext x
      have h1 : eL (homeoL.symm x) = x := homeoL.apply_symm_apply x
      have h2 : φL (homeoL.symm x).1 = x.1 := congrArg Subtype.val h1
      exact (hφLi.leftInvOn_invFunOn (sphere_subset_closedBall (homeoL.symm x).2)).symm.trans
        (congrArg gL h2) |>.symm
    rw [hval]
    exact continuous_subtype_val.comp homeoL.symm.continuous
  have hgU_cont : ContinuousOn gU (upperCurve c) := by
    have hcomp : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
    let eU : sphere (0 : ℂ) 1 → upperCurve c := fun q => ⟨φU q.1, hφUs ▸ mem_image_of_mem φU q.2⟩
    have heUc : Continuous eU := (hφUc.mono sphere_subset_closedBall).comp_continuous continuous_subtype_val (fun q => q.2) |>.subtype_mk _
    have heUb : Function.Bijective eU := ⟨fun q₁ q₂ h => Subtype.ext (hφUi (sphere_subset_closedBall q₁.2) (sphere_subset_closedBall q₂.2) (congrArg Subtype.val h)),
      fun x => by obtain ⟨q, hq, hqx⟩ := hφUs ▸ x.2; exact ⟨⟨q, hq⟩, Subtype.ext hqx⟩⟩
    haveI : CompactSpace (sphere (0 : ℂ) 1) := isCompact_iff_compactSpace.mp hcomp
    let homeoU := (Equiv.ofBijective eU heUb).toHomeomorphOfContinuousClosed heUc heUc.isClosedMap
    rw [continuousOn_iff_continuous_restrict]
    have hval : (upperCurve c).restrict gU = Subtype.val ∘ homeoU.symm := by
      funext x
      have h1 : eU (homeoU.symm x) = x := homeoU.apply_symm_apply x
      have h2 : φU (homeoU.symm x).1 = x.1 := congrArg Subtype.val h1
      exact (hφUi.leftInvOn_invFunOn (sphere_subset_closedBall (homeoU.symm x).2)).symm.trans
        (congrArg gU h2) |>.symm
    rw [hval]
    exact continuous_subtype_val.comp homeoU.symm.continuous
  have hnI_low : -Complex.I ∈ lowerCurve a := Or.inr ⟨1 / 2, by norm_num, by unfold botEdge; norm_num⟩
  have hI_up : Complex.I ∈ upperCurve c := Or.inr ⟨1 / 2, by norm_num, by unfold topEdge; norm_num⟩
  let qL0 : ℂ := gL (-Complex.I)
  let qU0 : ℂ := gU Complex.I
  have hqL0 : qL0 ∈ sphere (0 : ℂ) 1 ∧ φL qL0 = -Complex.I := hgL_sph _ hnI_low
  have hqU0 : qU0 ∈ sphere (0 : ℂ) 1 ∧ φU qU0 = Complex.I := hgU_sph _ hI_up
  let segL : ℂ → ℝ → ℂ := fun p s => ((1 - s : ℝ) : ℂ) * qL0 + (s : ℂ) * gL p
  let segU : ℂ → ℝ → ℂ := fun p s => ((1 - s : ℝ) : ℂ) * gU p + (s : ℂ) * qU0
  let kOf : ℂ → ℝ → ℂ := fun p s => if s ≤ 1 / 2 then φL (segL p (2 * s)) else φU (segU p (2 * s - 1))
  have hmem_low : ∀ {p}, p ∈ contactSet a c → p ∈ lowerCurve a := fun hp => Or.inl hp.1
  have hmem_up : ∀ {p}, p ∈ contactSet a c → p ∈ upperCurve c := fun hp => Or.inl hp.2
  have hp_ne_pmI : ∀ {p}, p ∈ contactSet a c → p ≠ -Complex.I ∧ p ≠ Complex.I := fun {p} hp => by
    obtain ⟨u, hu, rfl⟩ := hp.1
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · rw [packedRun_zero]; constructor <;> intro h <;> (have := congrArg Complex.re h; norm_num at this)
    · rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · rw [packedRun_one]; constructor <;> intro h <;> (have := congrArg Complex.re h; norm_num at this)
      · rw [packedRun_Ioo a ⟨hu0, hu1⟩]
        have hd := packedC_mem_openDiamond (a (Real.log (u / (1 - u))))
        constructor <;> intro h <;> (have := hd.2; rw [h] at this; norm_num at this)
  have hseg_mem : ∀ {q₁ q₂ : ℂ}, q₁ ∈ sphere (0 : ℂ) 1 → q₂ ∈ sphere (0 : ℂ) 1 →
      ∀ s ∈ Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * q₁ + (s : ℂ) * q₂ ∈ closedBall (0 : ℂ) 1 := by
    intro q₁ q₂ h1 h2 s hs
    rw [mem_closedBall, dist_zero_right]
    calc ‖((1 - s : ℝ) : ℂ) * q₁ + (s : ℂ) * q₂‖
        ≤ ‖((1 - s : ℝ) : ℂ) * q₁‖ + ‖(s : ℂ) * q₂‖ := norm_add_le _ _
      _ = (1 - s) * 1 + s * 1 := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs.2), abs_of_nonneg hs.1,
            mem_sphere_zero_iff_norm.1 h1, mem_sphere_zero_iff_norm.1 h2]
      _ = 1 := by ring
  have hseg_ball : ∀ {q₁ q₂ : ℂ}, q₁ ∈ sphere (0 : ℂ) 1 → q₂ ∈ sphere (0 : ℂ) 1 → q₁ ≠ q₂ →
      ∀ s ∈ Ioo (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * q₁ + (s : ℂ) * q₂ ∈ ball (0 : ℂ) 1 := by
    intro q₁ q₂ h1 h2 hne s hs
    rw [mem_ball, dist_zero_right]
    have hq1 : ‖q₁‖ = 1 := mem_sphere_zero_iff_norm.1 h1
    have hq2 : ‖q₂‖ = 1 := mem_sphere_zero_iff_norm.1 h2
    have hsq : ‖((1 - s : ℝ) : ℂ) * q₁ + (s : ℂ) * q₂‖ ^ 2 < 1 := by
      have hsm : ((1 - s : ℝ) : ℂ) * q₁ + (s : ℂ) * q₂ = (1 - s) • q₁ + s • q₂ := by
        simp [Complex.real_smul]
      rw [hsm, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (sub_pos.2 hs.2), abs_of_pos hs.1, mul_pow, mul_pow,
        real_inner_smul_left, real_inner_smul_right, hq1, hq2]
      have hin : inner ℝ q₁ q₂ < 1 := by
        have hle := real_inner_le_norm q₁ q₂
        rw [hq1, hq2, mul_one] at hle
        refine lt_of_le_of_ne hle fun he => hne ?_
        have h0 : ‖q₁ - q₂‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hq1, hq2, he]; norm_num
        exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero h0))
      nlinarith [hs.1, hs.2]
    nlinarith [norm_nonneg (((1 - s : ℝ) : ℂ) * q₁ + (s : ℂ) * q₂)]
  have hdisj_sides : Disjoint (packedC '' downSet a) (packedC '' upSet c) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
    exact Set.disjoint_left.1 hord.1 hz (packedC_injective heq ▸ hw)
  have hVC : ∀ (p : ℂ) (hp : p ∈ contactSet a c), VerticalCrosscut a c p := by
    intro p hp
    have hqLp := hgL_sph p (hmem_low hp)
    have hqUp := hgU_sph p (hmem_up hp)
    have hneL : qL0 ≠ gL p := fun he => (hp_ne_pmI hp).1 (hqLp.2.symm.trans ((congrArg φL he.symm).trans hqL0.2))
    have hneU : gU p ≠ qU0 := fun he => (hp_ne_pmI hp).2 (hqUp.2.symm.trans ((congrArg φU he).trans hqU0.2))
    have hk_half : kOf p (1 / 2) = p := by
      dsimp [kOf, segL]; rw [if_pos le_rfl]; norm_num; exact hqLp.2
    have hk_low : kOf p '' Ioo 0 (1 / 2) ⊆ packedC '' downSet a := by
      rintro _ ⟨s, hs, rfl⟩
      dsimp [kOf]; rw [if_pos hs.2.le]
      exact hφLb ▸ mem_image_of_mem φL (hseg_ball hqL0.1 hqLp.1 hneL (2 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hk_up : kOf p '' Ioo (1 / 2) 1 ⊆ packedC '' upSet c := by
      rintro _ ⟨s, hs, rfl⟩
      dsimp [kOf]; rw [if_neg (not_le.2 hs.1)]
      exact hφUb ▸ mem_image_of_mem φU (hseg_ball hqUp.1 hqU0.1 hneU (2 * s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hk_cont : ContinuousOn (kOf p) (Icc 0 1) := by
      have h1 : ContinuousOn (fun s => φL (segL p (2 * s))) (Icc 0 (1 / 2)) :=
        hφLc.comp (by unfold segL; fun_prop) fun s hs => hseg_mem hqL0.1 hqLp.1 (2 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h2 : ContinuousOn (fun s => φU (segU p (2 * s - 1))) (Icc (1 / 2) 1) :=
        hφUc.comp (by unfold segU; fun_prop) fun s hs => hseg_mem hqUp.1 hqU0.1 (2 * s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hcov : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
      rw [hcov]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact h1.congr fun s hs => by dsimp [kOf]; rw [if_pos hs.2]
      · exact h2.congr fun s hs => by
          dsimp [kOf]; rcases eq_or_lt_of_le hs.1 with rfl | hgt
          · rw [if_pos le_rfl]; dsimp [segL, segU]; norm_num; rw [hqLp.2, hqUp.2]
          · rw [if_neg (not_le.2 hgt)]
    have hk_inj : InjOn (kOf p) (Icc 0 1) := by
      intro s hs t ht heq
      by_cases hs1 : s ≤ 1 / 2 <;> by_cases ht1 : t ≤ 1 / 2
      · dsimp [kOf] at heq; rw [if_pos hs1, if_pos ht1] at heq
        have hseg := hφLi (hseg_mem hqL0.1 hqLp.1 (2 * s) ⟨by linarith [hs.1], by linarith⟩)
          (hseg_mem hqL0.1 hqLp.1 (2 * t) ⟨by linarith [ht.1], by linarith⟩) heq
        have hsub : ((2 * (s - t) : ℝ) : ℂ) * (gL p - qL0) = 0 := by
          dsimp [segL] at hseg; push_cast; linear_combination hseg
        rcases mul_eq_zero.1 hsub with hst | hne
        · have : 2 * (s - t) = 0 := by exact_mod_cast hst
          linarith
        · exact (hneL (sub_eq_zero.1 hne).symm).elim
      · push_neg at ht1; exfalso
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · dsimp [kOf] at heq; rw [if_pos hs1, if_neg (not_le.2 ht1)] at heq
          have h0 : φL (segL p (2 * 0)) = -Complex.I := by dsimp [segL]; simp [hqL0.2]
          rw [h0] at heq
          rcases eq_or_lt_of_le ht.2 with rfl | ht2
          · have h1 : φU (segU p (2 * 1 - 1)) = Complex.I := by dsimp [segU]; norm_num; exact hqU0.2
            rw [h1] at heq; have := congrArg Complex.im heq; norm_num at this
          · have hm : -Complex.I ∈ packedC '' upSet c := heq ▸ hk_up ⟨t, ⟨ht1, ht2⟩, rfl⟩
            obtain ⟨z, _, hz⟩ := hm; have := (packedC_mem_openDiamond z).2; rw [hz] at this; norm_num at this
        · rcases eq_or_lt_of_le hs1 with hslt | rfl
          · have hms : kOf p s ∈ packedC '' downSet a := hk_low ⟨s, ⟨hs0, hslt⟩, rfl⟩
            rcases eq_or_lt_of_le ht.2 with rfl | ht2
            · dsimp [kOf] at heq; rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)] at heq
              have h1 : φU (segU p (2 * 1 - 1)) = Complex.I := by dsimp [segU]; norm_num; exact hqU0.2
              rw [h1] at heq; rw [heq] at hms; obtain ⟨z, _, hz⟩ := hms
              have := (packedC_mem_openDiamond z).2; rw [hz] at this; norm_num at this
            · exact Set.disjoint_left.1 hdisj_sides hms (heq ▸ hk_up ⟨t, ⟨ht1, ht2⟩, rfl⟩)
          · rw [hk_half] at heq; dsimp [kOf] at heq; rw [if_neg (not_le.2 ht1)] at heq
            have hseg := hφUi (sphere_subset_closedBall hqUp.1)
              (hseg_mem hqUp.1 hqU0.1 (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩) (hqUp.2.trans heq)
            have hsub : ((2 * t - 1 : ℝ) : ℂ) * (qU0 - gU p) = 0 := by
              dsimp [segU] at hseg; push_cast; linear_combination -hseg
            rcases mul_eq_zero.1 hsub with h0 | hne
            · have : 2 * t - 1 = 0 := by exact_mod_cast h0
              linarith
            · exact hneU (sub_eq_zero.1 hne).symm
      · push_neg at hs1; exfalso
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · dsimp [kOf] at heq; rw [if_neg (not_le.2 hs1), if_pos ht1] at heq
          have h0 : φL (segL p (2 * 0)) = -Complex.I := by dsimp [segL]; simp [hqL0.2]
          rw [h0] at heq
          rcases eq_or_lt_of_le hs.2 with rfl | hs2
          · have h1 : φU (segU p (2 * 1 - 1)) = Complex.I := by dsimp [segU]; norm_num; exact hqU0.2
            rw [h1] at heq; have := congrArg Complex.im heq; norm_num at this
          · have hm : -Complex.I ∈ packedC '' upSet c := heq.symm ▸ hk_up ⟨s, ⟨hs1, hs2⟩, rfl⟩
            obtain ⟨z, _, hz⟩ := hm; have := (packedC_mem_openDiamond z).2; rw [hz] at this; norm_num at this
        · rcases eq_or_lt_of_le ht1 with htlt | rfl
          · have hmt : kOf p t ∈ packedC '' downSet a := hk_low ⟨t, ⟨ht0, htlt⟩, rfl⟩
            rcases eq_or_lt_of_le hs.2 with rfl | hs2
            · dsimp [kOf] at heq; rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)] at heq
              have h1 : φU (segU p (2 * 1 - 1)) = Complex.I := by dsimp [segU]; norm_num; exact hqU0.2
              rw [h1] at heq; rw [← heq] at hmt; obtain ⟨z, _, hz⟩ := hmt
              have := (packedC_mem_openDiamond z).2; rw [hz] at this; norm_num at this
            · exact Set.disjoint_left.1 hdisj_sides hmt (heq.symm ▸ hk_up ⟨s, ⟨hs1, hs2⟩, rfl⟩)
          · rw [hk_half] at heq; dsimp [kOf] at heq; rw [if_neg (not_le.2 hs1)] at heq
            have hseg := hφUi (hseg_mem hqUp.1 hqU0.1 (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩)
              (sphere_subset_closedBall hqUp.1) (heq.trans hqUp.2.symm)
            have hsub : ((2 * s - 1 : ℝ) : ℂ) * (qU0 - gU p) = 0 := by
              dsimp [segU] at hseg; push_cast; linear_combination hseg
            rcases mul_eq_zero.1 hsub with h0 | hne
            · have : 2 * s - 1 = 0 := by exact_mod_cast h0
              linarith
            · exact hneU (sub_eq_zero.1 hne).symm
      · push_neg at hs1 ht1
        dsimp [kOf] at heq; rw [if_neg (not_le.2 hs1), if_neg (not_le.2 ht1)] at heq
        have hseg := hφUi (hseg_mem hqUp.1 hqU0.1 (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩)
          (hseg_mem hqUp.1 hqU0.1 (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩) heq
        have hsub : ((2 * (s - t) : ℝ) : ℂ) * (qU0 - gU p) = 0 := by
          dsimp [segU] at hseg; push_cast; linear_combination hseg
        rcases mul_eq_zero.1 hsub with hst | hne
        · have : 2 * (s - t) = 0 := by exact_mod_cast hst
          linarith
        · exact (hneU (sub_eq_zero.1 hne).symm).elim
    exact ⟨kOf p, ⟨hk_cont, hk_inj, by dsimp [kOf, segL]; simp [hqL0.2],
      by dsimp [kOf, segU]; norm_num; exact hqU0.2⟩, hk_half, hk_low, hk_up⟩
  refine ⟨hVC, ?_, ?_⟩
  · intro p₁ p₂ h1 h2 hne
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hteq⟩
    have hqL1 := hgL_sph p₁ (hmem_low h1); have hqL2 := hgL_sph p₂ (hmem_low h2)
    have hqU1 := hgU_sph p₁ (hmem_up h1); have hqU2 := hgU_sph p₂ (hmem_up h2)
    have hneGL : gL p₁ ≠ gL p₂ := fun h => hne (hqL1.2.symm.trans ((congrArg φL h).trans hqL2.2))
    have hneGU : gU p₁ ≠ gU p₂ := fun h => hne (hqU1.2.symm.trans ((congrArg φU h).trans hqU2.2))
    have hnot_down_contact : ∀ {p}, p ∈ contactSet a c → p ∉ packedC '' downSet a := fun {p} hp ⟨z, hzD, hzEq⟩ => by
      have hm := packedRun_image_Icc a ▸ hp.1
      rcases hm with h1' | h2' | ⟨w, hw, hweq⟩
      · exact neg_one_notMem_openDiamond ((h1'.symm.trans hzEq.symm) ▸ packedC_mem_openDiamond z)
      · exact one_notMem_openDiamond ((h2'.symm.trans hzEq.symm) ▸ packedC_mem_openDiamond z)
      · exact (ha.sides'.2.2.2.1 ▸ Or.inr hzD : z ∉ range a) (packedC_injective (hzEq.trans hweq.symm) ▸ hw)
    have hnot_up_contact : ∀ {p}, p ∈ contactSet a c → p ∉ packedC '' upSet c := fun {p} hp ⟨z, hzU, hzEq⟩ => by
      have hm := packedRun_image_Icc c ▸ hp.2
      rcases hm with h1' | h2' | ⟨w, hw, hweq⟩
      · exact neg_one_notMem_openDiamond ((h1'.symm.trans hzEq.symm) ▸ packedC_mem_openDiamond z)
      · exact one_notMem_openDiamond ((h2'.symm.trans hzEq.symm) ▸ packedC_mem_openDiamond z)
      · exact (hc.sides'.2.2.2.1 ▸ Or.inl hzU : z ∉ range c) (packedC_injective (hzEq.trans hweq.symm) ▸ hw)
    rcases lt_trichotomy s (1 / 2) with hsL | rfl | hsU <;> rcases lt_trichotomy t (1 / 2) with htL | rfl | htU
    · dsimp [hVC, kOf] at hteq; rw [if_pos hsL.le, if_pos htL.le] at hteq
      have hseg := hφLi (hseg_mem hqL0.1 hqL2.1 (2 * t) ⟨by linarith [ht.1], by linarith⟩)
        (hseg_mem hqL0.1 hqL1.1 (2 * s) ⟨by linarith [hs.1], by linarith⟩) hteq
      exact unit_chords_disjoint (mem_sphere_zero_iff_norm.1 hqL0.1)
        (mem_sphere_zero_iff_norm.1 hqL2.1) (mem_sphere_zero_iff_norm.1 hqL1.1) hneGL.symm
        ⟨by linarith [ht.1], by linarith⟩ ⟨by linarith [hs.1], by linarith⟩ hseg
    · exact hnot_down_contact h2 ((hVC p₂ h2).p_eq ▸ hteq ▸ (hVC p₁ h1).lower_sub ⟨s, ⟨hs.1, hsL⟩, rfl⟩)
    · exact Set.disjoint_left.1 hdisj_sides ((hVC p₁ h1).lower_sub ⟨s, ⟨hs.1, hsL⟩, rfl⟩)
        (hteq ▸ (hVC p₂ h2).upper_sub ⟨t, ⟨htU, ht.2⟩, rfl⟩)
    · exact hnot_down_contact h1 ((hVC p₁ h1).p_eq ▸ hteq.symm ▸ (hVC p₂ h2).lower_sub ⟨t, ⟨ht.1, htL⟩, rfl⟩)
    · rw [(hVC p₁ h1).p_eq, (hVC p₂ h2).p_eq] at hteq; exact hne hteq.symm
    · exact hnot_up_contact h1 ((hVC p₁ h1).p_eq ▸ hteq.symm ▸ (hVC p₂ h2).upper_sub ⟨t, ⟨htU, ht.2⟩, rfl⟩)
    · exact Set.disjoint_left.1 hdisj_sides (hteq.symm ▸ (hVC p₂ h2).lower_sub ⟨t, ⟨ht.1, htL⟩, rfl⟩)
        ((hVC p₁ h1).upper_sub ⟨s, ⟨hsU, hs.2⟩, rfl⟩)
    · exact hnot_up_contact h2 ((hVC p₂ h2).p_eq ▸ hteq ▸ (hVC p₁ h1).upper_sub ⟨s, ⟨hsU, hs.2⟩, rfl⟩)
    · dsimp [hVC, kOf] at hteq; rw [if_neg (not_le.2 hsU), if_neg (not_le.2 htU)] at hteq
      have hseg := hφUi (hseg_mem hqU2.1 hqU0.1 (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩)
        (hseg_mem hqU1.1 hqU0.1 (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩) hteq
      have hseg' : ((1 - (2 - 2 * t) : ℝ) : ℂ) * qU0 + ((2 - 2 * t : ℝ) : ℂ) * gU p₂ =
          ((1 - (2 - 2 * s) : ℝ) : ℂ) * qU0 + ((2 - 2 * s : ℝ) : ℂ) * gU p₁ := by
        dsimp [segU] at hseg; push_cast at hseg ⊢; linear_combination hseg
      exact unit_chords_disjoint (mem_sphere_zero_iff_norm.1 hqU0.1)
        (mem_sphere_zero_iff_norm.1 hqU2.1) (mem_sphere_zero_iff_norm.1 hqU1.1) hneGU.symm
        ⟨by linarith [ht.2], by linarith⟩ ⟨by linarith [hs.2], by linarith⟩ hseg'
  · intro p₀ h0 ε hε
    have hφL_uc : UniformContinuousOn φL (closedBall 0 1) :=
      (isCompact_closedBall 0 1).uniformContinuousOn_of_continuous hφLc
    have hφU_uc : UniformContinuousOn φU (closedBall 0 1) :=
      (isCompact_closedBall 0 1).uniformContinuousOn_of_continuous hφUc
    obtain ⟨ηL, hηL, hL_uc⟩ := Metric.uniformContinuousOn_iff.1 hφL_uc ε hε
    obtain ⟨ηU, hηU, hU_uc⟩ := Metric.uniformContinuousOn_iff.1 hφU_uc ε hε
    obtain ⟨δL, hδL, hgL_d⟩ := Metric.continuousWithinAt_iff.1 (hgL_cont p₀ (hmem_low h0)) ηL hηL
    obtain ⟨δU, hδU, hgU_d⟩ := Metric.continuousWithinAt_iff.1 (hgU_cont p₀ (hmem_up h0)) ηU hηU
    refine ⟨min δL δU, lt_min hδL hδU, fun {p} hp hdist s hs => ?_⟩
    have hqLp := hgL_sph p (hmem_low hp); have hqLp0 := hgL_sph p₀ (hmem_low h0)
    have hqUp := hgU_sph p (hmem_up hp); have hqUp0 := hgU_sph p₀ (hmem_up h0)
    dsimp [hVC, kOf]
    split_ifs with hs1
    · refine hL_uc _ (hseg_mem hqL0.1 hqLp.1 (2 * s) ⟨by linarith [hs.1], by linarith⟩)
        _ (hseg_mem hqL0.1 hqLp0.1 (2 * s) ⟨by linarith [hs.1], by linarith⟩) ?_
      rw [dist_eq_norm]
      have hsub : segL p (2 * s) - segL p₀ (2 * s) = ((2 * s : ℝ) : ℂ) * (gL p - gL p₀) := by
        dsimp [segL]; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])]
      have h2s : 2 * s ≤ 1 := by linarith
      calc 2 * s * ‖gL p - gL p₀‖ ≤ 1 * ‖gL p - gL p₀‖ := mul_le_mul_of_nonneg_right h2s (norm_nonneg _)
        _ = dist (gL p) (gL p₀) := by rw [one_mul, dist_eq_norm]
        _ < ηL := hgL_d (hmem_low hp) (hdist.trans_le (min_le_left _ _))
    · push_neg at hs1
      refine hU_uc _ (hseg_mem hqUp.1 hqU0.1 (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩)
        _ (hseg_mem hqUp0.1 hqU0.1 (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩) ?_
      rw [dist_eq_norm]
      have hsub : segU p (2 * s - 1) - segU p₀ (2 * s - 1) = ((2 - 2 * s : ℝ) : ℂ) * (gU p - gU p₀) := by
        dsimp [segU]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
      have h2s : 2 - 2 * s ≤ 1 := by linarith
      calc (2 - 2 * s) * ‖gU p - gU p₀‖ ≤ 1 * ‖gU p - gU p₀‖ := mul_le_mul_of_nonneg_right h2s (norm_nonneg _)
        _ = dist (gU p) (gU p₀) := by rw [one_mul, dist_eq_norm]
        _ < ηU := hgU_d (hmem_up hp) (hdist.trans_le (min_le_right _ _))

/-- Helper: closure of the packed gap `packedC '' (upSet a ∩ downSet c)` only meets
`closedDiamond \ openDiamond` at `{-1, 1}` and misses `packedC '' downSet a ∪ packedC '' upSet c`. -/
theorem closure_packed_gap_subset {a c : ℝ → ℂ} (ha : ProperLine a) (hc : ProperLine c) :
    closure (packedC '' (upSet a ∩ downSet c)) ⊆
      packedC '' (upSet a ∩ downSet c) ∪ arc (packedRun a) ∪ arc (packedRun c) := by
  have h1 : packedC '' (upSet a ∩ downSet c) ⊆ jordanIn (upperCurve a) ∩ jordanIn (lowerCurve c) := by
    rw [jordanIn_upperCurve ha, jordanIn_lowerCurve hc]
    rintro _ ⟨z, ⟨hzu, hzd⟩, rfl⟩; exact ⟨⟨z, hzu, rfl⟩, ⟨z, hzd, rfl⟩⟩
  intro w hw
  have hcl := closure_mono h1 hw
  have hU : w ∈ closure (jordanIn (upperCurve a)) := closure_mono inter_subset_left hcl
  have hD : w ∈ closure (jordanIn (lowerCurve c)) := closure_mono inter_subset_right hcl
  rw [InteractingSLE.WangWu.closure_jordanIn (isJordanCurve_upperCurve ha), jordanIn_upperCurve ha] at hU
  rw [InteractingSLE.WangWu.closure_jordanIn (isJordanCurve_lowerCurve hc), jordanIn_lowerCurve hc] at hD
  rcases hU with ⟨z, hzu, rfl⟩ | (ha_mem | htop)
  · rcases hD with ⟨z', hzd, hz'eq⟩ | (hc_mem | ⟨s, hs, hbot⟩)
    · exact Or.inl (Or.inl ⟨z, ⟨hzu, packedC_injective hz'eq ▸ hzd⟩, rfl⟩)
    · exact Or.inr hc_mem
    · exact (botEdge_notMem_openDiamond hs (hbot.symm ▸ packedC_mem_openDiamond z)).elim
  · exact Or.inl (Or.inr ha_mem)
  · rcases hD with ⟨z, _, hzEq⟩ | (hc_mem | hbot)
    · obtain ⟨s, hs, htop_eq⟩ := htop
      exact (topEdge_notMem_openDiamond hs (htop_eq.symm ▸ hzEq ▸ packedC_mem_openDiamond z)).elim
    · exact Or.inr hc_mem
    · obtain ⟨s, hs, rfl⟩ := htop; obtain ⟨t, ht, hteq⟩ := hbot
      have hre1 := (topEdge_re_im hs).1; have hre2 := (botEdge_re_im ht).1
      have him1 := (topEdge_re_im hs).2; have him2 := (botEdge_re_im ht).2
      rw [hteq] at hre2 him2
      have h1' : |2 * s - 1| = 1 := by linarith
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 h1' with hp | hn
      · have hs1 : s = 1 := by linarith
        rw [hs1]; exact Or.inl (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [packedRun_one]; unfold topEdge; norm_num⟩)
      · have hs0 : s = 0 := by linarith
        rw [hs0]; exact Or.inl (Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [packedRun_zero]; unfold topEdge; simp⟩)

/-- **Exhaustion (`exists_gapInterval_of_mem_gap`)**: EVERY point `w ∈ packedC '' (upSet a ∩ downSet c)`
lies in `G.disk` for some `GapInterval a c`! -/
theorem exists_gapInterval_of_mem_gap {a b c : ℝ → ℂ}
    (ha : ProperLine a) (hb : ProperLine b) (hc : ProperLine c)
    (hbet : range b ⊆ closure (upSet a) ∩ closure (downSet c))
    {w : ℂ} (hw : w ∈ packedC '' (upSet a ∩ downSet c)) :
    ∃ G : GapInterval a c, w ∈ G.disk := by
  have hord := sides_ordered_of_between ha hb hc hbet
  have ha_in : range a ⊆ closure (upSet a) ∩ closure (downSet c) :=
    fun z hz => ⟨(ha.subset_closure_sides hz).1, hord.2.2.1 hz⟩
  have hc_in : range c ⊆ closure (upSet a) ∩ closure (downSet c) :=
    fun z hz => ⟨hord.2.1 hz, (hc.subset_closure_sides hz).2⟩
  obtain ⟨z₀, ⟨hz₀u, hz₀d⟩, rfl⟩ := hw
  have hwD : packedC z₀ ∈ openDiamond := packedC_mem_openDiamond z₀
  obtain ⟨Kfam, hK_disj, hK_uc⟩ := exists_crosscut_family ha hb hc hbet
  let E_a : Set ℝ := {u ∈ Icc (0 : ℝ) 1 | packedRun a u ∈ contactSet a c}
  have hEa_cl : IsClosed E_a :=
    isClosed_Icc.inter ((isClosed_contactSet ha hc).preimage_continuousOn isClosed_Icc (packedRun_continuousOn ha))
  have h0_Ea : (0 : ℝ) ∈ E_a := ⟨⟨le_rfl, zero_le_one⟩, packedRun_zero a ▸ neg_one_mem_contactSet a c⟩
  have h1_Ea : (1 : ℝ) ∈ E_a := ⟨⟨zero_le_one, le_rfl⟩, packedRun_one a ▸ one_mem_contactSet a c⟩
  let Ku : ∀ u, u ∈ E_a → VerticalCrosscut a c (packedRun a u) :=
    fun u hu => Kfam (packedRun a u) hu.2
  let S_R : Set ℝ := {u ∈ E_a | u = 0 ∨ ∃ h : u ∈ E_a ∧ u ∈ Ioo (0 : ℝ) 1, packedC z₀ ∈ (Ku u h.1).rightHalf}
  let S_L : Set ℝ := {u ∈ E_a | u = 1 ∨ ∃ h : u ∈ E_a ∧ u ∈ Ioo (0 : ℝ) 1, packedC z₀ ∈ (Ku u h.1).leftHalf}
  have hnot_K : ∀ u (hu : u ∈ E_a), packedC z₀ ∉ arc (Ku u hu).k := by
    intro u hu ⟨r, hr, hreq⟩
    rcases lt_trichotomy r (1 / 2) with hlt | rfl | hgt
    · rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · rw [(Ku u hu).arc_k.2.2.1] at hreq; have := hwD.2; rw [← hreq] at this; norm_num at this
      · obtain ⟨z, hzD, hzEq⟩ := (Ku u hu).lower_sub ⟨r, ⟨hr0, hlt⟩, rfl⟩
        exact Set.disjoint_left.1 ha.sides'.2.2.1 hz₀u (packedC_injective (hzEq.trans hreq) ▸ hzD)
    · rw [(Ku u hu).p_eq] at hreq
      rcases eq_or_lt_of_le hu.1.1 with rfl | hu0
      · rw [packedRun_zero] at hreq; exact neg_one_notMem_openDiamond (hreq ▸ hwD)
      · rcases eq_or_lt_of_le hu.1.2 with rfl | hu1
        · rw [packedRun_one] at hreq; exact one_notMem_openDiamond (hreq ▸ hwD)
        · rw [packedRun_Ioo a ⟨hu0, hu1⟩] at hreq
          exact (ha.sides'.2.2.2.1 ▸ Or.inl hz₀u : z₀ ∉ range a) ⟨_, packedC_injective hreq⟩
    · rcases eq_or_lt_of_le hr.2 with rfl | hr1
      · rw [(Ku u hu).arc_k.2.2.2] at hreq; have := hwD.2; rw [← hreq] at this; norm_num at this
      · obtain ⟨z, hzU, hzEq⟩ := (Ku u hu).upper_sub ⟨r, ⟨hgt, hr1⟩, rfl⟩
        exact Set.disjoint_left.1 hc.sides'.2.2.1 (packedC_injective (hzEq.trans hreq) ▸ hzU) hz₀d
  have hpart : ∀ u ∈ E_a, u ∈ S_R ∨ u ∈ S_L := fun u hu => by
    rcases eq_or_lt_of_le hu.1.1 with rfl | hu0
    · exact Or.inl ⟨hu, Or.inl rfl⟩
    · rcases eq_or_lt_of_le hu.1.2 with rfl | hu1
      · exact Or.inr ⟨hu, Or.inl rfl⟩
      · have hp_o : packedRun a u ∈ openDiamond := by rw [packedRun_Ioo a ⟨hu0, hu1⟩]; exact packedC_mem_openDiamond _
        rcases ((Ku u hu).split_openDiamond hp_o).2.2.2 ▸ ⟨hwD, hnot_K u hu⟩ with hL | hR
        · exact Or.inr ⟨hu, Or.inr ⟨⟨hu, hu0, hu1⟩, hL⟩⟩
        · exact Or.inl ⟨hu, Or.inr ⟨⟨hu, hu0, hu1⟩, hR⟩⟩
  have hdisj_SR_SL : Disjoint S_R S_L := by
    rw [Set.disjoint_left]
    rintro u ⟨_, rfl | ⟨h1, hR1⟩⟩ ⟨_, h1eq | ⟨h2, hL2⟩⟩
    · norm_num at h1eq
    · exact lt_irrefl (0 : ℝ) h2.2.1
    · exact lt_irrefl (1 : ℝ) (h1eq ▸ h1.2.2)
    · have hp_o : packedRun a u ∈ openDiamond := by rw [packedRun_Ioo a h1.2]; exact packedC_mem_openDiamond _
      exact Set.disjoint_left.1 ((Ku u h1.1).split_openDiamond hp_o).2.2.1 hL2 hR1
  -- Nesting of `leftHalf`/`rightHalf` for `u₁ < u₂` in `E_a ∩ Ioo 0 1`:
  have hnest : ∀ {u₁ u₂} (h1 : u₁ ∈ E_a ∧ u₁ ∈ Ioo (0 : ℝ) 1) (h2 : u₂ ∈ E_a ∧ u₂ ∈ Ioo (0 : ℝ) 1),
      u₁ < u₂ → (Ku u₁ h1.1).leftHalf ⊆ (Ku u₂ h2.1).leftHalf ∧ (Ku u₂ h2.1).rightHalf ⊆ (Ku u₁ h1.1).rightHalf := by
    intro u₁ u₂ h1 h2 hlt
    have hp1_o : packedRun a u₁ ∈ openDiamond := by rw [packedRun_Ioo a h1.2]; exact packedC_mem_openDiamond _
    have hp2_o : packedRun a u₂ ∈ openDiamond := by rw [packedRun_Ioo a h2.2]; exact packedC_mem_openDiamond _
    have hne12 : packedRun a u₁ ≠ packedRun a u₂ := fun h => hlt.ne (packedRun_injOn ha.inj h1.1.1 h2.1.1 h)
    have hKdisj : Disjoint (arcInt (Ku u₁ h1.1).k) (arcInt (Ku u₂ h2.1).k) := hK_disj h1.1.2 h2.1.2 hne12
    obtain ⟨ua2, hua2, hua2_eq, ha2_L, _⟩ := crosscut_sides_of_line ha hb hc ha hbet ha_in hp2_o (Ku u₂ h2.1)
    have hua2_id : ua2 = u₂ := packedRun_injOn ha.inj (Ioo_subset_Icc_self hua2) h2.1.1 hua2_eq
    have hp1_in_L2 : packedRun a u₁ ∈ (Ku u₂ h2.1).leftHalf := ha2_L ⟨u₁, ⟨h1.2.1, hua2_id.symm ▸ hlt⟩, rfl⟩
    obtain ⟨ua1, hua1, hua1_eq, _, ha1_R⟩ := crosscut_sides_of_line ha hb hc ha hbet ha_in hp1_o (Ku u₁ h1.1)
    have hua1_id : ua1 = u₁ := packedRun_injOn ha.inj (Ioo_subset_Icc_self hua1) h1.1.1 hua1_eq
    have hp2_in_R1 : packedRun a u₂ ∈ (Ku u₁ h1.1).rightHalf := ha1_R ⟨u₂, ⟨hua1_id.symm ▸ hlt, h2.2.2⟩, rfl⟩
    have hK1_in_L2 : arcInt (Ku u₁ h1.1).k ⊆ (Ku u₂ h2.1).leftHalf := by
      have hsub : arcInt (Ku u₁ h1.1).k ⊆ (Ku u₂ h2.1).leftHalf ∪ (Ku u₂ h2.1).rightHalf := fun x hx => by
        rw [((Ku u₂ h2.1).split_openDiamond hp2_o).2.2.2]
        refine ⟨(Ku u₁ h1.1).arcInt_subset_openDiamond hp1_o hx, fun ⟨r, hr, hreq⟩ => ?_⟩
        rcases eq_or_lt_of_le hr.1 with rfl | hr0
        · rw [(Ku u₂ h2.1).arc_k.2.2.1] at hreq
          have := ((Ku u₁ h1.1).arcInt_subset_openDiamond hp1_o hx).2; rw [← hreq] at this; norm_num at this
        · rcases eq_or_lt_of_le hr.2 with rfl | hr1
          · rw [(Ku u₂ h2.1).arc_k.2.2.2] at hreq
            have := ((Ku u₁ h1.1).arcInt_subset_openDiamond hp1_o hx).2; rw [← hreq] at this; norm_num at this
          · exact Set.disjoint_left.1 hKdisj hx ⟨r, ⟨hr0, hr1⟩, hreq⟩
      exact (isPreconnected_Ioo.image _ ((Ku u₁ h1.1).arc_k.1.mono Ioo_subset_Icc_self)).subset_left_of_subset_union
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₂ h2.1).isJordan_left hp2_o))
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₂ h2.1).isJordan_right hp2_o))
        ((Ku u₂ h2.1).split_openDiamond hp2_o).2.2.1 hsub
        ⟨packedRun a u₁, ⟨1 / 2, by norm_num, (Ku u₁ h1.1).p_eq⟩, hp1_in_L2⟩
    have hK2_in_R1 : arcInt (Ku u₂ h2.1).k ⊆ (Ku u₁ h1.1).rightHalf := by
      have hsub : arcInt (Ku u₂ h2.1).k ⊆ (Ku u₁ h1.1).rightHalf ∪ (Ku u₁ h1.1).leftHalf := fun x hx => by
        rw [union_comm, ((Ku u₁ h1.1).split_openDiamond hp1_o).2.2.2]
        refine ⟨(Ku u₂ h2.1).arcInt_subset_openDiamond hp2_o hx, fun ⟨r, hr, hreq⟩ => ?_⟩
        rcases eq_or_lt_of_le hr.1 with rfl | hr0
        · rw [(Ku u₁ h1.1).arc_k.2.2.1] at hreq
          have := ((Ku u₂ h2.1).arcInt_subset_openDiamond hp2_o hx).2; rw [← hreq] at this; norm_num at this
        · rcases eq_or_lt_of_le hr.2 with rfl | hr1
          · rw [(Ku u₁ h1.1).arc_k.2.2.2] at hreq
            have := ((Ku u₂ h2.1).arcInt_subset_openDiamond hp2_o hx).2; rw [← hreq] at this; norm_num at this
          · exact Set.disjoint_left.1 hKdisj ⟨r, ⟨hr0, hr1⟩, hreq⟩ hx
      exact (isPreconnected_Ioo.image _ ((Ku u₂ h2.1).arc_k.1.mono Ioo_subset_Icc_self)).subset_left_of_subset_union
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₁ h1.1).isJordan_right hp1_o))
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₁ h1.1).isJordan_left hp1_o))
        ((Ku u₁ h1.1).split_openDiamond hp1_o).2.2.1.symm hsub
        ⟨packedRun a u₂, ⟨1 / 2, by norm_num, (Ku u₂ h2.1).p_eq⟩, hp2_in_R1⟩
    constructor
    · have hsub : (Ku u₁ h1.1).leftHalf ⊆ (Ku u₂ h2.1).leftHalf ∪ (Ku u₂ h2.1).rightHalf := fun x hx => by
        rw [((Ku u₂ h2.1).split_openDiamond hp2_o).2.2.2]
        refine ⟨((Ku u₁ h1.1).split_openDiamond hp1_o).1 hx, fun ⟨r, hr, hreq⟩ => ?_⟩
        rcases eq_or_lt_of_le hr.1 with rfl | hr0
        · rw [(Ku u₂ h2.1).arc_k.2.2.1] at hreq
          have := (((Ku u₁ h1.1).split_openDiamond hp1_o).1 hx).2; rw [← hreq] at this; norm_num at this
        · rcases eq_or_lt_of_le hr.2 with rfl | hr1
          · rw [(Ku u₂ h2.1).arc_k.2.2.2] at hreq
            have := (((Ku u₁ h1.1).split_openDiamond hp1_o).1 hx).2; rw [← hreq] at this; norm_num at this
          · exact Set.disjoint_left.1 ((Ku u₁ h1.1).split_openDiamond hp1_o).2.2.1 hx (hK2_in_R1 ⟨r, ⟨hr0, hr1⟩, hreq⟩)
      have hp1_cl : packedRun a u₁ ∈ closure (Ku u₁ h1.1).leftHalf := by
        rw [InteractingSLE.WangWu.closure_jordanIn ((Ku u₁ h1.1).isJordan_left hp1_o)]
        exact Or.inr (Or.inl ⟨1 / 2, by norm_num, (Ku u₁ h1.1).p_eq⟩)
      obtain ⟨x₀, hx₀L2, hx₀L1⟩ := mem_closure_iff.1 hp1_cl _
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₂ h2.1).isJordan_left hp2_o)) hp1_in_L2
      exact (InteractingSLE.WangWu.isPreconnected_jordanIn ((Ku u₁ h1.1).isJordan_left hp1_o)).subset_left_of_subset_union
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₂ h2.1).isJordan_left hp2_o))
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₂ h2.1).isJordan_right hp2_o))
        ((Ku u₂ h2.1).split_openDiamond hp2_o).2.2.1 hsub ⟨x₀, hx₀L1, hx₀L2⟩
    · have hsub : (Ku u₂ h2.1).rightHalf ⊆ (Ku u₁ h1.1).rightHalf ∪ (Ku u₁ h1.1).leftHalf := fun x hx => by
        rw [union_comm, ((Ku u₁ h1.1).split_openDiamond hp1_o).2.2.2]
        refine ⟨((Ku u₂ h2.1).split_openDiamond hp2_o).2.1 hx, fun ⟨r, hr, hreq⟩ => ?_⟩
        rcases eq_or_lt_of_le hr.1 with rfl | hr0
        · rw [(Ku u₁ h1.1).arc_k.2.2.1] at hreq
          have := (((Ku u₂ h2.1).split_openDiamond hp2_o).2.1 hx).2; rw [← hreq] at this; norm_num at this
        · rcases eq_or_lt_of_le hr.2 with rfl | hr1
          · rw [(Ku u₁ h1.1).arc_k.2.2.2] at hreq
            have := (((Ku u₂ h2.1).split_openDiamond hp2_o).2.1 hx).2; rw [← hreq] at this; norm_num at this
          · exact Set.disjoint_left.1 ((Ku u₂ h2.1).split_openDiamond hp2_o).2.2.1 (hK1_in_L2 ⟨r, ⟨hr0, hr1⟩, hreq⟩) hx
      have hp2_cl : packedRun a u₂ ∈ closure (Ku u₂ h2.1).rightHalf := by
        rw [InteractingSLE.WangWu.closure_jordanIn ((Ku u₂ h2.1).isJordan_right hp2_o)]
        exact Or.inr (Or.inl ⟨1 / 2, by norm_num, (Ku u₂ h2.1).p_eq⟩)
      obtain ⟨x₀, hx₀R1, hx₀R2⟩ := mem_closure_iff.1 hp2_cl _
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₁ h1.1).isJordan_right hp1_o)) hp2_in_R1
      exact (InteractingSLE.WangWu.isPreconnected_jordanIn ((Ku u₂ h2.1).isJordan_right hp2_o)).subset_left_of_subset_union
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₁ h1.1).isJordan_right hp1_o))
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₁ h1.1).isJordan_left hp1_o))
        ((Ku u₁ h1.1).split_openDiamond hp1_o).2.2.1.symm hsub ⟨x₀, hx₀R2, hx₀R1⟩
  -- For `u = 1` (resp. `u = 0`), `(Ku 1 h1_Ea).leftCurve` (resp. `(Ku 0 h0_Ea).rightCurve`) is ALSO a Jordan curve containing `packedC z₀`!
  have hK1_left_jordan : IsJordanCurve (Ku 1 h1_Ea).leftCurve ∧ packedC z₀ ∈ (Ku 1 h1_Ea).leftHalf := by
    have hK1_disj_L : arc (Ku 1 h1_Ea).k ∩ arc leftEdge ⊆ {-Complex.I, Complex.I} := by
      rintro x ⟨⟨s, hs, rfl⟩, ⟨t, ht, hteq⟩⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · exact Or.inl (Ku 1 h1_Ea).arc_k.2.2.1
      · rcases eq_or_lt_of_le hs.2 with rfl | hs1
        · exact Or.inr (Ku 1 h1_Ea).arc_k.2.2.2
        · exfalso
          rcases lt_trichotomy s (1 / 2) with hslt | rfl | hsgt
          · obtain ⟨z, _, hz⟩ := (Ku 1 h1_Ea).lower_sub ⟨s, ⟨hs0, hslt⟩, rfl⟩
            exact leftEdge_notMem_openDiamond ht (hteq.symm ▸ hz ▸ packedC_mem_openDiamond z)
          · rw [(Ku 1 h1_Ea).p_eq, packedRun_one] at hteq
            have hre := (leftEdge_re_im ht).2; rw [hteq] at hre; simp at hre
            have : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩; linarith
          · obtain ⟨z, _, hz⟩ := (Ku 1 h1_Ea).upper_sub ⟨s, ⟨hsgt, hs1⟩, rfl⟩
            exact leftEdge_notMem_openDiamond ht (hteq.symm ▸ hz ▸ packedC_mem_openDiamond z)
    have hJ1 : IsJordanCurve (Ku 1 h1_Ea).leftCurve :=
      isJordanCurve_arc_union (Ku 1 h1_Ea).arc_k isArcFrom_leftEdge hK1_disj_L
    refine ⟨hJ1, ?_⟩
    -- Prove `packedC z₀ ∈ jordanIn (Ku 1 h1_Ea).leftCurve` by clopenness in `jordanOut (Ku 1 h1_Ea).leftCurve`!
    by_contra hnot
    have hw_out : packedC z₀ ∈ jordanOut (Ku 1 h1_Ea).leftCurve := by
      refine mem_jordanOut_of_not_mem_jordanIn ?_ hnot
      rintro (hk | ⟨t, ht, hteq⟩)
      · exact hnot_K 1 h1_Ea hk
      · exact leftEdge_notMem_openDiamond ht (hteq ▸ hwD)
    let U₀ : Set ℂ := jordanOut (Ku 1 h1_Ea).leftCurve ∩ packedC '' (upSet a ∩ downSet c)
    have hU₀_open : IsOpen U₀ :=
      (JordanSides hJ1).2.2.2.2.1.inter (isOpenMap_packedC _ (ha.sides'.1.inter hc.sides'.2.1))
    have hU₀_ne : U₀.Nonempty := ⟨packedC z₀, hw_out, ⟨z₀, ⟨hz₀u, hz₀d⟩, rfl⟩⟩
    -- Wait: what if `closure U₀ ∩ jordanOut` hits `arc (packedRun a)` or `arc (packedRun c)`?
    -- Better: `jordanIn (Ku 1 h1_Ea).leftCurve` contains ALL of `openDiamond \ (arc (Ku 1 h1_Ea).k ∪ closed_right_pockets)`!
    -- Even simpler: take `U₁ := jordanOut (Ku 1 h1_Ea).leftCurve ∩ openDiamond \ (packedC '' downSet a ∪ packedC '' upSet c)`?
    -- NO, `packedC '' downSet a` and `packedC '' upSet c` are OPEN, so `openDiamond \ (downSet a ∪ upSet c)` is CLOSED in `openDiamond`, not open!
    -- Look at the TWO sub-Jordan curves on the right of `Ku 1`:
    -- `R_bot := (Ku 1)[0, 1/2] ∪ (rightEdge)[0, 1/2]` (`-I → 1` and `-I → 1`), whose `jordanIn ⊆ packedC '' downSet a`!
    -- `R_top := (Ku 1)[1/2, 1] ∪ (rightEdge)[1/2, 1]` (`1 → I` and `1 → I`), whose `jordanIn ⊆ packedC '' upSet c`!
    -- And `openDiamond \ arc (Ku 1).k = jordanIn (Ku 1).leftCurve ∪ jordanIn R_bot ∪ jordanIn R_top`!
    -- PROOF IN 10 LINES:
    -- Since `(Ku 1)[0, 1/2] ⊆ closure (packedC '' downSet a)` and `(rightEdge)[0, 1/2] ⊆ arc botEdge`,
    -- `R_bot ⊆ closure (jordanIn (lowerCurve a))`, so `jordanOut (lowerCurve a) ⊆ jordanOut R_bot`,
    -- hence `jordanIn R_bot ⊆ closure (jordanIn (lowerCurve a))`, and being open and disjoint from `lowerCurve a`,
    -- `jordanIn R_bot ⊆ jordanIn (lowerCurve a) = packedC '' downSet a`!!
    -- Symmetrically, `jordanIn R_top ⊆ jordanIn (upperCurve c) = packedC '' upSet c`!!
    -- Wait: apply `jordanIn_diff_arc` TWICE (first cut `openDiamond` along `bot-half` from `-I` to `1`, then cut the remaining along `top-half` from `1` to `I`)!!
    -- Check the two arcs of `Ku 1`:
    let kL1 : ℝ → ℂ := fun s => (Ku 1 h1_Ea).k (s / 2)
    let kU1 : ℝ → ℂ := fun s => (Ku 1 h1_Ea).k (1 / 2 + s / 2)
    let rBot : ℝ → ℂ := fun s => rightEdge (s / 2)
    let rTop : ℝ → ℂ := fun s => rightEdge (1 / 2 + s / 2)
    have hkL1_arc : IsArcFrom kL1 (-Complex.I) 1 := by
      refine ⟨(Ku 1 h1_Ea).arc_k.1.comp (by fun_prop) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩),
        fun s hs t ht he => by
          have := (Ku 1 h1_Ea).arc_k.2.1 ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ he
          linarith,
        by dsimp [kL1]; simp [(Ku 1 h1_Ea).arc_k.2.2.1],
        by dsimp [kL1]; rw [show (1 : ℝ) / 2 = 1 / 2 from rfl, (Ku 1 h1_Ea).p_eq, packedRun_one]⟩
    have hkU1_arc : IsArcFrom kU1 1 Complex.I := by
      refine ⟨(Ku 1 h1_Ea).arc_k.1.comp (by fun_prop) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩),
        fun s hs t ht he => by
          have := (Ku 1 h1_Ea).arc_k.2.1 ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ he
          linarith,
        by dsimp [kU1]; simp [(Ku 1 h1_Ea).p_eq, packedRun_one],
        by dsimp [kU1]; rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, (Ku 1 h1_Ea).arc_k.2.2.2]⟩
    have hrBot_arc : IsArcFrom rBot (-Complex.I) 1 := by
      refine ⟨isArcFrom_rightEdge.1.comp (by fun_prop) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩),
        fun s hs t ht he => by
          have := isArcFrom_rightEdge.2.1 ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ he
          linarith,
        by dsimp [rBot]; simp [isArcFrom_rightEdge.2.2.1],
        by dsimp [rBot]; unfold rightEdge; norm_num⟩
    have hrTop_arc : IsArcFrom rTop 1 Complex.I := by
      refine ⟨isArcFrom_rightEdge.1.comp (by fun_prop) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩),
        fun s hs t ht he => by
          have := isArcFrom_rightEdge.2.1 ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ he
          linarith,
        by dsimp [rTop]; unfold rightEdge; norm_num,
        by dsimp [rTop]; rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num]; exact isArcFrom_rightEdge.2.2.2⟩
    -- Notice `kL1` has `arcInt kL1 ⊆ packedC '' downSet a ⊆ openDiamond` and `kU1` has `arcInt kU1 ⊆ packedC '' upSet c ⊆ openDiamond`!
    -- Apply `jordanIn_diff_arc` on `openDiamond = jordanIn (arc (leftEdge ++ rTop) ∪ arc rBot)` with crosscut `kL1`,
    -- then on the top piece `jordanIn (arc leftEdge ∪ arc (kL1 ++ rTop))` with crosscut `kU1`!
    -- Even faster: `R_bot := arc kL1 ∪ arc rBot` has `jordanIn R_bot ⊆ packedC '' downSet a`,
    -- `R_top := arc kU1 ∪ arc rTop` has `jordanIn R_top ⊆ packedC '' upSet c`, and
    -- `arc (Ku 1 h1_Ea).k = arc kL1 ∪ arc kU1`!
    -- Let `leftPlusTop` be the arc from `-I` to `1` going `-I → -1 → I → 1` (`leftEdge` followed by `rTop.rev`)!
    let leftPlusTop : ℝ → ℂ := fun s => if s ≤ 1 / 2 then leftEdge (2 * s) else rTop (2 - 2 * s)
    have hLPT_arc : IsArcFrom leftPlusTop (-Complex.I) 1 := by
      refine ⟨?_, ?_, by dsimp [leftPlusTop]; rw [if_pos (by norm_num), mul_zero]; exact isArcFrom_leftEdge.2.2.1,
        by dsimp [leftPlusTop]; rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2), show (2 : ℝ) - 2 * 1 = 0 by norm_num]; exact hrTop_arc.2.2.1⟩
      · have hcov : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
        rw [hcov]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact (isArcFrom_leftEdge.1.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr
            fun s hs => by dsimp [leftPlusTop]; rw [if_pos hs.2]
        · exact (hrTop_arc.1.comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩).congr
            fun s hs => by
              dsimp [leftPlusTop]; rcases eq_or_lt_of_le hs.1 with rfl | hgt
              · rw [if_pos le_rfl]; norm_num; rw [isArcFrom_leftEdge.2.2.2, hrTop_arc.2.2.2]
              · rw [if_neg (not_le.2 hgt)]
      · intro s hs t ht heq
        by_cases hs1 : s ≤ 1 / 2 <;> by_cases ht1 : t ≤ 1 / 2
        · dsimp [leftPlusTop] at heq; rw [if_pos hs1, if_pos ht1] at heq
          have := isArcFrom_leftEdge.2.1 ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ heq; linarith
        · push_neg at ht1; dsimp [leftPlusTop] at heq; rw [if_pos hs1, if_neg (not_le.2 ht1)] at heq
          have h1 := leftEdge_re_im ⟨by linarith [hs.1], by linarith⟩
          have h2 := rightEdge_re_im (show 1 / 2 + (2 - 2 * t) / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ht.2], by linarith⟩)
          dsimp [rTop] at heq; rw [heq] at h1
          have : |2 * (1 / 2 + (2 - 2 * t) / 2) - 1| = 1 := by linarith [h1.2, h2.2]
          have hpos : 0 ≤ 2 * (1 / 2 + (2 - 2 * t) / 2) - 1 := by linarith [ht.2]
          rw [abs_of_nonneg hpos] at this; linarith
        · push_neg at hs1; dsimp [leftPlusTop] at heq; rw [if_neg (not_le.2 hs1), if_pos ht1] at heq
          have h1 := leftEdge_re_im ⟨by linarith [ht.1], by linarith⟩
          have h2 := rightEdge_re_im (show 1 / 2 + (2 - 2 * s) / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hs.2], by linarith⟩)
          dsimp [rTop] at heq; rw [← heq] at h1
          have : |2 * (1 / 2 + (2 - 2 * s) / 2) - 1| = 1 := by linarith [h1.2, h2.2]
          have hpos : 0 ≤ 2 * (1 / 2 + (2 - 2 * s) / 2) - 1 := by linarith [hs.2]
          rw [abs_of_nonneg hpos] at this; linarith
        · push_neg at hs1 ht1; dsimp [leftPlusTop] at heq; rw [if_neg (not_le.2 hs1), if_neg (not_le.2 ht1)] at heq
          have := hrTop_arc.2.1 ⟨by linarith [hs.2], by linarith⟩ ⟨by linarith [ht.2], by linarith⟩ heq; linarith
    have hLPT_eq : arc leftPlusTop = arc leftEdge ∪ arc rTop := by
      ext x; constructor
      · rintro ⟨s, hs, rfl⟩; dsimp [leftPlusTop]; split_ifs with h
        · exact Or.inl ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, rfl⟩
        · exact Or.inr ⟨2 - 2 * s, ⟨by linarith [hs.2], by linarith⟩, rfl⟩
      · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
          dsimp [leftPlusTop]; rw [if_pos (by linarith [hs.2]), mul_div_cancel₀ _ two_ne_zero]
        · refine ⟨1 - s / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
          dsimp [leftPlusTop]; rcases eq_or_lt_of_le hs.2 with rfl | hs1
          · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, if_pos le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
              isArcFrom_leftEdge.2.2.2, hrTop_arc.2.2.2]
          · rw [if_neg (by linarith), show 2 - 2 * (1 - s / 2) = s by ring]
    have hrBot_union_rTop : arc rBot ∪ arc rTop = arc rightEdge := by
      ext x; constructor
      · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · exact ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
        · exact ⟨1 / 2 + s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
      · rintro ⟨s, hs, rfl⟩; by_cases h : s ≤ 1 / 2
        · left; exact ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, by dsimp [rBot]; rw [mul_div_cancel_left₀ _ two_ne_zero]⟩
        · right; exact ⟨2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, by dsimp [rTop]; congr 1; ring⟩
    have hDiam_eq1 : arc leftPlusTop ∪ arc rBot = arc leftEdge ∪ arc rightEdge := by
      rw [hLPT_eq, union_assoc, union_comm (arc rTop) (arc rBot), hrBot_union_rTop]
    -- Also `jordanIn (arc leftEdge ∪ arc rightEdge) = openDiamond`!
    have hDiam_in : jordanIn (arc leftPlusTop ∪ arc rBot) = openDiamond := by
      rw [hDiam_eq1]
      have hJ_d : IsJordanCurve (arc leftEdge ∪ arc rightEdge) :=
        isJordanCurve_arc_union isArcFrom_leftEdge isArcFrom_rightEdge fun z ⟨⟨s, hs, rfl⟩, ⟨t, ht, hwt⟩⟩ => by
          have hre1 := (leftEdge_re_im hs).2; have hre2 := (rightEdge_re_im ht).2
          have him1 := (leftEdge_re_im hs).1; have him2 := (rightEdge_re_im ht).1
          rw [hwt] at hre1 him1
          have h1' : |2 * t - 1| = 1 := by linarith
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 h1' with hp | hn
          · right; have : t = 1 := by linarith; rw [this]; unfold rightEdge; norm_num; ring
          · left; have : t = 0 := by linarith; rw [this]; unfold rightEdge; simp
      have hOutD := closedDiamond_compl_subset_jordanOut hJ_d
        (union_subset (fun _ ⟨s, hs, rfl⟩ => leftEdge_mem_closedDiamond hs)
          (fun _ ⟨s, hs, rfl⟩ => rightEdge_mem_closedDiamond hs))
      refine Subset.antisymm (fun x hx => ?_) ?_
      · have hcd : x ∈ closedDiamond := by
          by_contra hn; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hx (hOutD hn)
        by_contra hn; exact hx.1 (frontier_openDiamond_eq_lr ▸ ⟨hcd, hn⟩)
      · have hpre : IsPreconnected openDiamond := by
          rw [← range_packedC]; exact isPreconnected_univ.image _ continuous_packedC.continuousOn
        obtain ⟨x₀, hx₀⟩ := (JordanSides hJ_d).2.2.2.1
        have hx₀D : x₀ ∈ openDiamond := by
          have hcd : x₀ ∈ closedDiamond := by
            by_contra hn; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hx₀ (hOutD hn)
          by_contra hn; exact hx₀.1 (frontier_openDiamond_eq_lr ▸ ⟨hcd, hn⟩)
        rcases subset_jordanIn_or_subset_jordanOut hJ_d hpre
          (fun x hx hm => (frontier_openDiamond_eq_lr ▸ hm).2 hx) with hin | hout
        · exact hin
        · exact (Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hx₀ (hout hx₀D)).elim
    -- Cut 1: split `openDiamond` along `kL1` into `jordanIn (arc leftPlusTop ∪ arc kL1)` and `jordanIn (arc rBot ∪ arc kL1)`!
    have hkL1_in_D : arcInt kL1 ⊆ openDiamond := fun x ⟨s, hs, rfl⟩ => by
      obtain ⟨z, _, hz⟩ := (Ku 1 h1_Ea).lower_sub ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
      exact hz ▸ packedC_mem_openDiamond z
    have hsplit1 := jordanIn_diff_arc hLPT_arc hrBot_arc hkL1_arc
      (by rintro x ⟨h1', ⟨t, ht, rfl⟩⟩
          rw [hLPT_eq] at h1'
          rcases h1' with ⟨s, hs, hseq⟩ | ⟨s, hs, hseq⟩
          · have hre1 := (leftEdge_re_im hs).2; have hre2 := (rightEdge_re_im ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
            have him1 := (leftEdge_re_im hs).1; have him2 := (rightEdge_re_im ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
            dsimp [rBot] at hseq; rw [hseq] at hre1 him1
            have : |2 * (t / 2) - 1| = 1 := by linarith
            have hneg : 2 * (t / 2) - 1 ≤ 0 := by linarith [ht.2]
            rw [abs_of_nonpos hneg] at this; left; have : t = 0 := by linarith
            rw [this]; exact hrBot_arc.2.2.1
          · have := isArcFrom_rightEdge.2.1 (show 1 / 2 + s / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hs.1], by linarith [hs.2]⟩)
              ⟨by linarith [ht.1], by linarith [ht.2]⟩ hseq
            right; have : t = 1 := by linarith; rw [this]; exact hrBot_arc.2.2.2)
      (by rintro x ⟨h1', ⟨t, ht, rfl⟩⟩
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact Or.inl hkL1_arc.2.2.1
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · exact Or.inr hkL1_arc.2.2.2
            · exfalso; rw [hLPT_eq] at h1'
              rcases h1' with ⟨s, hs, hseq⟩ | ⟨s, hs, hseq⟩
              · exact leftEdge_notMem_openDiamond hs (hseq ▸ hkL1_in_D ⟨t, ⟨ht0, ht1⟩, rfl⟩)
              · exact rightEdge_notMem_openDiamond ⟨by linarith [hs.1], by linarith [hs.2]⟩
                  (hseq ▸ hkL1_in_D ⟨t, ⟨ht0, ht1⟩, rfl⟩))
      (by rintro x ⟨⟨s, hs, rfl⟩, ⟨t, ht, hteq⟩⟩
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact Or.inl (hteq.symm.trans hkL1_arc.2.2.1)
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · exact Or.inr (hteq.symm.trans hkL1_arc.2.2.2)
            · exact (rightEdge_notMem_openDiamond ⟨by linarith [hs.1], by linarith [hs.2]⟩
                (hteq.symm ▸ hkL1_in_D ⟨t, ⟨ht0, ht1⟩, rfl⟩)).elim)
      (hDiam_in.symm ▸ hkL1_in_D)
    rw [hDiam_in] at hsplit1
    -- `packedC z₀ ∉ jordanIn (arc rBot ∪ arc kL1)` because `arc rBot ∪ arc kL1 ⊆ closure (packedC '' downSet a)`, so `jordanIn (arc rBot ∪ arc kL1) ⊆ packedC '' downSet a`!
    have hrBot_kL1_sub : arc rBot ∪ arc kL1 ⊆ closure (jordanIn (lowerCurve a)) := by
      rw [InteractingSLE.WangWu.closure_jordanIn (isJordanCurve_lowerCurve ha), jordanIn_lowerCurve ha]
      rintro x (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · right; right; refine ⟨1 / 2 + s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
        dsimp [rBot]; unfold rightEdge botEdge
        rw [if_pos (by linarith [hs.2]), if_neg (by linarith [hs.1])]; push_cast; ring
      · rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · right; rw [hkL1_arc.2.2.1]; exact Or.inr ⟨1 / 2, by norm_num, by unfold botEdge; norm_num⟩
        · rcases eq_or_lt_of_le hs.2 with rfl | hs1
          · right; rw [hkL1_arc.2.2.2]; exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, packedRun_one a⟩
          · left; exact (Ku 1 h1_Ea).lower_sub ⟨s / 2, ⟨by linarith, by linarith⟩, rfl⟩
    have hnot_rBot : packedC z₀ ∉ jordanIn (arc rBot ∪ arc kL1) := by
      intro hm
      have hJrB : IsJordanCurve (arc rBot ∪ arc kL1) :=
        isJordanCurve_arc_union hrBot_arc hkL1_arc fun x ⟨⟨s, hs, rfl⟩, ⟨t, ht, hteq⟩⟩ => by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact Or.inl (hteq.symm.trans hkL1_arc.2.2.1)
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · exact Or.inr (hteq.symm.trans hkL1_arc.2.2.2)
            · exact (rightEdge_notMem_openDiamond ⟨by linarith [hs.1], by linarith [hs.2]⟩
                (hteq.symm ▸ hkL1_in_D ⟨t, ⟨ht0, ht1⟩, rfl⟩)).elim
      have hOut_sub : jordanOut (lowerCurve a) ⊆ (arc rBot ∪ arc kL1)ᶜ := fun x hx hmem =>
        Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
          (mem_closure_iff.1 (hrBot_kL1_sub hmem) _ (JordanSides (isJordanCurve_lowerCurve ha)).2.2.2.2.1 hx |>.choose_spec.2)
          (mem_closure_iff.1 (hrBot_kL1_sub hmem) _ (JordanSides (isJordanCurve_lowerCurve ha)).2.2.2.2.1 hx |>.choose_spec.1)
      have hOut_rB : jordanOut (lowerCurve a) ⊆ jordanOut (arc rBot ∪ arc kL1) :=
        subset_jordanOut_of_not_isBounded (InteractingSLE.WangWu.isPreconnected_jordanOut (isJordanCurve_lowerCurve ha))
          hOut_sub (JordanSides (isJordanCurve_lowerCurve ha)).2.2.2.2.2.2.1
      have hw_out_low : packedC z₀ ∈ jordanOut (lowerCurve a) := by
        refine mem_jordanOut_of_not_mem_jordanIn ?_ (by
          rw [jordanIn_lowerCurve ha]; rintro ⟨z, hzD, hzEq⟩
          exact Set.disjoint_left.1 ha.sides'.2.2.1 hz₀u (packedC_injective hzEq ▸ hzD))
        rintro (hrun | ⟨s, hs, hbot⟩)
        · rw [packedRun_image_Icc] at hrun
          rcases hrun with h1' | h2' | ⟨z, hz, hzEq⟩
          · exact neg_one_notMem_openDiamond (h1' ▸ hwD)
          · exact one_notMem_openDiamond (h2' ▸ hwD)
          · exact (ha.sides'.2.2.2.1 ▸ Or.inl hz₀u : z₀ ∉ range a) (packedC_injective hzEq ▸ hz)
        · exact botEdge_notMem_openDiamond hs (hbot.symm ▸ hwD)
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hm (hOut_rB hw_out_low)
    have hw_in_top : packedC z₀ ∈ jordanIn (arc leftPlusTop ∪ arc kL1) := by
      have hm : packedC z₀ ∈ openDiamond \ arc kL1 := ⟨hwD, fun ⟨s, hs, hseq⟩ =>
        hnot_K 1 h1_Ea ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hseq⟩⟩
      rw [hsplit1] at hm
      exact hm.resolve_right hnot_rBot
    -- Cut 2: split `jordanIn (arc leftPlusTop ∪ arc kL1)` along `kU1` (`1 → I`) into `jordanIn (Ku 1 h1_Ea).leftCurve` and `jordanIn (arc rTop ∪ arc kU1)`!
    -- Notice `arc leftPlusTop ∪ arc kL1 = arc (leftEdge_plus_kL1) ∪ arc rTop` where `leftEdge_plus_kL1` goes from `1 → -I → -1 → I`!
    let kL1PlusLeft : ℝ → ℂ := fun s => if s ≤ 1 / 2 then kL1 (1 - 2 * s) else leftEdge (2 * s - 1)
    have hkLL_arc : IsArcFrom kL1PlusLeft 1 Complex.I := by
      refine ⟨?_, ?_, by dsimp [kL1PlusLeft]; rw [if_pos (by norm_num)]; norm_num; exact hkL1_arc.2.2.2,
        by dsimp [kL1PlusLeft]; rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2), show (2 : ℝ) * 1 - 1 = 1 by norm_num]; exact isArcFrom_leftEdge.2.2.2⟩
      · have hcov : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
        rw [hcov]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact (hkL1_arc.1.comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩).congr
            fun s hs => by dsimp [kL1PlusLeft]; rw [if_pos hs.2]
        · exact (isArcFrom_leftEdge.1.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr
            fun s hs => by
              dsimp [kL1PlusLeft]; rcases eq_or_lt_of_le hs.1 with rfl | hgt
              · rw [if_pos le_rfl]; norm_num; rw [hkL1_arc.2.2.1, isArcFrom_leftEdge.2.2.1]
              · rw [if_neg (not_le.2 hgt)]
      · intro s hs t ht heq
        by_cases hs1 : s ≤ 1 / 2 <;> by_cases ht1 : t ≤ 1 / 2
        · dsimp [kL1PlusLeft] at heq; rw [if_pos hs1, if_pos ht1] at heq
          have := hkL1_arc.2.1 ⟨by linarith, by linarith [hs.1]⟩ ⟨by linarith, by linarith [ht.1]⟩ heq; linarith
        · push_neg at ht1; exfalso; dsimp [kL1PlusLeft] at heq; rw [if_pos hs1, if_neg (not_le.2 ht1)] at heq
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · norm_num [hkL1_arc.2.2.2] at heq
            have hre := (leftEdge_re_im ⟨by linarith, by linarith [ht.2]⟩).2; rw [← heq] at hre; simp at hre
            have : |2 * (2 * t - 1) - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith [ht.2]⟩; linarith
          · rcases eq_or_lt_of_le hs1 with hslt | rfl
            · exact leftEdge_notMem_openDiamond ⟨by linarith, by linarith [ht.2]⟩
                (heq ▸ hkL1_in_D ⟨1 - 2 * s, ⟨by linarith, by linarith⟩, rfl⟩)
            · norm_num [hkL1_arc.2.2.1] at heq
              have := isArcFrom_leftEdge.2.1 ⟨le_rfl, zero_le_one⟩ ⟨by linarith, by linarith [ht.2]⟩ (isArcFrom_leftEdge.2.2.1.trans heq)
              linarith
        · push_neg at hs1; exfalso; dsimp [kL1PlusLeft] at heq; rw [if_neg (not_le.2 hs1), if_pos ht1] at heq
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · norm_num [hkL1_arc.2.2.2] at heq
            have hre := (leftEdge_re_im ⟨by linarith, by linarith [hs.2]⟩).2; rw [heq] at hre; simp at hre
            have : |2 * (2 * s - 1) - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith [hs.2]⟩; linarith
          · rcases eq_or_lt_of_le ht1 with htlt | rfl
            · exact leftEdge_notMem_openDiamond ⟨by linarith, by linarith [hs.2]⟩
                (heq.symm ▸ hkL1_in_D ⟨1 - 2 * t, ⟨by linarith, by linarith⟩, rfl⟩)
            · norm_num [hkL1_arc.2.2.1] at heq
              have := isArcFrom_leftEdge.2.1 ⟨by linarith, by linarith [hs.2]⟩ ⟨le_rfl, zero_le_one⟩ (heq.trans isArcFrom_leftEdge.2.2.1.symm)
              linarith
        · push_neg at hs1 ht1; dsimp [kL1PlusLeft] at heq; rw [if_neg (not_le.2 hs1), if_neg (not_le.2 ht1)] at heq
          have := isArcFrom_leftEdge.2.1 ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith [ht.2]⟩ heq; linarith
    have hkLL_eq : arc kL1PlusLeft = arc kL1 ∪ arc leftEdge := by
      ext x; constructor
      · rintro ⟨s, hs, rfl⟩; dsimp [kL1PlusLeft]; split_ifs with h
        · exact Or.inl ⟨1 - 2 * s, ⟨by linarith, by linarith [hs.1]⟩, rfl⟩
        · exact Or.inr ⟨2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, rfl⟩
      · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · refine ⟨(1 - s) / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
          dsimp [kL1PlusLeft]; rw [if_pos (by linarith [hs.1]), show 1 - 2 * ((1 - s) / 2) = s by ring]
        · refine ⟨(1 + s) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
          dsimp [kL1PlusLeft]; rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · rw [show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, if_pos le_rfl, show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num,
              hkL1_arc.2.2.1, isArcFrom_leftEdge.2.2.1]
          · rw [if_neg (by linarith), show 2 * ((1 + s) / 2) - 1 = s by ring]
    have hcurve_eq2 : arc kL1PlusLeft ∪ arc rTop = arc leftPlusTop ∪ arc kL1 := by
      rw [hkLL_eq, hLPT_eq]; ext x; tauto
    have hkU1_in_top : arcInt kU1 ⊆ jordanIn (arc kL1PlusLeft ∪ arc rTop) := by
      rw [hcurve_eq2]
      rintro x ⟨s, hs, rfl⟩
      have hx_up : kU1 s ∈ packedC '' upSet c :=
        (Ku 1 h1_Ea).upper_sub ⟨1 / 2 + s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
      have hx_D : kU1 s ∈ openDiamond := by obtain ⟨z, _, hz⟩ := hx_up; exact hz ▸ packedC_mem_openDiamond z
      have hx_not_kL1 : kU1 s ∉ arc kL1 := fun ⟨t, ht, hteq⟩ => by
        have := (Ku 1 h1_Ea).arc_k.2.1 ⟨by linarith [ht.1], by linarith [ht.2]⟩
          ⟨by linarith [hs.1], by linarith [hs.2]⟩ hteq
        linarith [hs.1, ht.2]
      have hx_mem : kU1 s ∈ openDiamond \ arc kL1 := ⟨hx_D, hx_not_kL1⟩
      rw [hsplit1] at hx_mem
      refine hx_mem.resolve_right fun hm => ?_
      -- `kU1 s ∈ packedC '' upSet c`, disjoint from `jordanIn (arc rBot ∪ arc kL1) ⊆ packedC '' downSet a`!
      have hJrB : IsJordanCurve (arc rBot ∪ arc kL1) :=
        isJordanCurve_arc_union hrBot_arc hkL1_arc fun x ⟨⟨r, hr, rfl⟩, ⟨t, ht, hteq⟩⟩ => by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact Or.inl (hteq.symm.trans hkL1_arc.2.2.1)
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · exact Or.inr (hteq.symm.trans hkL1_arc.2.2.2)
            · exact (rightEdge_notMem_openDiamond ⟨by linarith [hr.1], by linarith [hr.2]⟩
                (hteq.symm ▸ hkL1_in_D ⟨t, ⟨ht0, ht1⟩, rfl⟩)).elim
      have hOut_rB : jordanOut (lowerCurve a) ⊆ jordanOut (arc rBot ∪ arc kL1) :=
        subset_jordanOut_of_not_isBounded (InteractingSLE.WangWu.isPreconnected_jordanOut (isJordanCurve_lowerCurve ha))
          (fun y hy hmem =>
            Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
              (mem_closure_iff.1 (hrBot_kL1_sub hmem) _ (JordanSides (isJordanCurve_lowerCurve ha)).2.2.2.2.1 hy |>.choose_spec.2)
              (mem_closure_iff.1 (hrBot_kL1_sub hmem) _ (JordanSides (isJordanCurve_lowerCurve ha)).2.2.2.2.1 hy |>.choose_spec.1))
          (JordanSides (isJordanCurve_lowerCurve ha)).2.2.2.2.2.2.1
      have hx_out_low : kU1 s ∈ jordanOut (lowerCurve a) := by
        obtain ⟨z, hzU, hzEq⟩ := hx_up
        refine mem_jordanOut_of_not_mem_jordanIn ?_ (by
          rw [jordanIn_lowerCurve ha]; rintro ⟨z', hzD, hz'Eq⟩
          exact Set.disjoint_left.1 hord.1 hzD (packedC_injective (hz'Eq.trans hzEq.symm) ▸ hzU))
        rintro (hrun | ⟨r, hr, hbot⟩)
        · rw [packedRun_image_Icc] at hrun
          rcases hrun with h1' | h2' | ⟨z', hz', hz'Eq⟩
          · exact neg_one_notMem_openDiamond (h1' ▸ hx_D)
          · exact one_notMem_openDiamond (h2' ▸ hx_D)
          · exact hc.sides'.2.2.1.closure_right.le_bot ⟨hzU, hord.2.2.1 (packedC_injective (hzEq.trans hz'Eq.symm) ▸ hz')⟩
        · exact botEdge_notMem_openDiamond hr (hbot.symm ▸ hx_D)
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hm (hOut_rB hx_out_low)
    have hsplit2 := jordanIn_diff_arc hkLL_arc hrTop_arc hkU1_arc
      (by rintro x ⟨h1', ⟨t, ht, rfl⟩⟩; rw [hkLL_eq] at h1'
          rcases h1' with ⟨s, hs, hseq⟩ | ⟨s, hs, hseq⟩
          · rcases eq_or_lt_of_le hs.1 with rfl | hs0
            · rw [hkL1_arc.2.2.1] at hseq
              have him := (rightEdge_re_im ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
              dsimp [rTop] at hseq; rw [← hseq] at him; simp at him; linarith [ht.1]
            · rcases eq_or_lt_of_le hs.2 with rfl | hs1
              · left; rw [← hseq, hkL1_arc.2.2.2]
              · exact (rightEdge_notMem_openDiamond ⟨by linarith [ht.1], by linarith [ht.2]⟩
                  (hseq ▸ hkL1_in_D ⟨s, ⟨hs0, hs1⟩, rfl⟩)).elim
          · have hre1 := (leftEdge_re_im hs).2; have hre2 := (rightEdge_re_im ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
            have him1 := (leftEdge_re_im hs).1; have him2 := (rightEdge_re_im ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
            dsimp [rTop] at hseq; rw [hseq] at hre1 him1
            have : |2 * (1 / 2 + t / 2) - 1| = 1 := by linarith
            have hpos : 0 ≤ 2 * (1 / 2 + t / 2) - 1 := by linarith [ht.1]
            rw [abs_of_nonneg hpos] at this; right; have : t = 1 := by linarith; rw [this]; exact hrTop_arc.2.2.2)
      (by rintro x ⟨h1', ⟨t, ht, rfl⟩⟩
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact Or.inl hkU1_arc.2.2.1
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · exact Or.inr hkU1_arc.2.2.2
            · exfalso; rw [hkLL_eq] at h1'
              obtain ⟨z, _, hz⟩ := (Ku 1 h1_Ea).upper_sub ⟨1 / 2 + t / 2, ⟨by linarith, by linarith⟩, rfl⟩
              rcases h1' with ⟨s, hs, hseq⟩ | ⟨s, hs, hseq⟩
              · have := (Ku 1 h1_Ea).arc_k.2.1 ⟨by linarith [hs.1], by linarith [hs.2]⟩
                  ⟨by linarith, by linarith⟩ hseq; linarith [hs.2]
              · exact leftEdge_notMem_openDiamond hs (hseq ▸ hz ▸ packedC_mem_openDiamond z))
      (by rintro x ⟨⟨s, hs, rfl⟩, ⟨t, ht, hteq⟩⟩
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact Or.inl (hteq.symm.trans hkU1_arc.2.2.1)
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · exact Or.inr (hteq.symm.trans hkU1_arc.2.2.2)
            · exfalso
              obtain ⟨z, _, hz⟩ := (Ku 1 h1_Ea).upper_sub ⟨1 / 2 + t / 2, ⟨by linarith, by linarith⟩, rfl⟩
              exact rightEdge_notMem_openDiamond ⟨by linarith [hs.1], by linarith [hs.2]⟩
                (hteq.symm ▸ hz ▸ packedC_mem_openDiamond z))
      hkU1_in_top
    have hw_not_kU1 : packedC z₀ ∉ arc kU1 := fun ⟨s, hs, hseq⟩ =>
      hnot_K 1 h1_Ea ⟨1 / 2 + s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hseq⟩
    have hw_split2 : packedC z₀ ∈ jordanIn (arc kL1PlusLeft ∪ arc kU1) ∪ jordanIn (arc rTop ∪ arc kU1) :=
      hsplit2 ▸ ⟨hcurve_eq2.symm ▸ hw_in_top, hw_not_kU1⟩
    -- Notice `arc kL1PlusLeft ∪ arc kU1 = (Ku 1 h1_Ea).leftCurve`!
    have hcurve_L1 : arc kL1PlusLeft ∪ arc kU1 = (Ku 1 h1_Ea).leftCurve := by
      rw [hkLL_eq]
      have hk_un : arc kL1 ∪ arc kU1 = arc (Ku 1 h1_Ea).k := by
        ext x; constructor
        · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
          · exact ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
          · exact ⟨1 / 2 + s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
        · rintro ⟨s, hs, rfl⟩; by_cases h : s ≤ 1 / 2
          · left; exact ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, by dsimp [kL1]; rw [mul_div_cancel_left₀ _ two_ne_zero]⟩
          · right; exact ⟨2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, by dsimp [kU1]; congr 1; ring⟩
      unfold VerticalCrosscut.leftCurve
      rw [← hk_un]; ext x; tauto
    rw [hcurve_L1] at hw_split2
    rcases hw_split2 with hL | hR
    · exact hnot hL
    · -- `packedC z₀ ∈ jordanIn (arc rTop ∪ arc kU1) ⊆ packedC '' upSet c`, contradicting `z₀ ∈ downSet c`!
      have hrTop_kU1_sub : arc rTop ∪ arc kU1 ⊆ closure (jordanIn (upperCurve c)) := by
        rw [InteractingSLE.WangWu.closure_jordanIn (isJordanCurve_upperCurve hc), jordanIn_upperCurve hc]
        rintro x (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · right; right; refine ⟨1 - s / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
          dsimp [rTop]; unfold rightEdge topEdge
          rw [if_neg (by linarith [hs.1] : ¬ (1 / 2 + s / 2 ≤ 1 / 2)),
            if_neg (by linarith [hs.2] : ¬ (1 - s / 2 ≤ 1 / 2))]; push_cast; ring
        · rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · right; rw [hkU1_arc.2.2.1]; exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, packedRun_one c⟩
          · rcases eq_or_lt_of_le hs.2 with rfl | hs1
            · right; rw [hkU1_arc.2.2.2]; exact Or.inr ⟨1 / 2, by norm_num, by unfold topEdge; norm_num⟩
            · left; exact (Ku 1 h1_Ea).upper_sub ⟨1 / 2 + s / 2, ⟨by linarith, by linarith⟩, rfl⟩
      have hOut_rT : jordanOut (upperCurve c) ⊆ jordanOut (arc rTop ∪ arc kU1) :=
        subset_jordanOut_of_not_isBounded (InteractingSLE.WangWu.isPreconnected_jordanOut (isJordanCurve_upperCurve hc))
          (fun y hy hmem =>
            Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
              (mem_closure_iff.1 (hrTop_kU1_sub hmem) _ (JordanSides (isJordanCurve_upperCurve hc)).2.2.2.2.1 hy |>.choose_spec.2)
              (mem_closure_iff.1 (hrTop_kU1_sub hmem) _ (JordanSides (isJordanCurve_upperCurve hc)).2.2.2.2.1 hy |>.choose_spec.1))
          (JordanSides (isJordanCurve_upperCurve hc)).2.2.2.2.2.2.1
      have hw_out_up : packedC z₀ ∈ jordanOut (upperCurve c) := by
        refine mem_jordanOut_of_not_mem_jordanIn ?_ (by
          rw [jordanIn_upperCurve hc]; rintro ⟨z, hzU, hzEq⟩
          exact Set.disjoint_left.1 hc.sides'.2.2.1 (packedC_injective hzEq ▸ hzU) hz₀d)
        rintro (hrun | ⟨s, hs, htop⟩)
        · rw [packedRun_image_Icc] at hrun
          rcases hrun with h1' | h2' | ⟨z, hz, hzEq⟩
          · exact neg_one_notMem_openDiamond (h1' ▸ hwD)
          · exact one_notMem_openDiamond (h2' ▸ hwD)
          · exact (hc.sides'.2.2.2.1 ▸ Or.inr hz₀d : z₀ ∉ range c) (packedC_injective hzEq ▸ hz)
        · exact topEdge_notMem_openDiamond hs (htop.symm ▸ hwD)
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hR (hOut_rT hw_out_up)
  -- Symmetrically, for `u = 0`: `(Ku 0 h0_Ea).rightCurve` is a Jordan curve with `packedC z₀ ∈ (Ku 0 h0_Ea).rightHalf`!
  have hK0_right_jordan : IsJordanCurve (Ku 0 h0_Ea).rightCurve ∧ packedC z₀ ∈ (Ku 0 h0_Ea).rightHalf := by
    have hK0_disj_R : arc (Ku 0 h0_Ea).k ∩ arc rightEdge ⊆ {-Complex.I, Complex.I} := by
      rintro x ⟨⟨s, hs, rfl⟩, ⟨t, ht, hteq⟩⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · exact Or.inl (Ku 0 h0_Ea).arc_k.2.2.1
      · rcases eq_or_lt_of_le hs.2 with rfl | hs1
        · exact Or.inr (Ku 0 h0_Ea).arc_k.2.2.2
        · exfalso
          rcases lt_trichotomy s (1 / 2) with hslt | rfl | hsgt
          · obtain ⟨z, _, hz⟩ := (Ku 0 h0_Ea).lower_sub ⟨s, ⟨hs0, hslt⟩, rfl⟩
            exact rightEdge_notMem_openDiamond ht (hteq.symm ▸ hz ▸ packedC_mem_openDiamond z)
          · rw [(Ku 0 h0_Ea).p_eq, packedRun_zero] at hteq
            have hre := (rightEdge_re_im ht).2; rw [hteq] at hre; simp at hre
            have : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩; linarith
          · obtain ⟨z, _, hz⟩ := (Ku 0 h0_Ea).upper_sub ⟨s, ⟨hsgt, hs1⟩, rfl⟩
            exact rightEdge_notMem_openDiamond ht (hteq.symm ▸ hz ▸ packedC_mem_openDiamond z)
    have hJ0 : IsJordanCurve (Ku 0 h0_Ea).rightCurve :=
      isJordanCurve_arc_union (Ku 0 h0_Ea).arc_k isArcFrom_rightEdge hK0_disj_R
    refine ⟨hJ0, ?_⟩
    by_contra hnot
    let kL0 : ℝ → ℂ := fun s => (Ku 0 h0_Ea).k (s / 2)
    let kU0 : ℝ → ℂ := fun s => (Ku 0 h0_Ea).k (1 / 2 + s / 2)
    let lBot : ℝ → ℂ := fun s => leftEdge (s / 2)
    let lTop : ℝ → ℂ := fun s => leftEdge (1 / 2 + s / 2)
    have hkL0_arc : IsArcFrom kL0 (-Complex.I) (-1) := by
      refine ⟨(Ku 0 h0_Ea).arc_k.1.comp (by fun_prop) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩),
        fun s hs t ht he => by
          have := (Ku 0 h0_Ea).arc_k.2.1 ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ he; linarith,
        by dsimp [kL0]; simp [(Ku 0 h0_Ea).arc_k.2.2.1],
        by dsimp [kL0]; rw [(Ku 0 h0_Ea).p_eq, packedRun_zero]⟩
    have hkU0_arc : IsArcFrom kU0 (-1) Complex.I := by
      refine ⟨(Ku 0 h0_Ea).arc_k.1.comp (by fun_prop) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩),
        fun s hs t ht he => by
          have := (Ku 0 h0_Ea).arc_k.2.1 ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ he; linarith,
        by dsimp [kU0]; simp [(Ku 0 h0_Ea).p_eq, packedRun_zero],
        by dsimp [kU0]; rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, (Ku 0 h0_Ea).arc_k.2.2.2]⟩
    have hlBot_arc : IsArcFrom lBot (-Complex.I) (-1) := by
      refine ⟨isArcFrom_leftEdge.1.comp (by fun_prop) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩),
        fun s hs t ht he => by
          have := isArcFrom_leftEdge.2.1 ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ he; linarith,
        by dsimp [lBot]; simp [isArcFrom_leftEdge.2.2.1],
        by dsimp [lBot]; unfold leftEdge; norm_num⟩
    have hlTop_arc : IsArcFrom lTop (-1) Complex.I := by
      refine ⟨isArcFrom_leftEdge.1.comp (by fun_prop) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩),
        fun s hs t ht he => by
          have := isArcFrom_leftEdge.2.1 ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ he; linarith,
        by dsimp [lTop]; unfold leftEdge; norm_num,
        by dsimp [lTop]; rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num]; exact isArcFrom_leftEdge.2.2.2⟩
    let rightPlusTop : ℝ → ℂ := fun s => if s ≤ 1 / 2 then rightEdge (2 * s) else lTop (2 - 2 * s)
    have hRPT_arc : IsArcFrom rightPlusTop (-Complex.I) (-1) := by
      refine ⟨?_, ?_, by dsimp [rightPlusTop]; rw [if_pos (by norm_num), mul_zero]; exact isArcFrom_rightEdge.2.2.1,
        by dsimp [rightPlusTop]; rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2), show (2 : ℝ) - 2 * 1 = 0 by norm_num]; exact hlTop_arc.2.2.1⟩
      · have hcov : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
        rw [hcov]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact (isArcFrom_rightEdge.1.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr
            fun s hs => by dsimp [rightPlusTop]; rw [if_pos hs.2]
        · exact (hlTop_arc.1.comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩).congr
            fun s hs => by
              dsimp [rightPlusTop]; rcases eq_or_lt_of_le hs.1 with rfl | hgt
              · rw [if_pos le_rfl]; norm_num; rw [isArcFrom_rightEdge.2.2.2, hlTop_arc.2.2.2]
              · rw [if_neg (not_le.2 hgt)]
      · intro s hs t ht heq
        by_cases hs1 : s ≤ 1 / 2 <;> by_cases ht1 : t ≤ 1 / 2
        · dsimp [rightPlusTop] at heq; rw [if_pos hs1, if_pos ht1] at heq
          have := isArcFrom_rightEdge.2.1 ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ heq; linarith
        · push_neg at ht1; dsimp [rightPlusTop] at heq; rw [if_pos hs1, if_neg (not_le.2 ht1)] at heq
          have h1 := rightEdge_re_im ⟨by linarith [hs.1], by linarith⟩
          have h2 := leftEdge_re_im (show 1 / 2 + (2 - 2 * t) / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ht.2], by linarith⟩)
          dsimp [lTop] at heq; rw [heq] at h1
          have : |2 * (1 / 2 + (2 - 2 * t) / 2) - 1| = 1 := by linarith [h1.2, h2.2]
          have hpos : 0 ≤ 2 * (1 / 2 + (2 - 2 * t) / 2) - 1 := by linarith [ht.2]
          rw [abs_of_nonneg hpos] at this; linarith
        · push_neg at hs1; dsimp [rightPlusTop] at heq; rw [if_neg (not_le.2 hs1), if_pos ht1] at heq
          have h1 := rightEdge_re_im ⟨by linarith [ht.1], by linarith⟩
          have h2 := leftEdge_re_im (show 1 / 2 + (2 - 2 * s) / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hs.2], by linarith⟩)
          dsimp [lTop] at heq; rw [← heq] at h1
          have : |2 * (1 / 2 + (2 - 2 * s) / 2) - 1| = 1 := by linarith [h1.2, h2.2]
          have hpos : 0 ≤ 2 * (1 / 2 + (2 - 2 * s) / 2) - 1 := by linarith [hs.2]
          rw [abs_of_nonneg hpos] at this; linarith
        · push_neg at hs1 ht1; dsimp [rightPlusTop] at heq; rw [if_neg (not_le.2 hs1), if_neg (not_le.2 ht1)] at heq
          have := hlTop_arc.2.1 ⟨by linarith [hs.2], by linarith⟩ ⟨by linarith [ht.2], by linarith⟩ heq; linarith
    have hRPT_eq : arc rightPlusTop = arc rightEdge ∪ arc lTop := by
      ext x; constructor
      · rintro ⟨s, hs, rfl⟩; dsimp [rightPlusTop]; split_ifs with h
        · exact Or.inl ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, rfl⟩
        · exact Or.inr ⟨2 - 2 * s, ⟨by linarith [hs.2], by linarith⟩, rfl⟩
      · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
          dsimp [rightPlusTop]; rw [if_pos (by linarith [hs.2]), mul_div_cancel₀ _ two_ne_zero]
        · refine ⟨1 - s / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
          dsimp [rightPlusTop]; rcases eq_or_lt_of_le hs.2 with rfl | hs1
          · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, if_pos le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
              isArcFrom_rightEdge.2.2.2, hlTop_arc.2.2.2]
          · rw [if_neg (by linarith), show 2 - 2 * (1 - s / 2) = s by ring]
    have hlBot_union_lTop : arc lBot ∪ arc lTop = arc leftEdge := by
      ext x; constructor
      · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · exact ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
        · exact ⟨1 / 2 + s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
      · rintro ⟨s, hs, rfl⟩; by_cases h : s ≤ 1 / 2
        · left; exact ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, by dsimp [lBot]; rw [mul_div_cancel_left₀ _ two_ne_zero]⟩
        · right; exact ⟨2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, by dsimp [lTop]; congr 1; ring⟩
    have hDiam_eq0 : arc rightPlusTop ∪ arc lBot = arc leftEdge ∪ arc rightEdge := by
      rw [hRPT_eq, union_assoc, union_comm (arc lTop) (arc lBot), hlBot_union_lTop, union_comm]
    have hDiam_in0 : jordanIn (arc rightPlusTop ∪ arc lBot) = openDiamond := by
      rw [hDiam_eq0]
      have hJ_d : IsJordanCurve (arc leftEdge ∪ arc rightEdge) :=
        isJordanCurve_arc_union isArcFrom_leftEdge isArcFrom_rightEdge fun z ⟨⟨s, hs, rfl⟩, ⟨t, ht, hwt⟩⟩ => by
          have hre1 := (leftEdge_re_im hs).2; have hre2 := (rightEdge_re_im ht).2
          have him1 := (leftEdge_re_im hs).1; have him2 := (rightEdge_re_im ht).1
          rw [hwt] at hre1 him1
          have h1' : |2 * t - 1| = 1 := by linarith
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 h1' with hp | hn
          · right; have : t = 1 := by linarith; rw [this]; unfold rightEdge; norm_num; ring
          · left; have : t = 0 := by linarith; rw [this]; unfold rightEdge; simp
      have hOutD := closedDiamond_compl_subset_jordanOut hJ_d
        (union_subset (fun _ ⟨s, hs, rfl⟩ => leftEdge_mem_closedDiamond hs)
          (fun _ ⟨s, hs, rfl⟩ => rightEdge_mem_closedDiamond hs))
      refine Subset.antisymm (fun x hx => ?_) ?_
      · have hcd : x ∈ closedDiamond := by
          by_contra hn; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hx (hOutD hn)
        by_contra hn; exact hx.1 (frontier_openDiamond_eq_lr ▸ ⟨hcd, hn⟩)
      · have hpre : IsPreconnected openDiamond := by
          rw [← range_packedC]; exact isPreconnected_univ.image _ continuous_packedC.continuousOn
        obtain ⟨x₀, hx₀⟩ := (JordanSides hJ_d).2.2.2.1
        have hx₀D : x₀ ∈ openDiamond := by
          have hcd : x₀ ∈ closedDiamond := by
            by_contra hn; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hx₀ (hOutD hn)
          by_contra hn; exact hx₀.1 (frontier_openDiamond_eq_lr ▸ ⟨hcd, hn⟩)
        rcases subset_jordanIn_or_subset_jordanOut hJ_d hpre
          (fun x hx hm => (frontier_openDiamond_eq_lr ▸ hm).2 hx) with hin | hout
        · exact hin
        · exact (Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hx₀ (hout hx₀D)).elim
    have hkL0_in_D : arcInt kL0 ⊆ openDiamond := fun x ⟨s, hs, rfl⟩ => by
      obtain ⟨z, _, hz⟩ := (Ku 0 h0_Ea).lower_sub ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
      exact hz ▸ packedC_mem_openDiamond z
    have hsplit1 := jordanIn_diff_arc hRPT_arc hlBot_arc hkL0_arc
      (by rintro x ⟨h1', ⟨t, ht, rfl⟩⟩; rw [hRPT_eq] at h1'
          rcases h1' with ⟨s, hs, hseq⟩ | ⟨s, hs, hseq⟩
          · have hre1 := (rightEdge_re_im hs).2; have hre2 := (leftEdge_re_im ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
            have him1 := (rightEdge_re_im hs).1; have him2 := (leftEdge_re_im ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
            dsimp [lBot] at hseq; rw [hseq] at hre1 him1
            have : |2 * (t / 2) - 1| = 1 := by linarith
            have hneg : 2 * (t / 2) - 1 ≤ 0 := by linarith [ht.2]
            rw [abs_of_nonpos hneg] at this; left; have : t = 0 := by linarith
            rw [this]; exact hlBot_arc.2.2.1
          · have := isArcFrom_leftEdge.2.1 (show 1 / 2 + s / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hs.1], by linarith [hs.2]⟩)
              ⟨by linarith [ht.1], by linarith [ht.2]⟩ hseq
            right; have : t = 1 := by linarith; rw [this]; exact hlBot_arc.2.2.2)
      (by rintro x ⟨h1', ⟨t, ht, rfl⟩⟩
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact Or.inl hkL0_arc.2.2.1
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · exact Or.inr hkL0_arc.2.2.2
            · exfalso; rw [hRPT_eq] at h1'
              rcases h1' with ⟨s, hs, hseq⟩ | ⟨s, hs, hseq⟩
              · exact rightEdge_notMem_openDiamond hs (hseq ▸ hkL0_in_D ⟨t, ⟨ht0, ht1⟩, rfl⟩)
              · exact leftEdge_notMem_openDiamond ⟨by linarith [hs.1], by linarith [hs.2]⟩
                  (hseq ▸ hkL0_in_D ⟨t, ⟨ht0, ht1⟩, rfl⟩))
      (by rintro x ⟨⟨s, hs, rfl⟩, ⟨t, ht, hteq⟩⟩
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact Or.inl (hteq.symm.trans hkL0_arc.2.2.1)
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · exact Or.inr (hteq.symm.trans hkL0_arc.2.2.2)
            · exact (leftEdge_notMem_openDiamond ⟨by linarith [hs.1], by linarith [hs.2]⟩
                (hteq.symm ▸ hkL0_in_D ⟨t, ⟨ht0, ht1⟩, rfl⟩)).elim)
      (hDiam_in0.symm ▸ hkL0_in_D)
    rw [hDiam_in0] at hsplit1
    have hlBot_kL0_sub : arc lBot ∪ arc kL0 ⊆ closure (jordanIn (lowerCurve a)) := by
      rw [InteractingSLE.WangWu.closure_jordanIn (isJordanCurve_lowerCurve ha), jordanIn_lowerCurve ha]
      rintro x (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · right; right; refine ⟨(1 - s) / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
        dsimp [lBot]; unfold leftEdge botEdge
        rw [if_pos (by linarith [hs.2]), if_pos (by linarith [hs.1])]; push_cast; ring
      · rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · right; rw [hkL0_arc.2.2.1]; exact Or.inr ⟨1 / 2, by norm_num, by unfold botEdge; norm_num⟩
        · rcases eq_or_lt_of_le hs.2 with rfl | hs1
          · right; rw [hkL0_arc.2.2.2]; exact Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, packedRun_zero a⟩
          · left; exact (Ku 0 h0_Ea).lower_sub ⟨s / 2, ⟨by linarith, by linarith⟩, rfl⟩
    have hnot_lBot : packedC z₀ ∉ jordanIn (arc lBot ∪ arc kL0) := by
      intro hm
      have hOut_lB : jordanOut (lowerCurve a) ⊆ jordanOut (arc lBot ∪ arc kL0) :=
        subset_jordanOut_of_not_isBounded (InteractingSLE.WangWu.isPreconnected_jordanOut (isJordanCurve_lowerCurve ha))
          (fun y hy hmem =>
            Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
              (mem_closure_iff.1 (hlBot_kL0_sub hmem) _ (JordanSides (isJordanCurve_lowerCurve ha)).2.2.2.2.1 hy |>.choose_spec.2)
              (mem_closure_iff.1 (hlBot_kL0_sub hmem) _ (JordanSides (isJordanCurve_lowerCurve ha)).2.2.2.2.1 hy |>.choose_spec.1))
          (JordanSides (isJordanCurve_lowerCurve ha)).2.2.2.2.2.2.1
      have hw_out_low : packedC z₀ ∈ jordanOut (lowerCurve a) := by
        refine mem_jordanOut_of_not_mem_jordanIn ?_ (by
          rw [jordanIn_lowerCurve ha]; rintro ⟨z, hzD, hzEq⟩
          exact Set.disjoint_left.1 ha.sides'.2.2.1 hz₀u (packedC_injective hzEq ▸ hzD))
        rintro (hrun | ⟨s, hs, hbot⟩)
        · rw [packedRun_image_Icc] at hrun
          rcases hrun with h1' | h2' | ⟨z, hz, hzEq⟩
          · exact neg_one_notMem_openDiamond (h1' ▸ hwD)
          · exact one_notMem_openDiamond (h2' ▸ hwD)
          · exact (ha.sides'.2.2.2.1 ▸ Or.inl hz₀u : z₀ ∉ range a) (packedC_injective hzEq ▸ hz)
        · exact botEdge_notMem_openDiamond hs (hbot.symm ▸ hwD)
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hm (hOut_lB hw_out_low)
    have hw_in_top : packedC z₀ ∈ jordanIn (arc rightPlusTop ∪ arc kL0) := by
      have hm : packedC z₀ ∈ openDiamond \ arc kL0 := ⟨hwD, fun ⟨s, hs, hseq⟩ =>
        hnot_K 0 h0_Ea ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hseq⟩⟩
      rw [hsplit1] at hm; exact hm.resolve_right hnot_lBot
    let kL0PlusRight : ℝ → ℂ := fun s => if s ≤ 1 / 2 then kL0 (1 - 2 * s) else rightEdge (2 * s - 1)
    have hkLR_arc : IsArcFrom kL0PlusRight (-1) Complex.I := by
      refine ⟨?_, ?_, by dsimp [kL0PlusRight]; rw [if_pos (by norm_num)]; norm_num; exact hkL0_arc.2.2.2,
        by dsimp [kL0PlusRight]; rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2), show (2 : ℝ) * 1 - 1 = 1 by norm_num]; exact isArcFrom_rightEdge.2.2.2⟩
      · have hcov : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
        rw [hcov]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact (hkL0_arc.1.comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩).congr
            fun s hs => by dsimp [kL0PlusRight]; rw [if_pos hs.2]
        · exact (isArcFrom_rightEdge.1.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr
            fun s hs => by
              dsimp [kL0PlusRight]; rcases eq_or_lt_of_le hs.1 with rfl | hgt
              · rw [if_pos le_rfl]; norm_num; rw [hkL0_arc.2.2.1, isArcFrom_rightEdge.2.2.1]
              · rw [if_neg (not_le.2 hgt)]
      · intro s hs t ht heq
        by_cases hs1 : s ≤ 1 / 2 <;> by_cases ht1 : t ≤ 1 / 2
        · dsimp [kL0PlusRight] at heq; rw [if_pos hs1, if_pos ht1] at heq
          have := hkL0_arc.2.1 ⟨by linarith, by linarith [hs.1]⟩ ⟨by linarith, by linarith [ht.1]⟩ heq; linarith
        · push_neg at ht1; exfalso; dsimp [kL0PlusRight] at heq; rw [if_pos hs1, if_neg (not_le.2 ht1)] at heq
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · norm_num [hkL0_arc.2.2.2] at heq
            have hre := (rightEdge_re_im ⟨by linarith, by linarith [ht.2]⟩).2; rw [← heq] at hre; simp at hre
            have : |2 * (2 * t - 1) - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith [ht.2]⟩; linarith
          · rcases eq_or_lt_of_le hs1 with hslt | rfl
            · exact rightEdge_notMem_openDiamond ⟨by linarith, by linarith [ht.2]⟩
                (heq ▸ hkL0_in_D ⟨1 - 2 * s, ⟨by linarith, by linarith⟩, rfl⟩)
            · norm_num [hkL0_arc.2.2.1] at heq
              have := isArcFrom_rightEdge.2.1 ⟨le_rfl, zero_le_one⟩ ⟨by linarith, by linarith [ht.2]⟩ (isArcFrom_rightEdge.2.2.1.trans heq)
              linarith
        · push_neg at hs1; exfalso; dsimp [kL0PlusRight] at heq; rw [if_neg (not_le.2 hs1), if_pos ht1] at heq
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · norm_num [hkL0_arc.2.2.2] at heq
            have hre := (rightEdge_re_im ⟨by linarith, by linarith [hs.2]⟩).2; rw [heq] at hre; simp at hre
            have : |2 * (2 * s - 1) - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith [hs.2]⟩; linarith
          · rcases eq_or_lt_of_le ht1 with htlt | rfl
            · exact rightEdge_notMem_openDiamond ⟨by linarith, by linarith [hs.2]⟩
                (heq.symm ▸ hkL0_in_D ⟨1 - 2 * t, ⟨by linarith, by linarith⟩, rfl⟩)
            · norm_num [hkL0_arc.2.2.1] at heq
              have := isArcFrom_rightEdge.2.1 ⟨by linarith, by linarith [hs.2]⟩ ⟨le_rfl, zero_le_one⟩ (heq.trans isArcFrom_rightEdge.2.2.1.symm)
              linarith
        · push_neg at hs1 ht1; dsimp [kL0PlusRight] at heq; rw [if_neg (not_le.2 hs1), if_neg (not_le.2 ht1)] at heq
          have := isArcFrom_rightEdge.2.1 ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith [ht.2]⟩ heq; linarith
    have hkLR_eq : arc kL0PlusRight = arc kL0 ∪ arc rightEdge := by
      ext x; constructor
      · rintro ⟨s, hs, rfl⟩; dsimp [kL0PlusRight]; split_ifs with h
        · exact Or.inl ⟨1 - 2 * s, ⟨by linarith, by linarith [hs.1]⟩, rfl⟩
        · exact Or.inr ⟨2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, rfl⟩
      · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · refine ⟨(1 - s) / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
          dsimp [kL0PlusRight]; rw [if_pos (by linarith [hs.1]), show 1 - 2 * ((1 - s) / 2) = s by ring]
        · refine ⟨(1 + s) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
          dsimp [kL0PlusRight]; rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · rw [show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, if_pos le_rfl, show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num,
              hkL0_arc.2.2.1, isArcFrom_rightEdge.2.2.1]
          · rw [if_neg (by linarith), show 2 * ((1 + s) / 2) - 1 = s by ring]
    have hcurve_eq2 : arc kL0PlusRight ∪ arc lTop = arc rightPlusTop ∪ arc kL0 := by
      rw [hkLR_eq, hRPT_eq]; ext x; tauto
    have hkU0_in_top : arcInt kU0 ⊆ jordanIn (arc kL0PlusRight ∪ arc lTop) := by
      rw [hcurve_eq2]
      rintro x ⟨s, hs, rfl⟩
      have hx_up : kU0 s ∈ packedC '' upSet c :=
        (Ku 0 h0_Ea).upper_sub ⟨1 / 2 + s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
      have hx_D : kU0 s ∈ openDiamond := by obtain ⟨z, _, hz⟩ := hx_up; exact hz ▸ packedC_mem_openDiamond z
      have hx_not_kL0 : kU0 s ∉ arc kL0 := fun ⟨t, ht, hteq⟩ => by
        have := (Ku 0 h0_Ea).arc_k.2.1 ⟨by linarith [ht.1], by linarith [ht.2]⟩
          ⟨by linarith [hs.1], by linarith [hs.2]⟩ hteq; linarith [hs.1, ht.2]
      have hx_mem : kU0 s ∈ openDiamond \ arc kL0 := ⟨hx_D, hx_not_kL0⟩
      rw [hsplit1] at hx_mem
      refine hx_mem.resolve_right fun hm => ?_
      have hOut_lB : jordanOut (lowerCurve a) ⊆ jordanOut (arc lBot ∪ arc kL0) :=
        subset_jordanOut_of_not_isBounded (InteractingSLE.WangWu.isPreconnected_jordanOut (isJordanCurve_lowerCurve ha))
          (fun y hy hmem =>
            Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
              (mem_closure_iff.1 (hlBot_kL0_sub hmem) _ (JordanSides (isJordanCurve_lowerCurve ha)).2.2.2.2.1 hy |>.choose_spec.2)
              (mem_closure_iff.1 (hlBot_kL0_sub hmem) _ (JordanSides (isJordanCurve_lowerCurve ha)).2.2.2.2.1 hy |>.choose_spec.1))
          (JordanSides (isJordanCurve_lowerCurve ha)).2.2.2.2.2.2.1
      have hx_out_low : kU0 s ∈ jordanOut (lowerCurve a) := by
        obtain ⟨z, hzU, hzEq⟩ := hx_up
        refine mem_jordanOut_of_not_mem_jordanIn ?_ (by
          rw [jordanIn_lowerCurve ha]; rintro ⟨z', hzD, hz'Eq⟩
          exact Set.disjoint_left.1 hord.1 hzD (packedC_injective (hz'Eq.trans hzEq.symm) ▸ hzU))
        rintro (hrun | ⟨r, hr, hbot⟩)
        · rw [packedRun_image_Icc] at hrun
          rcases hrun with h1' | h2' | ⟨z', hz', hz'Eq⟩
          · exact neg_one_notMem_openDiamond (h1' ▸ hx_D)
          · exact one_notMem_openDiamond (h2' ▸ hx_D)
          · exact hc.sides'.2.2.1.closure_right.le_bot ⟨hzU, hord.2.2.1 (packedC_injective (hzEq.trans hz'Eq.symm) ▸ hz')⟩
        · exact botEdge_notMem_openDiamond hr (hbot.symm ▸ hx_D)
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hm (hOut_lB hx_out_low)
    have hsplit2 := jordanIn_diff_arc hkLR_arc hlTop_arc hkU0_arc
      (by rintro x ⟨h1', ⟨t, ht, rfl⟩⟩; rw [hkLR_eq] at h1'
          rcases h1' with ⟨s, hs, hseq⟩ | ⟨s, hs, hseq⟩
          · rcases eq_or_lt_of_le hs.1 with rfl | hs0
            · rw [hkL0_arc.2.2.1] at hseq
              have him := (leftEdge_re_im ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
              dsimp [lTop] at hseq; rw [← hseq] at him; simp at him; linarith [ht.1]
            · rcases eq_or_lt_of_le hs.2 with rfl | hs1
              · left; rw [← hseq, hkL0_arc.2.2.2]
              · exact (leftEdge_notMem_openDiamond ⟨by linarith [ht.1], by linarith [ht.2]⟩
                  (hseq ▸ hkL0_in_D ⟨s, ⟨hs0, hs1⟩, rfl⟩)).elim
          · have hre1 := (rightEdge_re_im hs).2; have hre2 := (leftEdge_re_im ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
            have him1 := (rightEdge_re_im hs).1; have him2 := (leftEdge_re_im ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
            dsimp [lTop] at hseq; rw [hseq] at hre1 him1
            have : |2 * (1 / 2 + t / 2) - 1| = 1 := by linarith
            have hpos : 0 ≤ 2 * (1 / 2 + t / 2) - 1 := by linarith [ht.1]
            rw [abs_of_nonneg hpos] at this; right; have : t = 1 := by linarith; rw [this]; exact hlTop_arc.2.2.2)
      (by rintro x ⟨h1', ⟨t, ht, rfl⟩⟩
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact Or.inl hkU0_arc.2.2.1
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · exact Or.inr hkU0_arc.2.2.2
            · exfalso; rw [hkLR_eq] at h1'
              obtain ⟨z, _, hz⟩ := (Ku 0 h0_Ea).upper_sub ⟨1 / 2 + t / 2, ⟨by linarith, by linarith⟩, rfl⟩
              rcases h1' with ⟨s, hs, hseq⟩ | ⟨s, hs, hseq⟩
              · have := (Ku 0 h0_Ea).arc_k.2.1 ⟨by linarith [hs.1], by linarith [hs.2]⟩
                  ⟨by linarith, by linarith⟩ hseq; linarith [hs.2]
              · exact rightEdge_notMem_openDiamond hs (hseq ▸ hz ▸ packedC_mem_openDiamond z))
      (by rintro x ⟨⟨s, hs, rfl⟩, ⟨t, ht, hteq⟩⟩
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact Or.inl (hteq.symm.trans hkU0_arc.2.2.1)
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · exact Or.inr (hteq.symm.trans hkU0_arc.2.2.2)
            · exfalso
              obtain ⟨z, _, hz⟩ := (Ku 0 h0_Ea).upper_sub ⟨1 / 2 + t / 2, ⟨by linarith, by linarith⟩, rfl⟩
              exact leftEdge_notMem_openDiamond ⟨by linarith [hs.1], by linarith [hs.2]⟩
                (hteq.symm ▸ hz ▸ packedC_mem_openDiamond z))
      hkU0_in_top
    have hw_not_kU0 : packedC z₀ ∉ arc kU0 := fun ⟨s, hs, hseq⟩ =>
      hnot_K 0 h0_Ea ⟨1 / 2 + s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hseq⟩
    have hw_split2 : packedC z₀ ∈ jordanIn (arc kL0PlusRight ∪ arc kU0) ∪ jordanIn (arc lTop ∪ arc kU0) :=
      hsplit2 ▸ ⟨hcurve_eq2.symm ▸ hw_in_top, hw_not_kU0⟩
    have hcurve_R0 : arc kL0PlusRight ∪ arc kU0 = (Ku 0 h0_Ea).rightCurve := by
      rw [hkLR_eq]
      have hk_un : arc kL0 ∪ arc kU0 = arc (Ku 0 h0_Ea).k := by
        ext x; constructor
        · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
          · exact ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
          · exact ⟨1 / 2 + s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
        · rintro ⟨s, hs, rfl⟩; by_cases h : s ≤ 1 / 2
          · left; exact ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, by dsimp [kL0]; rw [mul_div_cancel_left₀ _ two_ne_zero]⟩
          · right; exact ⟨2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, by dsimp [kU0]; congr 1; ring⟩
      unfold VerticalCrosscut.rightCurve
      rw [← hk_un]; ext x; tauto
    rw [hcurve_R0] at hw_split2
    rcases hw_split2 with hR | hL
    · exact hnot hR
    · have hlTop_kU0_sub : arc lTop ∪ arc kU0 ⊆ closure (jordanIn (upperCurve c)) := by
        rw [InteractingSLE.WangWu.closure_jordanIn (isJordanCurve_upperCurve hc), jordanIn_upperCurve hc]
        rintro x (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · right; right; refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
          dsimp [lTop]; unfold leftEdge topEdge
          rw [if_neg (by linarith [hs.1] : ¬ (1 / 2 + s / 2 ≤ 1 / 2)),
            if_pos (by linarith [hs.2] : s / 2 ≤ 1 / 2)]; push_cast; ring
        · rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · right; rw [hkU0_arc.2.2.1]; exact Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, packedRun_zero c⟩
          · rcases eq_or_lt_of_le hs.2 with rfl | hs1
            · right; rw [hkU0_arc.2.2.2]; exact Or.inr ⟨1 / 2, by norm_num, by unfold topEdge; norm_num⟩
            · left; exact (Ku 0 h0_Ea).upper_sub ⟨1 / 2 + s / 2, ⟨by linarith, by linarith⟩, rfl⟩
      have hOut_lT : jordanOut (upperCurve c) ⊆ jordanOut (arc lTop ∪ arc kU0) :=
        subset_jordanOut_of_not_isBounded (InteractingSLE.WangWu.isPreconnected_jordanOut (isJordanCurve_upperCurve hc))
          (fun y hy hmem =>
            Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
              (mem_closure_iff.1 (hlTop_kU0_sub hmem) _ (JordanSides (isJordanCurve_upperCurve hc)).2.2.2.2.1 hy |>.choose_spec.2)
              (mem_closure_iff.1 (hlTop_kU0_sub hmem) _ (JordanSides (isJordanCurve_upperCurve hc)).2.2.2.2.1 hy |>.choose_spec.1))
          (JordanSides (isJordanCurve_upperCurve hc)).2.2.2.2.2.2.1
      have hw_out_up : packedC z₀ ∈ jordanOut (upperCurve c) := by
        refine mem_jordanOut_of_not_mem_jordanIn ?_ (by
          rw [jordanIn_upperCurve hc]; rintro ⟨z, hzU, hzEq⟩
          exact Set.disjoint_left.1 hc.sides'.2.2.1 (packedC_injective hzEq ▸ hzU) hz₀d)
        rintro (hrun | ⟨s, hs, htop⟩)
        · rw [packedRun_image_Icc] at hrun
          rcases hrun with h1' | h2' | ⟨z, hz, hzEq⟩
          · exact neg_one_notMem_openDiamond (h1' ▸ hwD)
          · exact one_notMem_openDiamond (h2' ▸ hwD)
          · exact (hc.sides'.2.2.2.1 ▸ Or.inr hz₀d : z₀ ∉ range c) (packedC_injective hzEq ▸ hz)
        · exact topEdge_notMem_openDiamond hs (htop.symm ▸ hwD)
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hL (hOut_lT hw_out_up)
  -- Helper: if `u ∈ S_L` (any `u ∈ E_a`, including `u = 1`!), then `u ∉ closure S_R` (via uniform continuity `hK_uc` + compact chord in `(Ku u).leftHalf ∪ {-1}`)!
  have hSR_closed : IsClosed S_R := by
    rw [← closure_subset_iff_isClosed]
    intro u hu
    have huE : u ∈ E_a := hEa_cl.closure_subset (closure_mono (fun _ h => h.1) hu)
    rcases hpart u huE with hR | hL
    · exact hR
    · exfalso
      have hJL_u : IsJordanCurve (Ku u huE).leftCurve ∧ packedC z₀ ∈ (Ku u huE).leftHalf := by
        rcases hL.2 with rfl | ⟨h, hmemL⟩
        · exact hK1_left_jordan
        · have hp_o : packedRun a u ∈ openDiamond := by rw [packedRun_Ioo a h.2]; exact packedC_mem_openDiamond _
          exact ⟨(Ku u huE).isJordan_left hp_o, hmemL⟩
      have hu_pos : 0 < u := by
        rcases hL.2 with rfl | ⟨h, _⟩
        · exact zero_lt_one
        · exact h.2.1
      have hJL := hJL_u.1
      have hmemL := hJL_u.2
      obtain ⟨φ, hφc, _, _, _, hφb, hφs⟩ := schoenflies_disc hJL
        ((InteractingSLE.WangWu.jordanIn_subset_compl _) hmemL) (InteractingSLE.WangWu.isBounded_jordanIn hJL)
      have hcc : connectedComponentIn (Ku u huE).leftCurveᶜ (packedC z₀) = (Ku u huE).leftHalf :=
        InteractingSLE.WangWu.connectedComponentIn_eq_jordanIn hJL
          ((InteractingSLE.WangWu.jordanIn_subset_compl _) hmemL) (InteractingSLE.WangWu.isBounded_jordanIn hJL)
      rw [hcc] at hφb
      obtain ⟨q0, hq0, hφq0⟩ : packedC z₀ ∈ φ '' ball 0 1 := hφb ▸ hmemL
      have hn1_L : (-1 : ℂ) ∈ (Ku u huE).leftCurve := Or.inr ⟨1 / 2, by norm_num, by unfold leftEdge; norm_num⟩
      obtain ⟨q1, hq1, hφq1⟩ : (-1 : ℂ) ∈ φ '' sphere 0 1 := hφs ▸ hn1_L
      let γ : ℝ → ℂ := fun t => φ (((1 - t : ℝ) : ℂ) * q0 + (t : ℂ) * q1)
      have hγ_cl : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * q0 + (t : ℂ) * q1 ∈ closedBall (0 : ℂ) 1 := fun t ht => by
        have : ((1 - t : ℝ) : ℂ) * q0 + (t : ℂ) * q1 = (1 - t) • q0 + t • q1 := by simp [Complex.real_smul]
        rw [this]
        exact convex_closedBall (0 : ℂ) 1 (ball_subset_closedBall hq0) (sphere_subset_closedBall hq1)
          (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
      have hγ_ball : ∀ t ∈ Ico (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * q0 + (t : ℂ) * q1 ∈ ball (0 : ℂ) 1 := fun t ht => by
        rw [mem_ball, dist_zero_right]
        have hq0n : ‖q0‖ < 1 := by simpa [mem_ball] using hq0
        have hq1n : ‖q1‖ = 1 := mem_sphere_zero_iff_norm.1 hq1
        calc ‖((1 - t : ℝ) : ℂ) * q0 + (t : ℂ) * q1‖
            ≤ ‖((1 - t : ℝ) : ℂ) * q0‖ + ‖(t : ℂ) * q1‖ := norm_add_le _ _
          _ = (1 - t) * ‖q0‖ + t * 1 := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2.le), abs_of_nonneg ht.1, hq1n]
          _ < (1 - t) * 1 + t * 1 := by nlinarith [ht.2]
          _ = 1 := by ring
      have hγ_cont : ContinuousOn γ (Icc 0 1) := hφc.comp (by fun_prop) hγ_cl
      have hγ_comp : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hγ_cont
      have hK_comp : IsCompact (arc (Ku u huE).k) := isCompact_Icc.image_of_continuousOn (Ku u huE).arc_k.1
      have hγ_disj_K : Disjoint (γ '' Icc 0 1) (arc (Ku u huE).k) := by
        rw [Set.disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ hxK
        rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · have hγ1 : γ 1 = -1 := by dsimp [γ]; simp [hφq1]
          rw [hγ1] at hxK
          obtain ⟨r, hr, hreq⟩ := hxK
          rcases lt_trichotomy r (1 / 2) with hlt | rfl | hgt
          · rcases eq_or_lt_of_le hr.1 with rfl | hr0
            · rw [(Ku u huE).arc_k.2.2.1] at hreq; have := congrArg Complex.re hreq; norm_num at this
            · obtain ⟨z, _, hz⟩ := (Ku u huE).lower_sub ⟨r, ⟨hr0, hlt⟩, rfl⟩
              exact neg_one_notMem_openDiamond ((hreq.symm.trans hz.symm) ▸ packedC_mem_openDiamond z)
          · rw [(Ku u huE).p_eq] at hreq
            have : u = 0 := packedRun_injOn ha.inj huE.1 ⟨le_rfl, zero_le_one⟩ (hreq.trans (packedRun_zero a).symm)
            exact hu_pos.ne' this
          · rcases eq_or_lt_of_le hr.2 with rfl | hr1
            · rw [(Ku u huE).arc_k.2.2.2] at hreq; have := congrArg Complex.re hreq; norm_num at this
            · obtain ⟨z, _, hz⟩ := (Ku u huE).upper_sub ⟨r, ⟨hgt, hr1⟩, rfl⟩
              exact neg_one_notMem_openDiamond ((hreq.symm.trans hz.symm) ▸ packedC_mem_openDiamond z)
        · have hmem : γ t ∈ (Ku u huE).leftHalf := hφb ▸ mem_image_of_mem φ (hγ_ball t ⟨ht.1, ht1⟩)
          exact hmem.1 (Or.inl hxK)
      obtain ⟨ε, hε, hsep⟩ : ∃ ε > 0, ∀ x ∈ γ '' Icc 0 1, ∀ y ∈ arc (Ku u huE).k, ε ≤ dist x y := by
        have hne1 : (γ '' Icc 0 1).Nonempty := ⟨γ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
        have hne2 : (arc (Ku u huE).k).Nonempty := ⟨(Ku u huE).k 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
        obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmin⟩ := (hγ_comp.prod hK_comp).exists_isMinOn (hne1.prod hne2) continuous_dist.continuousOn
        exact ⟨dist x y, dist_pos.2 fun hxy => Set.disjoint_left.1 hγ_disj_K hx (hxy ▸ hy),
          fun x' hx' y' hy' => hmin ⟨hx', hy'⟩⟩
      obtain ⟨δ, hδ, hδ_uc⟩ := hK_uc huE.2 hε
      obtain ⟨η, hη, hη_cont⟩ := Metric.continuousWithinAt_iff.1 (packedRun_continuousOn ha u huE.1) δ hδ
      obtain ⟨u', hu'_SR, hu'_ball⟩ := Metric.mem_closure_iff.1 hu (min η u) (lt_min hη hu_pos)
      have hu'_pos : 0 < u' := by
        rw [Real.dist_eq, abs_lt] at hu'_ball
        have := hu'_ball.2.trans_le (min_le_right _ _); linarith
      have hu'_lt1 : u' < 1 := lt_of_le_of_ne hu'_SR.1.1.2 fun h1 =>
        Set.disjoint_left.1 hdisj_SR_SL hu'_SR ⟨hu'_SR.1, Or.inl h1⟩
      have hu'_oo : u' ∈ Ioo (0 : ℝ) 1 := ⟨hu'_pos, hu'_lt1⟩
      have hp'_o : packedRun a u' ∈ openDiamond := by rw [packedRun_Ioo a hu'_oo]; exact packedC_mem_openDiamond _
      have hdist_p : dist (packedRun a u') (packedRun a u) < δ :=
        hη_cont hu'_SR.1.1 (by rw [dist_comm]; exact hu'_ball.trans_le (min_le_left _ _))
      have hγ_miss_K' : Disjoint (γ '' Icc 0 1) (arc (Ku u' hu'_SR.1).k) := by
        rw [Set.disjoint_left]
        rintro x hx ⟨r, hr, rfl⟩
        have h1 := hsep x hx ((Ku u huE).k r) ⟨r, hr, rfl⟩
        have h2 := hδ_uc hu'_SR.1.2 hdist_p r hr
        linarith
      -- Also `γ '' Ico 0 1 ⊆ openDiamond` (since `Ku u huE.leftHalf ⊆ openDiamond`!):
      have hL_u_openD : (Ku u huE).leftHalf ⊆ openDiamond := by
        have hsubCD_u : (Ku u huE).leftCurve ⊆ closedDiamond :=
          union_subset (by
            rintro _ ⟨r, hr, rfl⟩
            rcases lt_trichotomy r (1 / 2) with hlt | rfl | hgt
            · rcases eq_or_lt_of_le hr.1 with rfl | hr0
              · rw [(Ku u huE).arc_k.2.2.1]; exact ⟨by norm_num, by norm_num⟩
              · obtain ⟨z, _, hz⟩ := (Ku u huE).lower_sub ⟨r, ⟨hr0, hlt⟩, rfl⟩
                have hd := packedC_mem_openDiamond z; rw [← hz]; exact ⟨hd.1.le, hd.2.le⟩
            · rw [(Ku u huE).p_eq]; exact packedRun_mem_closedDiamond huE.1
            · rcases eq_or_lt_of_le hr.2 with rfl | hr1
              · rw [(Ku u huE).arc_k.2.2.2]; exact ⟨by norm_num, by norm_num⟩
              · obtain ⟨z, _, hz⟩ := (Ku u huE).upper_sub ⟨r, ⟨hgt, hr1⟩, rfl⟩
                have hd := packedC_mem_openDiamond z; rw [← hz]; exact ⟨hd.1.le, hd.2.le⟩)
            (fun _ ⟨r, hr, rfl⟩ => leftEdge_mem_closedDiamond hr)
        have hOut_u := closedDiamond_compl_subset_jordanOut hJL hsubCD_u
        intro x hx
        have hcd : x ∈ closedDiamond := by
          by_contra hn; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hx (hOut_u hn)
        by_contra hn
        rcases frontier_openDiamond_eq_lr ▸ ⟨hcd, hn⟩ with hle | ⟨r, hr, rfl⟩
        · exact hx.1 (Or.inr hle)
        · have hopenJ : IsOpen (Ku u huE).leftHalf := InteractingSLE.WangWu.isOpen_jordanIn hJL
          obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopenJ (rightEdge r) hx
          have hmem_out : rightEdge r + ((ρ / 2 : ℝ) : ℂ) ∈ closedDiamondᶜ := by
            intro hcd2
            obtain ⟨him, hre⟩ := rightEdge_re_im hr
            have h1 := hcd2.2; simp [hre, him, abs_of_nonneg (by linarith [abs_nonneg (2 * r - 1),
              (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩ : |2 * r - 1| ≤ 1)] : 0 ≤ 1 - |2 * r - 1| + ρ / 2)] at h1
            linarith
          have hmem_in : rightEdge r + ((ρ / 2 : ℝ) : ℂ) ∈ (Ku u huE).leftHalf := hball (by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]; linarith)
          exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hmem_in (hOut_u hmem_out)
      have hγ_in_LR : γ '' Ico 0 1 ⊆ (Ku u' hu'_SR.1).leftHalf ∪ (Ku u' hu'_SR.1).rightHalf := by
        rintro _ ⟨t, ht, rfl⟩
        rw [((Ku u' hu'_SR.1).split_openDiamond hp'_o).2.2.2]
        exact ⟨hL_u_openD (hφb ▸ mem_image_of_mem φ (hγ_ball t ht)),
          fun hm => Set.disjoint_left.1 hγ_miss_K' ⟨t, Ico_subset_Icc_self ht, rfl⟩ hm⟩
      have hJR' := (Ku u' hu'_SR.1).isJordan_right hp'_o
      have hn1_outR' : (-1 : ℂ) ∈ jordanOut (Ku u' hu'_SR.1).rightCurve := by
        have hsubR' : (Ku u' hu'_SR.1).rightCurve ⊆ closedDiamond :=
          union_subset (by
            rintro _ ⟨r, hr, rfl⟩
            rcases eq_or_lt_of_le hr.1 with rfl | hr0
            · rw [(Ku u' hu'_SR.1).arc_k.2.2.1]; exact ⟨by norm_num, by norm_num⟩
            · rcases eq_or_lt_of_le hr.2 with rfl | hr1
              · rw [(Ku u' hu'_SR.1).arc_k.2.2.2]; exact ⟨by norm_num, by norm_num⟩
              · have hm := (Ku u' hu'_SR.1).arcInt_subset_openDiamond hp'_o ⟨r, ⟨hr0, hr1⟩, rfl⟩; exact ⟨hm.1.le, hm.2.le⟩)
            (fun _ ⟨r, hr, rfl⟩ => rightEdge_mem_closedDiamond hr)
        have hOutR' := closedDiamond_compl_subset_jordanOut hJR' hsubR'
        have hn1_not : (-1 : ℂ) ∉ (Ku u' hu'_SR.1).rightCurve := by
          rintro (⟨r, hr, hr1⟩ | ⟨r, hr, hr1⟩)
          · rcases eq_or_lt_of_le hr.1 with rfl | hr0
            · rw [(Ku u' hu'_SR.1).arc_k.2.2.1] at hr1; have := congrArg Complex.re hr1; norm_num at this
            · rcases eq_or_lt_of_le hr.2 with rfl | hr2
              · rw [(Ku u' hu'_SR.1).arc_k.2.2.2] at hr1; have := congrArg Complex.re hr1; norm_num at this
              · exact neg_one_notMem_openDiamond (hr1 ▸ (Ku u' hu'_SR.1).arcInt_subset_openDiamond hp'_o ⟨r, ⟨hr0, hr2⟩, rfl⟩)
          · have hre := (rightEdge_re_im hr).2; rw [hr1] at hre; simp at hre
            have : |2 * r - 1| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩; linarith
        have hray : ((fun t : ℝ => -((1 + t : ℝ) : ℂ)) '' Ici 0) ⊆ (Ku u' hu'_SR.1).rightCurveᶜ := by
          rintro _ ⟨t, ht, rfl⟩ hm
          rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | ht0
          · simp at hm; exact hn1_not hm
          · have := (hsubR' hm).1; simp [abs_of_pos (by linarith : 0 < 1 + t)] at this; linarith
        rcases subset_jordanIn_or_subset_jordanOut hJR' (isPreconnected_Ici.image _ (by fun_prop)) hray with hin | hout
        · exfalso; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
            (hin ⟨1, by norm_num, by push_cast; ring⟩) (hOutR' fun hm => by have := hm.1; norm_num at this)
        · exact hout ⟨0, le_rfl, by simp⟩
      have hlim1 : Tendsto γ (𝓝[<] 1) (𝓝 (-1)) := by
        have h1 := ((hγ_cont 1 ⟨zero_le_one, le_rfl⟩).mono_left
          (nhdsWithin_mono 1 (Ioo_subset_Icc_self : Ioo (0 : ℝ) 1 ⊆ Icc 0 1))).mono_left
          (nhdsWithin_le_nhdsWithin_of_mem (Ioo_mem_nhdsLT zero_lt_one))
        have hγ1 : γ 1 = -1 := by dsimp [γ]; simp [hφq1]
        rwa [hγ1] at h1
      obtain ⟨t₀, ht₀_oo, ht₀_out⟩ := ((Ioo_mem_nhdsLT zero_lt_one).and
        (hlim1.eventually ((JordanSides hJR').2.2.2.2.1.mem_nhds hn1_outR'))).exists
      have ht₀_L' : γ t₀ ∈ (Ku u' hu'_SR.1).leftHalf :=
        (hγ_in_LR ⟨t₀, ⟨ht₀_oo.1.le, ht₀_oo.2⟩, rfl⟩).resolve_right fun hR =>
          Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hR ht₀_out
      have hγ_L' := (isPreconnected_Ico.image γ (hγ_cont.mono Ico_subset_Icc_self)).subset_left_of_subset_union
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u' hu'_SR.1).isJordan_left hp'_o))
        (InteractingSLE.WangWu.isOpen_jordanIn hJR')
        ((Ku u' hu'_SR.1).split_openDiamond hp'_o).2.2.1 hγ_in_LR
        ⟨γ t₀, ⟨t₀, ⟨ht₀_oo.1.le, ht₀_oo.2⟩, rfl⟩, ht₀_L'⟩
      have hw_L' : packedC z₀ ∈ (Ku u' hu'_SR.1).leftHalf := by
        have hγ0 : γ 0 = packedC z₀ := by dsimp [γ]; simp [hφq0]
        exact hγ0 ▸ hγ_L' ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
      exact Set.disjoint_left.1 hdisj_SR_SL hu'_SR ⟨hu'_SR.1, Or.inr ⟨⟨hu'_SR.1, hu'_oo⟩, hw_L'⟩⟩
  -- Symmetrically, `S_L` is closed in `ℝ`!
  have hSL_closed : IsClosed S_L := by
    rw [← closure_subset_iff_isClosed]
    intro u hu
    have huE : u ∈ E_a := hEa_cl.closure_subset (closure_mono (fun _ h => h.1) hu)
    rcases hpart u huE with hR | hL
    · exfalso
      have hJR_u : IsJordanCurve (Ku u huE).rightCurve ∧ packedC z₀ ∈ (Ku u huE).rightHalf := by
        rcases hR.2 with rfl | ⟨h, hmemR⟩
        · exact hK0_right_jordan
        · have hp_o : packedRun a u ∈ openDiamond := by rw [packedRun_Ioo a h.2]; exact packedC_mem_openDiamond _
          exact ⟨(Ku u huE).isJordan_right hp_o, hmemR⟩
      have hu_lt1 : u < 1 := by
        rcases hR.2 with rfl | ⟨h, _⟩
        · exact zero_lt_one
        · exact h.2.2
      have hJR := hJR_u.1
      have hmemR := hJR_u.2
      obtain ⟨φ, hφc, _, _, _, hφb, hφs⟩ := schoenflies_disc hJR
        ((InteractingSLE.WangWu.jordanIn_subset_compl _) hmemR) (InteractingSLE.WangWu.isBounded_jordanIn hJR)
      have hcc : connectedComponentIn (Ku u huE).rightCurveᶜ (packedC z₀) = (Ku u huE).rightHalf :=
        InteractingSLE.WangWu.connectedComponentIn_eq_jordanIn hJR
          ((InteractingSLE.WangWu.jordanIn_subset_compl _) hmemR) (InteractingSLE.WangWu.isBounded_jordanIn hJR)
      rw [hcc] at hφb
      obtain ⟨q0, hq0, hφq0⟩ : packedC z₀ ∈ φ '' ball 0 1 := hφb ▸ hmemR
      have h1_R : (1 : ℂ) ∈ (Ku u huE).rightCurve := Or.inr ⟨1 / 2, by norm_num, by unfold rightEdge; norm_num⟩
      obtain ⟨q1, hq1, hφq1⟩ : (1 : ℂ) ∈ φ '' sphere 0 1 := hφs ▸ h1_R
      let γ : ℝ → ℂ := fun t => φ (((1 - t : ℝ) : ℂ) * q0 + (t : ℂ) * q1)
      have hγ_cl : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * q0 + (t : ℂ) * q1 ∈ closedBall (0 : ℂ) 1 := fun t ht => by
        have : ((1 - t : ℝ) : ℂ) * q0 + (t : ℂ) * q1 = (1 - t) • q0 + t • q1 := by simp [Complex.real_smul]
        rw [this]
        exact convex_closedBall (0 : ℂ) 1 (ball_subset_closedBall hq0) (sphere_subset_closedBall hq1)
          (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
      have hγ_ball : ∀ t ∈ Ico (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * q0 + (t : ℂ) * q1 ∈ ball (0 : ℂ) 1 := fun t ht => by
        rw [mem_ball, dist_zero_right]
        have hq0n : ‖q0‖ < 1 := by simpa [mem_ball] using hq0
        have hq1n : ‖q1‖ = 1 := mem_sphere_zero_iff_norm.1 hq1
        calc ‖((1 - t : ℝ) : ℂ) * q0 + (t : ℂ) * q1‖
            ≤ ‖((1 - t : ℝ) : ℂ) * q0‖ + ‖(t : ℂ) * q1‖ := norm_add_le _ _
          _ = (1 - t) * ‖q0‖ + t * 1 := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2.le), abs_of_nonneg ht.1, hq1n]
          _ < (1 - t) * 1 + t * 1 := by nlinarith [ht.2]
          _ = 1 := by ring
      have hγ_cont : ContinuousOn γ (Icc 0 1) := hφc.comp (by fun_prop) hγ_cl
      have hγ_comp : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hγ_cont
      have hK_comp : IsCompact (arc (Ku u huE).k) := isCompact_Icc.image_of_continuousOn (Ku u huE).arc_k.1
      have hγ_disj_K : Disjoint (γ '' Icc 0 1) (arc (Ku u huE).k) := by
        rw [Set.disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ hxK
        rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · have hγ1 : γ 1 = 1 := by dsimp [γ]; simp [hφq1]
          rw [hγ1] at hxK
          obtain ⟨r, hr, hreq⟩ := hxK
          rcases lt_trichotomy r (1 / 2) with hlt | rfl | hgt
          · rcases eq_or_lt_of_le hr.1 with rfl | hr0
            · rw [(Ku u huE).arc_k.2.2.1] at hreq; have := congrArg Complex.re hreq; norm_num at this
            · obtain ⟨z, _, hz⟩ := (Ku u huE).lower_sub ⟨r, ⟨hr0, hlt⟩, rfl⟩
              exact one_notMem_openDiamond ((hreq.symm.trans hz.symm) ▸ packedC_mem_openDiamond z)
          · rw [(Ku u huE).p_eq] at hreq
            have : u = 1 := packedRun_injOn ha.inj huE.1 ⟨zero_le_one, le_rfl⟩ (hreq.trans (packedRun_one a).symm)
            exact hu_lt1.ne this
          · rcases eq_or_lt_of_le hr.2 with rfl | hr1
            · rw [(Ku u huE).arc_k.2.2.2] at hreq; have := congrArg Complex.re hreq; norm_num at this
            · obtain ⟨z, _, hz⟩ := (Ku u huE).upper_sub ⟨r, ⟨hgt, hr1⟩, rfl⟩
              exact one_notMem_openDiamond ((hreq.symm.trans hz.symm) ▸ packedC_mem_openDiamond z)
        · have hmem : γ t ∈ (Ku u huE).rightHalf := hφb ▸ mem_image_of_mem φ (hγ_ball t ⟨ht.1, ht1⟩)
          exact hmem.1 (Or.inl hxK)
      obtain ⟨ε, hε, hsep⟩ : ∃ ε > 0, ∀ x ∈ γ '' Icc 0 1, ∀ y ∈ arc (Ku u huE).k, ε ≤ dist x y := by
        have hne1 : (γ '' Icc 0 1).Nonempty := ⟨γ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
        have hne2 : (arc (Ku u huE).k).Nonempty := ⟨(Ku u huE).k 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
        obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmin⟩ := (hγ_comp.prod hK_comp).exists_isMinOn (hne1.prod hne2) continuous_dist.continuousOn
        exact ⟨dist x y, dist_pos.2 fun hxy => Set.disjoint_left.1 hγ_disj_K hx (hxy ▸ hy),
          fun x' hx' y' hy' => hmin ⟨hx', hy'⟩⟩
      obtain ⟨δ, hδ, hδ_uc⟩ := hK_uc huE.2 hε
      obtain ⟨η, hη, hη_cont⟩ := Metric.continuousWithinAt_iff.1 (packedRun_continuousOn ha u huE.1) δ hδ
      obtain ⟨u', hu'_SL, hu'_ball⟩ := Metric.mem_closure_iff.1 hu (min η (1 - u)) (lt_min hη (sub_pos.2 hu_lt1))
      have hu'_lt1 : u' < 1 := by
        rw [Real.dist_eq, abs_lt] at hu'_ball
        have := hu'_ball.1
        have h1 := min_le_right η (1 - u); linarith
      have hu'_pos : 0 < u' := lt_of_le_of_ne hu'_SL.1.1.1 fun h0 =>
        Set.disjoint_left.1 hdisj_SR_SL ⟨hu'_SL.1, Or.inl h0.symm⟩ hu'_SL
      have hu'_oo : u' ∈ Ioo (0 : ℝ) 1 := ⟨hu'_pos, hu'_lt1⟩
      have hp'_o : packedRun a u' ∈ openDiamond := by rw [packedRun_Ioo a hu'_oo]; exact packedC_mem_openDiamond _
      have hdist_p : dist (packedRun a u') (packedRun a u) < δ :=
        hη_cont hu'_SL.1.1 (by rw [dist_comm]; exact hu'_ball.trans_le (min_le_left _ _))
      have hγ_miss_K' : Disjoint (γ '' Icc 0 1) (arc (Ku u' hu'_SL.1).k) := by
        rw [Set.disjoint_left]
        rintro x hx ⟨r, hr, rfl⟩
        have h1 := hsep x hx ((Ku u huE).k r) ⟨r, hr, rfl⟩
        have h2 := hδ_uc hu'_SL.1.2 hdist_p r hr
        linarith
      have hR_u_openD : (Ku u huE).rightHalf ⊆ openDiamond := by
        have hsubCD_u : (Ku u huE).rightCurve ⊆ closedDiamond :=
          union_subset (by
            rintro _ ⟨r, hr, rfl⟩
            rcases lt_trichotomy r (1 / 2) with hlt | rfl | hgt
            · rcases eq_or_lt_of_le hr.1 with rfl | hr0
              · rw [(Ku u huE).arc_k.2.2.1]; exact ⟨by norm_num, by norm_num⟩
              · obtain ⟨z, _, hz⟩ := (Ku u huE).lower_sub ⟨r, ⟨hr0, hlt⟩, rfl⟩
                have hd := packedC_mem_openDiamond z; rw [← hz]; exact ⟨hd.1.le, hd.2.le⟩
            · rw [(Ku u huE).p_eq]; exact packedRun_mem_closedDiamond huE.1
            · rcases eq_or_lt_of_le hr.2 with rfl | hr1
              · rw [(Ku u huE).arc_k.2.2.2]; exact ⟨by norm_num, by norm_num⟩
              · obtain ⟨z, _, hz⟩ := (Ku u huE).upper_sub ⟨r, ⟨hgt, hr1⟩, rfl⟩
                have hd := packedC_mem_openDiamond z; rw [← hz]; exact ⟨hd.1.le, hd.2.le⟩)
            (fun _ ⟨r, hr, rfl⟩ => rightEdge_mem_closedDiamond hr)
        have hOut_u := closedDiamond_compl_subset_jordanOut hJR hsubCD_u
        intro x hx
        have hcd : x ∈ closedDiamond := by
          by_contra hn; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hx (hOut_u hn)
        by_contra hn
        rcases frontier_openDiamond_eq_lr ▸ ⟨hcd, hn⟩ with ⟨r, hr, rfl⟩ | hre_m
        · have hopenJ : IsOpen (Ku u huE).rightHalf := InteractingSLE.WangWu.isOpen_jordanIn hJR
          obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopenJ (leftEdge r) hx
          have hmem_out : leftEdge r - ((ρ / 2 : ℝ) : ℂ) ∈ closedDiamondᶜ := by
            intro hcd2
            obtain ⟨him, hre⟩ := leftEdge_re_im hr
            have h1 := hcd2.2
            have hneg : -(1 - |2 * r - 1|) - ρ / 2 ≤ 0 := by
              have : |2 * r - 1| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩; linarith
            simp [hre, him, abs_of_nonpos hneg] at h1
            linarith
          have hmem_in : leftEdge r - ((ρ / 2 : ℝ) : ℂ) ∈ (Ku u huE).rightHalf := hball (by
            rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]; linarith)
          exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hmem_in (hOut_u hmem_out)
        · exact hx.1 (Or.inr hre_m)
      have hγ_in_LR : γ '' Ico 0 1 ⊆ (Ku u' hu'_SL.1).rightHalf ∪ (Ku u' hu'_SL.1).leftHalf := by
        rintro _ ⟨t, ht, rfl⟩
        rw [union_comm, ((Ku u' hu'_SL.1).split_openDiamond hp'_o).2.2.2]
        exact ⟨hR_u_openD (hφb ▸ mem_image_of_mem φ (hγ_ball t ht)),
          fun hm => Set.disjoint_left.1 hγ_miss_K' ⟨t, Ico_subset_Icc_self ht, rfl⟩ hm⟩
      have hJL' := (Ku u' hu'_SL.1).isJordan_left hp'_o
      have h1_outL' : (1 : ℂ) ∈ jordanOut (Ku u' hu'_SL.1).leftCurve := by
        have hsubL' : (Ku u' hu'_SL.1).leftCurve ⊆ closedDiamond :=
          union_subset (by
            rintro _ ⟨r, hr, rfl⟩
            rcases eq_or_lt_of_le hr.1 with rfl | hr0
            · rw [(Ku u' hu'_SL.1).arc_k.2.2.1]; exact ⟨by norm_num, by norm_num⟩
            · rcases eq_or_lt_of_le hr.2 with rfl | hr1
              · rw [(Ku u' hu'_SL.1).arc_k.2.2.2]; exact ⟨by norm_num, by norm_num⟩
              · have hm := (Ku u' hu'_SL.1).arcInt_subset_openDiamond hp'_o ⟨r, ⟨hr0, hr1⟩, rfl⟩; exact ⟨hm.1.le, hm.2.le⟩)
            (fun _ ⟨r, hr, rfl⟩ => leftEdge_mem_closedDiamond hr)
        have hOutL' := closedDiamond_compl_subset_jordanOut hJL' hsubL'
        have h1_not : (1 : ℂ) ∉ (Ku u' hu'_SL.1).leftCurve := by
          rintro (⟨r, hr, hr1⟩ | ⟨r, hr, hr1⟩)
          · rcases eq_or_lt_of_le hr.1 with rfl | hr0
            · rw [(Ku u' hu'_SL.1).arc_k.2.2.1] at hr1; have := congrArg Complex.re hr1; norm_num at this
            · rcases eq_or_lt_of_le hr.2 with rfl | hr2
              · rw [(Ku u' hu'_SL.1).arc_k.2.2.2] at hr1; have := congrArg Complex.re hr1; norm_num at this
              · exact one_notMem_openDiamond (hr1 ▸ (Ku u' hu'_SL.1).arcInt_subset_openDiamond hp'_o ⟨r, ⟨hr0, hr2⟩, rfl⟩)
          · have hre := (leftEdge_re_im hr).2; rw [hr1] at hre; simp at hre
            have : |2 * r - 1| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩; linarith
        have hray : ((fun t : ℝ => ((1 + t : ℝ) : ℂ)) '' Ici 0) ⊆ (Ku u' hu'_SL.1).leftCurveᶜ := by
          rintro _ ⟨t, ht, rfl⟩ hm
          rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | ht0
          · simp at hm; exact h1_not hm
          · have := (hsubL' hm).1; simp [abs_of_pos (by linarith : 0 < 1 + t)] at this; linarith
        rcases subset_jordanIn_or_subset_jordanOut hJL' (isPreconnected_Ici.image _ (by fun_prop)) hray with hin | hout
        · exfalso; exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _)
            (hin ⟨1, by norm_num, by push_cast; ring⟩) (hOutL' fun hm => by have := hm.1; norm_num at this)
        · exact hout ⟨0, le_rfl, by simp⟩
      have hlim1 : Tendsto γ (𝓝[<] 1) (𝓝 1) := by
        have h1 := ((hγ_cont 1 ⟨zero_le_one, le_rfl⟩).mono_left
          (nhdsWithin_mono 1 (Ioo_subset_Icc_self : Ioo (0 : ℝ) 1 ⊆ Icc 0 1))).mono_left
          (nhdsWithin_le_nhdsWithin_of_mem (Ioo_mem_nhdsLT zero_lt_one))
        have hγ1 : γ 1 = 1 := by dsimp [γ]; simp [hφq1]
        rwa [hγ1] at h1
      obtain ⟨t₀, ht₀_oo, ht₀_out⟩ := ((Ioo_mem_nhdsLT zero_lt_one).and
        (hlim1.eventually ((JordanSides hJL').2.2.2.2.1.mem_nhds h1_outL'))).exists
      have ht₀_R' : γ t₀ ∈ (Ku u' hu'_SL.1).rightHalf :=
        (hγ_in_LR ⟨t₀, ⟨ht₀_oo.1.le, ht₀_oo.2⟩, rfl⟩).resolve_right fun hL =>
          Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hL ht₀_out
      have hγ_R' := (isPreconnected_Ico.image γ (hγ_cont.mono Ico_subset_Icc_self)).subset_left_of_subset_union
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u' hu'_SL.1).isJordan_right hp'_o))
        (InteractingSLE.WangWu.isOpen_jordanIn hJL')
        ((Ku u' hu'_SL.1).split_openDiamond hp'_o).2.2.1.symm hγ_in_LR
        ⟨γ t₀, ⟨t₀, ⟨ht₀_oo.1.le, ht₀_oo.2⟩, rfl⟩, ht₀_R'⟩
      have hw_R' : packedC z₀ ∈ (Ku u' hu'_SL.1).rightHalf := by
        have hγ0 : γ 0 = packedC z₀ := by dsimp [γ]; simp [hφq0]
        exact hγ0 ▸ hγ_R' ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
      exact Set.disjoint_left.1 hdisj_SR_SL ⟨hu'_SL.1, Or.inr ⟨⟨hu'_SL.1, hu'_oo⟩, hw_R'⟩⟩ hu'_SL
    · exact hL
  -- Now take `u₁ := sSup S_R ∈ S_R` and `u₂ := sInf S_L ∈ S_L`!
  have hSR_ne : S_R.Nonempty := ⟨0, h0_Ea, Or.inl rfl⟩
  have hSR_bdd : BddAbove S_R := ⟨1, fun u hu => hu.1.1.2⟩
  have hSL_ne : S_L.Nonempty := ⟨1, h1_Ea, Or.inl rfl⟩
  have hSL_bdd : BddBelow S_L := ⟨0, fun u hu => hu.1.1.1⟩
  let u₁ : ℝ := sSup S_R
  let u₂ : ℝ := sInf S_L
  have hu₁_SR : u₁ ∈ S_R := hSR_closed.csSup_mem hSR_ne hSR_bdd
  have hu₂_SL : u₂ ∈ S_L := hSL_closed.csInf_mem hSL_ne hSL_bdd
  have hu₁_lt_u₂ : u₁ < u₂ := by
    refine lt_of_le_of_ne ?_ fun heq => Set.disjoint_left.1 hdisj_SR_SL hu₁_SR (heq ▸ hu₂_SL)
    -- Every `x ∈ S_R` is `≤` every `y ∈ S_L` by `hnest`!
    refine csSup_le hSR_ne fun x hx => le_csInf hSL_ne fun y hy => ?_
    by_contra hlt; push_neg at hlt
    have hy0 : 0 < y := lt_of_le_of_ne hy.1.1.1 fun h0 => Set.disjoint_left.1 hdisj_SR_SL ⟨hy.1, Or.inl h0.symm⟩ hy
    have hx1 : x < 1 := lt_of_le_of_ne hx.1.1.2 fun h1 => Set.disjoint_left.1 hdisj_SR_SL hx ⟨hx.1, Or.inl h1⟩
    have hy_oo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy0, hlt.trans hx1⟩
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hy0.trans hlt, hx1⟩
    have hyL : packedC z₀ ∈ (Ku y hy.1).leftHalf := by
      rcases hy.2 with h1 | ⟨_, hm⟩; exact (hy_oo.2.ne h1).elim; exact hm
    have hxR : packedC z₀ ∈ (Ku x hx.1).rightHalf := by
      rcases hx.2 with h0 | ⟨_, hm⟩; exact (hx_oo.1.ne' h0).elim; exact hm
    have hL_in := (hnest ⟨hy.1, hy_oo⟩ ⟨hx.1, hx_oo⟩ hlt).1 hyL
    have hp_o : packedRun a x ∈ openDiamond := by rw [packedRun_Ioo a hx_oo]; exact packedC_mem_openDiamond _
    exact Set.disjoint_left.1 ((Ku x hx.1).split_openDiamond hp_o).2.2.1 hL_in hxR
  have hIoo_disj_Ea : Disjoint (Ioo u₁ u₂) E_a := by
    rw [Set.disjoint_left]
    intro u hu huE
    rcases hpart u huE with hR | hL
    · exact not_lt_of_ge (le_csSup hSR_bdd hR) hu.1
    · exact not_lt_of_ge (csInf_le hSL_bdd hL) hu.2
  -- Extract matching `v₁ < v₂` on `packedRun c`!
  obtain ⟨v₁, hv₁, hend₁⟩ := hu₁_SR.1.2.2
  obtain ⟨v₂, hv₂, hend₂⟩ := hu₂_SL.1.2.2
  have hv_lt : v₁ < v₂ :=
    (contact_order_iff ha hb hc hc hbet hc_in hu₁_SR.1.1 hu₂_SL.1.1 hv₁ hv₂
      hu₁_SR.1.2 hu₂_SL.1.2 hend₁.symm hend₂.symm).1 hu₁_lt_u₂
  have hdisj_a : Disjoint (packedRun a '' Ioo u₁ u₂) (arc (packedRun c)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ huc
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu₁_SR.1.1.1.trans hu.1.le, hu.2.le.trans hu₂_SL.1.1.2⟩
    exact Set.disjoint_left.1 hIoo_disj_Ea hu ⟨huI, ⟨u, huI, rfl⟩, huc⟩
  have hdisj_c : Disjoint (packedRun c '' Ioo v₁ v₂) (arc (packedRun a)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨u, hu, hueq⟩
    have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv₁.1.trans hv.1.le, hv.2.le.trans hv₂.2⟩
    have huC : packedRun a u ∈ contactSet a c := ⟨⟨u, hu, rfl⟩, ⟨v, hvI, hueq.symm⟩⟩
    have hu1 : u₁ < u := (contact_order_iff ha hb hc hc hbet hc_in hu₁_SR.1.1 hu hv₁ hvI
      hu₁_SR.1.2 huC hend₁.symm hueq).2 hv.1
    have hu2 : u < u₂ := (contact_order_iff ha hb hc hc hbet hc_in hu hu₂_SL.1.1 hvI hv₂
      huC hu₂_SL.1.2 hueq hend₂.symm).2 hv.2
    exact Set.disjoint_left.1 hIoo_disj_Ea ⟨hu1, hu2⟩ ⟨hu, huC⟩
  let G : GapInterval a c :=
    ⟨u₁, u₂, v₁, v₂, hu₁_SR.1.1, hu₂_SL.1.1, hv₁, hv₂, hu₁_lt_u₂, hv_lt, hend₁.symm, hend₂.symm, hdisj_a, hdisj_c⟩
  refine ⟨G, ?_⟩
  -- Prove `packedC z₀ ∈ G.disk` via the 15-line clopen-in-`jordanOut G.curve` argument!
  have hJG := G.isJordan ha hc
  by_contra hnot_disk
  have hw_not_G : packedC z₀ ∉ G.curve := by
    rintro (hwa | hwc)
    · rw [arc_subArc_eq a G.hu_lt] at hwa
      obtain ⟨u, hu, hueq⟩ := hwa
      have hu_oo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (G.hu₁.1.trans hu.1) fun h0 =>
        neg_one_notMem_openDiamond ((hueq.symm.trans (by rw [← h0, packedRun_zero])) ▸ hwD),
        lt_of_le_of_ne (hu.2.trans G.hu₂.2) fun h1 =>
        one_notMem_openDiamond ((hueq.symm.trans (by rw [h1, packedRun_one])) ▸ hwD)⟩
      rw [packedRun_Ioo a hu_oo] at hueq
      exact (ha.sides'.2.2.2.1 ▸ Or.inl hz₀u : z₀ ∉ range a) ⟨_, packedC_injective hueq⟩
    · rw [arc_subArc_eq c G.hv_lt] at hwc
      obtain ⟨v, hv, hveq⟩ := hwc
      have hv_oo : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (G.hv₁.1.trans hv.1) fun h0 =>
        neg_one_notMem_openDiamond ((hveq.symm.trans (by rw [← h0, packedRun_zero])) ▸ hwD),
        lt_of_le_of_ne (hv.2.trans G.hv₂.2) fun h1 =>
        one_notMem_openDiamond ((hveq.symm.trans (by rw [h1, packedRun_one])) ▸ hwD)⟩
      rw [packedRun_Ioo c hv_oo] at hveq
      exact (hc.sides'.2.2.2.1 ▸ Or.inr hz₀d : z₀ ∉ range c) ⟨_, packedC_injective hveq⟩
  have hw_out : packedC z₀ ∈ jordanOut G.curve := mem_jordanOut_of_not_mem_jordanIn hw_not_G hnot_disk
  let StripL : Set ℂ := if h1 : u₁ ∈ Ioo (0 : ℝ) 1 then (Ku u₁ hu₁_SR.1).rightHalf else univ
  let StripR : Set ℂ := if h2 : u₂ ∈ Ioo (0 : ℝ) 1 then (Ku u₂ hu₂_SL.1).leftHalf else univ
  let U₀ : Set ℂ := jordanOut G.curve ∩ openDiamond ∩ StripL ∩ StripR ∩ packedC '' (upSet a ∩ downSet c)
  have hStripL_open : IsOpen StripL := by
    dsimp [StripL]; split_ifs with h1
    · have hp1_o : packedRun a u₁ ∈ openDiamond := by rw [packedRun_Ioo a h1]; exact packedC_mem_openDiamond _
      exact InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₁ hu₁_SR.1).isJordan_right hp1_o)
    · exact isOpen_univ
  have hStripR_open : IsOpen StripR := by
    dsimp [StripR]; split_ifs with h2
    · have hp2_o : packedRun a u₂ ∈ openDiamond := by rw [packedRun_Ioo a h2]; exact packedC_mem_openDiamond _
      exact InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₂ hu₂_SL.1).isJordan_left hp2_o)
    · exact isOpen_univ
  have hU₀_open : IsOpen U₀ :=
    ((((JordanSides hJG).2.2.2.2.1.inter isOpen_openDiamond).inter hStripL_open).inter hStripR_open).inter
      (isOpenMap_packedC _ (ha.sides'.1.inter hc.sides'.2.1))
  have hw_U₀ : packedC z₀ ∈ U₀ := by
    refine ⟨⟨⟨⟨hw_out, hwD⟩, ?_⟩, ?_⟩, ⟨z₀, ⟨hz₀u, hz₀d⟩, rfl⟩⟩
    · dsimp [StripL]; split_ifs with h1
      · rcases hu₁_SR.2 with rfl | ⟨_, hm⟩; exact (lt_irrefl (0 : ℝ) h1.1).elim; exact hm
      · exact mem_univ _
    · dsimp [StripR]; split_ifs with h2
      · rcases hu₂_SL.2 with rfl | ⟨_, hm⟩; exact (lt_irrefl (1 : ℝ) h2.2).elim; exact hm
      · exact mem_univ _
  -- Show `closure U₀ ∩ jordanOut G.curve ⊆ U₀`, so `U₀` is clopen in connected `jordanOut G.curve`!
  have hU₀_clopen : closure U₀ ∩ jordanOut G.curve ⊆ U₀ := by
    intro x ⟨hxcl, hxout⟩
    have hx_gap_cl : x ∈ closure (packedC '' (upSet a ∩ downSet c)) :=
      closure_mono (fun _ h => h.2) hxcl
    have hx_in_3 := closure_packed_gap_subset ha hc hx_gap_cl
    -- First show `x ∈ openDiamond`: otherwise `x ∈ {-1, 1}` (since `closure_packed_gap_subset` has only `openDiamond ∪ {-1, 1}`)!
    have hx_openD : x ∈ openDiamond := by
      rcases hx_in_3 with (⟨z, _, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨v, hv, rfl⟩
      · exact packedC_mem_openDiamond z
      · rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · exfalso; rw [packedRun_zero] at hxcl hxout
          by_cases h1 : u₁ ∈ Ioo (0 : ℝ) 1
          · have hp1_o : packedRun a u₁ ∈ openDiamond := by rw [packedRun_Ioo a h1]; exact packedC_mem_openDiamond _
            have hx_clL : (-1 : ℂ) ∈ closure (Ku u₁ hu₁_SR.1).rightHalf := by
              have hsub : U₀ ⊆ (Ku u₁ hu₁_SR.1).rightHalf := fun y hy => by
                have := hy.1.1.2; dsimp [StripL] at this; rwa [dif_pos h1] at this
              exact closure_mono hsub hxcl
            -- `-1 ∈ jordanOut (Ku u₁).rightCurve`, disjoint from `closure (Ku u₁).rightHalf`!
            have hJR1 := (Ku u₁ hu₁_SR.1).isJordan_right hp1_o
            have hn1_not : (-1 : ℂ) ∉ (Ku u₁ hu₁_SR.1).rightCurve := by
              rintro (⟨r, hr, hr1⟩ | ⟨r, hr, hr1⟩)
              · rcases eq_or_lt_of_le hr.1 with rfl | hr0
                · rw [(Ku u₁ hu₁_SR.1).arc_k.2.2.1] at hr1; have := congrArg Complex.re hr1; norm_num at this
                · rcases eq_or_lt_of_le hr.2 with rfl | hr2
                  · rw [(Ku u₁ hu₁_SR.1).arc_k.2.2.2] at hr1; have := congrArg Complex.re hr1; norm_num at this
                  · exact neg_one_notMem_openDiamond (hr1 ▸ (Ku u₁ hu₁_SR.1).arcInt_subset_openDiamond hp1_o ⟨r, ⟨hr0, hr2⟩, rfl⟩)
              · have hre := (rightEdge_re_im hr).2; rw [hr1] at hre; simp at hre
                have : |2 * r - 1| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩; linarith
            rw [InteractingSLE.WangWu.closure_jordanIn hJR1] at hx_clL
            rcases hx_clL with hin | hcur
            · exact neg_one_notMem_openDiamond (((Ku u₁ hu₁_SR.1).split_openDiamond hp1_o).2.1 hin)
            · exact hn1_not hcur
          · have hu10 : u₁ = 0 := by
              have : ¬ (0 < u₁ ∧ u₁ < 1) := h1
              have hlt1 : u₁ < 1 := hu₁_lt_u₂.trans_le hu₂_SL.1.1.2
              have : ¬ (0 < u₁) := fun h => this ⟨h, hlt1⟩
              exact le_antisymm (not_lt.1 this) hu₁_SR.1.1.1
            exact hxout.1 (Or.inl (arc_subArc_eq a G.hu_lt ▸ ⟨u₁, left_mem_Icc.2 G.hu_lt.le, by rw [hu10, packedRun_zero]⟩))
        · rcases eq_or_lt_of_le hu.2 with rfl | hu1
          · exfalso; rw [packedRun_one] at hxcl hxout
            by_cases h2 : u₂ ∈ Ioo (0 : ℝ) 1
            · have hp2_o : packedRun a u₂ ∈ openDiamond := by rw [packedRun_Ioo a h2]; exact packedC_mem_openDiamond _
              have hx_clR : (1 : ℂ) ∈ closure (Ku u₂ hu₂_SL.1).leftHalf := by
                have hsub : U₀ ⊆ (Ku u₂ hu₂_SL.1).leftHalf := fun y hy => by
                  have := hy.1.2; dsimp [StripR] at this; rwa [dif_pos h2] at this
                exact closure_mono hsub hxcl
              have hJL2 := (Ku u₂ hu₂_SL.1).isJordan_left hp2_o
              have h1_not : (1 : ℂ) ∉ (Ku u₂ hu₂_SL.1).leftCurve := by
                rintro (⟨r, hr, hr1⟩ | ⟨r, hr, hr1⟩)
                · rcases eq_or_lt_of_le hr.1 with rfl | hr0
                  · rw [(Ku u₂ hu₂_SL.1).arc_k.2.2.1] at hr1; have := congrArg Complex.re hr1; norm_num at this
                  · rcases eq_or_lt_of_le hr.2 with rfl | hr2
                    · rw [(Ku u₂ hu₂_SL.1).arc_k.2.2.2] at hr1; have := congrArg Complex.re hr1; norm_num at this
                    · exact one_notMem_openDiamond (hr1 ▸ (Ku u₂ hu₂_SL.1).arcInt_subset_openDiamond hp2_o ⟨r, ⟨hr0, hr2⟩, rfl⟩)
                · have hre := (leftEdge_re_im hr).2; rw [hr1] at hre; simp at hre
                  have : |2 * r - 1| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩; linarith
              rw [InteractingSLE.WangWu.closure_jordanIn hJL2] at hx_clR
              rcases hx_clR with hin | hcur
              · exact one_notMem_openDiamond (((Ku u₂ hu₂_SL.1).split_openDiamond hp2_o).1 hin)
              · exact h1_not hcur
            · have hu21 : u₂ = 1 := by
                have hpos : 0 < u₂ := hu₁_SR.1.1.1.trans_lt hu₁_lt_u₂
                have : ¬ (u₂ < 1) := fun h => h2 ⟨hpos, h⟩
                exact le_antisymm hu₂_SL.1.1.2 (not_lt.1 this)
              exact hxout.1 (Or.inl (arc_subArc_eq a G.hu_lt ▸ ⟨u₂, right_mem_Icc.2 G.hu_lt.le, by rw [hu21, packedRun_one]⟩))
          · rw [packedRun_Ioo a ⟨hu0, hu1⟩]; exact packedC_mem_openDiamond _
      · rcases eq_or_lt_of_le hv.1 with rfl | hv0
        · exfalso; rw [packedRun_zero] at hxcl hxout
          by_cases h1 : u₁ ∈ Ioo (0 : ℝ) 1
          · have hp1_o : packedRun a u₁ ∈ openDiamond := by rw [packedRun_Ioo a h1]; exact packedC_mem_openDiamond _
            have hx_clL : (-1 : ℂ) ∈ closure (Ku u₁ hu₁_SR.1).rightHalf :=
              closure_mono (fun y hy => by have := hy.1.1.2; dsimp [StripL] at this; rwa [dif_pos h1] at this) hxcl
            have hJR1 := (Ku u₁ hu₁_SR.1).isJordan_right hp1_o
            rw [InteractingSLE.WangWu.closure_jordanIn hJR1] at hx_clL
            rcases hx_clL with hin | (⟨r, hr, hr1⟩ | ⟨r, hr, hr1⟩)
            · exact neg_one_notMem_openDiamond (((Ku u₁ hu₁_SR.1).split_openDiamond hp1_o).2.1 hin)
            · rcases eq_or_lt_of_le hr.1 with rfl | hr0
              · rw [(Ku u₁ hu₁_SR.1).arc_k.2.2.1] at hr1; have := congrArg Complex.re hr1; norm_num at this
              · rcases eq_or_lt_of_le hr.2 with rfl | hr2
                · rw [(Ku u₁ hu₁_SR.1).arc_k.2.2.2] at hr1; have := congrArg Complex.re hr1; norm_num at this
                · exact neg_one_notMem_openDiamond (hr1 ▸ (Ku u₁ hu₁_SR.1).arcInt_subset_openDiamond hp1_o ⟨r, ⟨hr0, hr2⟩, rfl⟩)
            · have hre := (rightEdge_re_im hr).2; rw [hr1] at hre; simp at hre
              have : |2 * r - 1| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩; linarith
          · have hu10 : u₁ = 0 := le_antisymm (not_lt.1 fun h => h1 ⟨h, hu₁_lt_u₂.trans_le hu₂_SL.1.1.2⟩) hu₁_SR.1.1.1
            exact hxout.1 (Or.inl (arc_subArc_eq a G.hu_lt ▸ ⟨u₁, left_mem_Icc.2 G.hu_lt.le, by rw [hu10, packedRun_zero]⟩))
        · rcases eq_or_lt_of_le hv.2 with rfl | hv1
          · exfalso; rw [packedRun_one] at hxcl hxout
            by_cases h2 : u₂ ∈ Ioo (0 : ℝ) 1
            · have hp2_o : packedRun a u₂ ∈ openDiamond := by rw [packedRun_Ioo a h2]; exact packedC_mem_openDiamond _
              have hx_clR : (1 : ℂ) ∈ closure (Ku u₂ hu₂_SL.1).leftHalf :=
                closure_mono (fun y hy => by have := hy.1.2; dsimp [StripR] at this; rwa [dif_pos h2] at this) hxcl
              have hJL2 := (Ku u₂ hu₂_SL.1).isJordan_left hp2_o
              rw [InteractingSLE.WangWu.closure_jordanIn hJL2] at hx_clR
              rcases hx_clR with hin | (⟨r, hr, hr1⟩ | ⟨r, hr, hr1⟩)
              · exact one_notMem_openDiamond (((Ku u₂ hu₂_SL.1).split_openDiamond hp2_o).1 hin)
              · rcases eq_or_lt_of_le hr.1 with rfl | hr0
                · rw [(Ku u₂ hu₂_SL.1).arc_k.2.2.1] at hr1; have := congrArg Complex.re hr1; norm_num at this
                · rcases eq_or_lt_of_le hr.2 with rfl | hr2
                  · rw [(Ku u₂ hu₂_SL.1).arc_k.2.2.2] at hr1; have := congrArg Complex.re hr1; norm_num at this
                  · exact one_notMem_openDiamond (hr1 ▸ (Ku u₂ hu₂_SL.1).arcInt_subset_openDiamond hp2_o ⟨r, ⟨hr0, hr2⟩, rfl⟩)
              · have hre := (leftEdge_re_im hr).2; rw [hr1] at hre; simp at hre
                have : |2 * r - 1| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩; linarith
            · have hu21 : u₂ = 1 := le_antisymm hu₂_SL.1.1.2 (not_lt.1 fun h => h2 ⟨hu₁_SR.1.1.1.trans_lt hu₁_lt_u₂, h⟩)
              exact hxout.1 (Or.inl (arc_subArc_eq a G.hu_lt ▸ ⟨u₂, right_mem_Icc.2 G.hu_lt.le, by rw [hu21, packedRun_one]⟩))
          · rw [packedRun_Ioo c ⟨hv0, hv1⟩]; exact packedC_mem_openDiamond _
    -- Next show `x ∈ StripL` and `x ∈ StripR`:
    have hx_SL : x ∈ StripL := by
      dsimp [StripL]; split_ifs with h1
      · have hp1_o : packedRun a u₁ ∈ openDiamond := by rw [packedRun_Ioo a h1]; exact packedC_mem_openDiamond _
        have hx_clL : x ∈ closure (Ku u₁ hu₁_SR.1).rightHalf :=
          closure_mono (fun y hy => by have := hy.1.1.2; dsimp [StripL] at this; rwa [dif_pos h1] at this) hxcl
        rw [InteractingSLE.WangWu.closure_jordanIn ((Ku u₁ hu₁_SR.1).isJordan_right hp1_o)] at hx_clL
        rcases hx_clL with hin | (⟨r, hr, hreq⟩ | ⟨r, hr, hreq⟩)
        · exact hin
        · exfalso
          rcases lt_trichotomy r (1 / 2) with hrlt | rfl | hrgt
          · rcases eq_or_lt_of_le hr.1 with rfl | hr0
            · rw [(Ku u₁ hu₁_SR.1).arc_k.2.2.1] at hreq; have := hx_openD.2; rw [← hreq] at this; norm_num at this
            · have hxD : x ∈ packedC '' downSet a := hreq ▸ (Ku u₁ hu₁_SR.1).lower_sub ⟨r, ⟨hr0, hrlt⟩, rfl⟩
              have hopenD : IsOpen (packedC '' downSet a) := isOpenMap_packedC _ ha.sides'.2.1
              obtain ⟨y, hyD, hyU⟩ := mem_closure_iff.1 hx_gap_cl _ hopenD hxD
              obtain ⟨z1, hz1D, rfl⟩ := hyD; obtain ⟨z2, ⟨hz2u, _⟩, hzEq⟩ := hyU
              exact Set.disjoint_left.1 ha.sides'.2.2.1 (packedC_injective hzEq ▸ hz2u) hz1D
          · rw [(Ku u₁ hu₁_SR.1).p_eq] at hreq
            exact hxout.1 (Or.inl (arc_subArc_eq a G.hu_lt ▸ ⟨u₁, left_mem_Icc.2 G.hu_lt.le, hreq⟩))
          · rcases eq_or_lt_of_le hr.2 with rfl | hr1
            · rw [(Ku u₁ hu₁_SR.1).arc_k.2.2.2] at hreq; have := hx_openD.2; rw [← hreq] at this; norm_num at this
            · have hxU : x ∈ packedC '' upSet c := hreq ▸ (Ku u₁ hu₁_SR.1).upper_sub ⟨r, ⟨hrgt, hr1⟩, rfl⟩
              have hopenU : IsOpen (packedC '' upSet c) := isOpenMap_packedC _ hc.sides'.1
              obtain ⟨y, hyU, hyG⟩ := mem_closure_iff.1 hx_gap_cl _ hopenU hxU
              obtain ⟨z1, hz1U, rfl⟩ := hyU; obtain ⟨z2, ⟨_, hz2d⟩, hzEq⟩ := hyG
              exact Set.disjoint_left.1 hc.sides'.2.2.1 hz1U (packedC_injective hzEq ▸ hz2d)
        · exact (rightEdge_notMem_openDiamond hr (hreq ▸ hx_openD)).elim
      · exact mem_univ _
    have hx_SR : x ∈ StripR := by
      dsimp [StripR]; split_ifs with h2
      · have hp2_o : packedRun a u₂ ∈ openDiamond := by rw [packedRun_Ioo a h2]; exact packedC_mem_openDiamond _
        have hx_clR : x ∈ closure (Ku u₂ hu₂_SL.1).leftHalf :=
          closure_mono (fun y hy => by have := hy.1.2; dsimp [StripR] at this; rwa [dif_pos h2] at this) hxcl
        rw [InteractingSLE.WangWu.closure_jordanIn ((Ku u₂ hu₂_SL.1).isJordan_left hp2_o)] at hx_clR
        rcases hx_clR with hin | (⟨r, hr, hreq⟩ | ⟨r, hr, hreq⟩)
        · exact hin
        · exfalso
          rcases lt_trichotomy r (1 / 2) with hrlt | rfl | hrgt
          · rcases eq_or_lt_of_le hr.1 with rfl | hr0
            · rw [(Ku u₂ hu₂_SL.1).arc_k.2.2.1] at hreq; have := hx_openD.2; rw [← hreq] at this; norm_num at this
            · have hxD : x ∈ packedC '' downSet a := hreq ▸ (Ku u₂ hu₂_SL.1).lower_sub ⟨r, ⟨hr0, hrlt⟩, rfl⟩
              have hopenD : IsOpen (packedC '' downSet a) := isOpenMap_packedC _ ha.sides'.2.1
              obtain ⟨y, hyD, hyU⟩ := mem_closure_iff.1 hx_gap_cl _ hopenD hxD
              obtain ⟨z1, hz1D, rfl⟩ := hyD; obtain ⟨z2, ⟨hz2u, _⟩, hzEq⟩ := hyU
              exact Set.disjoint_left.1 ha.sides'.2.2.1 (packedC_injective hzEq ▸ hz2u) hz1D
          · rw [(Ku u₂ hu₂_SL.1).p_eq] at hreq
            exact hxout.1 (Or.inl (arc_subArc_eq a G.hu_lt ▸ ⟨u₂, right_mem_Icc.2 G.hu_lt.le, hreq⟩))
          · rcases eq_or_lt_of_le hr.2 with rfl | hr1
            · rw [(Ku u₂ hu₂_SL.1).arc_k.2.2.2] at hreq; have := hx_openD.2; rw [← hreq] at this; norm_num at this
            · have hxU : x ∈ packedC '' upSet c := hreq ▸ (Ku u₂ hu₂_SL.1).upper_sub ⟨r, ⟨hrgt, hr1⟩, rfl⟩
              have hopenU : IsOpen (packedC '' upSet c) := isOpenMap_packedC _ hc.sides'.1
              obtain ⟨y, hyU, hyG⟩ := mem_closure_iff.1 hx_gap_cl _ hopenU hxU
              obtain ⟨z1, hz1U, rfl⟩ := hyU; obtain ⟨z2, ⟨_, hz2d⟩, hzEq⟩ := hyG
              exact Set.disjoint_left.1 hc.sides'.2.2.1 hz1U (packedC_injective hzEq ▸ hz2d)
        · exact (leftEdge_notMem_openDiamond hr (hreq ▸ hx_openD)).elim
      · exact mem_univ _
    -- Finally, `x ∉ arc (packedRun a) ∪ arc (packedRun c)`, so from `hx_in_3`, `x ∈ packedC '' (upSet a ∩ downSet c)`!
    have hx_gap : x ∈ packedC '' (upSet a ∩ downSet c) := by
      rcases hx_in_3 with (hgap | ⟨u, hu, rfl⟩) | ⟨v, hv, rfl⟩
      · exact hgap
      · exfalso
        by_cases hmid : u ∈ Icc u₁ u₂
        · exact hxout.1 (Or.inl (arc_subArc_eq a G.hu_lt ▸ ⟨u, hmid, rfl⟩))
        · simp only [mem_Icc, not_and_or, not_le] at hmid
          rcases hmid with hlt | hgt
          · have h1 : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans_lt hlt, hu₁_lt_u₂.trans_le hu₂_SL.1.1.2⟩
            have hp1_o : packedRun a u₁ ∈ openDiamond := by rw [packedRun_Ioo a h1]; exact packedC_mem_openDiamond _
            dsimp [StripL] at hx_SL; rw [dif_pos h1] at hx_SL
            obtain ⟨ua, hua, hua_eq, ha_L, _⟩ := crosscut_sides_of_line ha hb hc ha hbet ha_in hp1_o (Ku u₁ hu₁_SR.1)
            have hua_id : ua = u₁ := packedRun_injOn ha.inj (Ioo_subset_Icc_self hua) hu₁_SR.1.1 hua_eq
            have hu_pos : 0 < u := lt_of_le_of_ne hu.1 fun h0 => neg_one_notMem_openDiamond (by rwa [← h0, packedRun_zero] at hx_openD)
            exact Set.disjoint_left.1 ((Ku u₁ hu₁_SR.1).split_openDiamond hp1_o).2.2.1
              (ha_L ⟨u, ⟨hu_pos, hua_id.symm ▸ hlt⟩, rfl⟩) hx_SL
          · have h2 : u₂ ∈ Ioo (0 : ℝ) 1 := ⟨hu₁_SR.1.1.1.trans_lt hu₁_lt_u₂, hgt.trans_le hu.2⟩
            have hp2_o : packedRun a u₂ ∈ openDiamond := by rw [packedRun_Ioo a h2]; exact packedC_mem_openDiamond _
            dsimp [StripR] at hx_SR; rw [dif_pos h2] at hx_SR
            obtain ⟨ua, hua, hua_eq, _, ha_R⟩ := crosscut_sides_of_line ha hb hc ha hbet ha_in hp2_o (Ku u₂ hu₂_SL.1)
            have hua_id : ua = u₂ := packedRun_injOn ha.inj (Ioo_subset_Icc_self hua) hu₂_SL.1.1 hua_eq
            have hu_lt1 : u < 1 := lt_of_le_of_ne hu.2 fun h1 => one_notMem_openDiamond (by rwa [h1, packedRun_one] at hx_openD)
            exact Set.disjoint_left.1 ((Ku u₂ hu₂_SL.1).split_openDiamond hp2_o).2.2.1
              hx_SR (ha_R ⟨u, ⟨hua_id.symm ▸ hgt, hu_lt1⟩, rfl⟩)
      · exfalso
        by_cases hmid : v ∈ Icc v₁ v₂
        · exact hxout.1 (Or.inr (arc_subArc_eq c G.hv_lt ▸ ⟨v, hmid, rfl⟩))
        · simp only [mem_Icc, not_and_or, not_le] at hmid
          rcases hmid with hlt | hgt
          · have h1 : u₁ ∈ Ioo (0 : ℝ) 1 := by
              refine ⟨lt_of_le_of_ne hu₁_SR.1.1.1 fun h0 => ?_, hu₁_lt_u₂.trans_le hu₂_SL.1.1.2⟩
              have hv10 : v₁ = 0 := packedRun_injOn hc.inj hv₁ ⟨le_rfl, zero_le_one⟩
                (hend₁.trans ((h0.symm ▸ packedRun_zero a).trans (packedRun_zero c).symm))
              linarith [hv.1]
            have hp1_o : packedRun a u₁ ∈ openDiamond := by rw [packedRun_Ioo a h1]; exact packedC_mem_openDiamond _
            dsimp [StripL] at hx_SL; rw [dif_pos h1] at hx_SL
            obtain ⟨vc, hvc, hvc_eq, hc_L, _⟩ := crosscut_sides_of_line ha hb hc hc hbet hc_in hp1_o (Ku u₁ hu₁_SR.1)
            have hvc_id : vc = v₁ := packedRun_injOn hc.inj (Ioo_subset_Icc_self hvc) hv₁ (hvc_eq.trans hend₁.symm)
            have hv_pos : 0 < v := lt_of_le_of_ne hv.1 fun h0 => neg_one_notMem_openDiamond (by rwa [← h0, packedRun_zero] at hx_openD)
            exact Set.disjoint_left.1 ((Ku u₁ hu₁_SR.1).split_openDiamond hp1_o).2.2.1
              (hc_L ⟨v, ⟨hv_pos, hvc_id.symm ▸ hlt⟩, rfl⟩) hx_SL
          · have h2 : u₂ ∈ Ioo (0 : ℝ) 1 := by
              refine ⟨hu₁_SR.1.1.1.trans_lt hu₁_lt_u₂, lt_of_le_of_ne hu₂_SL.1.1.2 fun h1 => ?_⟩
              have hv21 : v₂ = 1 := packedRun_injOn hc.inj hv₂ ⟨zero_le_one, le_rfl⟩
                (hend₂.trans ((h1 ▸ packedRun_one a).trans (packedRun_one c).symm))
              linarith [hv.2]
            have hp2_o : packedRun a u₂ ∈ openDiamond := by rw [packedRun_Ioo a h2]; exact packedC_mem_openDiamond _
            dsimp [StripR] at hx_SR; rw [dif_pos h2] at hx_SR
            obtain ⟨vc, hvc, hvc_eq, _, hc_R⟩ := crosscut_sides_of_line ha hb hc hc hbet hc_in hp2_o (Ku u₂ hu₂_SL.1)
            have hvc_id : vc = v₂ := packedRun_injOn hc.inj (Ioo_subset_Icc_self hvc) hv₂ (hvc_eq.trans hend₂.symm)
            have hv_lt1 : v < 1 := lt_of_le_of_ne hv.2 fun h1 => one_notMem_openDiamond (by rwa [h1, packedRun_one] at hx_openD)
            exact Set.disjoint_left.1 ((Ku u₂ hu₂_SL.1).split_openDiamond hp2_o).2.2.1
              hx_SR (hc_R ⟨v, ⟨hvc_id.symm ▸ hgt, hv_lt1⟩, rfl⟩)
    exact ⟨⟨⟨⟨hxout, hx_openD⟩, hx_SL⟩, hx_SR⟩, hx_gap⟩
  -- Since `U₀` is nonempty, open, and closed in connected `jordanOut G.curve`, `U₀ = jordanOut G.curve`!
  have hOut_sub_U₀ : jordanOut G.curve ⊆ U₀ := by
    have hdisj_compl : Disjoint U₀ (jordanOut G.curve \ U₀) := disjoint_sdiff_self_right
    have hopen_compl : IsOpen (jordanOut G.curve \ U₀) := by
      have heq : jordanOut G.curve \ U₀ = jordanOut G.curve ∩ (closure U₀)ᶜ := by
        ext x; constructor
        · rintro ⟨hxo, hxn⟩; exact ⟨hxo, fun hcl => hxn (hU₀_clopen ⟨hcl, hxo⟩)⟩
        · rintro ⟨hxo, hnc⟩; exact ⟨hxo, fun h => hnc (subset_closure h)⟩
      rw [heq]; exact (JordanSides hJG).2.2.2.2.1.inter isClosed_closure.isOpen_compl
    exact (InteractingSLE.WangWu.isPreconnected_jordanOut hJG).subset_left_of_subset_union
      hU₀_open hopen_compl hdisj_compl (fun x hx => by by_cases h : x ∈ U₀; exact Or.inl h; exact Or.inr ⟨hx, h⟩)
      ⟨packedC z₀, hw_out, hw_U₀⟩
  -- Contradiction: `U₀ ⊆ closedDiamond` is bounded, whereas `jordanOut G.curve` is unbounded!
  have hU₀_bdd : IsBounded U₀ := isCompact_closedDiamond.isBounded.subset fun x hx =>
    ⟨hx.1.1.1.2.1.le, hx.1.1.1.2.2.le⟩
  exact (JordanSides hJG).2.2.2.2.2.2.1 (hU₀_bdd.subset hOut_sub_U₀)

/-! ### Part 6: Crossing (`Lens.crosses`) and global component order (Clauses 6 & 7 of `logPartition`) -/

/-- For any incident `Lens l` whose `points l.dom` is a component `U` of `a.gapRegion c`,
extract the unique `GapInterval a c` with `l.room = pt '' G.disk`, `l.entry = pt (packedRun a G.u₁)`,
and `l.exit = pt (packedRun a G.u₂)`. -/
theorem gapInterval_of_incident {a b c : Passage}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hc : ProperLine c.pos)
    (hbet : a.between b c) {l : Lens} (hl : l.incident a c) :
    ∃ G : GapInterval a.pos c.pos,
      l.room = pt '' G.disk ∧
      l.entry = pt (packedRun a.pos G.u₁) ∧
      l.exit = pt (packedRun a.pos G.u₂) := by
  obtain ⟨z₀, hz₀G, hU_eq⟩ := hl.2.1
  have hz₀_pack : packedC z₀ ∈ packedC '' (upSet a.pos ∩ downSet c.pos) := ⟨z₀, hz₀G, rfl⟩
  obtain ⟨G, hG_mem⟩ := exists_gapInterval_of_mem_gap ha hb hc hbet hz₀_pack
  have hG_comp := G.disk_isComp ha hb hc hbet
  have hpack_U : packedC '' points l.dom = G.disk := by
    have h1 : packedC '' points l.dom = connectedComponentIn (packedC '' (upSet a.pos ∩ downSet c.pos)) (packedC z₀) := by
      rw [hU_eq]
      have hhomeo : packedHomeomorph '' connectedComponentIn (upSet a.pos ∩ downSet c.pos) z₀ =
          connectedComponentIn (packedHomeomorph '' (upSet a.pos ∩ downSet c.pos)) (packedHomeomorph z₀) :=
        packedHomeomorph.image_connectedComponentIn _
      -- Pull back via subtype coercion `openDiamond → ℂ`:
      have hsub1 : packedC '' connectedComponentIn (upSet a.pos ∩ downSet c.pos) z₀ ⊆
          connectedComponentIn (packedC '' (upSet a.pos ∩ downSet c.pos)) (packedC z₀) :=
        (isPreconnected_connectedComponentIn.image _ continuous_packedC.continuousOn).subset_connectedComponentIn
          ⟨z₀, mem_connectedComponentIn hz₀G, rfl⟩
          (image_mono (connectedComponentIn_subset _ _))
      have hsub2 : connectedComponentIn (packedC '' (upSet a.pos ∩ downSet c.pos)) (packedC z₀) ⊆
          packedC '' connectedComponentIn (upSet a.pos ∩ downSet c.pos) z₀ := by
        intro w hw
        have hwD : w ∈ openDiamond := by
          obtain ⟨z, _, rfl⟩ := connectedComponentIn_subset _ _ hw; exact packedC_mem_openDiamond z
        refine ⟨unpackC w, ?_, packedC_unpackC hwD⟩
        have hpre : IsPreconnected (unpackC '' connectedComponentIn (packedC '' (upSet a.pos ∩ downSet c.pos)) (packedC z₀)) :=
          isPreconnected_connectedComponentIn.image _ (continuousOn_unpackC.mono fun y hy => by
            obtain ⟨z, _, rfl⟩ := connectedComponentIn_subset _ _ hy; exact packedC_mem_openDiamond z)
        have hsub : unpackC '' connectedComponentIn (packedC '' (upSet a.pos ∩ downSet c.pos)) (packedC z₀) ⊆
            upSet a.pos ∩ downSet c.pos := by
          rintro _ ⟨y, hy, rfl⟩
          obtain ⟨z, hz, rfl⟩ := connectedComponentIn_subset _ _ hy
          rwa [unpackC_packedC]
        exact hpre.subset_connectedComponentIn ⟨packedC z₀, mem_connectedComponentIn hz₀_pack, unpackC_packedC z₀⟩ hsub
          ⟨w, hw, rfl⟩
      exact Subset.antisymm hsub1 hsub2
    obtain ⟨w₁, hw₁, hG_eq⟩ := hG_comp
    rw [h1, hG_eq]
    exact (connectedComponentIn_eq (hG_eq ▸ hG_mem)).symm
  have hroom : l.room = pt '' G.disk := by
    unfold Lens.room; rw [← hpack_U, image_image]; rfl
  -- Identify `l.entry = pt (packedRun a.pos G.u₁)` and `l.exit = pt (packedRun a.pos G.u₂)` from `hl.2.2` (`l.walls`)!
  have hcl_room : closure l.room = pt '' (G.disk ∪ G.curve) := by
    rw [hroom, ← InteractingSLE.WangWu.closure_jordanIn (G.isJordan ha hc)]
    have hcomp : IsCompact (closure G.disk) :=
      (InteractingSLE.WangWu.isBounded_jordanIn (G.isJordan ha hc)).isCompact_closure
    refine (closure_minimal (image_mono subset_closure) (hcomp.image OnePoint.continuous_coe).isClosed).antisymm
      (image_closure_subset_closure_image OnePoint.continuous_coe)
  -- `l.entry` and `l.exit` lie in `a.packedLine.trace ∩ c.packedLine.trace ∩ closure l.room`!
  -- Wait: `l.walls a.packedLine c.packedLine` says:
  -- `a.packedLine.precedes l.entry l.exit`, `c.packedLine.precedes l.entry l.exit`,
  -- `(a.packedLine.between l.entry l.exit).openTrace = bank l.chart .right`,
  -- `(c.packedLine.between l.entry l.exit).openTrace = bank l.chart .left`.
  -- Since `l.chart` is a bijection `closure half → closure l.room` sending `half → l.room`,
  -- `bank l.chart .right ∪ bank l.chart .left ∪ {l.entry, l.exit} = closure l.room \ l.room = pt '' G.curve`!
  -- Since `l.entry ∈ a.packedLine.trace ∩ c.packedLine.trace` and `l.entry ∈ pt '' G.curve`,
  -- the ONLY points in `pt '' G.curve ∩ a.packedLine.trace ∩ c.packedLine.trace` are `pt (packedRun a G.u₁)` and `pt (packedRun a G.u₂)`!
  have hend_only : ∀ p : Sph, p ∈ a.packedLine.trace → p ∈ c.packedLine.trace → p ∈ closure l.room →
      p = pt (packedRun a.pos G.u₁) ∨ p = pt (packedRun a.pos G.u₂) := by
    intro p hpa hpc hpcl
    rw [hcl_room] at hpcl
    obtain ⟨w, hw, rfl⟩ := hpcl
    rcases hw with hdisk | (hwa | hwc)
    · exfalso
      -- `w ∈ G.disk ⊆ packedC '' (upSet a ∩ downSet c)`, disjoint from `a.packedLine.trace`!
      obtain ⟨z, ⟨hzu, _⟩, rfl⟩ := G.disk_subset_gap ha hb hc hbet hdisk
      rw [packedLine_trace ha] at hpa
      obtain ⟨w', ⟨u, hu, rfl⟩, hweq⟩ := hpa
      have hw_eq := OnePoint.coe_injective hweq
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · exact neg_one_notMem_openDiamond ((hw_eq ▸ packedRun_zero a.pos) ▸ packedC_mem_openDiamond z)
      · rcases eq_or_lt_of_le hu.2 with rfl | hu1
        · exact one_notMem_openDiamond ((hw_eq ▸ packedRun_one a.pos) ▸ packedC_mem_openDiamond z)
        · rw [packedRun_Ioo a.pos ⟨hu0, hu1⟩] at hw_eq
          exact (ha.sides'.2.2.2.1 ▸ Or.inl hzu : z ∉ range a.pos) ⟨_, packedC_injective hw_eq⟩
    · rw [arc_subArc_eq a.pos G.hu_lt] at hwa
      obtain ⟨u, hu, rfl⟩ := hwa
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hu.2 with rfl | hu1
        · exact Or.inr rfl
        · exfalso
          rw [packedLine_trace hc] at hpc
          obtain ⟨w', hw', hweq⟩ := hpc
          exact Set.disjoint_left.1 G.disj_a ⟨u, ⟨hu0, hu1⟩, rfl⟩ (OnePoint.coe_injective hweq ▸ hw')
    · rw [arc_subArc_eq c.pos G.hv_lt] at hwc
      obtain ⟨v, hv, rfl⟩ := hwc
      rcases eq_or_lt_of_le hv.1 with rfl | hv0
      · exact Or.inl (congrArg pt G.end₁.symm)
      · rcases eq_or_lt_of_le hv.2 with rfl | hv1
        · exact Or.inr (congrArg pt G.end₂.symm)
        · exfalso
          rw [packedLine_trace ha] at hpa
          obtain ⟨w', hw', hweq⟩ := hpa
          exact Set.disjoint_left.1 G.disj_c ⟨v, ⟨hv0, hv1⟩, rfl⟩ (OnePoint.coe_injective hweq ▸ hw')
  have hbij := hl.1.2.2.2.1
  have hent_cl : l.entry ∈ closure l.room := hbij.mapsTo (subset_closure (by
    -- `pt 0 ∈ closure half`
    exact N9_8.realPt_mem_closure_half 0) |> fun _ => N9_8.realPt_mem_closure_half 0)
  have hexit_cl : l.exit ∈ closure l.room := hbij.mapsTo (by
    -- `pole ∈ closure half`
    have ht := OnePoint.tendsto_coe_infty (X := ℂ)
    rw [Filter.coclosedCompact_eq_cocompact] at ht
    refine mem_closure_of_tendsto (ht.comp (tendsto_norm_atTop_iff_cobounded.1
      (show Tendsto (fun n : ℕ => ‖(((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I‖) atTop atTop by
        simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).congr fun n =>
          (abs_of_pos (by positivity : 0 < (n : ℝ) + 1)).symm))) ?_
    exact Eventually.of_forall fun n => by
      show pt ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I) ∈ half
      exact N4_5.pt_mem_half (by simp; positivity))
  have hent_ne_exit : l.entry ≠ l.exit := fun h =>
    (OnePoint.coe_ne_infty (0 : ℂ)) (hbij.injOn (N9_8.realPt_mem_closure_half 0)
      (by
        have ht := OnePoint.tendsto_coe_infty (X := ℂ)
        rw [Filter.coclosedCompact_eq_cocompact] at ht
        refine mem_closure_of_tendsto (ht.comp (tendsto_norm_atTop_iff_cobounded.1
          (show Tendsto (fun n : ℕ => ‖(((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I‖) atTop atTop by
            simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).congr fun n =>
              (abs_of_pos (by positivity : 0 < (n : ℝ) + 1)).symm))) ?_
        exact Eventually.of_forall fun n => N4_5.pt_mem_half (by simp; positivity)) h)
  have h1 := hend_only l.entry hl.2.2.1.1 hl.2.2.2.1.1 hent_cl
  have h2 := hend_only l.exit hl.2.2.1.2.1 hl.2.2.2.1.2.1 hexit_cl
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact (hent_ne_exit (h1.trans h2.symm)).elim
  · exact ⟨G, hroom, h1, h2⟩
  · exfalso
    -- `l.entry = pt (packedRun a G.u₂)` and `l.exit = pt (packedRun a G.u₁)` contradicts `a.packedLine.precedes l.entry l.exit`!
    have hpre := hl.2.2.1
    rw [h1, h2, packedLine_precedes_iff ha G.hu₂ G.hu₁] at hpre
    exact not_le_of_gt G.hu_lt hpre
  · exact (hent_ne_exit (h1.trans h2.symm)).elim

/-- **Clause 6 of `logPartition`**: every incident `Lens l` is crossed by `b.packedLine`! -/
theorem crosses_of_incident {a b c : Passage}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hc : ProperLine c.pos)
    (hbet : a.between b c)
    (hno_shared : ∀ r₁ r₂ : ℝ, r₁ < r₂ →
      ¬ (b.pos '' Icc r₁ r₂ ⊆ range a.pos) ∧ ¬ (b.pos '' Icc r₁ r₂ ⊆ range c.pos))
    {l : Lens} (hl : l.incident a c) :
    l.crosses b.packedLine := by
  obtain ⟨G, hroom, hentry, hexit⟩ := gapInterval_of_incident ha hb hc hbet hl
  have hord := sides_ordered_of_between ha hb hc hbet
  have hp1_c : packedRun a.pos G.u₁ ∈ contactSet a.pos c.pos :=
    ⟨⟨G.u₁, G.hu₁, rfl⟩, ⟨G.v₁, G.hv₁, G.end₁.symm⟩⟩
  have hp2_c : packedRun a.pos G.u₂ ∈ contactSet a.pos c.pos :=
    ⟨⟨G.u₂, G.hu₂, rfl⟩, ⟨G.v₂, G.hv₂, G.end₂.symm⟩⟩
  obtain ⟨w₁, hw₁, hwb₁⟩ := contactSet_subset_arc_b ha hb hc hbet hp1_c
  obtain ⟨w₂, hw₂, hwb₂⟩ := contactSet_subset_arc_b ha hb hc hbet hp2_c
  have hw_lt : w₁ < w₂ :=
    (contact_order_iff ha hb hc hb hbet hbet G.hu₁ G.hu₂ hw₁ hw₂ hp1_c hp2_c hwb₁.symm hwb₂.symm).1 G.hu_lt
  have hprec : b.packedLine.precedes l.entry l.exit := by
    rw [hentry, hexit, ← hwb₁, ← hwb₂, packedLine_precedes_iff hb hw₁ hw₂]
    exact hw_lt.le
  have hcl_room : closure l.room = pt '' (G.disk ∪ G.curve) := by
    rw [hroom, ← InteractingSLE.WangWu.closure_jordanIn (G.isJordan ha hc)]
    have hcomp : IsCompact (closure G.disk) :=
      (InteractingSLE.WangWu.isBounded_jordanIn (G.isJordan ha hc)).isCompact_closure
    refine (closure_minimal (image_mono subset_closure) (hcomp.image OnePoint.continuous_coe).isClosed).antisymm
      (image_closure_subset_closure_image OnePoint.continuous_coe)
  -- Show `packedRun b '' Ioo w₁ w₂ ⊆ G.disk ∪ G.curve` AND `packedRun b '' (Icc 0 1 \ Icc w₁ w₂) ∩ (G.disk ∪ G.curve) = ∅`!
  have hb_in_cl : ∀ w ∈ Icc w₁ w₂, packedRun b.pos w ∈ G.disk ∪ G.curve := by
    intro w hw
    rcases eq_or_lt_of_le hw.1 with rfl | hw_gt1
    · exact Or.inr (Or.inl (arc_subArc_eq a.pos G.hu_lt ▸ ⟨G.u₁, left_mem_Icc.2 G.hu_lt.le, hwb₁.symm⟩))
    · rcases eq_or_lt_of_le hw.2 with rfl | hw_lt2
      · exact Or.inr (Or.inl (arc_subArc_eq a.pos G.hu_lt ▸ ⟨G.u₂, right_mem_Icc.2 G.hu_lt.le, hwb₂.symm⟩))
      · have hw_oo : w ∈ Ioo (0 : ℝ) 1 := ⟨hw₁.1.trans_lt hw_gt1, hw_lt2.trans_le hw₂.2⟩
        -- `packedRun b w = packedC (b (logit w))`, and `b (logit w) ∈ closure (upSet a) ∩ closure (downSet c)`!
        rw [packedRun_Ioo b.pos hw_oo]
        let z := b.pos (Real.log (w / (1 - w)))
        have hz_mem : z ∈ closure (upSet a.pos) ∩ closure (downSet c.pos) := hbet (mem_range_self _)
        by_cases hz_gap : z ∈ upSet a.pos ∩ downSet c.pos
        · -- By exhaustion, `packedC z ∈ G'.disk` for some `GapInterval G'`, and by crosscuts at `u₁, u₂`, `G' = G`!
          obtain ⟨G', hG'⟩ := exists_gapInterval_of_mem_gap ha hb hc hbet ⟨z, hz_gap, rfl⟩
          -- Show `G'.u₁ = G.u₁` and `G'.u₂ = G.u₂` (so `G'.disk = G.disk`)!
          have hG'eq : G'.u₁ = G.u₁ ∧ G'.u₂ = G.u₂ := by
            -- Look at crosscuts at `G.u₁` (if `0 < G.u₁`) and `G.u₂` (if `G.u₂ < 1`):
            -- Since `w₁ < w < w₂`, `packedRun b w` lies in `K₁.rightHalf` (if `0 < G.u₁`) and `K₂.leftHalf` (if `G.u₂ < 1`),
            -- forcing `G.u₁ ≤ G'.u₁` and `G'.u₂ ≤ G.u₂`! Since `Ioo G.u₁ G.u₂` has NO contacts, `G'.u₁ = G.u₁` and `G'.u₂ = G.u₂`!
            have hle1 : G.u₁ ≤ G'.u₁ := by
              by_contra hlt; push_neg at hlt
              have hu1_oo : G.u₁ ∈ Ioo (0 : ℝ) 1 := ⟨G'.hu₁.1.trans_lt hlt, G.hu_lt.trans_le G.hu₂.2⟩
              -- Wait: `G'.u₁ < G.u₁`! If `G.u₁ < G'.u₂`, then `G.u₁ ∈ Ioo G'.u₁ G'.u₂` is a contact in `G'`, impossible!
              -- So `G'.u₂ ≤ G.u₁`! Then take crosscut `K₁` at `G.u₁`: `G'.disk ⊆ K₁.leftHalf`, whereas `packedRun b w ∈ K₁.rightHalf`!
              have hle_u2 : G'.u₂ ≤ G.u₁ := by
                by_contra hgt; push_neg at hgt
                exact Set.disjoint_left.1 G'.disj_a ⟨G.u₁, ⟨hlt, hgt⟩, rfl⟩ hp1_c.2
              have hp1_a : packedRun a.pos G.u₁ ∈ packedC '' range a.pos := packedRun_image_Ioo a.pos ▸ ⟨G.u₁, hu1_oo, rfl⟩
              have hp1_o : packedRun a.pos G.u₁ ∈ openDiamond := by obtain ⟨y, _, hy⟩ := hp1_a; exact hy ▸ packedC_mem_openDiamond y
              have hp1_c' : packedRun a.pos G.u₁ ∈ packedC '' range c.pos := by
                rw [G.end₁]
                have hv1_oo : G.v₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne G.hv₁.1 fun h0 =>
                  neg_one_notMem_openDiamond (by rw [← h0, packedRun_zero] at hp1_o; exact hp1_o), G.hv_lt.trans_le G.hv₂.2⟩
                exact packedRun_image_Ioo c.pos ▸ ⟨G.v₁, hv1_oo, rfl⟩
              obtain ⟨K₁⟩ := exists_verticalCrosscut ha hb hc hbet hp1_a hp1_c'
              obtain ⟨wb, hwb_oo, hwb_eq, _, hb_R⟩ := crosscut_sides_of_line ha hb hc hb hbet hbet hp1_o K₁
              have hwb_id : wb = w₁ := packedRun_injOn hb.inj (Ioo_subset_Icc_self hwb_oo) hw₁ (hwb_eq.trans hwb₁.symm)
              have hz_R : packedC z ∈ K₁.rightHalf := by
                have := hb_R ⟨w, ⟨hwb_id.symm ▸ hw_gt1, hw_oo.2⟩, rfl⟩
                rwa [packedRun_Ioo b.pos hw_oo] at this
              -- Meanwhile `G'.disk` is connected, misses `arc K₁.k`, and touches `packedRun a ((G'.u₁ + G'.u₂)/2) ∈ K₁.leftHalf`!
              have ha_in : range a.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos) :=
                fun y hy => ⟨(ha.subset_closure_sides hy).1, hord.2.2.1 hy⟩
              obtain ⟨ua, hua, hua_eq, ha_L, _⟩ := crosscut_sides_of_line ha hb hc ha hbet ha_in hp1_o K₁
              have hua_id : ua = G.u₁ := packedRun_injOn ha.inj (Ioo_subset_Icc_self hua) G.hu₁ hua_eq
              have hmid_L : packedRun a.pos ((G'.u₁ + G'.u₂) / 2) ∈ K₁.leftHalf :=
                ha_L ⟨(G'.u₁ + G'.u₂) / 2, ⟨by linarith [G'.hu_lt, G'.hu₁.1], by rw [hua_id]; linarith [G'.hu_lt, hle_u2]⟩, rfl⟩
              have hG'_miss_K : G'.disk ⊆ (arc K₁.k)ᶜ := fun x hx ⟨r, hr, hreq⟩ => by
                obtain ⟨y, ⟨hyu, hyd⟩, hyEq⟩ := G'.disk_subset_gap ha hb hc hbet hx
                rcases lt_trichotomy r (1 / 2) with hrlt | rfl | hrgt
                · rcases eq_or_lt_of_le hr.1 with rfl | hr0
                  · rw [K₁.arc_k.2.2.1] at hreq; have := (packedC_mem_openDiamond y).2; rw [hyEq, ← hreq] at this; norm_num at this
                  · obtain ⟨y', hy'D, hy'Eq⟩ := K₁.lower_sub ⟨r, ⟨hr0, hrlt⟩, rfl⟩
                    exact Set.disjoint_left.1 ha.sides'.2.2.1 hyu (packedC_injective (hyEq.trans (hreq.symm.trans hy'Eq.symm)) ▸ hy'D)
                · rw [K₁.p_eq] at hreq
                  have hx_a : y ∈ range a.pos := by
                    rw [packedRun_Ioo a.pos hu1_oo] at hreq
                    exact ⟨_, packedC_injective (hreq.trans hyEq.symm)⟩
                  exact (ha.sides'.2.2.2.1 ▸ Or.inl hyu : y ∉ range a.pos) hx_a
                · rcases eq_or_lt_of_le hr.2 with rfl | hr1
                  · rw [K₁.arc_k.2.2.2] at hreq; have := (packedC_mem_openDiamond y).2; rw [hyEq, ← hreq] at this; norm_num at this
                  · obtain ⟨y', hy'U, hy'Eq⟩ := K₁.upper_sub ⟨r, ⟨hrgt, hr1⟩, rfl⟩
                    exact Set.disjoint_left.1 hc.sides'.2.2.1 (packedC_injective (hyEq.trans (hreq.symm.trans hy'Eq.symm)) ▸ hy'U) hyd
              have hG'_LR : G'.disk ⊆ K₁.leftHalf ∪ K₁.rightHalf := fun x hx => by
                rw [(K₁.split_openDiamond hp1_o).2.2.2]
                obtain ⟨y, _, rfl⟩ := G'.disk_subset_gap ha hb hc hbet hx
                exact ⟨packedC_mem_openDiamond y, hG'_miss_K hx⟩
              have hmid_cl : packedRun a.pos ((G'.u₁ + G'.u₂) / 2) ∈ closure G'.disk := by
                rw [InteractingSLE.WangWu.closure_jordanIn (G'.isJordan ha hc)]
                exact Or.inr (Or.inl (arc_subArc_eq a.pos G'.hu_lt ▸ ⟨_, ⟨by linarith [G'.hu_lt], by linarith [G'.hu_lt]⟩, rfl⟩))
              obtain ⟨x₀, hx₀L, hx₀G'⟩ := mem_closure_iff.1 hmid_cl _
                (InteractingSLE.WangWu.isOpen_jordanIn (K₁.isJordan_left hp1_o)) hmid_L
              have hG'_L := (InteractingSLE.WangWu.isPreconnected_jordanIn (G'.isJordan ha hc)).subset_left_of_subset_union
                (InteractingSLE.WangWu.isOpen_jordanIn (K₁.isJordan_left hp1_o))
                (InteractingSLE.WangWu.isOpen_jordanIn (K₁.isJordan_right hp1_o))
                (K₁.split_openDiamond hp1_o).2.2.1 hG'_LR ⟨x₀, hx₀G', hx₀L⟩
              exact Set.disjoint_left.1 (K₁.split_openDiamond hp1_o).2.2.1 (hG'_L hG') hz_R
            have hle2 : G'.u₂ ≤ G.u₂ := by
              by_contra hgt; push_neg at hgt
              have hu2_oo : G.u₂ ∈ Ioo (0 : ℝ) 1 := ⟨G.hu₁.1.trans_lt G.hu_lt, hgt.trans_le G'.hu₂.2⟩
              have hle_u1 : G.u₂ ≤ G'.u₁ := by
                by_contra hlt; push_neg at hlt
                exact Set.disjoint_left.1 G'.disj_a ⟨G.u₂, ⟨hlt, hgt⟩, rfl⟩ hp2_c.2
              have hp2_a : packedRun a.pos G.u₂ ∈ packedC '' range a.pos := packedRun_image_Ioo a.pos ▸ ⟨G.u₂, hu2_oo, rfl⟩
              have hp2_o : packedRun a.pos G.u₂ ∈ openDiamond := by obtain ⟨y, _, hy⟩ := hp2_a; exact hy ▸ packedC_mem_openDiamond y
              have hp2_c' : packedRun a.pos G.u₂ ∈ packedC '' range c.pos := by
                rw [G.end₂]
                have hv2_oo : G.v₂ ∈ Ioo (0 : ℝ) 1 := ⟨G.hv₁.1.trans_lt G.hv_lt, lt_of_le_of_ne G.hv₂.2 fun h1 =>
                  one_notMem_openDiamond (by rw [h1, packedRun_one] at hp2_o; exact hp2_o)⟩
                exact packedRun_image_Ioo c.pos ▸ ⟨G.v₂, hv2_oo, rfl⟩
              obtain ⟨K₂⟩ := exists_verticalCrosscut ha hb hc hbet hp2_a hp2_c'
              obtain ⟨wb, hwb_oo, hwb_eq, hb_L, _⟩ := crosscut_sides_of_line ha hb hc hb hbet hbet hp2_o K₂
              have hwb_id : wb = w₂ := packedRun_injOn hb.inj (Ioo_subset_Icc_self hwb_oo) hw₂ (hwb_eq.trans hwb₂.symm)
              have hz_L : packedC z ∈ K₂.leftHalf := by
                have := hb_L ⟨w, ⟨hw_oo.1, hwb_id.symm ▸ hw_lt2⟩, rfl⟩
                rwa [packedRun_Ioo b.pos hw_oo] at this
              have ha_in : range a.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos) :=
                fun y hy => ⟨(ha.subset_closure_sides hy).1, hord.2.2.1 hy⟩
              obtain ⟨ua, hua, hua_eq, _, ha_R⟩ := crosscut_sides_of_line ha hb hc ha hbet ha_in hp2_o K₂
              have hua_id : ua = G.u₂ := packedRun_injOn ha.inj (Ioo_subset_Icc_self hua) G.hu₂ hua_eq
              have hmid_R : packedRun a.pos ((G'.u₁ + G'.u₂) / 2) ∈ K₂.rightHalf :=
                ha_R ⟨(G'.u₁ + G'.u₂) / 2, ⟨by rw [hua_id]; linarith [G'.hu_lt, hle_u1], by linarith [G'.hu_lt, G'.hu₂.2]⟩, rfl⟩
              have hG'_miss_K : G'.disk ⊆ (arc K₂.k)ᶜ := fun x hx ⟨r, hr, hreq⟩ => by
                obtain ⟨y, ⟨hyu, hyd⟩, hyEq⟩ := G'.disk_subset_gap ha hb hc hbet hx
                rcases lt_trichotomy r (1 / 2) with hrlt | rfl | hrgt
                · rcases eq_or_lt_of_le hr.1 with rfl | hr0
                  · rw [K₂.arc_k.2.2.1] at hreq; have := (packedC_mem_openDiamond y).2; rw [hyEq, ← hreq] at this; norm_num at this
                  · obtain ⟨y', hy'D, hy'Eq⟩ := K₂.lower_sub ⟨r, ⟨hr0, hrlt⟩, rfl⟩
                    exact Set.disjoint_left.1 ha.sides'.2.2.1 hyu (packedC_injective (hyEq.trans (hreq.symm.trans hy'Eq.symm)) ▸ hy'D)
                · rw [K₂.p_eq] at hreq
                  have hx_a : y ∈ range a.pos := by
                    rw [packedRun_Ioo a.pos hu2_oo] at hreq
                    exact ⟨_, packedC_injective (hreq.trans hyEq.symm)⟩
                  exact (ha.sides'.2.2.2.1 ▸ Or.inl hyu : y ∉ range a.pos) hx_a
                · rcases eq_or_lt_of_le hr.2 with rfl | hr1
                  · rw [K₂.arc_k.2.2.2] at hreq; have := (packedC_mem_openDiamond y).2; rw [hyEq, ← hreq] at this; norm_num at this
                  · obtain ⟨y', hy'U, hy'Eq⟩ := K₂.upper_sub ⟨r, ⟨hrgt, hr1⟩, rfl⟩
                    exact Set.disjoint_left.1 hc.sides'.2.2.1 (packedC_injective (hyEq.trans (hreq.symm.trans hy'Eq.symm)) ▸ hy'U) hyd
              have hG'_LR : G'.disk ⊆ K₂.rightHalf ∪ K₂.leftHalf := fun x hx => by
                rw [union_comm, (K₂.split_openDiamond hp2_o).2.2.2]
                obtain ⟨y, _, rfl⟩ := G'.disk_subset_gap ha hb hc hbet hx
                exact ⟨packedC_mem_openDiamond y, hG'_miss_K hx⟩
              have hmid_cl : packedRun a.pos ((G'.u₁ + G'.u₂) / 2) ∈ closure G'.disk := by
                rw [InteractingSLE.WangWu.closure_jordanIn (G'.isJordan ha hc)]
                exact Or.inr (Or.inl (arc_subArc_eq a.pos G'.hu_lt ▸ ⟨_, ⟨by linarith [G'.hu_lt], by linarith [G'.hu_lt]⟩, rfl⟩))
              obtain ⟨x₀, hx₀R, hx₀G'⟩ := mem_closure_iff.1 hmid_cl _
                (InteractingSLE.WangWu.isOpen_jordanIn (K₂.isJordan_right hp2_o)) hmid_R
              have hG'_R := (InteractingSLE.WangWu.isPreconnected_jordanIn (G'.isJordan ha hc)).subset_left_of_subset_union
                (InteractingSLE.WangWu.isOpen_jordanIn (K₂.isJordan_right hp2_o))
                (InteractingSLE.WangWu.isOpen_jordanIn (K₂.isJordan_left hp2_o))
                (K₂.split_openDiamond hp2_o).2.2.1.symm hG'_LR ⟨x₀, hx₀G', hx₀R⟩
              exact Set.disjoint_left.1 (K₂.split_openDiamond hp2_o).2.2.1 hz_L (hG'_R hG')
            constructor
            · refine le_antisymm ?_ hle1
              by_contra hgt; push_neg at hgt
              exact Set.disjoint_left.1 G.disj_a ⟨G'.u₁, ⟨hgt, G'.hu_lt.trans_le hle2⟩, rfl⟩
                ⟨G'.v₁, G'.hv₁, G'.end₁.symm⟩
            · refine le_antisymm hle2 ?_
              by_contra hlt; push_neg at hlt
              exact Set.disjoint_left.1 G.disj_a ⟨G'.u₂, ⟨hle1.trans_lt G'.hu_lt, hlt⟩, rfl⟩
                ⟨G'.v₂, G'.hv₂, G'.end₂.symm⟩
          have hG'v : G'.v₁ = G.v₁ ∧ G'.v₂ = G.v₂ :=
            ⟨packedRun_injOn hc.inj G'.hv₁ G.hv₁ (G'.end₁.symm.trans (hG'eq.1 ▸ G.end₁)),
             packedRun_injOn hc.inj G'.hv₂ G.hv₂ (G'.end₂.symm.trans (hG'eq.2 ▸ G.end₂))⟩
          have hcurve_eq : G'.curve = G.curve := by
            unfold GapInterval.curve
            rw [arc_subArc_eq a.pos G'.hu_lt, arc_subArc_eq a.pos G.hu_lt,
              arc_subArc_eq c.pos G'.hv_lt, arc_subArc_eq c.pos G.hv_lt,
              hG'eq.1, hG'eq.2, hG'v.1, hG'v.2]
          exact Or.inl (by unfold GapInterval.disk at hG' ⊢; rwa [hcurve_eq] at hG')
        · -- `z ∈ range a.pos ∪ range c.pos`! Since `w ∈ Ioo w₁ w₂`, it lies on `packedRun a '' Ioo G.u₁ G.u₂` or `packedRun c '' Ioo G.v₁ G.v₂`!
          have hz_wall : z ∈ range a.pos ∨ z ∈ range c.pos := by
            by_contra hnot; push_neg at hnot
            have h1 : z ∈ upSet a.pos := (ha.sides'.2.2.2.1.symm ▸ hnot.1 : z ∈ upSet a.pos ∪ downSet a.pos).resolve_right
              fun hd => ha.sides'.2.2.1.symm.closure_right.le_bot ⟨hd, hz_mem.1⟩
            have h2 : z ∈ downSet c.pos := (hc.sides'.2.2.2.1.symm ▸ hnot.2 : z ∈ upSet c.pos ∪ downSet c.pos).resolve_left
              fun hu => hc.sides'.2.2.1.closure_right.le_bot ⟨hu, hz_mem.2⟩
            exact hz_gap ⟨h1, h2⟩
          rcases hz_wall with hza | hzc
          · obtain ⟨u, hu, hueq⟩ : packedC z ∈ packedRun a.pos '' Ioo 0 1 := packedRun_image_Ioo a.pos ▸ ⟨z, hza, rfl⟩
            have hu_in : u ∈ Icc G.u₁ G.u₂ := by
              -- By crosscuts at `G.u₁` and `G.u₂`, `packedRun a u = packedRun b w` must have `u ∈ Icc G.u₁ G.u₂`!
              constructor
              · by_contra hlt; push_neg at hlt
                have hu1_oo : G.u₁ ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hlt, G.hu_lt.trans_le G.hu₂.2⟩
                have hp1_a : packedRun a.pos G.u₁ ∈ packedC '' range a.pos := packedRun_image_Ioo a.pos ▸ ⟨G.u₁, hu1_oo, rfl⟩
                have hp1_o : packedRun a.pos G.u₁ ∈ openDiamond := by obtain ⟨y, _, hy⟩ := hp1_a; exact hy ▸ packedC_mem_openDiamond y
                have hp1_c' : packedRun a.pos G.u₁ ∈ packedC '' range c.pos := by
                  rw [G.end₁]
                  have hv1_oo : G.v₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne G.hv₁.1 fun h0 =>
                    neg_one_notMem_openDiamond (by rw [← h0, packedRun_zero] at hp1_o; exact hp1_o), G.hv_lt.trans_le G.hv₂.2⟩
                  exact packedRun_image_Ioo c.pos ▸ ⟨G.v₁, hv1_oo, rfl⟩
                obtain ⟨K₁⟩ := exists_verticalCrosscut ha hb hc hbet hp1_a hp1_c'
                have ha_in : range a.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos) :=
                  fun y hy => ⟨(ha.subset_closure_sides hy).1, hord.2.2.1 hy⟩
                obtain ⟨ua, hua, hua_eq, ha_L, _⟩ := crosscut_sides_of_line ha hb hc ha hbet ha_in hp1_o K₁
                obtain ⟨wb, hwb_oo, hwb_eq, _, hb_R⟩ := crosscut_sides_of_line ha hb hc hb hbet hbet hp1_o K₁
                have hua_id : ua = G.u₁ := packedRun_injOn ha.inj (Ioo_subset_Icc_self hua) G.hu₁ hua_eq
                have hwb_id : wb = w₁ := packedRun_injOn hb.inj (Ioo_subset_Icc_self hwb_oo) hw₁ (hwb_eq.trans hwb₁.symm)
                have hL : packedC z ∈ K₁.leftHalf := hueq ▸ ha_L ⟨u, ⟨hu.1, hua_id.symm ▸ hlt⟩, rfl⟩
                have hR : packedC z ∈ K₁.rightHalf := by
                  have := hb_R ⟨w, ⟨hwb_id.symm ▸ hw_gt1, hw_oo.2⟩, rfl⟩; rwa [packedRun_Ioo b.pos hw_oo] at this
                exact Set.disjoint_left.1 (K₁.split_openDiamond hp1_o).2.2.1 hL hR
              · by_contra hgt; push_neg at hgt
                have hu2_oo : G.u₂ ∈ Ioo (0 : ℝ) 1 := ⟨G.hu₁.1.trans_lt G.hu_lt, hgt.trans hu.2⟩
                have hp2_a : packedRun a.pos G.u₂ ∈ packedC '' range a.pos := packedRun_image_Ioo a.pos ▸ ⟨G.u₂, hu2_oo, rfl⟩
                have hp2_o : packedRun a.pos G.u₂ ∈ openDiamond := by obtain ⟨y, _, hy⟩ := hp2_a; exact hy ▸ packedC_mem_openDiamond y
                have hp2_c' : packedRun a.pos G.u₂ ∈ packedC '' range c.pos := by
                  rw [G.end₂]
                  have hv2_oo : G.v₂ ∈ Ioo (0 : ℝ) 1 := ⟨G.hv₁.1.trans_lt G.hv_lt, lt_of_le_of_ne G.hv₂.2 fun h1 =>
                    one_notMem_openDiamond (by rw [h1, packedRun_one] at hp2_o; exact hp2_o)⟩
                  exact packedRun_image_Ioo c.pos ▸ ⟨G.v₂, hv2_oo, rfl⟩
                obtain ⟨K₂⟩ := exists_verticalCrosscut ha hb hc hbet hp2_a hp2_c'
                have ha_in : range a.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos) :=
                  fun y hy => ⟨(ha.subset_closure_sides hy).1, hord.2.2.1 hy⟩
                obtain ⟨ua, hua, hua_eq, _, ha_R⟩ := crosscut_sides_of_line ha hb hc ha hbet ha_in hp2_o K₂
                obtain ⟨wb, hwb_oo, hwb_eq, hb_L, _⟩ := crosscut_sides_of_line ha hb hc hb hbet hbet hp2_o K₂
                have hua_id : ua = G.u₂ := packedRun_injOn ha.inj (Ioo_subset_Icc_self hua) G.hu₂ hua_eq
                have hwb_id : wb = w₂ := packedRun_injOn hb.inj (Ioo_subset_Icc_self hwb_oo) hw₂ (hwb_eq.trans hwb₂.symm)
                have hR : packedC z ∈ K₂.rightHalf := hueq ▸ ha_R ⟨u, ⟨hua_id.symm ▸ hgt, hu.2⟩, rfl⟩
                have hL : packedC z ∈ K₂.leftHalf := by
                  have := hb_L ⟨w, ⟨hw_oo.1, hwb_id.symm ▸ hw_lt2⟩, rfl⟩; rwa [packedRun_Ioo b.pos hw_oo] at this
                exact Set.disjoint_left.1 (K₂.split_openDiamond hp2_o).2.2.1 hL hR
            exact Or.inr (Or.inl (arc_subArc_eq a.pos G.hu_lt ▸ ⟨u, hu_in, hueq⟩))
          · obtain ⟨v, hv, hveq⟩ : packedC z ∈ packedRun c.pos '' Ioo 0 1 := packedRun_image_Ioo c.pos ▸ ⟨z, hzc, rfl⟩
            have hv_in : v ∈ Icc G.v₁ G.v₂ := by
              constructor
              · by_contra hlt; push_neg at hlt
                have hv1_oo : G.v₁ ∈ Ioo (0 : ℝ) 1 := ⟨hv.1.trans hlt, G.hv_lt.trans_le G.hv₂.2⟩
                have hp1_c' : packedRun a.pos G.u₁ ∈ packedC '' range c.pos := G.end₁.symm ▸ (packedRun_image_Ioo c.pos ▸ ⟨G.v₁, hv1_oo, rfl⟩)
                have hp1_o : packedRun a.pos G.u₁ ∈ openDiamond := by obtain ⟨y, _, hy⟩ := hp1_c'; exact hy ▸ packedC_mem_openDiamond y
                have hp1_a : packedRun a.pos G.u₁ ∈ packedC '' range a.pos := by
                  have hu1_oo : G.u₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne G.hu₁.1 fun h0 =>
                    neg_one_notMem_openDiamond (by rw [← h0, packedRun_zero] at hp1_o; exact hp1_o), G.hu_lt.trans_le G.hu₂.2⟩
                  exact packedRun_image_Ioo a.pos ▸ ⟨G.u₁, hu1_oo, rfl⟩
                obtain ⟨K₁⟩ := exists_verticalCrosscut ha hb hc hbet hp1_a hp1_c'
                have hc_in : range c.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos) :=
                  fun y hy => ⟨hord.2.1 hy, (hc.subset_closure_sides hy).2⟩
                obtain ⟨vc, hvc, hvc_eq, hc_L, _⟩ := crosscut_sides_of_line ha hb hc hc hbet hc_in hp1_o K₁
                obtain ⟨wb, hwb_oo, hwb_eq, _, hb_R⟩ := crosscut_sides_of_line ha hb hc hb hbet hbet hp1_o K₁
                have hvc_id : vc = G.v₁ := packedRun_injOn hc.inj (Ioo_subset_Icc_self hvc) G.hv₁ (hvc_eq.trans G.end₁)
                have hwb_id : wb = w₁ := packedRun_injOn hb.inj (Ioo_subset_Icc_self hwb_oo) hw₁ (hwb_eq.trans hwb₁.symm)
                have hL : packedC z ∈ K₁.leftHalf := hveq ▸ hc_L ⟨v, ⟨hv.1, hvc_id.symm ▸ hlt⟩, rfl⟩
                have hR : packedC z ∈ K₁.rightHalf := by
                  have := hb_R ⟨w, ⟨hwb_id.symm ▸ hw_gt1, hw_oo.2⟩, rfl⟩; rwa [packedRun_Ioo b.pos hw_oo] at this
                exact Set.disjoint_left.1 (K₁.split_openDiamond hp1_o).2.2.1 hL hR
              · by_contra hgt; push_neg at hgt
                have hv2_oo : G.v₂ ∈ Ioo (0 : ℝ) 1 := ⟨G.hv₁.1.trans_lt G.hv_lt, hgt.trans hv.2⟩
                have hp2_c' : packedRun a.pos G.u₂ ∈ packedC '' range c.pos := G.end₂.symm ▸ (packedRun_image_Ioo c.pos ▸ ⟨G.v₂, hv2_oo, rfl⟩)
                have hp2_o : packedRun a.pos G.u₂ ∈ openDiamond := by obtain ⟨y, _, hy⟩ := hp2_c'; exact hy ▸ packedC_mem_openDiamond y
                have hp2_a : packedRun a.pos G.u₂ ∈ packedC '' range a.pos := by
                  have hu2_oo : G.u₂ ∈ Ioo (0 : ℝ) 1 := ⟨G.hu₁.1.trans_lt G.hu_lt, lt_of_le_of_ne G.hu₂.2 fun h1 =>
                    one_notMem_openDiamond (by rw [h1, packedRun_one] at hp2_o; exact hp2_o)⟩
                  exact packedRun_image_Ioo a.pos ▸ ⟨G.u₂, hu2_oo, rfl⟩
                obtain ⟨K₂⟩ := exists_verticalCrosscut ha hb hc hbet hp2_a hp2_c'
                have hc_in : range c.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos) :=
                  fun y hy => ⟨hord.2.1 hy, (hc.subset_closure_sides hy).2⟩
                obtain ⟨vc, hvc, hvc_eq, _, hc_R⟩ := crosscut_sides_of_line ha hb hc hc hbet hc_in hp2_o K₂
                obtain ⟨wb, hwb_oo, hwb_eq, hb_L, _⟩ := crosscut_sides_of_line ha hb hc hb hbet hbet hp2_o K₂
                have hvc_id : vc = G.v₂ := packedRun_injOn hc.inj (Ioo_subset_Icc_self hvc) G.hv₂ (hvc_eq.trans G.end₂)
                have hwb_id : wb = w₂ := packedRun_injOn hb.inj (Ioo_subset_Icc_self hwb_oo) hw₂ (hwb_eq.trans hwb₂.symm)
                have hR : packedC z ∈ K₂.rightHalf := hveq ▸ hc_R ⟨v, ⟨hvc_id.symm ▸ hgt, hv.2⟩, rfl⟩
                have hL : packedC z ∈ K₂.leftHalf := by
                  have := hb_L ⟨w, ⟨hw_oo.1, hwb_id.symm ▸ hw_lt2⟩, rfl⟩; rwa [packedRun_Ioo b.pos hw_oo] at this
                exact Set.disjoint_left.1 (K₂.split_openDiamond hp2_o).2.2.1 hL hR
            exact Or.inr (Or.inr (arc_subArc_eq c.pos G.hv_lt ▸ ⟨v, hv_in, hveq⟩))
  -- Also if `w ∈ Icc 0 1 \ Icc w₁ w₂`, then `packedRun b w ∉ G.disk ∪ G.curve`!
  have hb_out_cl : ∀ w ∈ Icc (0 : ℝ) 1, w ∉ Icc w₁ w₂ → packedRun b.pos w ∉ G.disk ∪ G.curve := by
    intro w hw hnot hm
    simp only [mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hlt | hgt
    · -- `0 ≤ w < w₁`, so `0 < G.u₁ < 1` (since `w₁ > 0` forces `packedRun b w₁ = packedRun a G.u₁ ≠ -1`)!
      have hw1_pos : 0 < w₁ := hw.1.trans_lt hlt
      have hu1_oo : G.u₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne G.hu₁.1 fun h0 =>
        hw1_pos.ne' (packedRun_injOn hb.inj hw₁ ⟨le_rfl, zero_le_one⟩ (hwb₁.trans ((h0.symm ▸ packedRun_zero a.pos).trans (packedRun_zero b.pos).symm))),
        G.hu_lt.trans_le G.hu₂.2⟩
      have hp1_a : packedRun a.pos G.u₁ ∈ packedC '' range a.pos := packedRun_image_Ioo a.pos ▸ ⟨G.u₁, hu1_oo, rfl⟩
      have hp1_o : packedRun a.pos G.u₁ ∈ openDiamond := by obtain ⟨y, _, hy⟩ := hp1_a; exact hy ▸ packedC_mem_openDiamond y
      have hp1_c' : packedRun a.pos G.u₁ ∈ packedC '' range c.pos := by
        rw [G.end₁]
        have hv1_oo : G.v₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne G.hv₁.1 fun h0 =>
          neg_one_notMem_openDiamond (by rw [← h0, packedRun_zero] at hp1_o; exact hp1_o), G.hv_lt.trans_le G.hv₂.2⟩
        exact packedRun_image_Ioo c.pos ▸ ⟨G.v₁, hv1_oo, rfl⟩
      obtain ⟨K₁⟩ := exists_verticalCrosscut ha hb hc hbet hp1_a hp1_c'
      have ha_in : range a.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos) :=
        fun y hy => ⟨(ha.subset_closure_sides hy).1, hord.2.2.1 hy⟩
      have hc_in : range c.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos) :=
        fun y hy => ⟨hord.2.1 hy, (hc.subset_closure_sides hy).2⟩
      obtain ⟨wb, hwb_oo, hwb_eq, hb_L, _⟩ := crosscut_sides_of_line ha hb hc hb hbet hbet hp1_o K₁
      have hwb_id : wb = w₁ := packedRun_injOn hb.inj (Ioo_subset_Icc_self hwb_oo) hw₁ (hwb_eq.trans hwb₁.symm)
      obtain ⟨ua, hua, hua_eq, _, ha_R⟩ := crosscut_sides_of_line ha hb hc ha hbet ha_in hp1_o K₁
      have hua_id : ua = G.u₁ := packedRun_injOn ha.inj (Ioo_subset_Icc_self hua) G.hu₁ hua_eq
      obtain ⟨vc, hvc, hvc_eq, _, hc_R⟩ := crosscut_sides_of_line ha hb hc hc hbet hc_in hp1_o K₁
      have hvc_id : vc = G.v₁ := packedRun_injOn hc.inj (Ioo_subset_Icc_self hvc) G.hv₁ (hvc_eq.trans G.end₁)
      -- First rule out `w = 0` (`-1 ∉ G.disk ∪ G.curve` because `G.u₁ > 0` and `G.v₁ > 0`!)
      rcases eq_or_lt_of_le hw.1 with rfl | hw_pos
      · rw [packedRun_zero] at hm
        rcases hm with hdisk | (hwa | hwc)
        · obtain ⟨y, _, hy⟩ := G.disk_subset_gap ha hb hc hbet hdisk
          exact neg_one_notMem_openDiamond (hy ▸ packedC_mem_openDiamond y)
        · rw [arc_subArc_eq a.pos G.hu_lt] at hwa
          obtain ⟨u, hu, hueq⟩ := hwa
          have : u = 0 := packedRun_injOn ha.inj ⟨G.hu₁.1.trans hu.1, hu.2.trans G.hu₂.2⟩ ⟨le_rfl, zero_le_one⟩
            (hueq.trans (packedRun_zero a.pos).symm)
          linarith [hu1_oo.1, hu.1]
        · rw [arc_subArc_eq c.pos G.hv_lt] at hwc
          obtain ⟨v, hv, hveq⟩ := hwc
          have : v = 0 := packedRun_injOn hc.inj ⟨G.hv₁.1.trans hv.1, hv.2.trans G.hv₂.2⟩ ⟨le_rfl, zero_le_one⟩
            (hveq.trans (packedRun_zero c.pos).symm)
          have hv1_pos : 0 < G.v₁ := lt_of_le_of_ne G.hv₁.1 fun h0 =>
            neg_one_notMem_openDiamond (by rw [G.end₁, ← h0, packedRun_zero] at hp1_o; exact hp1_o)
          linarith [hv1_pos, hv.1]
      · -- `0 < w < w₁`: `packedRun b w ∈ K₁.leftHalf`, whereas `G.disk ∪ G.curve \ {p₁} ⊆ K₁.rightHalf ∪ {1}`!
        have hw_L : packedRun b.pos w ∈ K₁.leftHalf := hb_L ⟨w, ⟨hw_pos, hwb_id.symm ▸ hlt⟩, rfl⟩
        rcases hm with hdisk | (hwa | hwc)
        · -- `G.disk ⊆ K₁.rightHalf`!
          have hG_miss_K : G.disk ⊆ (arc K₁.k)ᶜ := fun x hx ⟨r, hr, hreq⟩ => by
            obtain ⟨y, ⟨hyu, hyd⟩, hyEq⟩ := G.disk_subset_gap ha hb hc hbet hx
            rcases lt_trichotomy r (1 / 2) with hrlt | rfl | hrgt
            · rcases eq_or_lt_of_le hr.1 with rfl | hr0
              · rw [K₁.arc_k.2.2.1] at hreq; have := (packedC_mem_openDiamond y).2; rw [hyEq, ← hreq] at this; norm_num at this
              · obtain ⟨y', hy'D, hy'Eq⟩ := K₁.lower_sub ⟨r, ⟨hr0, hrlt⟩, rfl⟩
                exact Set.disjoint_left.1 ha.sides'.2.2.1 hyu (packedC_injective (hyEq.trans (hreq.symm.trans hy'Eq.symm)) ▸ hy'D)
            · rw [K₁.p_eq] at hreq; rw [packedRun_Ioo a.pos hu1_oo] at hreq
              exact (ha.sides'.2.2.2.1 ▸ Or.inl hyu : y ∉ range a.pos) ⟨_, packedC_injective (hreq.trans hyEq.symm)⟩
            · rcases eq_or_lt_of_le hr.2 with rfl | hr1
              · rw [K₁.arc_k.2.2.2] at hreq; have := (packedC_mem_openDiamond y).2; rw [hyEq, ← hreq] at this; norm_num at this
              · obtain ⟨y', hy'U, hy'Eq⟩ := K₁.upper_sub ⟨r, ⟨hrgt, hr1⟩, rfl⟩
                exact Set.disjoint_left.1 hc.sides'.2.2.1 (packedC_injective (hyEq.trans (hreq.symm.trans hy'Eq.symm)) ▸ hy'U) hyd
          have hG_LR : G.disk ⊆ K₁.rightHalf ∪ K₁.leftHalf := fun x hx => by
            rw [union_comm, (K₁.split_openDiamond hp1_o).2.2.2]
            obtain ⟨y, _, rfl⟩ := G.disk_subset_gap ha hb hc hbet hx
            exact ⟨packedC_mem_openDiamond y, hG_miss_K hx⟩
          have hmid_R : packedRun a.pos ((G.u₁ + G.u₂) / 2) ∈ K₁.rightHalf :=
            ha_R ⟨(G.u₁ + G.u₂) / 2, ⟨by rw [hua_id]; linarith [G.hu_lt], by linarith [G.hu_lt, G.hu₂.2]⟩, rfl⟩
          have hmid_cl : packedRun a.pos ((G.u₁ + G.u₂) / 2) ∈ closure G.disk := by
            rw [InteractingSLE.WangWu.closure_jordanIn (G.isJordan ha hc)]
            exact Or.inr (Or.inl (arc_subArc_eq a.pos G.hu_lt ▸ ⟨_, ⟨by linarith [G.hu_lt], by linarith [G.hu_lt]⟩, rfl⟩))
          obtain ⟨x₀, hx₀R, hx₀G⟩ := mem_closure_iff.1 hmid_cl _
            (InteractingSLE.WangWu.isOpen_jordanIn (K₁.isJordan_right hp1_o)) hmid_R
          have hG_R := (InteractingSLE.WangWu.isPreconnected_jordanIn (G.isJordan ha hc)).subset_left_of_subset_union
            (InteractingSLE.WangWu.isOpen_jordanIn (K₁.isJordan_right hp1_o))
            (InteractingSLE.WangWu.isOpen_jordanIn (K₁.isJordan_left hp1_o))
            (K₁.split_openDiamond hp1_o).2.2.1.symm hG_LR ⟨x₀, hx₀G, hx₀R⟩
          exact Set.disjoint_left.1 (K₁.split_openDiamond hp1_o).2.2.1 hw_L (hG_R hdisk)
        · rw [arc_subArc_eq a.pos G.hu_lt] at hwa
          obtain ⟨u, hu, hueq⟩ := hwa
          rcases eq_or_lt_of_le hu.1 with rfl | hu_gt
          · exact hlt.ne (packedRun_injOn hb.inj hw hw₁ (hueq.symm.trans hwb₁.symm))
          · rcases eq_or_lt_of_le (hu.2.trans G.hu₂.2) with hu1 | hu_lt1
            · rw [hu1, packedRun_one] at hueq
              exact one_notMem_openDiamond (hueq ▸ ((K₁.split_openDiamond hp1_o).1 hw_L))
            · exact Set.disjoint_left.1 (K₁.split_openDiamond hp1_o).2.2.1 hw_L
                (hueq ▸ ha_R ⟨u, ⟨hua_id.symm ▸ hu_gt, hu_lt1⟩, rfl⟩)
        · rw [arc_subArc_eq c.pos G.hv_lt] at hwc
          obtain ⟨v, hv, hveq⟩ := hwc
          rcases eq_or_lt_of_le hv.1 with rfl | hv_gt
          · exact hlt.ne (packedRun_injOn hb.inj hw hw₁ (hveq.symm.trans (G.end₁.symm.trans hwb₁.symm)))
          · rcases eq_or_lt_of_le (hv.2.trans G.hv₂.2) with hv1 | hv_lt1
            · rw [hv1, packedRun_one] at hveq
              exact one_notMem_openDiamond (hveq ▸ ((K₁.split_openDiamond hp1_o).1 hw_L))
            · exact Set.disjoint_left.1 (K₁.split_openDiamond hp1_o).2.2.1 hw_L
                (hveq ▸ hc_R ⟨v, ⟨hvc_id.symm ▸ hv_gt, hv_lt1⟩, rfl⟩)
    · -- Symmetric: `w₂ < w ≤ 1`!
      have hw2_lt1 : w₂ < 1 := hgt.trans_le hw.2
      have hu2_oo : G.u₂ ∈ Ioo (0 : ℝ) 1 := ⟨G.hu₁.1.trans_lt G.hu_lt, lt_of_le_of_ne G.hu₂.2 fun h1 =>
        hw2_lt1.ne (packedRun_injOn hb.inj hw₂ ⟨zero_le_one, le_rfl⟩ (hwb₂.trans ((h1 ▸ packedRun_one a.pos).trans (packedRun_one b.pos).symm)))⟩
      have hp2_a : packedRun a.pos G.u₂ ∈ packedC '' range a.pos := packedRun_image_Ioo a.pos ▸ ⟨G.u₂, hu2_oo, rfl⟩
      have hp2_o : packedRun a.pos G.u₂ ∈ openDiamond := by obtain ⟨y, _, hy⟩ := hp2_a; exact hy ▸ packedC_mem_openDiamond y
      have hp2_c' : packedRun a.pos G.u₂ ∈ packedC '' range c.pos := by
        rw [G.end₂]
        have hv2_oo : G.v₂ ∈ Ioo (0 : ℝ) 1 := ⟨G.hv₁.1.trans_lt G.hv_lt, lt_of_le_of_ne G.hv₂.2 fun h1 =>
          one_notMem_openDiamond (by rw [h1, packedRun_one] at hp2_o; exact hp2_o)⟩
        exact packedRun_image_Ioo c.pos ▸ ⟨G.v₂, hv2_oo, rfl⟩
      obtain ⟨K₂⟩ := exists_verticalCrosscut ha hb hc hbet hp2_a hp2_c'
      have ha_in : range a.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos) :=
        fun y hy => ⟨(ha.subset_closure_sides hy).1, hord.2.2.1 hy⟩
      have hc_in : range c.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos) :=
        fun y hy => ⟨hord.2.1 hy, (hc.subset_closure_sides hy).2⟩
      obtain ⟨wb, hwb_oo, hwb_eq, _, hb_R⟩ := crosscut_sides_of_line ha hb hc hb hbet hbet hp2_o K₂
      have hwb_id : wb = w₂ := packedRun_injOn hb.inj (Ioo_subset_Icc_self hwb_oo) hw₂ (hwb_eq.trans hwb₂.symm)
      obtain ⟨ua, hua, hua_eq, ha_L, _⟩ := crosscut_sides_of_line ha hb hc ha hbet ha_in hp2_o K₂
      have hua_id : ua = G.u₂ := packedRun_injOn ha.inj (Ioo_subset_Icc_self hua) G.hu₂ hua_eq
      obtain ⟨vc, hvc, hvc_eq, hc_L, _⟩ := crosscut_sides_of_line ha hb hc hc hbet hc_in hp2_o K₂
      have hvc_id : vc = G.v₂ := packedRun_injOn hc.inj (Ioo_subset_Icc_self hvc) G.hv₂ (hvc_eq.trans G.end₂)
      rcases eq_or_lt_of_le hw.2 with rfl | hw_lt1
      · rw [packedRun_one] at hm
        rcases hm with hdisk | (hwa | hwc)
        · obtain ⟨y, _, hy⟩ := G.disk_subset_gap ha hb hc hbet hdisk
          exact one_notMem_openDiamond (hy ▸ packedC_mem_openDiamond y)
        · rw [arc_subArc_eq a.pos G.hu_lt] at hwa
          obtain ⟨u, hu, hueq⟩ := hwa
          have : u = 1 := packedRun_injOn ha.inj ⟨G.hu₁.1.trans hu.1, hu.2.trans G.hu₂.2⟩ ⟨zero_le_one, le_rfl⟩
            (hueq.trans (packedRun_one a.pos).symm)
          linarith [hu2_oo.2, hu.2]
        · rw [arc_subArc_eq c.pos G.hv_lt] at hwc
          obtain ⟨v, hv, hveq⟩ := hwc
          have : v = 1 := packedRun_injOn hc.inj ⟨G.hv₁.1.trans hv.1, hv.2.trans G.hv₂.2⟩ ⟨zero_le_one, le_rfl⟩
            (hveq.trans (packedRun_one c.pos).symm)
          have hv2_lt1 : G.v₂ < 1 := lt_of_le_of_ne G.hv₂.2 fun h1 =>
            one_notMem_openDiamond (by rw [G.end₂, h1, packedRun_one] at hp2_o; exact hp2_o)
          linarith [hv2_lt1, hv.2]
      · have hw_R : packedRun b.pos w ∈ K₂.rightHalf := hb_R ⟨w, ⟨hwb_id.symm ▸ hgt, hw_lt1⟩, rfl⟩
        rcases hm with hdisk | (hwa | hwc)
        · have hG_miss_K : G.disk ⊆ (arc K₂.k)ᶜ := fun x hx ⟨r, hr, hreq⟩ => by
            obtain ⟨y, ⟨hyu, hyd⟩, hyEq⟩ := G.disk_subset_gap ha hb hc hbet hx
            rcases lt_trichotomy r (1 / 2) with hrlt | rfl | hrgt
            · rcases eq_or_lt_of_le hr.1 with rfl | hr0
              · rw [K₂.arc_k.2.2.1] at hreq; have := (packedC_mem_openDiamond y).2; rw [hyEq, ← hreq] at this; norm_num at this
              · obtain ⟨y', hy'D, hy'Eq⟩ := K₂.lower_sub ⟨r, ⟨hr0, hrlt⟩, rfl⟩
                exact Set.disjoint_left.1 ha.sides'.2.2.1 hyu (packedC_injective (hyEq.trans (hreq.symm.trans hy'Eq.symm)) ▸ hy'D)
            · rw [K₂.p_eq] at hreq; rw [packedRun_Ioo a.pos hu2_oo] at hreq
              exact (ha.sides'.2.2.2.1 ▸ Or.inl hyu : y ∉ range a.pos) ⟨_, packedC_injective (hreq.trans hyEq.symm)⟩
            · rcases eq_or_lt_of_le hr.2 with rfl | hr1
              · rw [K₂.arc_k.2.2.2] at hreq; have := (packedC_mem_openDiamond y).2; rw [hyEq, ← hreq] at this; norm_num at this
              · obtain ⟨y', hy'U, hy'Eq⟩ := K₂.upper_sub ⟨r, ⟨hrgt, hr1⟩, rfl⟩
                exact Set.disjoint_left.1 hc.sides'.2.2.1 (packedC_injective (hyEq.trans (hreq.symm.trans hy'Eq.symm)) ▸ hy'U) hyd
          have hG_LR : G.disk ⊆ K₂.leftHalf ∪ K₂.rightHalf := fun x hx => by
            rw [(K₂.split_openDiamond hp2_o).2.2.2]
            obtain ⟨y, _, rfl⟩ := G.disk_subset_gap ha hb hc hbet hx
            exact ⟨packedC_mem_openDiamond y, hG_miss_K hx⟩
          have hmid_L : packedRun a.pos ((G.u₁ + G.u₂) / 2) ∈ K₂.leftHalf :=
            ha_L ⟨(G.u₁ + G.u₂) / 2, ⟨by linarith [G.hu_lt, G.hu₁.1], by rw [hua_id]; linarith [G.hu_lt]⟩, rfl⟩
          have hmid_cl : packedRun a.pos ((G.u₁ + G.u₂) / 2) ∈ closure G.disk := by
            rw [InteractingSLE.WangWu.closure_jordanIn (G.isJordan ha hc)]
            exact Or.inr (Or.inl (arc_subArc_eq a.pos G.hu_lt ▸ ⟨_, ⟨by linarith [G.hu_lt], by linarith [G.hu_lt]⟩, rfl⟩))
          obtain ⟨x₀, hx₀L, hx₀G⟩ := mem_closure_iff.1 hmid_cl _
            (InteractingSLE.WangWu.isOpen_jordanIn (K₂.isJordan_left hp2_o)) hmid_L
          have hG_L := (InteractingSLE.WangWu.isPreconnected_jordanIn (G.isJordan ha hc)).subset_left_of_subset_union
            (InteractingSLE.WangWu.isOpen_jordanIn (K₂.isJordan_left hp2_o))
            (InteractingSLE.WangWu.isOpen_jordanIn (K₂.isJordan_right hp2_o))
            (K₂.split_openDiamond hp2_o).2.2.1 hG_LR ⟨x₀, hx₀G, hx₀L⟩
          exact Set.disjoint_left.1 (K₂.split_openDiamond hp2_o).2.2.1 (hG_L hdisk) hw_R
        · rw [arc_subArc_eq a.pos G.hu_lt] at hwa
          obtain ⟨u, hu, hueq⟩ := hwa
          rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
          · exact hgt.ne' (packedRun_injOn hb.inj hw hw₂ (hueq.symm.trans hwb₂.symm))
          · rcases eq_or_lt_of_le (G.hu₁.1.trans hu.1) with hu0 | hu_pos
            · rw [← hu0, packedRun_zero] at hueq
              exact neg_one_notMem_openDiamond (hueq ▸ ((K₂.split_openDiamond hp2_o).2.1 hw_R))
            · exact Set.disjoint_left.1 (K₂.split_openDiamond hp2_o).2.2.1
                (hueq ▸ ha_L ⟨u, ⟨hu_pos, hua_id.symm ▸ hu_lt⟩, rfl⟩) hw_R
        · rw [arc_subArc_eq c.pos G.hv_lt] at hwc
          obtain ⟨v, hv, hveq⟩ := hwc
          rcases eq_or_lt_of_le hv.2 with rfl | hv_lt
          · exact hgt.ne' (packedRun_injOn hb.inj hw hw₂ (hveq.symm.trans (G.end₂.symm.trans hwb₂.symm)))
          · rcases eq_or_lt_of_le (G.hv₁.1.trans hv.1) with hv0 | hv_pos
            · rw [← hv0, packedRun_zero] at hveq
              exact neg_one_notMem_openDiamond (hveq ▸ ((K₂.split_openDiamond hp2_o).2.1 hw_R))
            · exact Set.disjoint_left.1 (K₂.split_openDiamond hp2_o).2.2.1
                (hveq ▸ hc_L ⟨v, ⟨hv_pos, hvc_id.symm ▸ hv_lt⟩, rfl⟩) hw_R
  -- Assemble all three clauses of `l.crosses b.packedLine`!
  refine ⟨hprec, ?_, ?_⟩
  · rw [hentry, hexit, ← hwb₁, ← hwb₂, packedLine_between_trace hb hw₁ hw₂ hw_lt.le,
      packedLine_trace hb, hcl_room]
    ext x; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨⟨_, ⟨w, ⟨hw₁.1.trans hw.1, hw.2.trans hw₂.2⟩, rfl⟩, rfl⟩, ⟨_, hb_in_cl w hw, rfl⟩⟩
    · rintro ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, ⟨y, hy, hyEq⟩⟩
      have hw_in : w ∈ Icc w₁ w₂ := by
        by_contra hnot
        exact hb_out_cl w hw hnot (OnePoint.coe_injective hyEq ▸ hy)
      exact ⟨_, ⟨w, hw_in, rfl⟩, rfl⟩
  · -- Open trace meets `l.room`: if `packedRun b '' Ioo w₁ w₂ ⊆ G.curve \ {p₁, p₂}`,
    -- then by connectedness it lies inside `arcInt (subArc a)` OR `arcInt (subArc c)`, contradicting `hno_shared`!
    rw [hentry, hexit, ← hwb₁, ← hwb₂, packedLine_between_openTrace hb hw₁ hw₂ hw_lt, hroom]
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hsub_curve : packedRun b.pos '' Ioo w₁ w₂ ⊆ (packedRun a.pos '' Ioo G.u₁ G.u₂) ∪ (packedRun c.pos '' Ioo G.v₁ G.v₂) := by
      rintro _ ⟨w, hw, rfl⟩
      have hmem := hb_in_cl w (Ioo_subset_Icc_self hw)
      have hnot_disk : packedRun b.pos w ∉ G.disk := fun hd => by
        have : pt (packedRun b.pos w) ∈ (pt '' (packedRun b.pos '' Ioo w₁ w₂)) ∩ (pt '' G.disk) :=
          ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, ⟨_, hd, rfl⟩⟩
        rw [hEmpty] at this; exact this
      rcases hmem.resolve_left hnot_disk with hwa | hwc
      · rw [arc_subArc_eq a.pos G.hu_lt] at hwa
        obtain ⟨u, hu, hueq⟩ := hwa
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · exact (hw.1.ne' (packedRun_injOn hb.inj ⟨hw₁.1.trans hw.1.le, hw.2.le.trans hw₂.2⟩ hw₁ (hueq.symm.trans hwb₁.symm))).elim
        · rcases eq_or_lt_of_le hu.2 with rfl | hu1
          · exact (hw.2.ne (packedRun_injOn hb.inj ⟨hw₁.1.trans hw.1.le, hw.2.le.trans hw₂.2⟩ hw₂ (hueq.symm.trans hwb₂.symm))).elim
          · exact Or.inl ⟨u, ⟨hu0, hu1⟩, hueq⟩
      · rw [arc_subArc_eq c.pos G.hv_lt] at hwc
        obtain ⟨v, hv, hveq⟩ := hwc
        rcases eq_or_lt_of_le hv.1 with rfl | hv0
        · exact (hw.1.ne' (packedRun_injOn hb.inj ⟨hw₁.1.trans hw.1.le, hw.2.le.trans hw₂.2⟩ hw₁ (hveq.symm.trans (G.end₁.symm.trans hwb₁.symm)))).elim
        · rcases eq_or_lt_of_le hv.2 with rfl | hv1
          · exact (hw.2.ne (packedRun_injOn hb.inj ⟨hw₁.1.trans hw.1.le, hw.2.le.trans hw₂.2⟩ hw₂ (hveq.symm.trans (G.end₂.symm.trans hwb₂.symm)))).elim
          · exact Or.inr ⟨v, ⟨hv0, hv1⟩, hveq⟩
    -- Take a compact closed subinterval `Icc s₁ s₂ ⊆ Ioo w₁ w₂` (`s₁ < s₂`)!
    -- `packedRun a '' Icc G.u₁ G.u₂` and `packedRun c '' Icc G.v₁ G.v₂` are CLOSED, and their intersection on `packedRun b '' Ioo w₁ w₂` is EMPTY!
    let s₁ : ℝ := (2 * w₁ + w₂) / 3
    let s₂ : ℝ := (w₁ + 2 * w₂) / 3
    have hs_lt : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
    have hs_sub : Icc s₁ s₂ ⊆ Ioo w₁ w₂ := fun s hs => ⟨by dsimp [s₁] at hs; linarith [hs.1], by dsimp [s₂] at hs; linarith [hs.2]⟩
    have hs_01 : Icc s₁ s₂ ⊆ Ioo (0 : ℝ) 1 := fun s hs => ⟨hw₁.1.trans_lt (hs_sub hs).1, (hs_sub hs).2.trans_le hw₂.2⟩
    let Fa : Set ℂ := packedRun a.pos '' Icc G.u₁ G.u₂
    let Fc : Set ℂ := packedRun c.pos '' Icc G.v₁ G.v₂
    have hFa_cl : IsClosed Fa := (isCompact_Icc.image_of_continuousOn
      ((packedRun_continuousOn ha).mono fun u hu => ⟨G.hu₁.1.trans hu.1, hu.2.trans G.hu₂.2⟩)).isClosed
    have hFc_cl : IsClosed Fc := (isCompact_Icc.image_of_continuousOn
      ((packedRun_continuousOn hc).mono fun v hv => ⟨G.hv₁.1.trans hv.1, hv.2.trans G.hv₂.2⟩)).isClosed
    have hB_pre : IsPreconnected (packedRun b.pos '' Icc s₁ s₂) :=
      isPreconnected_Icc.image _ ((packedRun_continuousOn hb).mono fun s hs => Ioo_subset_Icc_self (hs_01 hs))
    have hB_cov : packedRun b.pos '' Icc s₁ s₂ ⊆ Fa ∪ Fc := fun x hx => by
      rcases hsub_curve (image_mono hs_sub hx) with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
      · exact Or.inl ⟨u, Ioo_subset_Icc_self hu, rfl⟩
      · exact Or.inr ⟨v, Ioo_subset_Icc_self hv, rfl⟩
    have hB_disj : (packedRun b.pos '' Icc s₁ s₂) ∩ (Fa ∩ Fc) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hxB ⟨⟨u, hu, hueq⟩, ⟨v, hv, hveq⟩⟩
      obtain ⟨s, hs, rfl⟩ := hxB
      have hs_oo := hs_sub hs
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · exact hs_oo.1.ne' (packedRun_injOn hb.inj (Ioo_subset_Icc_self (hs_01 hs)) hw₁ (hueq.symm.trans hwb₁.symm))
      · rcases eq_or_lt_of_le hu.2 with rfl | hu1
        · exact hs_oo.2.ne (packedRun_injOn hb.inj (Ioo_subset_Icc_self (hs_01 hs)) hw₂ (hueq.symm.trans hwb₂.symm))
        · exact Set.disjoint_left.1 G.disj_a ⟨u, ⟨hu0, hu1⟩, rfl⟩
            ⟨v, ⟨G.hv₁.1.trans hv.1, hv.2.trans G.hv₂.2⟩, hveq.trans hueq.symm⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hB_pre Fa Fc hFa_cl hFc_cl hB_cov hB_disj.subset with hsubA | hsubC
    · -- `b.pos '' Icc (logit s₁) (logit s₂) ⊆ range a.pos`, contradicting `hno_shared`!
      let r₁ : ℝ := Real.log (s₁ / (1 - s₁))
      let r₂ : ℝ := Real.log (s₂ / (1 - s₂))
      have hr_lt : r₁ < r₂ := logit_strictMonoOn (hs_01 (left_mem_Icc.2 hs_lt.le)) (hs_01 (right_mem_Icc.2 hs_lt.le)) hs_lt
      refine (hno_shared r₁ r₂ hr_lt).1 ?_
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨s, hs01, hsr⟩ := logit_surjOn (mem_univ r)
      have hs_in : s ∈ Icc s₁ s₂ := by
        constructor
        · by_contra hlt; push_neg at hlt
          exact not_lt_of_ge hr.1 (hsr ▸ logit_strictMonoOn hs01 (hs_01 (left_mem_Icc.2 hs_lt.le)) hlt)
        · by_contra hgt; push_neg at hgt
          exact not_lt_of_ge hr.2 (hsr ▸ logit_strictMonoOn (hs_01 (right_mem_Icc.2 hs_lt.le)) hs01 hgt)
      obtain ⟨u, hu, hueq⟩ := hsubA ⟨s, hs_in, rfl⟩
      rw [packedRun_Ioo b.pos hs01, hsr] at hueq
      have hu_oo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (G.hu₁.1.trans hu.1) fun h0 =>
        neg_one_notMem_openDiamond ((hueq.symm.trans (by rw [← h0, packedRun_zero])) ▸ packedC_mem_openDiamond _),
        lt_of_le_of_ne (hu.2.trans G.hu₂.2) fun h1 =>
        one_notMem_openDiamond ((hueq.symm.trans (by rw [h1, packedRun_one])) ▸ packedC_mem_openDiamond _)⟩
      rw [packedRun_Ioo a.pos hu_oo] at hueq
      exact ⟨_, packedC_injective hueq⟩
    · let r₁ : ℝ := Real.log (s₁ / (1 - s₁))
      let r₂ : ℝ := Real.log (s₂ / (1 - s₂))
      have hr_lt : r₁ < r₂ := logit_strictMonoOn (hs_01 (left_mem_Icc.2 hs_lt.le)) (hs_01 (right_mem_Icc.2 hs_lt.le)) hs_lt
      refine (hno_shared r₁ r₂ hr_lt).2 ?_
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨s, hs01, hsr⟩ := logit_surjOn (mem_univ r)
      have hs_in : s ∈ Icc s₁ s₂ := by
        constructor
        · by_contra hlt; push_neg at hlt
          exact not_lt_of_ge hr.1 (hsr ▸ logit_strictMonoOn hs01 (hs_01 (left_mem_Icc.2 hs_lt.le)) hlt)
        · by_contra hgt; push_neg at hgt
          exact not_lt_of_ge hr.2 (hsr ▸ logit_strictMonoOn (hs_01 (right_mem_Icc.2 hs_lt.le)) hs01 hgt)
      obtain ⟨v, hv, hveq⟩ := hsubC ⟨s, hs_in, rfl⟩
      rw [packedRun_Ioo b.pos hs01, hsr] at hveq
      have hv_oo : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (G.hv₁.1.trans hv.1) fun h0 =>
        neg_one_notMem_openDiamond ((hveq.symm.trans (by rw [← h0, packedRun_zero])) ▸ packedC_mem_openDiamond _),
        lt_of_le_of_ne (hv.2.trans G.hv₂.2) fun h1 =>
        one_notMem_openDiamond ((hveq.symm.trans (by rw [h1, packedRun_one])) ▸ packedC_mem_openDiamond _)⟩
      rw [packedRun_Ioo c.pos hv_oo] at hveq
      exact ⟨_, packedC_injective hveq⟩

/-- **Clause 7 of `logPartition`**: component precedence along `a.packedLine` implies the same
precedence along `c.packedLine` and `b.packedLine`! -/
theorem order_of_incident {a b c : Passage}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hc : ProperLine c.pos)
    (hbet : a.between b c) {l j : Lens} (hl : l.incident a c) (hj : j.incident a c)
    (hprec : a.packedLine.precedes l.exit j.entry) :
    c.packedLine.precedes l.exit j.entry ∧ b.packedLine.precedes l.exit j.entry := by
  obtain ⟨Gl, _, _, hl_exit⟩ := gapInterval_of_incident ha hb hc hbet hl
  obtain ⟨Gj, _, hj_entry, _⟩ := gapInterval_of_incident ha hb hc hbet hj
  have hord := sides_ordered_of_between ha hb hc hbet
  have hc_in : range c.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos) :=
    fun z hz => ⟨hord.2.1 hz, (hc.subset_closure_sides hz).2⟩
  rw [hl_exit, hj_entry, packedLine_precedes_iff ha Gl.hu₂ Gj.hu₁] at hprec
  have hp1 : packedRun a.pos Gl.u₂ ∈ contactSet a.pos c.pos :=
    ⟨⟨Gl.u₂, Gl.hu₂, rfl⟩, ⟨Gl.v₂, Gl.hv₂, Gl.end₂.symm⟩⟩
  have hp2 : packedRun a.pos Gj.u₁ ∈ contactSet a.pos c.pos :=
    ⟨⟨Gj.u₁, Gj.hu₁, rfl⟩, ⟨Gj.v₁, Gj.hv₁, Gj.end₁.symm⟩⟩
  obtain ⟨wl, hwl, hwlb⟩ := contactSet_subset_arc_b ha hb hc hbet hp1
  obtain ⟨wj, hwj, hwjb⟩ := contactSet_subset_arc_b ha hb hc hbet hp2
  constructor
  · rw [hl_exit, hj_entry, Gl.end₂, Gj.end₁, packedLine_precedes_iff hc Gl.hv₂ Gj.hv₁]
    rcases eq_or_lt_of_le hprec with heq | hlt
    · exact le_of_eq (packedRun_injOn hc.inj Gl.hv₂ Gj.hv₁ (Gl.end₂.symm.trans ((congrArg (packedRun a.pos) heq).trans Gj.end₁)))
    · exact ((contact_order_iff ha hb hc hc hbet hc_in Gl.hu₂ Gj.hu₁ Gl.hv₂ Gj.hv₁
        hp1 hp2 Gl.end₂ Gj.end₁).1 hlt).le
  · rw [hl_exit, hj_entry, ← hwlb, ← hwjb, packedLine_precedes_iff hb hwl hwj]
    rcases eq_or_lt_of_le hprec with heq | hlt
    · exact le_of_eq (packedRun_injOn hb.inj hwl hwj (hwlb.trans ((congrArg (packedRun a.pos) heq).trans hwjb.symm)))
    · exact ((contact_order_iff ha hb hc hb hbet hbet Gl.hu₂ Gj.hu₁ hwl hwj
        hp1 hp2 hwlb.symm hwjb.symm).1 hlt).le

end IGBlueprint.Lib.N29_5
