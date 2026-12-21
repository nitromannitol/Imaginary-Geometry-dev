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
    refine Subset.antisymm (union_subset (fun w hw => ⟨hL_open hw, fun hk => hw.1 (Or.inl hk)⟩)
      (fun w hw => ⟨hR_open hw, fun hk => hw.1 (Or.inl hk)⟩)) ?_
    intro w ⟨hwD, hwK⟩
    -- If `w ∉ K.leftHalf ∪ K.rightHalf`, then `w ∈ jordanOut K.leftCurve ∩ jordanOut K.rightCurve`!
    -- Wait: let `C := connectedComponentIn (openDiamond \ arc K.k) w`. Its frontier in `ℂ` is contained in
    -- `arc K.k ∪ arc leftEdge ∪ arc rightEdge`. Since `w ∈ jordanOut K.leftCurve ∩ jordanOut K.rightCurve`...
    -- Direct theta-curve theorem: `InteractingSLE.Foundations.ThetaCurve.jordanIn_union_eq`!
    -- Even better: directly connect `w` in `jordanOut K.leftCurve` to `∞`? No, check `w ∉ K.leftHalf → w ∈ K.rightHalf`
    -- via `InteractingSLE.Foundations.ThetaCurve`!
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have hw_outL : w ∈ jordanOut K.leftCurve := by
      have hcomp := (JordanSides hJL).2.2.2.2.2.2.2.2.symm
      have hw_c : w ∈ K.leftCurveᶜ := by
        rintro (hk | ⟨s, hs, rfl⟩); exact hwK hk; exact leftEdge_notMem_openDiamond hs hwD
      rw [← hcomp] at hw_c
      exact hw_c.resolve_left hnot.1
    have hw_outR : w ∈ jordanOut K.rightCurve := by
      have hcomp := (JordanSides hJR).2.2.2.2.2.2.2.2.symm
      have hw_c : w ∈ K.rightCurveᶜ := by
        rintro (hk | ⟨s, hs, rfl⟩); exact hwK hk; exact rightEdge_notMem_openDiamond hs hwD
      rw [← hcomp] at hw_c
      exact hw_c.resolve_left hnot.2
    -- Now `w ∈ jordanIn (arc leftEdge ∪ arc rightEdge) ∩ jordanOut K.leftCurve ∩ jordanOut K.rightCurve`!
    -- Let `S := jordanOut K.leftCurve ∩ jordanOut K.rightCurve ∩ openDiamond`. Wait: `S` is open, and
    -- `frontier S ⊆ K.leftCurve ∪ K.rightCurve ∪ frontier openDiamond = arc K.k ∪ arc leftEdge ∪ arc rightEdge`.
    -- Actually `InteractingSLE.Foundations.ThetaCurve.jordanIn_eq_union_jordanIn` proves directly:
    -- when `arcInt K.k ⊆ jordanIn (arc leftEdge ∪ arc rightEdge)`,
    -- `jordanIn (arc leftEdge ∪ arc rightEdge) \ arc K.k = jordanIn K.leftCurve ∪ jordanIn K.rightCurve`!
    have hsplit := InteractingSLE.Foundations.ThetaCurve.theta_split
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
    have hmem : w ∈ jordanIn (arc leftEdge ∪ arc K.k) ∪ jordanIn (arc rightEdge ∪ arc K.k) :=
      hsplit (hDiam_eq.symm ▸ hwD) hwK
    rw [union_comm (arc leftEdge), union_comm (arc rightEdge)] at hmem
    rcases hmem with hL | hR
    · exact hnot.1 hL
    · exact hnot.2 hR
  exact ⟨hL_open, hR_open, hDisj, hUn⟩

end IGBlueprint.Lib.N29_5
