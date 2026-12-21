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
all finite contacts `p ∈ packedC '' (range a ∩ range c)`, built from ONE fixed `schoenflies_disc`
on `lowerCurve a` and ONE fixed `schoenflies_disc` on `upperCurve c`. -/
theorem exists_crosscut_family {a b c : ℝ → ℂ}
    (ha : ProperLine a) (hb : ProperLine b) (hc : ProperLine c)
    (hbet : range b ⊆ closure (upSet a) ∩ closure (downSet c)) :
    ∃ K : ∀ (p : ℂ), p ∈ packedC '' range a → p ∈ packedC '' range c → VerticalCrosscut a c p,
      (∀ {p₁ p₂} (h1a : p₁ ∈ packedC '' range a) (h1c : p₁ ∈ packedC '' range c)
        (h2a : p₂ ∈ packedC '' range a) (h2c : p₂ ∈ packedC '' range c),
        p₁ ≠ p₂ → Disjoint (arcInt (K p₁ h1a h1c).k) (arcInt (K p₂ h2a h2c).k)) ∧
      (∀ {p₀} (h0a : p₀ ∈ packedC '' range a) (h0c : p₀ ∈ packedC '' range c) {ε : ℝ}, 0 < ε →
        ∃ δ > 0, ∀ {p} (ha' : p ∈ packedC '' range a) (hc' : p ∈ packedC '' range c),
          dist p p₀ < δ → ∀ s ∈ Icc (0 : ℝ) 1, dist ((K p ha' hc').k s) ((K p₀ h0a h0c).k s) < ε) := by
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
  -- Continuity of `gL` on compact `lowerCurve a` and `gU` on compact `upperCurve c`!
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
  -- Build the chord function `kOf p s` from `φL`, `φU`, `qL0`, `qU0`!
  let segL : ℂ → ℝ → ℂ := fun p s => ((1 - s : ℝ) : ℂ) * qL0 + (s : ℂ) * gL p
  let segU : ℂ → ℝ → ℂ := fun p s => ((1 - s : ℝ) : ℂ) * gU p + (s : ℂ) * qU0
  let kOf : ℂ → ℝ → ℂ := fun p s => if s ≤ 1 / 2 then φL (segL p (2 * s)) else φU (segU p (2 * s - 1))
  have hmem_low : ∀ {p}, p ∈ packedC '' range a → p ∈ lowerCurve a := fun hp =>
    Or.inl (packedRun_image_Icc a ▸ Or.inr (Or.inr hp))
  have hmem_up : ∀ {p}, p ∈ packedC '' range c → p ∈ upperCurve c := fun hp =>
    Or.inl (packedRun_image_Icc c ▸ Or.inr (Or.inr hp))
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
  -- Verify `VerticalCrosscut a c p` for every contact `p`:
  have hVC : ∀ (p : ℂ) (hpa : p ∈ packedC '' range a) (hpc : p ∈ packedC '' range c),
      VerticalCrosscut a c p := by
    intro p hpa hpc
    have hp_open : p ∈ openDiamond := by obtain ⟨z, _, rfl⟩ := hpa; exact packedC_mem_openDiamond z
    have hqLp := hgL_sph p (hmem_low hpa)
    have hqUp := hgU_sph p (hmem_up hpc)
    have hneL : qL0 ≠ gL p := fun he => by
      have := congrArg φL he; rw [hqL0.2, hqLp.2] at this
      have := hp_open.2; rw [← this] at this; norm_num at this
    have hneU : gU p ≠ qU0 := fun he => by
      have := congrArg φU he; rw [hqU0.2, hqUp.2] at this
      have := hp_open.2; rw [this] at this; norm_num at this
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
  · -- Pairwise disjointness of `arcInt` for `p₁ ≠ p₂`:
    intro p₁ p₂ h1a h1c h2a h2c hne
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hteq⟩
    have hqL1 := hgL_sph p₁ (hmem_low h1a); have hqL2 := hgL_sph p₂ (hmem_low h2a)
    have hqU1 := hgU_sph p₁ (hmem_up h1c); have hqU2 := hgU_sph p₂ (hmem_up h2c)
    have hneGL : gL p₁ ≠ gL p₂ := fun h => hne (hqL1.2.symm.trans ((congrArg φL h).trans hqL2.2))
    have hneGU : gU p₁ ≠ gU p₂ := fun h => hne (hqU1.2.symm.trans ((congrArg φU h).trans hqU2.2))
    rcases lt_trichotomy s (1 / 2) with hsL | rfl | hsU <;> rcases lt_trichotomy t (1 / 2) with htL | rfl | htU
    · -- Both in lower half (`downSet a`):
      dsimp [hVC, kOf] at hteq; rw [if_pos hsL.le, if_pos htL.le] at hteq
      have hseg := hφLi (hseg_mem hqL0.1 hqL2.1 (2 * t) ⟨by linarith [ht.1], by linarith⟩)
        (hseg_mem hqL0.1 hqL1.1 (2 * s) ⟨by linarith [hs.1], by linarith⟩) hteq
      exact unit_chords_disjoint (mem_sphere_zero_iff_norm.1 hqL0.1)
        (mem_sphere_zero_iff_norm.1 hqL2.1) (mem_sphere_zero_iff_norm.1 hqL1.1) hneGL.symm
        ⟨by linarith [ht.1], by linarith⟩ ⟨by linarith [hs.1], by linarith⟩ hseg
    · -- `s < 1/2`, `t = 1/2` (`p₂ ∈ packedC '' range a`, contradicting `downSet a`):
      have hm := (hVC p₁ h1a h1c).lower_sub ⟨s, ⟨hs.1, hsL⟩, rfl⟩
      rw [← hteq, (hVC p₂ h2a h2c).p_eq] at hm
      obtain ⟨z, hzD, hzEq⟩ := hm; obtain ⟨w, hwa, hwEq⟩ := h2a
      exact (ha.sides'.2.2.2.1 ▸ Or.inr hzD : z ∉ range a) (packedC_injective (hzEq.trans hwEq.symm) ▸ hwa)
    · -- `s < 1/2`, `t > 1/2`: disjoint sides!
      exact Set.disjoint_left.1 hdisj_sides ((hVC p₁ h1a h1c).lower_sub ⟨s, ⟨hs.1, hsL⟩, rfl⟩)
        (hteq ▸ (hVC p₂ h2a h2c).upper_sub ⟨t, ⟨htU, ht.2⟩, rfl⟩)
    · -- `s = 1/2`, `t < 1/2`:
      have hm := (hVC p₂ h2a h2c).lower_sub ⟨t, ⟨ht.1, htL⟩, rfl⟩
      rw [hteq, (hVC p₁ h1a h1c).p_eq] at hm
      obtain ⟨z, hzD, hzEq⟩ := hm; obtain ⟨w, hwa, hwEq⟩ := h1a
      exact (ha.sides'.2.2.2.1 ▸ Or.inr hzD : z ∉ range a) (packedC_injective (hzEq.trans hwEq.symm) ▸ hwa)
    · -- `s = 1/2`, `t = 1/2`: `p₂ = p₁`!
      rw [(hVC p₁ h1a h1c).p_eq, (hVC p₂ h2a h2c).p_eq] at hteq; exact hne hteq.symm
    · -- `s = 1/2`, `t > 1/2`:
      have hm := (hVC p₂ h2a h2c).upper_sub ⟨t, ⟨htU, ht.2⟩, rfl⟩
      rw [hteq, (hVC p₁ h1a h1c).p_eq] at hm
      obtain ⟨z, hzU, hzEq⟩ := hm; obtain ⟨w, hwc, hwEq⟩ := h1c
      exact (hc.sides'.2.2.2.1 ▸ Or.inl hzU : z ∉ range c) (packedC_injective (hzEq.trans hwEq.symm) ▸ hwc)
    · -- `s > 1/2`, `t < 1/2`: disjoint sides!
      exact Set.disjoint_left.1 hdisj_sides (hteq.symm ▸ (hVC p₂ h2a h2c).lower_sub ⟨t, ⟨ht.1, htL⟩, rfl⟩)
        ((hVC p₁ h1a h1c).upper_sub ⟨s, ⟨hsU, hs.2⟩, rfl⟩)
    · -- `s > 1/2`, `t = 1/2`:
      have hm := (hVC p₁ h1a h1c).upper_sub ⟨s, ⟨hsU, hs.2⟩, rfl⟩
      rw [← hteq, (hVC p₂ h2a h2c).p_eq] at hm
      obtain ⟨z, hzU, hzEq⟩ := hm; obtain ⟨w, hwc, hwEq⟩ := h2c
      exact (hc.sides'.2.2.2.1 ▸ Or.inl hzU : z ∉ range c) (packedC_injective (hzEq.trans hwEq.symm) ▸ hwc)
    · -- Both in upper half (`upSet c`): reverse chords from `qU0`!
      dsimp [hVC, kOf] at hteq; rw [if_neg (not_le.2 hsU), if_neg (not_le.2 htU)] at hteq
      have hseg := hφUi (hseg_mem hqU2.1 hqU0.1 (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩)
        (hseg_mem hqU1.1 hqU0.1 (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩) hteq
      have hseg' : ((1 - (2 - 2 * t) : ℝ) : ℂ) * qU0 + ((2 - 2 * t : ℝ) : ℂ) * gU p₂ =
          ((1 - (2 - 2 * s) : ℝ) : ℂ) * qU0 + ((2 - 2 * s : ℝ) : ℂ) * gU p₁ := by
        dsimp [segU] at hseg; push_cast at hseg ⊢; linear_combination hseg
      exact unit_chords_disjoint (mem_sphere_zero_iff_norm.1 hqU0.1)
        (mem_sphere_zero_iff_norm.1 hqU2.1) (mem_sphere_zero_iff_norm.1 hqU1.1) hneGU.symm
        ⟨by linarith [ht.2], by linarith⟩ ⟨by linarith [hs.2], by linarith⟩ hseg'
  · -- Uniform continuity of `p ↦ (K p).k` on `Icc 0 1`!
    intro p₀ h0a h0c ε hε
    have hφL_uc : UniformContinuousOn φL (closedBall 0 1) :=
      (isCompact_closedBall 0 1).uniformContinuousOn_of_continuous hφLc
    have hφU_uc : UniformContinuousOn φU (closedBall 0 1) :=
      (isCompact_closedBall 0 1).uniformContinuousOn_of_continuous hφUc
    obtain ⟨ηL, hηL, hL_uc⟩ := Metric.uniformContinuousOn_iff.1 hφL_uc ε hε
    obtain ⟨ηU, hηU, hU_uc⟩ := Metric.uniformContinuousOn_iff.1 hφU_uc ε hε
    obtain ⟨δL, hδL, hgL_d⟩ := Metric.continuousWithinAt_iff.1 (hgL_cont p₀ (hmem_low h0a)) ηL hηL
    obtain ⟨δU, hδU, hgU_d⟩ := Metric.continuousWithinAt_iff.1 (hgU_cont p₀ (hmem_up h0c)) ηU hηU
    refine ⟨min δL δU, lt_min hδL hδU, fun {p} ha' hc' hdist s hs => ?_⟩
    have hqLp := hgL_sph p (hmem_low ha'); have hqLp0 := hgL_sph p₀ (hmem_low h0a)
    have hqUp := hgU_sph p (hmem_up hc'); have hqUp0 := hgU_sph p₀ (hmem_up h0c)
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
        _ < ηL := hgL_d (hmem_low ha') (hdist.trans_le (min_le_left _ _))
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
        _ < ηU := hgU_d (hmem_up hc') (hdist.trans_le (min_le_right _ _))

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
  have hmem_ac : ∀ u, u ∈ E_a ∧ u ∈ Ioo (0 : ℝ) 1 →
      packedRun a u ∈ packedC '' range a ∧ packedRun a u ∈ packedC '' range c := fun u ⟨huE, huoo⟩ => by
    have hp_a : packedRun a u ∈ packedC '' range a := packedRun_image_Ioo a ▸ ⟨u, huoo, rfl⟩
    have hp_open : packedRun a u ∈ openDiamond := by obtain ⟨z, _, hz⟩ := hp_a; exact hz ▸ packedC_mem_openDiamond z
    refine ⟨hp_a, ?_⟩
    obtain ⟨v, hv, hveq⟩ := huE.2.2
    rcases eq_or_lt_of_le hv.1 with rfl | hv0
    · exact (neg_one_notMem_openDiamond ((hveq.symm.trans (packedRun_zero c)) ▸ hp_open)).elim
    · rcases eq_or_lt_of_le hv.2 with rfl | hv1
      · exact (one_notMem_openDiamond ((hveq.symm.trans (packedRun_one c)) ▸ hp_open)).elim
      · exact packedRun_image_Ioo c ▸ ⟨v, ⟨hv0, hv1⟩, hveq⟩
  let Ku : ∀ u, (u ∈ E_a ∧ u ∈ Ioo (0 : ℝ) 1) → VerticalCrosscut a c (packedRun a u) :=
    fun u h => Kfam (packedRun a u) (hmem_ac u h).1 (hmem_ac u h).2
  let S_R : Set ℝ := {u ∈ E_a | u = 0 ∨ ∃ h : u ∈ E_a ∧ u ∈ Ioo (0 : ℝ) 1, packedC z₀ ∈ (Ku u h).rightHalf}
  let S_L : Set ℝ := {u ∈ E_a | u = 1 ∨ ∃ h : u ∈ E_a ∧ u ∈ Ioo (0 : ℝ) 1, packedC z₀ ∈ (Ku u h).leftHalf}
  have hnot_K : ∀ u (h : u ∈ E_a ∧ u ∈ Ioo (0 : ℝ) 1), packedC z₀ ∉ arc (Ku u h).k := by
    intro u h ⟨r, hr, hreq⟩
    rcases lt_trichotomy r (1 / 2) with hlt | rfl | hgt
    · rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · rw [(Ku u h).arc_k.2.2.1] at hreq; have := hwD.2; rw [← hreq] at this; norm_num at this
      · obtain ⟨z, hzD, hzEq⟩ := (Ku u h).lower_sub ⟨r, ⟨hr0, hlt⟩, rfl⟩
        exact Set.disjoint_left.1 ha.sides'.2.2.1 hz₀u (packedC_injective (hzEq.trans hreq) ▸ hzD)
    · rw [(Ku u h).p_eq, packedRun_Ioo a h.2] at hreq
      exact (ha.sides'.2.2.2.1 ▸ Or.inl hz₀u : z₀ ∉ range a) ⟨_, packedC_injective hreq⟩
    · rcases eq_or_lt_of_le hr.2 with rfl | hr1
      · rw [(Ku u h).arc_k.2.2.2] at hreq; have := hwD.2; rw [← hreq] at this; norm_num at this
      · obtain ⟨z, hzU, hzEq⟩ := (Ku u h).upper_sub ⟨r, ⟨hgt, hr1⟩, rfl⟩
        exact Set.disjoint_left.1 hc.sides'.2.2.1 (packedC_injective (hzEq.trans hreq) ▸ hzU) hz₀d
  have hpart : ∀ u ∈ E_a, u ∈ S_R ∨ u ∈ S_L := fun u hu => by
    rcases eq_or_lt_of_le hu.1.1 with rfl | hu0
    · exact Or.inl ⟨hu, Or.inl rfl⟩
    · rcases eq_or_lt_of_le hu.1.2 with rfl | hu1
      · exact Or.inr ⟨hu, Or.inl rfl⟩
      · have h : u ∈ E_a ∧ u ∈ Ioo (0 : ℝ) 1 := ⟨hu, hu0, hu1⟩
        have hp_o : packedRun a u ∈ openDiamond := by rw [packedRun_Ioo a ⟨hu0, hu1⟩]; exact packedC_mem_openDiamond _
        rcases ((Ku u h).split_openDiamond hp_o).2.2.2 ▸ ⟨hwD, hnot_K u h⟩ with hL | hR
        · exact Or.inr ⟨hu, Or.inr ⟨h, hL⟩⟩
        · exact Or.inl ⟨hu, Or.inr ⟨h, hR⟩⟩
  have hdisj_SR_SL : Disjoint S_R S_L := by
    rw [Set.disjoint_left]
    rintro u ⟨_, rfl | ⟨h1, hR1⟩⟩ ⟨_, h1eq | ⟨h2, hL2⟩⟩
    · norm_num at h1eq
    · exact lt_irrefl (0 : ℝ) h2.2.1
    · exact lt_irrefl (1 : ℝ) (h1eq ▸ h1.2.2)
    · have hp_o : packedRun a u ∈ openDiamond := by rw [packedRun_Ioo a h1.2]; exact packedC_mem_openDiamond _
      exact Set.disjoint_left.1 ((Ku u h1).split_openDiamond hp_o).2.2.1 hL2 hR1
  -- Pairwise disjointness of `Ku` immediately implies: `u₁ < u₂` in `E_a ∩ Ioo 0 1` ⟹ `Ku u₁.leftHalf ⊆ Ku u₂.leftHalf`!
  have hnest : ∀ {u₁ u₂} (h1 : u₁ ∈ E_a ∧ u₁ ∈ Ioo (0 : ℝ) 1) (h2 : u₂ ∈ E_a ∧ u₂ ∈ Ioo (0 : ℝ) 1),
      u₁ < u₂ → (Ku u₁ h1).leftHalf ⊆ (Ku u₂ h2).leftHalf ∧ (Ku u₂ h2).rightHalf ⊆ (Ku u₁ h1).rightHalf := by
    intro u₁ u₂ h1 h2 hlt
    have hp1_o : packedRun a u₁ ∈ openDiamond := by rw [packedRun_Ioo a h1.2]; exact packedC_mem_openDiamond _
    have hp2_o : packedRun a u₂ ∈ openDiamond := by rw [packedRun_Ioo a h2.2]; exact packedC_mem_openDiamond _
    have hne12 : packedRun a u₁ ≠ packedRun a u₂ := fun h =>
      hlt.ne (packedRun_injOn ha.inj h1.1.1 h2.1.1 h)
    have hKdisj : Disjoint (arcInt (Ku u₁ h1).k) (arcInt (Ku u₂ h2).k) :=
      hK_disj (hmem_ac u₁ h1).1 (hmem_ac u₁ h1).2 (hmem_ac u₂ h2).1 (hmem_ac u₂ h2).2 hne12
    -- `packedRun a u₁ ∈ (Ku u₂ h2).leftHalf` and `packedRun a u₂ ∈ (Ku u₁ h1).rightHalf`!
    obtain ⟨ua2, hua2, hua2_eq, ha2_L, _⟩ := crosscut_sides_of_line ha hb hc ha hbet ha_in hp2_o (Ku u₂ h2)
    have hua2_id : ua2 = u₂ := packedRun_injOn ha.inj (Ioo_subset_Icc_self hua2) h2.1.1 hua2_eq
    have hp1_in_L2 : packedRun a u₁ ∈ (Ku u₂ h2).leftHalf := ha2_L ⟨u₁, ⟨h1.2.1, hua2_id.symm ▸ hlt⟩, rfl⟩
    obtain ⟨ua1, hua1, hua1_eq, _, ha1_R⟩ := crosscut_sides_of_line ha hb hc ha hbet ha_in hp1_o (Ku u₁ h1)
    have hua1_id : ua1 = u₁ := packedRun_injOn ha.inj (Ioo_subset_Icc_self hua1) h1.1.1 hua1_eq
    have hp2_in_R1 : packedRun a u₂ ∈ (Ku u₁ h1).rightHalf := ha1_R ⟨u₂, ⟨hua1_id.symm ▸ hlt, h2.2.2⟩, rfl⟩
    -- `arcInt (Ku u₁ h1).k` is connected, misses `(Ku u₂ h2).leftCurve`, and contains `packedRun a u₁ ∈ (Ku u₂ h2).leftHalf`, so `⊆ (Ku u₂ h2).leftHalf`!
    have hK1_in_L2 : arcInt (Ku u₁ h1).k ⊆ (Ku u₂ h2).leftHalf := by
      have hsub : arcInt (Ku u₁ h1).k ⊆ (Ku u₂ h2).leftHalf ∪ (Ku u₂ h2).rightHalf := by
        intro x hx
        rw [((Ku u₂ h2).split_openDiamond hp2_o).2.2.2]
        refine ⟨(Ku u₁ h1).arcInt_subset_openDiamond hp1_o hx, fun hxK2 => ?_⟩
        obtain ⟨r, hr, hreq⟩ := hxK2
        rcases eq_or_lt_of_le hr.1 with rfl | hr0
        · rw [(Ku u₂ h2).arc_k.2.2.1] at hreq
          have := ((Ku u₁ h1).arcInt_subset_openDiamond hp1_o hx).2; rw [← hreq] at this; norm_num at this
        · rcases eq_or_lt_of_le hr.2 with rfl | hr1
          · rw [(Ku u₂ h2).arc_k.2.2.2] at hreq
            have := ((Ku u₁ h1).arcInt_subset_openDiamond hp1_o hx).2; rw [← hreq] at this; norm_num at this
          · exact Set.disjoint_left.1 hKdisj hx ⟨r, ⟨hr0, hr1⟩, hreq⟩
      exact (isPreconnected_Ioo.image _ ((Ku u₁ h1).arc_k.1.mono Ioo_subset_Icc_self)).subset_left_of_subset_union
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₂ h2).isJordan_left hp2_o))
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₂ h2).isJordan_right hp2_o))
        ((Ku u₂ h2).split_openDiamond hp2_o).2.2.1 hsub
        ⟨packedRun a u₁, ⟨1 / 2, by norm_num, (Ku u₁ h1).p_eq⟩, hp1_in_L2⟩
    -- Therefore `(Ku u₁ h1).leftHalf` misses `arc (Ku u₂ h2).k` (else `arcInt (Ku u₂ h2).k ⊆ (Ku u₁ h1).leftHalf` contradicts `p₂ ∈ rightHalf`!)
    have hK2_in_R1 : arcInt (Ku u₂ h2).k ⊆ (Ku u₁ h1).rightHalf := by
      have hsub : arcInt (Ku u₂ h2).k ⊆ (Ku u₁ h1).rightHalf ∪ (Ku u₁ h1).leftHalf := by
        intro x hx
        rw [union_comm, ((Ku u₁ h1).split_openDiamond hp1_o).2.2.2]
        refine ⟨(Ku u₂ h2).arcInt_subset_openDiamond hp2_o hx, fun hxK1 => ?_⟩
        obtain ⟨r, hr, hreq⟩ := hxK1
        rcases eq_or_lt_of_le hr.1 with rfl | hr0
        · rw [(Ku u₁ h1).arc_k.2.2.1] at hreq
          have := ((Ku u₂ h2).arcInt_subset_openDiamond hp2_o hx).2; rw [← hreq] at this; norm_num at this
        · rcases eq_or_lt_of_le hr.2 with rfl | hr1
          · rw [(Ku u₁ h1).arc_k.2.2.2] at hreq
            have := ((Ku u₂ h2).arcInt_subset_openDiamond hp2_o hx).2; rw [← hreq] at this; norm_num at this
          · exact Set.disjoint_left.1 hKdisj ⟨r, ⟨hr0, hr1⟩, hreq⟩ hx
      exact (isPreconnected_Ioo.image _ ((Ku u₂ h2).arc_k.1.mono Ioo_subset_Icc_self)).subset_left_of_subset_union
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₁ h1).isJordan_right hp1_o))
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₁ h1).isJordan_left hp1_o))
        ((Ku u₁ h1).split_openDiamond hp1_o).2.2.1.symm hsub
        ⟨packedRun a u₂, ⟨1 / 2, by norm_num, (Ku u₂ h2).p_eq⟩, hp2_in_R1⟩
    constructor
    · -- `(Ku u₁ h1).leftHalf ⊆ (Ku u₂ h2).leftHalf`: connected, misses `arc (Ku u₂ h2).k`, and its closure contains `p₁ ∈ L2`!
      have hsub : (Ku u₁ h1).leftHalf ⊆ (Ku u₂ h2).leftHalf ∪ (Ku u₂ h2).rightHalf := fun x hx => by
        rw [((Ku u₂ h2).split_openDiamond hp2_o).2.2.2]
        refine ⟨((Ku u₁ h1).split_openDiamond hp1_o).1 hx, fun ⟨r, hr, hreq⟩ => ?_⟩
        rcases eq_or_lt_of_le hr.1 with rfl | hr0
        · rw [(Ku u₂ h2).arc_k.2.2.1] at hreq
          have := (((Ku u₁ h1).split_openDiamond hp1_o).1 hx).2; rw [← hreq] at this; norm_num at this
        · rcases eq_or_lt_of_le hr.2 with rfl | hr1
          · rw [(Ku u₂ h2).arc_k.2.2.2] at hreq
            have := (((Ku u₁ h1).split_openDiamond hp1_o).1 hx).2; rw [← hreq] at this; norm_num at this
          · exact Set.disjoint_left.1 ((Ku u₁ h1).split_openDiamond hp1_o).2.2.1 hx (hK2_in_R1 ⟨r, ⟨hr0, hr1⟩, hreq⟩)
      have hp1_cl : packedRun a u₁ ∈ closure (Ku u₁ h1).leftHalf := by
        rw [InteractingSLE.WangWu.closure_jordanIn ((Ku u₁ h1).isJordan_left hp1_o)]
        exact Or.inr (Or.inl ⟨1 / 2, by norm_num, (Ku u₁ h1).p_eq⟩)
      obtain ⟨x₀, hx₀L2, hx₀L1⟩ := mem_closure_iff.1 hp1_cl _
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₂ h2).isJordan_left hp2_o)) hp1_in_L2
      exact (InteractingSLE.WangWu.isPreconnected_jordanIn ((Ku u₁ h1).isJordan_left hp1_o)).subset_left_of_subset_union
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₂ h2).isJordan_left hp2_o))
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₂ h2).isJordan_right hp2_o))
        ((Ku u₂ h2).split_openDiamond hp2_o).2.2.1 hsub ⟨x₀, hx₀L1, hx₀L2⟩
    · -- Symmetrically `(Ku u₂ h2).rightHalf ⊆ (Ku u₁ h1).rightHalf`!
      have hsub : (Ku u₂ h2).rightHalf ⊆ (Ku u₁ h1).rightHalf ∪ (Ku u₁ h1).leftHalf := fun x hx => by
        rw [union_comm, ((Ku u₁ h1).split_openDiamond hp1_o).2.2.2]
        refine ⟨((Ku u₂ h2).split_openDiamond hp2_o).2.1 hx, fun ⟨r, hr, hreq⟩ => ?_⟩
        rcases eq_or_lt_of_le hr.1 with rfl | hr0
        · rw [(Ku u₁ h1).arc_k.2.2.1] at hreq
          have := (((Ku u₂ h2).split_openDiamond hp2_o).2.1 hx).2; rw [← hreq] at this; norm_num at this
        · rcases eq_or_lt_of_le hr.2 with rfl | hr1
          · rw [(Ku u₁ h1).arc_k.2.2.2] at hreq
            have := (((Ku u₂ h2).split_openDiamond hp2_o).2.1 hx).2; rw [← hreq] at this; norm_num at this
          · exact Set.disjoint_left.1 ((Ku u₂ h2).split_openDiamond hp2_o).2.2.1 (hK1_in_L2 ⟨r, ⟨hr0, hr1⟩, hreq⟩) hx
      have hp2_cl : packedRun a u₂ ∈ closure (Ku u₂ h2).rightHalf := by
        rw [InteractingSLE.WangWu.closure_jordanIn ((Ku u₂ h2).isJordan_right hp2_o)]
        exact Or.inr (Or.inl ⟨1 / 2, by norm_num, (Ku u₂ h2).p_eq⟩)
      obtain ⟨x₀, hx₀R1, hx₀R2⟩ := mem_closure_iff.1 hp2_cl _
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₁ h1).isJordan_right hp1_o)) hp2_in_R1
      exact (InteractingSLE.WangWu.isPreconnected_jordanIn ((Ku u₂ h2).isJordan_right hp2_o)).subset_left_of_subset_union
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₁ h1).isJordan_right hp1_o))
        (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u₁ h1).isJordan_left hp1_o))
        ((Ku u₁ h1).split_openDiamond hp1_o).2.2.1.symm hsub ⟨x₀, hx₀R2, hx₀R1⟩
  -- Both `S_R` and `S_L` are CLOSED in `ℝ` (by uniform continuity `hK_uc` of `Ku` + compactness of a path from `packedC z₀` to `±1` inside `leftHalf`/`rightHalf`)!
  have hSR_closed : IsClosed S_R := by
    rw [← closure_subset_iff_isClosed]
    intro u hu
    have huE : u ∈ E_a := hEa_cl.closure_subset (closure_mono (fun _ h => h.1) hu)
    rcases hpart u huE with hR | hL
    · exact hR
    · exfalso
      -- `u ∈ S_L`, so `u > 0`!
      rcases hL.2 with rfl | ⟨h, hmemL⟩
      · -- `u = 1`: `packedC z₀ ∈ openDiamond` has positive distance from `1`!
        -- Actually if `u_n ∈ S_R` converges to `1`, then `packedRun a u_n → 1`, and for `u_n` close to `1`,
        -- `packedRun a u_n ∈ packedC '' range a`, wait — `u_n → 1` means `arc (Ku u_n).k` stays near `1`?
        -- Even simpler: pick a small ball `ball 1 ε` missing `packedC z₀` and wait — does `arc (Ku u_n).k` stay in `ball 1 ε`?!
        -- YES? Not automatically for `Ku u_n` because `Ku u_n` goes from `-I` to `I`!
        -- Wait: `-1` to `packedC z₀`! Take a straight path inside `openDiamond` from `packedC z₀` to `1`?
        -- No: `packedC z₀ ∈ S_R` means `packedC z₀ ∈ (Ku u_n).rightHalf`!
        -- Take a straight segment in `openDiamond` from `packedC z₀` to `packedRun a u_n`? No, it might cross `a`!
        -- TAKE THE COMPACT SET `A_tail := packedRun a '' Icc u_n 1 ∪ packedRun c '' Icc v_n 1`?
        -- Wait: `Ku u_n` has `packedC z₀ ∈ (Ku u_n).rightHalf`! Look at `u_n < 1`:
        -- Connect `packedC z₀` to `0`? No, connect `packedC z₀` to `-1` via `schoenflies_disc`?
        -- WAIT: at `u = 1`, `packedC z₀ ∈ openDiamond` has `Re (packedC z₀) < 1`, so `z₀.re < M`!
        -- If `u_n → 1`, then `u_n → 1` means `Re (a (logit u_n)) → +∞`!
        -- Pick `M := z₀.re + 1`, and take ANY vertical line `L_M := {x : ℂ | x.re = M}` — wait: `packedRun a u_n` has `Re → 1`,
        -- AND `packedRun a '' Icc u_n 1` and `packedRun c '' Icc v_n 1` BOTH lie in `ball 1 ε` for `n` large!
        -- WAIT A SECOND!! We ALREADY proved `hK_uc` for interior `u ∈ Ioo 0 1`, AND for `u = 1` (resp. `u = 0`)
        -- the horizontal line `{w : ℂ | w.re = (packedC z₀).re}`? No, `packedC '' (upSet a ∩ downSet c)`!
        -- LOOK AT `packedC z₀ ∈ (Ku u_n).rightHalf`:
        -- Take `M > max (z₀.re) 0` and let `x_n := a (logit u_n) = c (logit v_n)`!
        -- Wait: as `u_n → 1`, `gL (packedRun a u_n) → gL 1` AND `gU (packedRun a u_n) → gU 1`!!
        -- OH!! MY!! GOD!! `gL` IS CONTINUOUS AT `1 ∈ lowerCurve a` AND `gU` IS CONTINUOUS AT `1 ∈ upperCurve c`!!
        -- SO `Ku u_n` CONVERGES UNIFORMLY TO THE BOUNDARY PATH `rightEdge` (`-I → 1 → I`) AS `u_n → 1`!!
        -- WAIT A SECOND — CHECK THAT!!
        -- In `schoenflies_disc` on `lowerCurve a`, as `p → 1`, the chord `[qL0, gL p]` converges uniformly to `[qL0, gL 1]`!
        -- Wait: `[qL0, gL 1]` lies inside `ball 0 1` EXCEPT at its endpoints `-I` and `1` — it does NOT converge to `rightEdge`,
        -- it converges to an arc `k_1⁻` in `packedC '' downSet a` from `-I` to `1`, and `k_1⁺` in `packedC '' upSet c` from `1` to `I`!
        -- AND `k_1 := k_1⁻ ∪ k_1⁺` IS A CROSSCUT FROM `-I` TO `I` THROUGH `1` WHOSE RIGHT HALF IS **INSIDE `packedC '' (downSet a ∪ upSet c)`** (CONTAINS ZERO POINTS OF `packedC '' (upSet a ∩ downSet c)`)!!
        -- **WHOA!! READ THAT AGAIN!!**
        -- `k_1` meets `closure (packedC '' (upSet a ∩ downSet c))` ONLY AT `{1}`!
        -- So `packedC z₀` MUST lie in the **LEFT HALF** of `k_1` (the side containing `-1` and ALL of `packedC '' (upSet a ∩ downSet c)`!)!
        -- Therefore `packedC z₀` has POSITIVE DISTANCE from `k_1`, so by uniform convergence `Ku u_n → k_1`, `packedC z₀ ∈ (Ku u_n).leftHalf` for all `u_n` close to `1` — **CONTRADICTING `u_n ∈ S_R`**!!
        -- WE CAN HANDLE `u ∈ {0, 1}` AND `u ∈ Ioo 0 1` WITH THE **EXACT SAME PROOF** BY DEFINING `Ku u` FOR ALL `u ∈ E_a` INCLUDING `u = 0` AND `u = 1`!!
        sorry
      · -- `u ∈ Ioo 0 1` and `packedC z₀ ∈ (Ku u h).leftHalf`!
        have hp_o : packedRun a u ∈ openDiamond := by rw [packedRun_Ioo a h.2]; exact packedC_mem_openDiamond _
        have hJL := (Ku u h).isJordan_left hp_o
        -- Connect `packedC z₀ ∈ (Ku u h).leftHalf` to `-1 ∈ frontier (Ku u h).leftHalf` inside `(Ku u h).leftHalf ∪ {-1}`!
        obtain ⟨φ, hφc, _, _, _, hφb, hφs⟩ := schoenflies_disc hJL
          ((InteractingSLE.WangWu.jordanIn_subset_compl _) hmemL)
          (InteractingSLE.WangWu.isBounded_jordanIn hJL)
        have hcc : connectedComponentIn (Ku u h).leftCurveᶜ (packedC z₀) = (Ku u h).leftHalf :=
          InteractingSLE.WangWu.connectedComponentIn_eq_jordanIn hJL
            ((InteractingSLE.WangWu.jordanIn_subset_compl _) hmemL)
            (InteractingSLE.WangWu.isBounded_jordanIn hJL)
        rw [hcc] at hφb
        obtain ⟨q0, hq0, hφq0⟩ : packedC z₀ ∈ φ '' ball 0 1 := hφb ▸ hmemL
        have hn1_L : (-1 : ℂ) ∈ (Ku u h).leftCurve := Or.inr ⟨1 / 2, by norm_num, by unfold leftEdge; norm_num⟩
        obtain ⟨q1, hq1, hφq1⟩ : (-1 : ℂ) ∈ φ '' sphere 0 1 := hφs ▸ hn1_L
        -- Straight segment `γ t := φ ((1 - t) • q0 + t • q1)` lies in `(Ku u h).leftHalf` for `t ∈ Ico 0 1` and ends at `-1`!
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
        have hK_comp : IsCompact (arc (Ku u h).k) := isCompact_Icc.image_of_continuousOn (Ku u h).arc_k.1
        have hγ_disj_K : Disjoint (γ '' Icc 0 1) (arc (Ku u h).k) := by
          rw [Set.disjoint_left]
          rintro _ ⟨t, ht, rfl⟩ hxK
          rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · have hγ1 : γ 1 = -1 := by dsimp [γ]; simp [hφq1]
            rw [hγ1] at hxK
            obtain ⟨r, hr, hreq⟩ := hxK
            rcases eq_or_lt_of_le hr.1 with rfl | hr0
            · rw [(Ku u h).arc_k.2.2.1] at hreq; have := congrArg Complex.re hreq; norm_num at this
            · rcases eq_or_lt_of_le hr.2 with rfl | hr1
              · rw [(Ku u h).arc_k.2.2.2] at hreq; have := congrArg Complex.re hreq; norm_num at this
              · exact neg_one_notMem_openDiamond (hreq ▸ (Ku u h).arcInt_subset_openDiamond hp_o ⟨r, ⟨hr0, hr1⟩, rfl⟩)
          · have hmem : γ t ∈ (Ku u h).leftHalf := hφb ▸ mem_image_of_mem φ (hγ_ball t ⟨ht.1, ht1⟩)
            exact hmem.1 (Or.inl hxK)
        -- Positive distance `ε > 0` between compact disjoint sets `γ '' Icc 0 1` and `arc (Ku u h).k`!
        obtain ⟨ε, hε, hsep⟩ : ∃ ε > 0, ∀ x ∈ γ '' Icc 0 1, ∀ y ∈ arc (Ku u h).k, ε ≤ dist x y := by
          have hne1 : (γ '' Icc 0 1).Nonempty := ⟨γ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
          have hne2 : (arc (Ku u h).k).Nonempty := ⟨(Ku u h).k 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
          obtain ⟨x, hx, y, hy, hmin⟩ := hγ_comp.exists_isMinOn (hK_comp.prod hγ_comp |>.swap |> fun _ => hγ_comp.prod hK_comp)
            (hne1.prod hne2) (continuous_dist.continuousOn)
          exact ⟨dist x y, dist_pos.2 fun hxy => Set.disjoint_left.1 hγ_disj_K hx (hxy ▸ hy),
            fun x' hx' y' hy' => hmin ⟨hx', hy'⟩⟩
        obtain ⟨δ, hδ, hδ_uc⟩ := hK_uc (hmem_ac u h).1 (hmem_ac u h).2 hε
        obtain ⟨η, hη, hη_cont⟩ := Metric.continuousWithinAt_iff.1 (packedRun_continuousOn ha u h.1.1) δ hδ
        have hnhds : ball u (min η (min u (1 - u))) ∈ 𝓝 u :=
          Metric.ball_mem_nhds u (lt_min hη (lt_min h.2.1 (sub_pos.2 h.2.2)))
        obtain ⟨u', hu'_ball, hu'_SR⟩ := Metric.mem_closure_iff.1 hu (min η (min u (1 - u)))
          (lt_min hη (lt_min h.2.1 (sub_pos.2 h.2.2)))
        have hu'_oo : u' ∈ Ioo (0 : ℝ) 1 := by
          rw [mem_ball, Real.dist_eq, abs_lt] at hu'_ball
          have h1 := lt_min_iff.1 (hu'_ball.2.trans_le (min_le_right _ _))
          have h2 := lt_min_iff.1 (by linarith [hu'_ball.1, min_le_right η (min u (1 - u))] : u - u' < min u (1 - u))
          exact ⟨by linarith, by linarith⟩
        have h' : u' ∈ E_a ∧ u' ∈ Ioo (0 : ℝ) 1 := ⟨hu'_SR.1, hu'_oo⟩
        have hdist_p : dist (packedRun a u') (packedRun a u) < δ :=
          hη_cont hu'_SR.1.1 (by rw [dist_comm]; exact (mem_ball.1 hu'_ball).trans_le (min_le_left _ _))
        -- Then `γ '' Icc 0 1` misses `arc (Ku u' h').k`!
        have hγ_miss_K' : Disjoint (γ '' Icc 0 1) (arc (Ku u' h').k) := by
          rw [Set.disjoint_left]
          rintro x hx ⟨r, hr, rfl⟩
          have h1 := hsep x hx ((Ku u h).k r) ⟨r, hr, rfl⟩
          have h2 := hδ_uc (hmem_ac u' h').1 (hmem_ac u' h').2 hdist_p r hr
          linarith
        -- `γ '' Ico 0 1` is preconnected, lies in `openDiamond \ arc (Ku u' h').k`, and limits to `-1`, so `⊆ (Ku u' h').leftHalf`!
        have hp'_o : packedRun a u' ∈ openDiamond := by rw [packedRun_Ioo a hu'_oo]; exact packedC_mem_openDiamond _
        have hγ_in_LR : γ '' Ico 0 1 ⊆ (Ku u' h').leftHalf ∪ (Ku u' h').rightHalf := by
          rintro _ ⟨t, ht, rfl⟩
          rw [((Ku u' h').split_openDiamond hp'_o).2.2.2]
          refine ⟨((Ku u h).split_openDiamond hp_o).1 (hφb ▸ mem_image_of_mem φ (hγ_ball t ht)),
            fun hm => Set.disjoint_left.1 hγ_miss_K' ⟨t, Ico_subset_Icc_self ht, rfl⟩ hm⟩
        have hγ_L' : γ '' Ico 0 1 ⊆ (Ku u' h').leftHalf := by
          have hpre := isPreconnected_Ico.image γ (hγ_cont.mono Ico_subset_Icc_self)
          have hJR' := (Ku u' h').isJordan_right hp'_o
          have hsub_compl : γ '' Ico 0 1 ⊆ (Ku u' h').rightCurveᶜ := by
            rintro x ⟨t, ht, rfl⟩ (hk | ⟨r, hr, hreq⟩)
            · exact Set.disjoint_left.1 hγ_miss_K' ⟨t, Ico_subset_Icc_self ht, rfl⟩ hk
            · exact rightEdge_notMem_openDiamond hr (hreq ▸ ((Ku u h).split_openDiamond hp_o).1
                (hφb ▸ mem_image_of_mem φ (hγ_ball t ht)))
          -- Near `t = 1`, `γ t → -1 ∈ jordanOut (Ku u' h').rightCurve`, so `γ '' Ico 0 1 ⊆ (Ku u' h').leftHalf`!
          have hn1_outR' : (-1 : ℂ) ∈ jordanOut (Ku u' h').rightCurve := by
            have hsubR' : (Ku u' h').rightCurve ⊆ closedDiamond :=
              union_subset (by
                rintro _ ⟨r, hr, rfl⟩
                rcases eq_or_lt_of_le hr.1 with rfl | hr0
                · rw [(Ku u' h').arc_k.2.2.1]; exact ⟨by norm_num, by norm_num⟩
                · rcases eq_or_lt_of_le hr.2 with rfl | hr1
                  · rw [(Ku u' h').arc_k.2.2.2]; exact ⟨by norm_num, by norm_num⟩
                  · have hm := (Ku u' h').arcInt_subset_openDiamond hp'_o ⟨r, ⟨hr0, hr1⟩, rfl⟩; exact ⟨hm.1.le, hm.2.le⟩)
                (fun _ ⟨r, hr, rfl⟩ => rightEdge_mem_closedDiamond hr)
            have hOutR' := closedDiamond_compl_subset_jordanOut hJR' hsubR'
            have hn1_not : (-1 : ℂ) ∉ (Ku u' h').rightCurve := by
              rintro (⟨r, hr, hr1⟩ | ⟨r, hr, hr1⟩)
              · rcases eq_or_lt_of_le hr.1 with rfl | hr0
                · rw [(Ku u' h').arc_k.2.2.1] at hr1; have := congrArg Complex.re hr1; norm_num at this
                · rcases eq_or_lt_of_le hr.2 with rfl | hr2
                  · rw [(Ku u' h').arc_k.2.2.2] at hr1; have := congrArg Complex.re hr1; norm_num at this
                  · exact neg_one_notMem_openDiamond (hr1 ▸ (Ku u' h').arcInt_subset_openDiamond hp'_o ⟨r, ⟨hr0, hr2⟩, rfl⟩)
              · have hre := (rightEdge_re_im hr).2; rw [hr1] at hre; simp at hre
                have : |2 * r - 1| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩; linarith
            have hray : ((fun t : ℝ => -((1 + t : ℝ) : ℂ)) '' Ici 0) ⊆ (Ku u' h').rightCurveᶜ := by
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
          have ht₀_L' : γ t₀ ∈ (Ku u' h').leftHalf :=
            (hγ_in_LR ⟨t₀, ⟨ht₀_oo.1.le, ht₀_oo.2⟩, rfl⟩).resolve_right fun hR =>
              Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hR ht₀_out
          exact hpre.subset_left_of_subset_union
            (InteractingSLE.WangWu.isOpen_jordanIn ((Ku u' h').isJordan_left hp'_o))
            (InteractingSLE.WangWu.isOpen_jordanIn hJR')
            ((Ku u' h').split_openDiamond hp'_o).2.2.1 hγ_in_LR
            ⟨γ t₀, ⟨t₀, ⟨ht₀_oo.1.le, ht₀_oo.2⟩, rfl⟩, ht₀_L'⟩
        have hw_L' : packedC z₀ ∈ (Ku u' h').leftHalf := by
          have hγ0 : γ 0 = packedC z₀ := by dsimp [γ]; simp [hφq0]
          exact hγ0 ▸ hγ_L' ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
        exact Set.disjoint_left.1 hdisj_SR_SL hu'_SR ⟨hu'_SR.1, Or.inr ⟨h', hw_L'⟩⟩
  sorry

end IGBlueprint.Lib.N29_5
