import IGBlueprint.Lib.N6_4FieldMatch
import IGBlueprint.Lib.N6_4Bank
import IGBlueprint.Lib.N14_1OpeningMatch

/-! Node 6.4, field comparison near the chord end, second chart. Through a
matching chart the second mean, corrected by the chart argument, reads the
first heights at every matched real point off the marks. The gap between the
chart reading and the first mean therefore vanishes at the boundary, also at
the finitely many marks and at the image of infinity where it is only
bounded, and the chart reading through the inverse Möbius chart matches the
reference mean. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib.N2_2Integrand

/-- **A matching chart carries the heights.** -/
theorem match_heights {k : ℝ} {v w : Word} (hv : v.ordered) (hw : w.ordered) (M : MatchChart v w)
    {x : ℝ} (hx : x ∈ M.I) (hxm : x ∉ v.marks) : w.heights k (M.f x).re = v.heights k x := by
  have hxw := M.marks x hx hxm
  rw [IGBlueprint.Lib.N14_1.heights_of_unmarked_cum hw k hxw,
    IGBlueprint.Lib.N14_1.heights_of_unmarked_cum hv k hxm]
  have h0m : (0 : ℝ) ∈ v.marks := mem_insert _ _
  have hx0 : x ≠ 0 := fun h => hxm (by rw [h]; exact h0m)
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have hr : x ∈ Side.left.ray := show (0 : ℝ) < (-1) * x by linarith
    have hfr : (0 : ℝ) < (-1) * (M.f x).re := M.side x hx .left hr
    rw [if_pos hneg, if_pos (by linarith : (M.f x).re < 0), M.cum x hx .left hr]
  · have hr : x ∈ Side.right.ray := show (0 : ℝ) < 1 * x by linarith
    have hfr : (0 : ℝ) < 1 * (M.f x).re := M.side x hx .right hr
    rw [if_neg (not_lt.2 hpos.le), if_neg (not_lt.2 (by linarith : (0 : ℝ) ≤ (M.f x).re)),
      M.cum x hx .right hr]

/-- The gap between the chart reading and the first mean. -/
def chartGap (k : ℝ) {v w : Word} (M : MatchChart v w) (ζ : ℂ) : ℝ :=
  w.mean k (M.f ζ) - chi k * M.a ζ - v.mean k ζ

theorem tendsto_chartGap {k : ℝ} {v w : Word} (hv : v.ordered) (hw : w.ordered) (M : MatchChart v w)
    {x : ℝ} (hx : x ∈ M.I) (hxm : x ∉ v.marks) :
    Tendsto (chartGap k M) (𝓝[points M.W] (x : ℂ)) (𝓝 0) := by
  have hxw := M.marks x hx hxm
  have hfx : M.f x = (((M.f x).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [M.real x hx]
  have hf : Tendsto M.f (𝓝[points M.W] (x : ℂ)) (𝓝[QuantumZipper.H] ((((M.f x).re : ℝ)) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => M.maps hz⟩
    rw [← hfx]
    exact ((M.cont (x : ℂ) (Or.inr ⟨x, hx, rfl⟩)).tendsto).mono_left
      (nhdsWithin_mono _ subset_union_left)
  have hW : points M.W ⊆ QuantumZipper.H := M.W_sub
  have hV : Tendsto (v.mean k) (𝓝[points M.W] (x : ℂ)) (𝓝 (v.heights k x)) :=
    ((mean_ext v k).2.2 x hxm).mono_left (nhdsWithin_mono _ hW)
  have h : Tendsto (chartGap k M) (𝓝[points M.W] (x : ℂ))
      (𝓝 (w.heights k (M.f x).re - chi k * 0 - v.heights k x)) :=
    ((((mean_ext w k).2.2 _ hxw).comp hf).sub ((M.arg_lim x hx).const_mul (chi k))).sub hV
  rw [match_heights hv hw M hx hxm, mul_zero, sub_zero, sub_self] at h
  exact h

theorem mem_ball_of_Ioo {x ρ s : ℝ} (hs : s ∈ Ioo (x - ρ) (x + ρ)) : (s : ℂ) ∈ ball (x : ℂ) ρ := by
  rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_sub_lt_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩

theorem tendsto_mobR_W {j : ℝ} (hj0 : j ≠ 0) {v w : Word} (M : MatchChart v w) {x ρ : ℝ}
    (hWR : ∀ z ∈ ball (x : ℂ) ρ ∩ QuantumZipper.H, mobR j z ∈ points M.W) {s : ℝ}
    (hs : s ∈ Ioo (x - ρ) (x + ρ)) (hjs : j + s ≠ 0) :
    Tendsto (mobR j) (𝓝[QuantumZipper.H] (s : ℂ)) (𝓝[points M.W] ((mobRr j s : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_mobR hj0 hjs).mono_right nhdsWithin_le_nhds, ?_⟩
  filter_upwards [inter_mem_nhdsWithin QuantumZipper.H (isOpen_ball.mem_nhds (mem_ball_of_Ioo hs))]
    with z hz
  exact hWR z ⟨hz.2, hz.1⟩

/-- A uniform bound for the gap through the inverse chart. -/
theorem abs_chartGap_le {k j : ℝ} (hj0 : j ≠ 0) {v w : Word} (M : MatchChart v w) {A B C : ℝ}
    (hA : ∀ z ∈ QuantumZipper.H, |w.mean k z| ≤ A) (hC : ∀ z ∈ QuantumZipper.H, |v.mean k z| ≤ C)
    {z : ℂ} (hz : z ∈ QuantumZipper.H) (hzW : mobR j z ∈ points M.W) (ha : |M.a (mobR j z)| ≤ B) :
    |chartGap k M (mobR j z)| ≤ A + |chi k| * B + C := by
  have h1 := hA _ (M.maps hzW)
  have h2 := hC _ (mobR_mem_QH hj0 hz)
  have h3 : |chi k * M.a (mobR j z)| ≤ |chi k| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  unfold chartGap
  have := abs_sub (w.mean k (M.f (mobR j z)) - chi k * M.a (mobR j z)) (v.mean k (mobR j z))
  have := abs_sub (w.mean k (M.f (mobR j z))) (chi k * M.a (mobR j z))
  linarith

/-- **The gap vanishes at the boundary through the inverse chart**, also at the
finitely many marks and at the image of infinity, where it is only bounded. -/
theorem tendsto_chartGap_comp {k j : ℝ} (hj : j < 0) {v w : Word} (hv : v.ordered) (hw : w.ordered)
    (M : MatchChart v w) {x ρ : ℝ}
    (hWR : ∀ z ∈ ball (x : ℂ) ρ ∩ QuantumZipper.H, mobR j z ∈ points M.W)
    (hIR : ∀ s ∈ Ioo (x - ρ) (x + ρ), s ≠ -j → mobRr j s ∈ M.I)
    (hend : -j ∈ Ioo (x - ρ) (x + ρ) → ∃ δ > 0, ∃ B,
      ∀ z ∈ ball ((-j : ℝ) : ℂ) δ ∩ QuantumZipper.H, |M.a (mobR j z)| ≤ B) :
    ∀ t ∈ Ioo (x - ρ) (x + ρ),
      Tendsto (fun z => chartGap k M (mobR j z)) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
  have hj0 : j ≠ 0 := hj.ne
  let F : Set ℝ := {-j} ∪ (mobSr j '' v.marks)
  have hF : F.Finite := (finite_singleton _).union ((IGBlueprint.Lib.N4_1.marks_finite v).image _)
  obtain ⟨A, hA⟩ := (mean_ext w k).2.1
  obtain ⟨C, hC⟩ := (mean_ext v k).2.1
  have hWo : IsOpen (points M.W) := M.W.isOpen
  have hharm : InnerProductSpace.HarmonicOnNhd (fun z => chartGap k M (mobR j z))
      (ball (x : ℂ) ρ ∩ QuantumZipper.H) := by
    intro z hz
    have hRz := hWR z hz
    have hRa : AnalyticAt ℂ (mobR j) z :=
      differentiableOn_mobR.analyticAt (IGBlueprint.Lib.N4_5.isOpen_QH.mem_nhds hz.2)
    have hfa : AnalyticAt ℂ (M.f ∘ mobR j) z :=
      (M.diff.analyticAt (hWo.mem_nhds hRz)).comp hRa
    have h1 : InnerProductSpace.HarmonicAt (w.mean k ∘ (M.f ∘ mobR j)) z :=
      IGBlueprint.Lib.N4_1.harmonicAt_comp (f := M.f ∘ mobR j) (z := z)
        ((mean_ext w k).1 (M.f (mobR j z)) (M.maps hRz)) hfa
    have h2 : InnerProductSpace.HarmonicAt (M.a ∘ mobR j) z :=
      IGBlueprint.Lib.N4_1.harmonicAt_comp (f := mobR j) (z := z)
        (IGBlueprint.Lib.N4_1.harmonicOnNhd_lift hWo M.diff M.lift (mobR j z) hRz) hRa
    have h3 : InnerProductSpace.HarmonicAt (v.mean k ∘ mobR j) z :=
      IGBlueprint.Lib.N4_1.harmonicAt_comp (f := mobR j) (z := z)
        ((mean_ext v k).1 (mobR j z) (mobR_mem_QH hj0 hz.2)) hRa
    exact (h1.sub (h2.const_smul (c := chi k))).sub h3
  refine IGBlueprint.Lib.HarmRemovable.tendsto_zero_of_finite hF hharm ?_ ?_
  · intro t htF ht
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.1 isOpen_ball _ (mem_ball_of_Ioo ht)
    by_cases htj : t = -j
    · subst htj
      obtain ⟨δ, hδ, B, hB⟩ := hend ht
      refine ⟨min δ δ₂, lt_min hδ hδ₂, A + |chi k| * B + C, fun z hz => ?_⟩
      have hzb : z ∈ ball (x : ℂ) ρ := hb₂ (ball_subset_ball (min_le_right _ _) hz.1)
      exact abs_chartGap_le hj0 M hA hC hz.2 (hWR z ⟨hzb, hz.2⟩)
        (hB z ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩)
    · have hjt : j + t ≠ 0 := fun h => htj (by linarith)
      have hlim := (M.arg_lim _ (hIR t ht htj)).comp (tendsto_mobR_W hj0 M hWR ht hjt)
      have hev : ∀ᶠ z in 𝓝[QuantumZipper.H] (t : ℂ), -1 < M.a (mobR j z) ∧ M.a (mobR j z) < 1 :=
        (hlim.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))).and
          (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
      refine ⟨min ε δ₂, lt_min hε hδ₂, A + |chi k| * 1 + C, fun z hz => ?_⟩
      have hzb : z ∈ ball (x : ℂ) ρ := hb₂ (ball_subset_ball (min_le_right _ _) hz.1)
      have hP := hsub ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
      exact abs_chartGap_le hj0 M hA hC hz.2 (hWR z ⟨hzb, hz.2⟩) (abs_le.2 ⟨hP.1.le, hP.2.le⟩)
  · intro s hs hsF
    have hsj : s ≠ -j := fun h => hsF (Or.inl h)
    have hjs : j + s ≠ 0 := fun h => hsj (by linarith)
    have hsv : mobRr j s ∉ v.marks := fun h => hsF (Or.inr ⟨_, h, mobSr_mobRr hj0 hjs⟩)
    exact (tendsto_chartGap hv hw M (hIR s hs hsj) hsv).comp (tendsto_mobR_W hj0 M hWR hs hjs)

/-- **The chart reading through the inverse Möbius chart matches the
reference mean.** -/
theorem tendsto_ref_w {k j c : ℝ} (hk : 0 < k) (hj : j < 0) (hcj : c < j) {v w : Word}
    (hv : v.ordered) (hw : w.ordered) (hc : ∀ m ∈ v.left, c < m.1) (M : MatchChart v w) {x ρ : ℝ}
    (hWR : ∀ z ∈ ball (x : ℂ) ρ ∩ QuantumZipper.H, mobR j z ∈ points M.W)
    (hIR : ∀ s ∈ Ioo (x - ρ) (x + ρ), s ≠ -j → mobRr j s ∈ M.I)
    (hend : -j ∈ Ioo (x - ρ) (x + ρ) → ∃ δ > 0, ∃ B,
      ∀ z ∈ ball ((-j : ℝ) : ℂ) δ ∩ QuantumZipper.H, |M.a (mobR j z)| ≤ B)
    {t : ℝ} (ht : t ∈ Ioo (x - ρ) (x + ρ)) (htc : t < mobSr j c) :
    Tendsto (fun z => w.mean k (M.f (mobR j z)) - chi k * (M.a (mobR j z) + mobArg j z) -
      (refWord k j v).mean k z) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
  have h := (tendsto_ref_v hk hj hcj hv hc htc).add
    (tendsto_chartGap_comp (k := k) hj hv hw M hWR hIR hend t ht)
  rw [add_zero] at h
  refine h.congr fun z => ?_
  unfold chartGap
  ring

end IGBlueprint.Lib.N6_4
