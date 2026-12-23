import IGBlueprint.Lib.N16_1FinLeft
import InteractingSLE.Spec.Restart.FCK2TermZero

/-!
# Node 51.2: the chart of the future at the first visit of a negative point, after a visit of the positive axis

At the first visit of `-x` by a path which has visited `y ≥ 0`: the marks in `[0, y]` have one image (`img_eq`), the ray to the right of
this image is sent to the right of `y` (`right_far`), and the negative axis with `0` to the left of `-x` (`left_far`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.LiftedFuture
open IGBlueprint.Lib.N16_1Fin (First seg_real continuous_bext bext good_trace attain ell)
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (Hbar fwdMapInv fwdHull)

variable {a : Stage} {t : ℝ≥0} {x y : ℝ}

/-- The point `y ≥ 0` is `0` or was visited. -/
def Seen (a : Stage) (t : ℝ≥0) (y : ℝ) : Prop := y = 0 ∨ (0 < y ∧ ∃ s ≤ t, a.η s = (y : ℂ))

theorem Seen.dead (h : Seen a t y) (ha : a ∈ GoodSt) (hy : 0 < y) : ¬ Alive a.toDrive.realDriver y t := by
  rcases h with rfl | ⟨-, s, hs, he⟩
  · exact absurd hy (lt_irrefl _)
  have hs0 : 0 < s := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0, ha.1.1.1] at he
    exact hy.ne (Complex.ofReal_eq_zero.1 he.symm).symm
  have h1 := InteractingSLE.Restart.FCPlumb.not_alive_of_closed_real_visit ha.1.1 ha.2.2.1.1 ha.2.2.2 hs0
    (by rw [ha.2.1]; exact le_top) he
  exact fun h2 => h1 (h2.mono (NNReal.coe_le_coe.2 hs))

/-- The marks up to a visited point have one image. -/
theorem Seen.img_eq (h : Seen a t y) (ha : a ∈ GoodSt) {z : ℝ} (hz : z ∈ Icc 0 y) :
    rightImg a.toDrive.realDriver z t = rightImg a.toDrive.realDriver 0 t := by
  have hW := realDriver_cont ha.2.2.1.1
  have ht0 := NNReal.coe_nonneg t
  rcases hz.1.eq_or_lt with rfl | h0
  · rfl
  have hy : 0 < y := h0.trans_le hz.2
  have hd := h.dead ha hy
  have hdz : ¬ Alive a.toDrive.realDriver z t := fun h1 => hd (h1.of_le hW hz.2 ht0)
  unfold rightImg
  congr 1
  ext c
  constructor
  · rintro ⟨u, h1, h2, h3⟩
    exact ⟨u, h0.trans h1, h2, h3⟩
  · rintro ⟨u, h1, h2, h3⟩
    refine ⟨u, ?_, h2, h3⟩
    by_contra hn
    exact hdz (h2.of_le hW (not_lt.1 hn) ht0)

theorem bext_alive (ha : a ∈ GoodSt) (hal : Alive a.toDrive.realDriver y t) :
    bext a t ((gImg a.toDrive.realDriver y t - a.toDrive.realDriver t : ℝ) : ℂ) = y := by
  have hW := realDriver_cont ha.2.2.1.1
  have hW0 := realDriver_zero' ha.2.2.2
  have hB := (good_trace ha).hasBdryLimits hW hW0 (NNReal.coe_nonneg t)
  have he := Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hB hW hW0 (NNReal.coe_nonneg t)
    (by simp [Hbar] : (y : ℂ) ∈ Hbar) (WangWu.isForwardSol_of_alive hW hal)
  have : gImg a.toDrive.realDriver y t - a.toDrive.realDriver t = cflow a.toDrive.realDriver y t := by
    unfold gImg; ring
  rw [this]
  exact he

theorem closed_ge (ha : a ∈ GoodSt) {v₀ : ℝ} {S : Set ℝ} (hS : IsClosed S) {L : Filter ℝ} [L.NeBot] (hL : Tendsto id L (𝓝 v₀))
    (h : ∀ᶠ v : ℝ in L, ∃ u ∈ S, bext a t (v : ℂ) = (u : ℂ)) : ∃ u ∈ S, bext a t (v₀ : ℂ) = (u : ℂ) := by
  have h1 : IsClosed ((fun u : ℝ => (u : ℂ)) '' S) := Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ hS
  have h2 := h1.mem_of_tendsto (((continuous_bext (t := t) ha).tendsto v₀).comp hL) (by
    filter_upwards [h] with v hv
    obtain ⟨u, hu, e⟩ := hv
    exact ⟨u, hu, e.symm⟩)
  obtain ⟨u, hu, e⟩ := h2
  exact ⟨u, hu, e.symm⟩

/-- **The far ray goes beyond the visited point.** -/
theorem Seen.right_far (h : Seen a t y) (ha : a ∈ GoodSt) (ht : 0 < t) {v : ℝ} (hv : ell a t ≤ v) :
    ∃ u ≥ y, segChart (a.segment t) (realPt v) = realPt u := by
  have hW := realDriver_cont ha.2.2.1.1
  have ht0 := NNReal.coe_nonneg t
  have hy0 : 0 ≤ y := by rcases h with rfl | h; exacts [le_rfl, h.1.le]
  have key : ∀ v : ℝ, ell a t < v → ∃ u ∈ Ici y, bext a t (v : ℂ) = (u : ℂ) := fun v hv => by
    have h1 := h.img_eq ha ⟨hy0, le_rfl⟩
    obtain ⟨u, hu, hal, hyg⟩ := attain hW ht0 (x := y) (c := v + a.toDrive.realDriver t) (by
      unfold ell at hv; rw [h1]; linarith)
    have h2 := bext_alive ha hal
    rw [hyg, add_sub_cancel_right] at h2
    exact ⟨u, hu.le, h2⟩
  have h3 : ∃ u ∈ Ici y, bext a t (v : ℂ) = (u : ℂ) := by
    rcases hv.eq_or_lt with rfl | hv
    · exact closed_ge ha isClosed_Ici (L := 𝓝[>] ell a t) nhdsWithin_le_nhds
        (eventually_nhdsWithin_of_forall fun v hv => key v hv)
    · exact key v hv
  obtain ⟨u, hu, e⟩ := h3
  exact ⟨u, hu, by rw [seg_real ha ht, e]; rfl⟩

/-- **The negative axis goes to the left of the tip.** -/
theorem left_far (h : First a t x) {v : ℝ} (hv : v ≤ 0) : ∃ u ≤ -x, segChart (a.segment t) (realPt v) = realPt u := by
  have ha := h.good
  have key : ∀ v : ℝ, v < 0 → ∃ u ∈ Iic (-x), bext a t (v : ℂ) = (u : ℂ) := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := h.exists_lco hv
    exact ⟨-u, neg_le_neg hu.le, h.bext_lco hu⟩
  have h3 : ∃ u ∈ Iic (-x), bext a t (v : ℂ) = (u : ℂ) := by
    rcases hv.eq_or_lt with rfl | hv
    · exact closed_ge ha isClosed_Iic (L := 𝓝[<] (0 : ℝ)) nhdsWithin_le_nhds
        (eventually_nhdsWithin_of_forall fun v hv => key v hv)
    · exact key v hv
  obtain ⟨u, hu, e⟩ := h3
  exact ⟨u, hu, by rw [seg_real ha h.pos, e]; rfl⟩

end IGBlueprint.Lib.N51_2Fin
