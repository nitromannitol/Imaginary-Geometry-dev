import IGBlueprint.S40Dictionary
import IGBlueprint.S05
import IGBlueprint.S04Local

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

/-! Two rational cursors before a shared endpoint and a rational disk separating it from the earlier arcs. -/

theorem RationalCursors (a b : ℝ → ℂ) (ha : Continuous a) (hb : Continuous b)
    (s t u v : ℝ) (hs : s < t) (hu : u < v)
    (h : Set.InjOn a (Icc s t)) (he : a '' Icc s t = b '' Icc u v)
    (hf : a t = b v) (hinj : Set.InjOn b (Icc u v)) :
    ∃ r q : ℚ, ∃ z : ℂ, ∃ ε : ℝ, s < r ∧ r < t ∧ u < q ∧ q < v ∧
      z.re ∈ Set.range (fun y : ℚ => (y : ℝ)) ∧ z.im ∈ Set.range (fun y : ℚ => (y : ℝ)) ∧ ε ∈ Set.range (fun y : ℚ => (y : ℝ)) ∧
      0 < ε ∧ a t ∈ Metric.ball z ε ∧
      Disjoint (a '' Icc s r ∪ b '' Icc u q) (Metric.closedBall z ε) := by
  obtain ⟨r, hsr, hrt⟩ := exists_rat_btwn hs
  obtain ⟨q, huq, hqv⟩ := exists_rat_btwn hu
  have hK : IsClosed (a '' Icc s r ∪ b '' Icc u q) :=
    ((isCompact_Icc.image ha).union (isCompact_Icc.image hb)).isClosed
  have hat : a t ∉ a '' Icc s r ∪ b '' Icc u q := by
    rintro (⟨x, hx, hxe⟩ | ⟨y, hy, hye⟩)
    · have e : x = t := h ⟨hx.1, hx.2.trans hrt.le⟩ ⟨hs.le, le_rfl⟩ hxe
      rw [e] at hx
      exact absurd hx.2 (not_le.2 hrt)
    · have e : y = v := hinj ⟨hy.1, hy.2.trans hqv.le⟩ ⟨hu.le, le_rfl⟩ (hye.trans hf)
      rw [e] at hy
      exact absurd hy.2 (not_le.2 hqv)
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl (a t) hat
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show (a t).re - R/16 < (a t).re + R/16 by linarith)
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show (a t).im - R/16 < (a t).im + R/16 by linarith)
  have hz : dist (⟨x, y⟩ : ℂ) (a t) < R/4 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 : |((⟨x, y⟩ : ℂ) - a t).re| < R/16 := by
      rw [Complex.sub_re, abs_lt]
      constructor <;> dsimp only <;> linarith
    have h2 : |((⟨x, y⟩ : ℂ) - a t).im| < R/16 := by
      rw [Complex.sub_im, abs_lt]
      constructor <;> dsimp only <;> linarith
    linarith
  obtain ⟨e, he1, he2⟩ := exists_rat_btwn (show R/4 < R/2 by linarith)
  refine ⟨r, q, ⟨x, y⟩, e, hsr, hrt, huq, hqv, ⟨x, rfl⟩, ⟨y, rfl⟩, ⟨e, rfl⟩, by linarith, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_comm]
    exact hz.trans he1
  · rw [disjoint_left]
    intro w hw hwc
    refine hball (show w ∈ Metric.ball (a t) R from ?_) hw
    rw [Metric.mem_ball]
    have := dist_triangle w (⟨x, y⟩ : ℂ) (a t)
    rw [Metric.mem_closedBall] at hwc
    linarith

end IGBlueprint.Lib.N40_1
