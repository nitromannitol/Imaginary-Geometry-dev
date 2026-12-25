import IGBlueprint.Lib.N77_3FinSecond
import IGBlueprint.Lib.N69_3FinJhl
import IGBlueprint.Lib.N79_1FstGen
import MoT.S13FDef

/-! # 13-F, first part: the words of the rays, the rays as graphs of shifted fields, their laws -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13F

open IGBlueprint.Lib

variable {γ T x y : ℝ}

theorem flowing_sq (hγ : γ ∈ Ioo 0 2) : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩

theorem ordinary_sq (hγ : γ ∈ Ioo 0 2) : ordinary (γ ^ 2) := ⟨(flowing_sq hγ).1, (flowing_sq hγ).2.le⟩

theorem lam_pos (hγ : γ ∈ Ioo 0 2) : 0 < lam (γ ^ 2) := InteractingSLE.Sec4.sleLambda_pos (flowing_sq hγ).1

theorem chi_pos (hγ : γ ∈ Ioo 0 2) : 0 < chi (γ ^ 2) :=
  InteractingSLE.Sec4.chiC_pos (flowing_sq hγ).1 (flowing_sq hγ).2

theorem angle (hγ : γ ∈ Ioo 0 2) (x : ℝ) : (1 - x) * lam (γ ^ 2) / chi (γ ^ 2) * chi (γ ^ 2) = (1 - x) * lam (γ ^ 2) :=
  div_mul_cancel₀ _ (chi_pos hγ).ne'

theorem fanData_valid (γ T : ℝ) : (fanData γ T).valid := by
  intro y hy
  have hy0 : y ≠ 0 := by simpa [fanData] using hy
  rcases lt_or_gt_of_ne hy0 with h | h
  · filter_upwards [gt_mem_nhds h] with z hz
    simp [fanData, h, show z < 0 from hz]
  · filter_upwards [lt_mem_nhds h] with z hz
    simp [fanData, h.not_gt, (show 0 < z from hz).not_gt]

theorem fan_out (γ T : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    N5_2Fin.outL (fanData γ T).value s (s.sign * r + 0) = s.select 0 ((T - 2) * lam (γ ^ 2)) := by
  cases s
  · show N5_2Fin.limL _ _ = (0 : ℝ)
    refine N5_2Fin.limL_eq ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h1 : y < -1 * r + 0 := hy
    exact ite_eq_left (by linarith)
  · show N5_2Fin.limR _ _ = (T - 2) * lam (γ ^ 2)
    refine N5_2Fin.limR_eq ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h1 : 1 * r + 0 < y := hy
    exact ite_eq_right (by linarith)

/-- The word of the ray at `x`. -/
def rayWord (T x : ℝ) : Word := .adjacent (x - 2) (T - x - 2)

theorem rayWord_legal (hx : x ∈ Ioo 0 T) : (rayWord T x).legal :=
  N7_1.legal_adj (by linarith [hx.1]) (by linarith [hx.2])

theorem cum_rayWord (T x : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (rayWord T x).cum s r = s.select (x - 2) (T - x - 2) := by
  cases s
  exacts [N7_1.cum_adj_left _ _ hr, N7_1.cum_adj_right _ _ hr]

theorem fan_cum (hγ : γ ∈ Ioo 0 2) (T x : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    ((fanData γ T).word (γ ^ 2) 0 ((1 - x) * lam (γ ^ 2) / chi (γ ^ 2))).cum s r = (rayWord T x).cum s r := by
  have h := N5_2Fin.cum_out (flowing_sq hγ).1 (fanData_valid γ T) 0 ((1 - x) * lam (γ ^ 2) / chi (γ ^ 2)) s hr
  rw [fan_out γ T s hr, angle hγ] at h
  rw [cum_rayWord T x s hr]
  have hl := lam_pos hγ
  refine mul_right_cancel₀ hl.ne' ?_
  cases s
  · simp only [Side.sign, Side.select, ite_true] at h ⊢
    linarith
  · simp only [Side.sign, Side.select, reduceCtorEq, ite_false] at h ⊢
    linarith

theorem fan_ordered (γ T θ : ℝ) : ((fanData γ T).word (γ ^ 2) 0 θ).ordered := N5_2.word_ordered _ _ _ _

theorem paired_word (hγ : γ ∈ Ioo 0 2) (hx : x ∈ Ioo 0 T) :
    paired (γ ^ 2) ((fanData γ T).word (γ ^ 2) 0 ((1 - x) * lam (γ ^ 2) / chi (γ ^ 2))) =
      paired (γ ^ 2) (rayWord T x) :=
  N27_4.paired_eq_of_cum (flowing_sq hγ).1 (fan_ordered _ _ _) (rayWord_legal hx).1 fun s _ hr => fan_cum hγ T x s hr

/-- Words with the same paired law have the same graph. -/
theorem graph_congr {k : ℝ} {v w : Word} (h : paired k v = paired k w) : graphPath k v = graphPath k w := by
  unfold graphPath
  congr 1
  funext G
  unfold FieldGraph
  rw [h]

theorem field_congr {k : ℝ} (hk : 0 < k) {v w : Word} (hv : v.ordered) (hw : w.ordered)
    (h : paired k v = paired k w) : v.field k = w.field k := by
  rw [← N37_3.paired_snd hk hv, h, N37_3.paired_snd hk hw]

/-- The field in the frame of the ray `x`. -/
def frame (γ x : ℝ) (h : HField) : HField := shift h ((1 - x) * lam (γ ^ 2))

theorem measurable_shift (c : ℝ) : Measurable fun h : HField => shift h c := N25_2.measurable_add_fld _

theorem measurable_frame (γ x : ℝ) : Measurable (frame γ x) := measurable_shift _

theorem shift_shift (h : HField) (a b : ℝ) : shift (shift h a) b = shift h (a + b) := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring

theorem shift_zero (h : HField) : shift h 0 = h := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [N25_2Pin.shift_apply]; ring

theorem ray_eq (hγ : γ ∈ Ioo 0 2) (hx : x ∈ Ioo 0 T) (h : HField) :
    ray γ T x h = graphPath (γ ^ 2) (rayWord T x) (frame γ x h) := by
  unfold ray frame
  rw [ExtMillerWu.line_shift, angle hγ, graph_congr (paired_word hγ hx)]

theorem measurable_ray (hγ : γ ∈ Ioo 0 2) (hx : x ∈ Ioo 0 T) : Measurable (ray γ T x) := by
  rw [show ray γ T x = _ from funext (ray_eq hγ hx)]
  exact (N15_6.fieldGraph_graphPath (flowing_sq hγ).1 (rayWord_legal hx).1).1.comp (measurable_frame γ x)

theorem prob_fan (hγ : γ ∈ Ioo 0 2) (T : ℝ) : IsProbabilityMeasure (fanData γ T).law :=
  N42_1Fin.prob_law (flowing_sq hγ) (fanData_valid γ T)

theorem frame_law (hγ : γ ∈ Ioo 0 2) (hx : x ∈ Ioo 0 T) :
    HasLawOn (fanData γ T).law (frame γ x) ((rayWord T x).field (γ ^ 2)) := by
  refine ⟨(measurable_frame γ x).aemeasurable, ?_⟩
  have h := ExtMillerWu.law_shift (flowing_sq hγ) (fanData_valid γ T) ((1 - x) * lam (γ ^ 2) / chi (γ ^ 2))
  rw [angle hγ, field_congr (flowing_sq hγ).1 (fan_ordered _ _ _) (rayWord_legal hx).1 (paired_word hγ hx)] at h
  exact h

theorem ray_path (hγ : γ ∈ Ioo 0 2) (hx : x ∈ Ioo 0 T) :
    PathOf (γ ^ 2) (rayWord T x) (fanData γ T).law (frame γ x) (ray γ T x) := by
  rw [show ray γ T x = _ from funext (ray_eq hγ hx)]
  exact N5_3Fin.path_of_graph (flowing_sq hγ).1 (rayWord_legal hx).1 (frame_law hγ hx)

/-- **13-F (a).** The law of one ray. -/
theorem ray_law (hγ : γ ∈ Ioo 0 2) (hx : x ∈ Ioo 0 T) :
    HasLawOn (fanData γ T).law (ray γ T x) (adjLaw (γ ^ 2) (x - 2) (T - x - 2)) := by
  refine ⟨(measurable_ray hγ hx).aemeasurable, ?_⟩
  have h := ray_path hγ hx
  rw [show adjLaw (γ ^ 2) (x - 2) (T - x - 2) = chordal (γ ^ 2) (rayWord T x) from rfl,
    ← N15_6.paired_fst (flowing_sq hγ).1 (rayWord_legal hx).1, ← h.2,
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h.1]
  rfl

theorem rayWord_heights (γ T x z : ℝ) : (rayWord T x).heights (γ ^ 2) z =
    if z < 0 then (1 - x) * lam (γ ^ 2) else (T - x - 1) * lam (γ ^ 2) := by
  rw [N7_1H.heights_eq]
  have e : lam (γ ^ 2) = Real.pi / Real.sqrt (γ ^ 2) := rfl
  split_ifs with h
  · simp [rayWord, Word.adjacent, h, e]; ring
  · simp [rayWord, Word.adjacent, not_lt.1 h, e]; ring

/-- Two rays differ by the height `(x' - x) λ`. -/
theorem rays_diff (γ T x x' : ℝ) : DiffBy (γ ^ 2) ((x' - x) * lam (γ ^ 2)) (rayWord T x) (rayWord T x') := by
  intro z _
  rw [rayWord_heights, rayWord_heights]
  split_ifs <;> ring

end MoT.S13F
