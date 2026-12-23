import IGBlueprint.Lib.N40_2RepState
import IGBlueprint.Lib.N40_2CorRay

/-!
# Node 40.2, repaired form: good states

`Held S j y e`: the state `y` is the state at its time of the generated ray `e` with nice drivers. If the radial path `d`
starts from the word of `y` and is regular, then the ray continued by `d` is generated and nice, its coordinates are read
by `extC`, and it holds the next state `nxt`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N20_0 (exteriorTipM)

variable {S : List (ℝ × ℤ)} {j : ℕ} {y : St} {e : PlaneRay} {d : Radial}

/-- The state `y` is a state of the ray `e`. -/
structure Held (S : List (ℝ × ℤ)) (j : ℕ) (y : St) (e : PlaneRay) : Prop where
  gen : e.generated
  nice : RayNice e
  U : ∀ t, y.1 t = e.U (min t y.2.2.1)
  X : ∀ t, y.2.1 t = e.X (min t y.2.2.1)
  w : y.2.2.2.2.w = -e.U y.2.2.1
  v : ∀ x, y.2.2.2.2.data[j]? = some x → x.1 = -e.U y.2.2.1 - e.X y.2.2.1
  ord : y.2.2.2.2.ordered
  shp : shape y.2.2.2.2 = S

/-- A state of some ray. -/
def GoodSt (S : List (ℝ × ℤ)) (j : ℕ) (y : St) : Prop := ∃ e, Held S j y e

/-- The ray continued by `d`. -/
def glued (j : ℕ) (e : PlaneRay) (s : ℝ) (d : Radial) : PlaneRay := cont e s d.W fun u => d.W u - d.V j u

/-- The path `d` starts from the word `a` and is regular. -/
structure From (S : List (ℝ × ℤ)) (j : ℕ) (a : CircleWord) (d : Radial) : Prop where
  reg : Reg S j d
  cut : d.atCut a 0 = a

theorem getElem_atCut (d : Radial) (a : CircleWord) (t : ℝ≥0) {i : ℕ} (hi : i < a.data.length) :
    (d.atCut a t).data[i]? = some (d.V i t, a.ρ ⟨i, hi⟩, a.turns ⟨i, hi⟩) := by
  unfold Radial.atCut
  rw [List.getElem?_ofFn]
  simp [hi]

theorem src_eq (j : ℕ) (d : Radial) (u : ℝ≥0) : src j d u = fullTurn - (d.W u - d.V j u) := by
  unfold src fullTurn; ring

namespace Held

theorem lt (h : Held S j y e) (hj : j < S.length) : j < y.2.2.2.2.data.length := by
  rw [← shape_length h.shp]; exact hj

theorem W0 (h : Held S j y e) (hd : From S j y.2.2.2.2 d) : d.W 0 = -e.U y.2.2.1 := by
  rw [← h.w, ← hd.cut]; rfl

theorem X0 (h : Held S j y e) (hj : j < S.length) (hd : From S j y.2.2.2.2 d) :
    d.W 0 - d.V j 0 = e.X y.2.2.1 := by
  have h1 := getElem_atCut d y.2.2.2.2 0 (h.lt hj)
  rw [hd.cut] at h1
  have h2 := h.v _ h1
  simp only at h2
  rw [h.W0 hd, h2]; ring

theorem gap_mem (hd : From S j y.2.2.2.2 d) (t : ℝ≥0) : d.W t - d.V j t ∈ Icc 0 (2 * π) := by
  have := hd.reg.nice.force.mem t
  rw [src_eq, fullTurn] at this
  exact ⟨by linarith [this.2], by linarith [this.1]⟩

theorem glued_gen (h : Held S j y e) (hd : From S j y.2.2.2.2 d) : (glued j e y.2.2.1 d).generated :=
  cont_generated h.gen hd.reg.nice.gen (gap_mem hd) (h.W0 hd)

theorem glued_nice (h : Held S j y e) (hj : j < S.length) (hd : From S j y.2.2.2.2 d) :
    RayNice (glued j e y.2.2.1 d) :=
  h.nice.cont hd.reg.nice (h.W0 hd) (h.X0 hj hd) (src_eq j d)

theorem glued_cont (h : Held S j y e) (hj : j < S.length) (hd : From S j y.2.2.2.2 d) :
    glued j e y.2.2.1 d ∈ N22_1Fin.Good := by
  have h1 := N20_0.continuous_of_generated (h.glued_gen hd)
  have h2 := N20_0.continuous_of_generated h.gen
  have hX : Continuous e.X := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨a, ha, hn⟩ := h.nice (t - 1)
    have h3 := hn.force.cont
    have h4 : ∀ r, a ≤ r → e.X r = fullTurn - (fun u : ℝ≥0 => fullTurn - e.X (a + u)) (r - a).toNNReal := by
      intro r hr
      simp only [Real.coe_toNNReal _ (sub_nonneg.2 hr), add_sub_cancel, sub_sub_cancel]
    have h5 : Continuous fun r : ℝ => fullTurn - (fun u : ℝ≥0 => fullTurn - e.X (a + u)) (r - a).toNNReal :=
      continuous_const.sub (h3.comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const)))
    refine h5.continuousAt.congr ?_
    filter_upwards [Ioi_mem_nhds (show a < t by linarith)] with r hr
    exact (h4 r (le_of_lt hr)).symm
  refine ⟨h1.1, h1.2, continuous_cont_X hX ?_ (h.X0 hj hd)⟩
  exact hd.reg.cont.1.sub (hd.reg.cont.2 j)

theorem extU_eq (h : Held S j y e) : extU y d = (glued j e y.2.2.1 d).U := by
  funext t
  show (if t < y.2.2.1 then y.1 t else _) = if t < y.2.2.1 then e.U t else _
  split_ifs with ht
  · rw [h.U, min_eq_left ht.le]
  · rfl

theorem extX_eq (h : Held S j y e) : extX j y d = (glued j e y.2.2.1 d).X := by
  funext t
  show (if t < y.2.2.1 then y.2.1 t else _) = if t < y.2.2.1 then e.X t else _
  split_ifs with ht
  · rw [h.X, min_eq_left ht.le]
  · rfl

/-- **The coordinates of the continued ray.** -/
theorem extC_eq (h : Held S j y e) (hd : From S j y.2.2.2.2 d) :
    extC j y d = crd (glued j e y.2.2.1 d) := by
  have hg := h.glued_gen hd
  unfold extC crd
  rw [h.extU_eq (d := d) (j := j), h.extX_eq]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext t
  exact N20_0.exteriorTipM_of_prefix hg (N20_0.continuous_of_generated hg).1 fun _ _ => rfl

/-- **The next state.** -/
theorem next (h : Held S j y e) (hj : j < S.length) (hd : From S j y.2.2.2.2 d) (δ θ : ℝ) (v : ℝ≥0) :
    Held (turnS S δ) (j + 1) (nxt S j δ θ y d v) (glued j e y.2.2.1 d) := by
  have hc : (wd S (d.W v) fun i => d.V i v) = d.atCut y.2.2.2.2 v := (atCut_eq_wd h.shp v).symm
  refine ⟨h.glued_gen hd, h.glued_nice hj hd, fun t => ?_, fun t => ?_, ?_, fun x hx => ?_, ?_, ?_⟩
  · show (if t < y.2.2.1 then y.1 t else _) = (glued j e y.2.2.1 d).U (min t (y.2.2.1 + v))
    split_ifs with ht
    · rw [min_eq_left (by linarith [v.coe_nonneg]), h.U, min_eq_left ht.le]
      exact (cont_U_lt ht).symm
    · have e1 : min t (y.2.2.1 + v) = y.2.2.1 + (min (t - y.2.2.1).toNNReal v : ℝ≥0) := by
        rw [NNReal.coe_min, Real.coe_toNNReal _ (sub_nonneg.2 (not_lt.1 ht)), ← min_add_add_left]; ring_nf
      rw [e1]; exact (cont_U_add _).symm
  · show (if t < y.2.2.1 then y.2.1 t else _) = (glued j e y.2.2.1 d).X (min t (y.2.2.1 + v))
    split_ifs with ht
    · rw [min_eq_left (by linarith [v.coe_nonneg]), h.X, min_eq_left ht.le]
      exact (cont_X_lt ht).symm
    · have e1 : min t (y.2.2.1 + v) = y.2.2.1 + (min (t - y.2.2.1).toNNReal v : ℝ≥0) := by
        rw [NNReal.coe_min, Real.coe_toNNReal _ (sub_nonneg.2 (not_lt.1 ht)), ← min_add_add_left]; ring_nf
      rw [e1]; unfold glued; rw [cont_X_add]
  · show d.W v = -(glued j e y.2.2.1 d).U (y.2.2.1 + v)
    unfold glued; rw [cont_U_add, neg_neg]
  · have hx' : ((d.atCut y.2.2.2.2 v).turn δ).data[j + 1]? = some x := by rw [← hc]; exact hx
    have hj' : j < (d.atCut y.2.2.2.2 v).data.length := by
      rw [N21_1Pair.cutWord_length]; exact h.lt hj
    unfold CircleWord.turn at hx'
    simp only [List.cons_append, List.getElem?_cons_succ] at hx'
    rw [List.getElem?_append_left hj', getElem_atCut d _ v (h.lt hj)] at hx'
    rw [← Option.some.inj hx']
    show d.V j v = -(glued j e y.2.2.1 d).U (y.2.2.1 + v) - (glued j e y.2.2.1 d).X (y.2.2.1 + v)
    unfold glued; rw [cont_U_add, cont_X_add]; ring
  · exact ordered_turn (hd.reg.ord v) δ
  · show shape (CircleWord.turn _ δ) = _
    rw [shape_turn, shape_wd]

end Held

end IGBlueprint.Lib.N40_2Rep
