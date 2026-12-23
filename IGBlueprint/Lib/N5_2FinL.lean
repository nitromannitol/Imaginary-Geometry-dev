import IGBlueprint.Lib.N5_2FinC
import IGBlueprint.Lib.N5_2FinG
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N5_2F
import IGBlueprint.Lib.N4_5PointMean
import IGBlueprint.Lib.N6_6
import IGBlueprint.Lib.N4_3

/-!
# Node 5.2, final assembly, part L: words of flow lines and the base coordinate

* `cum_out`: the cumulatives of a flow-line word through the one-sided limits of the data;
* `ready_of_cum`, `mem_sites_word`, `word_abs_xL`, `word_abs_xR`: the marks of such a word;
* `atReal_mono`, `base_atReal`: the chart of a pocket along its side ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N4_5J

/-! ### Generalities on flow-line words -/

/-- The one-sided limit on the side `s`. -/
def outL (f : ℝ → ℝ) (s : Side) (y : ℝ) : ℝ := s.select (limL f y) (limR f y)

theorem cum_out {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) (x θ : ℝ) (s : Side) {r : ℝ}
    (hr : 0 ≤ r) : s.sign * lam k * (1 + (b.word k x θ).cum s r) =
      outL b.value s (s.sign * r + x) + θ * chi k := by
  cases s
  · have h := cum_left_lim hk hb x θ hr
    simpa [Side.sign, outL, Side.select] using h
  · have h := cum_right_lim hk hb x θ hr
    simpa [Side.sign, outL, Side.select] using h

theorem ready_of_cum {w : Word} (hw : w.ordered) (h : ∀ s, -2 < w.cum s 0) : w.ready := by
  refine ⟨hw, ?_⟩
  rintro (h' | h')
  · refine absurd h' (not_le.2 ?_)
    rw [Finset.sum_filter]
    refine lt_of_lt_of_eq (h .left) ?_
    show (∑ i : Fin w.left.length, if |(w.left.get i).1| ≤ 0 then (w.left.get i).2 else 0) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w.xL i = 0
    · have ha : |(w.left.get i).1| ≤ 0 := by
        show |w.xL i| ≤ 0
        rw [hi, abs_zero]
      exact (ite_eq_left ha).trans (ite_eq_left hi).symm
    · have ha : ¬ |(w.left.get i).1| ≤ 0 := fun h' => hi (abs_nonpos_iff.1 h')
      exact (ite_eq_right ha).trans (ite_eq_right hi).symm
  · refine absurd h' (not_le.2 ?_)
    rw [Finset.sum_filter]
    refine lt_of_lt_of_eq (h .right) ?_
    show (∑ i : Fin w.right.length, if |(w.right.get i).1| ≤ 0 then (w.right.get i).2 else 0) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w.xR i = 0
    · have ha : |(w.right.get i).1| ≤ 0 := by
        show |w.xR i| ≤ 0
        rw [hi, abs_zero]
      exact (ite_eq_left ha).trans (ite_eq_left hi).symm
    · have ha : ¬ |(w.right.get i).1| ≤ 0 := fun h' => hi (abs_nonpos_iff.1 h')
      exact (ite_eq_right ha).trans (ite_eq_right hi).symm

theorem mem_sites_word {b : Steps} {k x θ y : ℝ} {s : Side} : y ∈ (b.word k x θ).sites s ↔
    y = 0 ∨ (0 < s.sign * y ∧ limL b.value (y + x) ≠ limR b.value (y + x) ∧ y + x ∈ b.changes) := by
  cases s
  · have h1 : (b.word k x θ).sites .left = range (b.word k x θ).xL := by
      ext z
      constructor
      · rintro ⟨q, hq⟩
        obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show (z, q) ∈ (b.word k x θ).left from hq)
        exact ⟨i, congrArg Prod.fst hi⟩
      · rintro ⟨i, rfl⟩
        exact ⟨_, List.get_mem _ i⟩
    rw [h1, range_xL]
    simp [Side.sign]
  · have h1 : (b.word k x θ).sites .right = range (b.word k x θ).xR := by
      ext z
      constructor
      · rintro ⟨q, hq⟩
        obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show (z, q) ∈ (b.word k x θ).right from hq)
        exact ⟨i, congrArg Prod.fst hi⟩
      · rintro ⟨i, rfl⟩
        exact ⟨_, List.get_mem _ i⟩
    rw [h1, range_xR]
    simp [Side.sign]

theorem word_abs_xL (b : Steps) (k x θ : ℝ) (i j : Fin (b.word k x θ).left.length) :
    |(b.word k x θ).xL i| ≤ |(b.word k x θ).xL j| ↔ i ≤ j := by
  have hm : StrictMono fun i : Fin (InteractingSLE.flowLineNL b.value b.changes x) =>
      -InteractingSLE.flowLineXL b.value b.changes x i := fun i j hij =>
    neg_lt_neg (InteractingSLE.Theorem14.GW0.flowLineXL_lt b.value b.changes x hij)
  have hn := flowLineXL_nonpos (word_ordered b k x θ)
  rw [word_xL]
  dsimp only
  rw [abs_of_nonpos (hn _), abs_of_nonpos (hn _)]
  exact hm.le_iff_le

theorem word_abs_xR (b : Steps) (k x θ : ℝ) (i j : Fin (b.word k x θ).right.length) :
    |(b.word k x θ).xR i| ≤ |(b.word k x θ).xR j| ↔ i ≤ j := by
  have hm : StrictMono fun i : Fin (InteractingSLE.flowLineNR b.value b.changes x) =>
      InteractingSLE.flowLineXR b.value b.changes x i := fun i j hij =>
    InteractingSLE.Theorem14.GW0.flowLineXR_lt b.value b.changes x hij
  have hn := flowLineXR_nonneg (word_ordered b k x θ)
  rw [word_xR]
  dsimp only
  rw [abs_of_nonneg (hn _), abs_of_nonneg (hn _)]
  exact hm.le_iff_le

/-! ### The base coordinate -/

variable {p : Pocket} {c : Curve}

theorem ray_convex (s : Side) : Convex ℝ s.ray := by
  cases s
  · have h : Side.left.ray = Iio 0 := by ext x; simp [Side.ray, Side.sign]
    rw [h]; exact convex_Iio 0
  · have h : Side.right.ray = Ioi 0 := by ext x; simp [Side.ray, Side.sign]
    rw [h]; exact convex_Ioi 0

theorem ray_open (s : Side) : IsOpen s.ray :=
  isOpen_lt continuous_const (continuous_const.mul continuous_id)

theorem atReal_deriv (hp : p.ofChord c) {x : ℝ} (hx : x ∈ p.side.ray) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt p.atReal d x := by
  obtain ⟨-, -, -, -, hS⟩ := N5_2L.pocket_chart hp
  obtain ⟨d, h1, h2, -⟩ := N6_6.realDerivatives hp hx (hS x hx)
  exact ⟨d, h1, h2⟩

theorem atReal_mono (hp : p.ofChord c) : StrictMonoOn p.atReal p.side.ray := by
  refine strictMonoOn_of_deriv_pos (ray_convex _) (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨d, -, hd⟩ := atReal_deriv hp hx
    exact hd.continuousAt.continuousWithinAt
  · rw [(ray_open _).interior_eq] at hx
    obtain ⟨d, h0, hd⟩ := atReal_deriv hp hx
    rwa [hd.deriv]

theorem atReal_tendsto_lt (hp : p.ofChord c) {x : ℝ} (hx : x ∈ p.side.ray) :
    Tendsto p.atReal (𝓝[<] x) (𝓝[<] (p.atReal x)) := by
  obtain ⟨d, -, hd⟩ := atReal_deriv hp hx
  refine tendsto_nhdsWithin_iff.2 ⟨hd.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [nhdsWithin_le_nhds ((ray_open p.side).mem_nhds hx), self_mem_nhdsWithin]
    with z hz hzx
  exact atReal_mono hp hz hx hzx

theorem atReal_tendsto_gt (hp : p.ofChord c) {x : ℝ} (hx : x ∈ p.side.ray) :
    Tendsto p.atReal (𝓝[>] x) (𝓝[>] (p.atReal x)) := by
  obtain ⟨d, -, hd⟩ := atReal_deriv hp hx
  refine tendsto_nhdsWithin_iff.2 ⟨hd.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [nhdsWithin_le_nhds ((ray_open p.side).mem_nhds hx), self_mem_nhdsWithin]
    with z hz hzx
  exact atReal_mono hp hx hz hzx

theorem base_atReal (hp : p.ofChord c) {x : ℝ} (hx : x ∈ p.side.ray) :
    realPt (p.atReal x) ∈ p.base := by
  obtain ⟨-, -, -, -, hS⟩ := N5_2L.pocket_chart hp
  exact ⟨realPt x, ⟨x, hx, rfl⟩, hS x hx⟩

end IGBlueprint.Lib.N5_2Fin
