import MoT.S15A3C
import MoT.Sk15Def

/-!
# 15.A3, clause 2: the reversed arm at its launch

The reversed chord of `armWord γ w` is a tilt of the chord of the word `⟨[(0,w-2)], [(0,k-w),(1,-(k-w))]⟩` (6.5), and that chord has at its
launch the germ of `SLE_k(w-2; k-w)` (6.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A3

open MoT.Anc MoT.Sk15

/-- The word of the reversed arm. -/
def backWord (γ w : ℝ) : Word := ⟨[(0, w - 2)], [(0, γ ^ 2 - w), (1, -(γ ^ 2 - w))]⟩

theorem arm_total_right (γ w : ℝ) : (armWord γ w).total .right = w - 2 := by
  have : (armWord γ w).total .right = ∑ i : Fin 1, ([(0, w - 2)].get i : ℝ × ℝ).2 := rfl
  rw [this, Fin.sum_univ_one]
  rfl

theorem arm_total_left (γ w : ℝ) : (armWord γ w).total .left = γ ^ 2 - w := by
  have : (armWord γ w).total .left = ∑ i : Fin 1, ([(-1, γ ^ 2 - w)].get i : ℝ × ℝ).2 := rfl
  rw [this, Fin.sum_univ_one]
  rfl

theorem arm_cum_right (γ w : ℝ) {r : ℝ} (hr : 0 ≤ r) : (armWord γ w).cum .right r = w - 2 := by
  have : (armWord γ w).cum .right r = ∑ i : Fin 1, if |([(0, w - 2)].get i : ℝ × ℝ).1| ≤ r then ([(0, w - 2)].get i : ℝ × ℝ).2 else 0 := rfl
  rw [this, Fin.sum_univ_one]
  simp [hr]

theorem arm_cum_left (γ w r : ℝ) : (armWord γ w).cum .left r = if 1 ≤ r then γ ^ 2 - w else 0 := by
  have : (armWord γ w).cum .left r = ∑ i : Fin 1, if |([(-1, γ ^ 2 - w)].get i : ℝ × ℝ).1| ≤ r then
      ([(-1, γ ^ 2 - w)].get i : ℝ × ℝ).2 else 0 := rfl
  rw [this, Fin.sum_univ_one]
  simp

theorem arm_check (γ w : ℝ) : (armWord γ w).check = backWord γ w := by
  rw [Word.check, Word.checkSide, Word.checkSide, arm_total_right, arm_total_left]
  simp [Word.atSide, Side.select, armWord, backWord]

theorem arm_legal {γ w : ℝ} (hw : 0 < w) (hw' : w < γ ^ 2) : (armWord γ w).legal := by
  refine ⟨⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩, fun s r hr => ?_⟩
  · rw [show i = j from Subsingleton.elim (α := Fin 1) i j]
  · rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) i 0]
    show (-1 : ℝ) ≤ 0; norm_num
  · rw [show i = j from Subsingleton.elim (α := Fin 1) i j]
  · rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) i 0]
    exact le_refl (0 : ℝ)
  · cases s
    · rw [arm_cum_left]; split_ifs <;> linarith
    · rw [arm_cum_right γ w hr]; linarith

theorem arm_atMostOne (γ w : ℝ) : (armWord γ w).atMostOne := by
  intro s x hx y hy
  obtain ⟨⟨m, hm⟩, -⟩ := hx
  obtain ⟨⟨n, hn⟩, -⟩ := hy
  cases s <;> simp [Word.atSide, armWord, Side.select] at hm hn <;> rw [hm.1, hn.1]

theorem back_cum_right (γ w : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (backWord γ w).cum .right r = (γ ^ 2 - w) + if 1 ≤ r then -(γ ^ 2 - w) else 0 := by
  have : (backWord γ w).cum .right r = ∑ i : Fin 2, if |([(0, γ ^ 2 - w), (1, -(γ ^ 2 - w))].get i : ℝ × ℝ).1| ≤ r then
      ([(0, γ ^ 2 - w), (1, -(γ ^ 2 - w))].get i : ℝ × ℝ).2 else 0 := rfl
  rw [this, Fin.sum_univ_two]
  simp [hr]

theorem back_cum_left (γ w : ℝ) {r : ℝ} (hr : 0 ≤ r) : (backWord γ w).cum .left r = w - 2 := by
  have : (backWord γ w).cum .left r = ∑ i : Fin 1, if |([(0, w - 2)].get i : ℝ × ℝ).1| ≤ r then ([(0, w - 2)].get i : ℝ × ℝ).2 else 0 := rfl
  rw [this, Fin.sum_univ_one]
  simp [hr]

theorem back_total_right (γ w : ℝ) : (backWord γ w).total .right = 0 := by
  have : (backWord γ w).total .right = ∑ i : Fin 2, ([(0, γ ^ 2 - w), (1, -(γ ^ 2 - w))].get i : ℝ × ℝ).2 := rfl
  rw [this, Fin.sum_univ_two]
  simp

theorem back_total_left (γ w : ℝ) : (backWord γ w).total .left = w - 2 := by
  have : (backWord γ w).total .left = ∑ i : Fin 1, ([(0, w - 2)].get i : ℝ × ℝ).2 := rfl
  rw [this, Fin.sum_univ_one]
  rfl

theorem back_legal {γ w : ℝ} (hw : 0 < w) (hw' : w < γ ^ 2) : (backWord γ w).legal := by
  refine ⟨⟨fun i j _ => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩, fun s r hr => ?_⟩
  · rw [show i = j from Subsingleton.elim (α := Fin 1) i j]
  · rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) i 0]
    exact le_refl (0 : ℝ)
  · have key : Monotone (fun i : Fin 2 => ([(0, γ ^ 2 - w), (1, -(γ ^ 2 - w))].get i : ℝ × ℝ).1) := by
      rw [Fin.monotone_iff_le_succ]
      intro i
      rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) i 0]
      show (0 : ℝ) ≤ 1; norm_num
    exact key hij
  · have key : ∀ i : Fin 2, 0 ≤ ([(0, γ ^ 2 - w), (1, -(γ ^ 2 - w))].get i : ℝ × ℝ).1 := by
      rw [Fin.forall_fin_two]
      exact ⟨le_refl (0 : ℝ), zero_le_one⟩
    exact key i
  · cases s
    · rw [back_cum_left γ w hr]; linarith
    · rw [back_cum_right γ w hr]; split_ifs <;> linarith

theorem tilt_ac {X : Type} [MeasurableSpace X] {ν μ : Measure X} {p : X → ℝ} (h : IsTilt ν μ p) : ν ≪ μ := by
  rw [h.2.2.2, IGBlueprint.normalize, weight]
  exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

/-- **15.A3, clause 2.** -/
theorem reversed_launch {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2) :
    LocAbsCont (reverseLaw (chordal (γ ^ 2) (armWord γ w))) (adjLaw (γ ^ 2) (w - 2) (γ ^ 2 - w)) := by
  have hk : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  have hb := back_legal hw hw'
  have h5 : reverseLaw (chordal (γ ^ 2) (armWord γ w)) ≪ chordal (γ ^ 2) (backWord γ w) := by
    have := n6_5 (γ ^ 2) (armWord γ w) hk (arm_legal hw hw') (arm_atMostOne γ w)
    rw [ReversalByPowers, arm_check] at this
    exact tilt_ac this
  have h3 := (n6_3 (γ ^ 2) (backWord γ w) hk hb).2
  rw [endReference, back_cum_left γ w le_rfl, back_cum_right γ w le_rfl, back_total_left, back_total_right,
    ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0), add_zero] at h3
  have i1 : IsProbabilityMeasure (chordal (γ ^ 2) (backWord γ w)) := StageLaw.isProbabilityMeasure_chordal hk.1 hb.1
  have i2 : IsProbabilityMeasure (adjLaw (γ ^ 2) (w - 2) (γ ^ 2 - w)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (N7_1.legal_adj (by linarith) (by linarith)).1
  have i3 : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 (w - 2)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (N7_1.legal_adj (by norm_num) (by linarith)).1
  have i4 : IsProbabilityMeasure (inChart exchange (adjLaw (γ ^ 2) 0 (w - 2))) := by
    unfold inChart; infer_instance
  exact locAbsCont_of_commonGerm h5 h3

end MoT.S15A3
