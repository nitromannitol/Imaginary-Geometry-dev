import IGBlueprint.Bichords
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N1_1
import IGBlueprint.Lib.N61_1F

/-!
# Node 14.3: a force position cannot be suppressed

The printed proof (IG.tex 6929-6937) takes both laws from 14.1 at `κ = 2`, in the half-plane chart
`id` (`N17_2Close.stripChart_id`). By 14.1 the right marginals are the chordal laws of
`w.more 2 0`, for `w = Word.one .right x 1`, `x = 1, 2`. These two chordal laws differ.

* `legal_one_right`: the two words are legal.
* `marginal_snd`: a bichord law in the chart `id` is a `Bichord` law, and its right marginal is the
  chordal law of `w.more 2 0`.
* `n14_3_of`: node 14.3 from 14.1 (in the chart `id`) and the inequality of the two chordal laws.
* `more_wdil`, `ne_of_not_invariant`: by scaling (`N61_1.chordal_wdil'`), the inequality follows
  if the chordal law for the force at `1` is not invariant under `dilation 2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N14_3

open IGBlueprint IGBlueprint.Lib

theorem ordered_one_right {x ρ : ℝ} (hx : 0 ≤ x) : (Word.one .right x ρ).ordered := by
  refine ⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
  · fin_cases i
  · fin_cases i
  · fin_cases i
    fin_cases j
    exact le_rfl
  · fin_cases i
    simpa [Word.xR, Word.one, Side.select] using hx

theorem legal_one_right {x ρ : ℝ} (hx : 0 ≤ x) (hρ : -2 < ρ) : (Word.one .right x ρ).legal := by
  refine ⟨ordered_one_right hx, fun s r _ => ?_⟩
  cases s
  · show (-2 : ℝ) < ∑ i : Fin 0, (if |(([] : List (ℝ × ℝ)).get i).1| ≤ r then
      (([] : List (ℝ × ℝ)).get i).2 else 0)
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    norm_num
  · show (-2 : ℝ) < ∑ i : Fin 1, (if |([(x, ρ)].get i).1| ≤ r then ([(x, ρ)].get i).2 else 0)
    rw [Fin.sum_univ_one]
    show (-2 : ℝ) < (if |x| ≤ r then ρ else 0)
    split_ifs <;> linarith

/-- The content of 14.1 used here: at `κ = 2`, in the chart `id`. -/
def Bichord14 : Prop :=
  ∀ w : Word, w.legal → (∃! μ, BichordIn id 2 w μ) ∧
    ∀ μ, BichordIn id 2 w μ →
      μ.map Prod.fst = chordIn id 2 (w.more 0 2) ∧ μ.map Prod.snd = chordIn id 2 (w.more 2 0)

theorem map_id_pair : (fun xy : Curve × Curve => (xy.1.map id, xy.2.map id)) = id :=
  funext fun xy => by
    rw [N1_1.map_id, N1_1.map_id]
    rfl

/-- A bichord law in the chart `id` is a `Bichord` law with right marginal the chordal law of
`w.more 2 0`. -/
theorem marginal_snd (h : Bichord14) {w : Word} (hw : w.legal) :
    ∃ ν, Bichord 2 w ν ∧ ν.map Prod.snd = chordal 2 (w.more 2 0) := by
  obtain ⟨μ, hμ, -⟩ := (h w hw).1
  have hm := ((h w hw).2 μ hμ).2
  obtain ⟨ν, hν, -, hlaw⟩ := hμ
  rw [map_id_pair, Measure.map_id] at hlaw
  subst hlaw
  refine ⟨ν, hν, ?_⟩
  rw [hm]
  exact N1_1.inChart_id _

/-- **Node 14.3** from 14.1 in the chart `id` and the inequality of the two right marginals. -/
theorem n14_3_of (h : Bichord14)
    (hne : chordal 2 ((Word.one .right 1 1).more 2 0) ≠ chordal 2 ((Word.one .right 2 1).more 2 0)) :
    ∃ μ ν, Bichord 2 (.one .right 1 1) μ ∧ Bichord 2 (.one .right 2 1) ν ∧
      μ.map Prod.snd ≠ ν.map Prod.snd := by
  obtain ⟨μ, hμ, e1⟩ := marginal_snd h (legal_one_right (x := 1) (ρ := 1) (by norm_num) (by norm_num))
  obtain ⟨ν, hν, e2⟩ := marginal_snd h (legal_one_right (x := 2) (ρ := 1) (by norm_num) (by norm_num))
  exact ⟨μ, ν, hμ, hν, fun he => hne (by rw [← e1, ← e2, he])⟩

/-! ### The scaling form of the inequality -/

theorem more_wdil : N61_1.wdil 2 ((Word.one .right 1 1).more 2 0) = (Word.one .right 2 1).more 2 0 := by
  simp [N61_1.wdil, Word.more, Word.one, Side.select]

/-- The inequality of the two right marginals follows if the chordal law for the force at `1` is
not invariant under `dilation 2`. -/
theorem ne_of_not_invariant
    (h : inChart (dilation 2) (chordal 2 ((Word.one .right 1 1).more 2 0)) ≠
      chordal 2 ((Word.one .right 1 1).more 2 0)) :
    chordal 2 ((Word.one .right 1 1).more 2 0) ≠ chordal 2 ((Word.one .right 2 1).more 2 0) := by
  intro he
  apply h
  have hw : ((Word.one .right 1 1).more 2 0).ordered := by
    refine ⟨fun i j _ => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i
      fin_cases j
      exact le_rfl
    · fin_cases i
      simp [Word.xL, Word.more, Word.one, Side.select]
    · fin_cases i <;> fin_cases j <;> simp_all [Word.xR, Word.more, Word.one, Side.select]
    · fin_cases i <;> simp [Word.xR, Word.more, Word.one, Side.select]
  rw [← more_wdil, N61_1.chordal_wdil' (by norm_num) hw (by norm_num)] at he
  exact he.symm

end IGBlueprint.Lib.N14_3
