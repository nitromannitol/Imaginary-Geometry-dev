import IGBlueprint.Lib.N78_MynZip
import IGBlueprint.Lib.N78_MygVal

/-!
# Node 78.1, `HeadWordStep`: the two words with one mark on each side

`seg_side`: the word of the head has one mark on each side, `img a t σ 0`, with the weights of the word of the line. `single_heights`: the heights of such a word.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mzb
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N14_1FinTrcFwd (img)
open IGBlueprint.Lib.N78_Mxh (mks)

attribute [-instance] IGBlueprint.curveTopology

theorem cum_single {w : Word} {σ : Side} {m ρ : ℝ} (h : w.atSide σ = [(m, ρ)]) (r : ℝ) : w.cum σ r = if |m| ≤ r then ρ else 0 := by
  unfold Word.cum
  rw [h]
  simp

/-- The heights of a word with one mark on the side `σ`. -/
theorem single_heights {w : Word} (hw : w.ordered) {q : ℝ} {σ : Side} {m ρ x : ℝ} (h : w.atSide σ = [(m, ρ)]) (hm : 0 ≤ σ.sign * m) (hx : x ∈ σ.ray)
    (hb : x ∉ w.breaks) (hne : x ≠ m) : w.heights q x = σ.sign * lam q * (1 + if σ.sign * m < σ.sign * x then ρ else 0) := by
  rw [N79_1RulBnk.cum_heights hw q hx hb, cum_single h]
  have e1 : |x| = σ.sign * x := by
    have hx' : 0 < σ.sign * x := hx
    cases σ <;> simp only [Side.sign] at hx' ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  have e2 : |m| = σ.sign * m := by
    cases σ <;> simp only [Side.sign] at hm ⊢
    · rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith)]; ring
  rw [e1, e2]
  have key : (σ.sign * m ≤ σ.sign * x) ↔ (σ.sign * m < σ.sign * x) := by
    refine ⟨fun h1 => lt_of_le_of_ne h1 fun h2 => hne ?_, le_of_lt⟩
    cases σ <;> simp only [Side.sign] at h2 <;> linarith
  simp only [key]

/-- **The word of the head.** -/
theorem seg_side {a : Stage} {t : ℝ≥0} (ha : a ∈ GoodSt) {l r : ℝ} (hm : a ∈ wordM (Word.adjacent l r)) (ht : 0 < t) (σ : Side) :
    (segWord (Word.adjacent l r) (a.segment t)).atSide σ = [(img a t σ 0, σ.select l r)] := by
  have h1 := N78_Myn.mks_zip ha hm ht σ
  rw [← h1, ← StrongMarkov.reword_eq_segWord _ ha hm ht]
  cases σ <;> rfl

/-- **The word of a chamber which starts at the driver**: the marks are at the nearest base points. -/
theorem word_side {p : PairParameters} {I : AnnularCut} {A : Curve} {D : Chamber} (hD : D.marked) (he : D.enter = I.start false) {σ : Side} {r : ℝ}
    (hr : D.chart (realPt r) = pt ((I.nearestBase A σ : ℂ) * Complex.I)) : (I.word p false A D).atSide σ = [(r, σ.select p.right p.left)] := by
  have hc := N79_1Rul.chart_strip hD
  have q := Classical.epsilon_spec (p := fun z => z ∈ closure half ∧ D.chart z = pt ((I.nearestBase A σ : ℂ) * Complex.I))
    ⟨_, N78_2Mark.realPt_mem_closure r, hr⟩
  have e : InverseOn D.chart (closure half) (pt ((I.nearestBase A σ : ℂ) * Complex.I)) = realPt r :=
    hc.2 q.1 (N78_2Mark.realPt_mem_closure _) (q.2.trans hr.symm)
  have e2 : (value (InverseOn D.chart (closure half) (pt ((I.nearestBase A σ : ℂ) * Complex.I)))).re = r := by rw [e]; rfl
  have e3 : I.word p false A D = ⟨[((value (InverseOn D.chart (closure half) (pt ((I.nearestBase A .left : ℂ) * Complex.I)))).re, p.right)],
      [((value (InverseOn D.chart (closure half) (pt ((I.nearestBase A .right : ℂ) * Complex.I)))).re, p.left)]⟩ :=
    (ite_eq_right (t := p.word) Bool.false_ne_true).trans (ite_eq_left he)
  rw [e3]
  cases σ
  · show [(_, p.right)] = [(r, p.right)]
    rw [e2]
  · show [(_, p.left)] = [(r, p.left)]
    rw [e2]

end IGBlueprint.Lib.N78_Mzb
