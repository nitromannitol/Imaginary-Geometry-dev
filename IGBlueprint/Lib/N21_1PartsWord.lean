import IGBlueprint.Lib.N21_1PartsDefs
import IGBlueprint.Lib.N21_1ParamWord
import IGBlueprint.Lib.N21_1PairWindowRestart

/-!
# Node 21.1: ordered and killed words

Both sets of words are Borel, and on the live event every cut of the radial path is an ordered
word which is not killed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Parts

open IGBlueprint.Lib.N21_1Pair

theorem gap_paramWord {N : ℕ} (u : ParamWord N) (i : Fin N) :
    (paramWord N u).gap (Fin.cast (paramWord_length N u).symm i) =
      (u.2 i).1 + 2*π*((u.2 i).2.2 : ℝ) - u.1 := by
  simp [CircleWord.gap, CircleWord.v, CircleWord.offset, CircleWord.turns, paramWord]
  rfl

theorem rho_paramWord {N : ℕ} (u : ParamWord N) (i : Fin N) :
    (paramWord N u).ρ (Fin.cast (paramWord_length N u).symm i) = (u.2 i).2.1 := by
  simp [CircleWord.ρ, paramWord]
  rfl

theorem measurable_gapRead {N : ℕ} (i : Fin N) :
    Measurable fun u : ParamWord N => (u.2 i).1 + 2*π*((u.2 i).2.2 : ℝ) - u.1 := by
  have hi : Measurable fun u : ParamWord N => u.2 i := (measurable_pi_apply i).comp measurable_snd
  exact (hi.fst.add (measurable_const.mul
    ((measurable_of_countable (f := fun k : ℤ => (k : ℝ))).comp hi.snd.snd))).sub measurable_fst

theorem measurable_atGap (x : ℝ) : Measurable fun a : CircleWord => a.atGap x := by
  apply measurable_word_of_fixedLength
  intro N
  have e : (fun a : CircleWord => a.atGap x) ∘ paramWord N = fun u : ParamWord N =>
      ∑ i : Fin N, if (u.2 i).1 + 2*π*((u.2 i).2.2 : ℝ) - u.1 = x then (u.2 i).2.1 else 0 := by
    funext u
    refine (Fintype.sum_equiv (finCongr (paramWord_length N u).symm) _ _ fun i => ?_).symm
    change _ = if (paramWord N u).gap (Fin.cast (paramWord_length N u).symm i) = x then
      (paramWord N u).ρ (Fin.cast (paramWord_length N u).symm i) else 0
    rw [gap_paramWord, rho_paramWord]
  rw [e]
  refine Finset.measurable_sum _ fun i _ => ?_
  have hi : Measurable fun u : ParamWord N => u.2 i := (measurable_pi_apply i).comp measurable_snd
  exact Measurable.ite (measurable_gapRead i (measurableSet_singleton x)) hi.snd.fst measurable_const

theorem measurableSet_killed : MeasurableSet {a : CircleWord | a.killed} :=
  (measurableSet_le (measurable_atGap 0) measurable_const).union
    (measurableSet_le (measurable_atGap (2*π)) measurable_const)

theorem measurableSet_ordered : MeasurableSet {a : CircleWord | a.ordered} := by
  refine measurableSet_setOfPred.2 (measurable_word_of_fixedLength fun N => ?_)
  let G (u : ParamWord N) (i : Fin N) := (u.2 i).1 + 2*π*((u.2 i).2.2 : ℝ) - u.1
  have e : CircleWord.ordered ∘ paramWord N = fun u : ParamWord N =>
      (∀ i j : Fin N, i ≤ j → G u i ≤ G u j) ∧ ∀ i, G u i ∈ Icc 0 (2*π) := by
    funext u
    have hs := (finCongr (paramWord_length N u).symm).surjective
    refine propext (and_congr ?_ ?_)
    · constructor
      · intro h i j hij
        have := h (a := Fin.cast (paramWord_length N u).symm i)
          (b := Fin.cast (paramWord_length N u).symm j) hij
        rwa [gap_paramWord, gap_paramWord] at this
      · intro h i j hij
        obtain ⟨i, rfl⟩ := hs i
        obtain ⟨j, rfl⟩ := hs j
        change (paramWord N u).gap (Fin.cast (paramWord_length N u).symm i) ≤ (paramWord N u).gap (Fin.cast (paramWord_length N u).symm j)
        rw [gap_paramWord, gap_paramWord]
        exact h i j hij
    · constructor
      · intro h i
        have := h (Fin.cast (paramWord_length N u).symm i)
        rwa [gap_paramWord] at this
      · intro h i
        obtain ⟨i, rfl⟩ := hs i
        change (paramWord N u).gap (Fin.cast (paramWord_length N u).symm i) ∈ _
        rw [gap_paramWord]
        exact h i
  rw [e]
  refine (Measurable.forall fun i => Measurable.forall fun j => Measurable.forall fun _ =>
    measurableSet_setOfPred.1 (measurableSet_le (measurable_gapRead i) (measurable_gapRead j))).and ?_
  exact Measurable.forall fun i => measurableSet_setOfPred.1 (measurable_gapRead i measurableSet_Icc)

/-- Before the lifetime no cut is killed. -/
theorem ae_live_cut {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) (hk : ¬a.killed) :
    ∀ᵐ r ∂radial q μ a, ∀ t : ℝ≥0, (t : ℝ≥0∞) < r.life →
      (r.atCut a t).ordered ∧ ¬(r.atCut a t).killed := by
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ := exists_radialCode_experiment (μ := μ) hq ha hk
  let : IsProbabilityMeasure P := hP
  rw [← hL]
  apply ae_radial_of_experiment hX.2.1 hXc
  filter_upwards [hX.2.2.2.2] with ω hω t ht
  exact ⟨(hω.2 t ht.le).1, fun h => ht.ne ((hω.2 t ht.le).2.1.1 h)⟩

end IGBlueprint.Lib.N21_1Parts
