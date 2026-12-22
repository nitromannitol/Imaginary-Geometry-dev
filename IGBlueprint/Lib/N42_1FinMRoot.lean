import IGBlueprint.Lib.N42_1FinMWord
import IGBlueprint.Outward

/-!
# Node 42.1: the word seen from a new root is measurable

`measurable_atNewRoot`, `measurable_lengthToVertex`, `measurable_forward`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical ENNReal

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N5_2Fin
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)

variable {Ω : Type} [MeasurableSpace Ω] {V : Ω → Word}

theorem measurable_rightLim (hV : Measurable V) (k : ℝ) {x : Ω → ℝ} (hx : Measurable x) :
    Measurable fun ω => rightLim ((V ω).heights k) (x ω) := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω => (V ω).heights k (x ω + 1 / ((n : ℝ) + 1)))
    (fun n => measurable_heights hV k (hx.add_const _)) (tendsto_pi_nhds.2 fun ω => ?_)
  have h1 := eventually_limR (breaks_valid k (V ω)) (x ω)
  have h2 : Tendsto (fun n : ℕ => x ω + 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (x ω)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (x ω)
    · show x ω < x ω + 1 / ((n : ℝ) + 1)
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  exact tendsto_const_nhds.congr' ((h2.eventually h1).mono fun n hn => hn.2.symm)

theorem measurable_leftLim (hV : Measurable V) (k : ℝ) {x : Ω → ℝ} (hx : Measurable x) :
    Measurable fun ω => leftLim ((V ω).heights k) (x ω) := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω => (V ω).heights k (x ω - 1 / ((n : ℝ) + 1)))
    (fun n => measurable_heights hV k (hx.sub_const _)) (tendsto_pi_nhds.2 fun ω => ?_)
  have h1 := eventually_limL (breaks_valid k (V ω)) (x ω)
  have h2 : Tendsto (fun n : ℕ => x ω - 1 / ((n : ℝ) + 1)) atTop (𝓝[<] (x ω)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (x ω)
    · show x ω - 1 / ((n : ℝ) + 1) < x ω
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  exact tendsto_const_nhds.congr' ((h2.eventually h1).mono fun n hn => hn.2.symm)

/-- The breaks of the word as measurable points. -/
def bp (V : Ω → Word) : ℕ → Ω → ℝ
  | 0, _ => 0
  | i + 1, ω => (entry ((V ω).left ++ (V ω).right) i).1

def bq (V : Ω → Word) : ℕ → Ω → Prop
  | 0, _ => True
  | i + 1, ω => i < ((V ω).left ++ (V ω).right).length

theorem measurable_both (hV : Measurable V) : Measurable fun ω => (V ω).left ++ (V ω).right :=
  measurable_append (measurable_atSide hV .left) (measurable_atSide hV .right)

theorem measurable_bp (hV : Measurable V) (j : ℕ) : Measurable (bp V j) := by
  cases j with
  | zero => exact measurable_const
  | succ i => exact measurable_fst.comp (measurable_getD (measurable_both hV) i)

theorem measurableSet_bq (hV : Measurable V) (j : ℕ) : MeasurableSet {ω | bq V j ω} := by
  cases j with
  | zero => exact MeasurableSet.const _
  | succ i => exact measurableSet_lt measurable_const (measurable_length.comp (measurable_both hV))

omit [MeasurableSpace Ω] in
theorem mem_breaks_iff (ω : Ω) (y : ℝ) : y ∈ (V ω).breaks ↔ ∃ j, bq V j ω ∧ bp V j ω = y := by
  unfold Word.breaks
  rw [Finset.mem_insert, List.mem_toFinset, List.mem_map]
  constructor
  · rintro (h | ⟨m, h1, h2⟩)
    · exact ⟨0, trivial, h.symm⟩
    · obtain ⟨i, h3, h4⟩ := mem_iff_entry.1 h1
      exact ⟨i + 1, h3, by show (entry ((V ω).left ++ (V ω).right) i).1 = y; rw [h4, h2]⟩
  · rintro ⟨_ | i, h1, h2⟩
    · exact Or.inl h2.symm
    · exact Or.inr ⟨_, mem_iff_entry.2 ⟨i, h1, rfl⟩, h2⟩

theorem measurable_atNewRoot (hV : Measurable V) (k : ℝ) {x : Ω → ℝ} (hx : Measurable x) :
    Measurable fun ω => (V ω).atNewRoot k (x ω) := by
  have hmark : Measurable (Function.uncurry fun ω y => N8_1Fin.jmark k ((V ω).heights k) (x ω) y) := by
    refine (measurable_snd.sub (hx.comp measurable_fst)).prodMk (Measurable.div_const ?_ _)
    exact (measurable_rightLim (hV.comp measurable_fst) k measurable_snd).sub
      (measurable_leftLim (hV.comp measurable_fst) k measurable_snd)
  have hjump : ∀ j, MeasurableSet {ω | bq V j ω ∧
      leftLim ((V ω).heights k) (bp V j ω) ≠ rightLim ((V ω).heights k) (bp V j ω)} := fun j =>
    (measurableSet_bq hV j).inter (measurableSet_eq_fun (measurable_leftLim hV k (measurable_bp hV j))
      (measurable_rightLim hV k (measurable_bp hV j))).compl
  have hR : Measurable fun ω => ((V ω).atNewRoot k (x ω)).right := by
    unfold Word.atNewRoot
    simp only [N8_1Fin.word_right]
    refine measurable_cons (measurable_const.prodMk ((((measurable_rightLim hV k hx).add_const _).div_const
      _).sub_const _)) (measurable_map ?_ hmark)
    refine measurable_sort (p := bp V) (q := fun j ω => (bq V j ω ∧
      leftLim ((V ω).heights k) (bp V j ω) ≠ rightLim ((V ω).heights k) (bp V j ω)) ∧ x ω < bp V j ω)
      (measurable_bp hV) (fun j => (hjump j).inter (measurableSet_lt hx (measurable_bp hV j))) ?_
    intro ω y
    simp only [jumpSet, Finset.mem_filter, mem_breaks_iff]
    constructor
    · rintro ⟨⟨⟨j, h1, rfl⟩, h2⟩, h3⟩
      exact ⟨j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    · rintro ⟨j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨⟨⟨j, h1, rfl⟩, h2⟩, h3⟩
  have hL : Measurable fun ω => ((V ω).atNewRoot k (x ω)).left := by
    unfold Word.atNewRoot
    simp only [N8_1Fin.word_left]
    refine measurable_cons (measurable_const.prodMk ((((measurable_leftLim hV k hx).add_const _).neg.div_const
      _).sub_const _)) (measurable_reverse (measurable_map ?_ hmark))
    refine measurable_sort (p := bp V) (q := fun j ω => (bq V j ω ∧
      leftLim ((V ω).heights k) (bp V j ω) ≠ rightLim ((V ω).heights k) (bp V j ω)) ∧ bp V j ω < x ω)
      (measurable_bp hV) (fun j => (hjump j).inter (measurableSet_lt (measurable_bp hV j) hx)) ?_
    intro ω y
    simp only [jumpSet, Finset.mem_filter, mem_breaks_iff]
    constructor
    · rintro ⟨⟨⟨j, h1, rfl⟩, h2⟩, h3⟩
      exact ⟨j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    · rintro ⟨j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨⟨⟨j, h1, rfl⟩, h2⟩, h3⟩
  exact measurable_word hL hR

theorem measurable_forward (hV : Measurable V) (tie : Side) :
    Measurable fun ω => Outward.forward (V ω) tie :=
  Measurable.ite (measurableSet_le (measurable_cum hV tie measurable_const) measurable_const)
    measurable_const measurable_const

theorem measurable_lengthToVertex (hV : Measurable V) (s : Side) :
    Measurable fun ω => Outward.lengthToVertex (V ω) s := by
  have hx : ∀ i : ℕ, Measurable fun ω => (entry ((V ω).atSide s) i).1 := fun i =>
    measurable_fst.comp (measurable_getD (measurable_atSide hV s) i)
  have e : (fun ω => Outward.lengthToVertex (V ω) s) = fun ω => ⨅ i : ℕ,
      if i < ((V ω).atSide s).length ∧ 0 < s.sign * (entry ((V ω).atSide s) i).1 then
        ENNReal.ofReal |(entry ((V ω).atSide s) i).1| else ⊤ := by
    funext ω
    unfold Outward.lengthToVertex
    refine le_antisymm (le_iInf fun i => ?_) (le_sInf ?_)
    · split_ifs with h
      · exact sInf_le ⟨_, ⟨⟨(entry ((V ω).atSide s) i).2, mem_iff_entry.2 ⟨i, h.1, rfl⟩⟩, h.2⟩, rfl⟩
      · exact le_top
    · rintro _ ⟨y, ⟨⟨b, hb⟩, hy⟩, rfl⟩
      obtain ⟨i, hi, he⟩ := mem_iff_entry.1 hb
      refine (iInf_le _ i).trans ?_
      rw [he, ite_eq_left ⟨hi, hy⟩]
      exact le_rfl
  rw [e]
  refine Measurable.iInf fun i => Measurable.ite ((measurableSet_lt measurable_const
    (measurable_length.comp (measurable_atSide hV s))).inter (measurableSet_lt measurable_const
      (measurable_const.mul (hx i)))) (ENNReal.measurable_ofReal.comp (hx i).abs) measurable_const

end IGBlueprint.Lib.N42_1Fin
