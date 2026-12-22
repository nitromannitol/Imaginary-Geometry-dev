import IGBlueprint.Lib.N10_6FinRev
import IGBlueprint.Lib.N10_7FinCap
import IGBlueprint.Lib.N6_5Closed
import IGBlueprint.Lib.N6_5FinSide

/-!
# Node 10.8: a two-force chord and its reversal

`two_ok`: the words of 10.8 are legal with uniform bounds, and so are the reversed words. `rev_ae`: a two-force
chord read backwards and the chord of the reversed word have the same null events. `rev_cost`: an event that
is unlikely for the reversed word is unlikely for the chord read backwards.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_8Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin

variable {k l r x y : ℝ}

/-- The positions allowed in 10.8. -/
def Pos (ε x y : ℝ) : Prop := (x = 0 ∧ y = 0) ∨ comparableGaps ε x y

theorem Pos.nonneg {ε : ℝ} (h : Pos ε x y) : 0 ≤ x ∧ 0 ≤ y := by
  rcases h with ⟨rfl, rfl⟩ | h
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨h.1.le, h.2.1.le⟩

theorem cum_two (l r x y : ℝ) (s : Side) (z : ℝ) :
    (Word.two l r x y).cum s z = if |s.select (-x) y| ≤ z then s.select l r else 0 := by
  cases s
  · show ∑ i : Fin 1, _ = _
    rw [Fin.sum_univ_one]; rfl
  · show ∑ i : Fin 1, _ = _
    rw [Fin.sum_univ_one]; rfl

theorem two_in (l r x y : ℝ) (s : Side) (z : ℝ) :
    min 0 (min l r) ≤ (Word.two l r x y).cum s z ∧ (Word.two l r x y).cum s z ≤ max 0 (max l r) := by
  rw [cum_two]
  split_ifs
  · cases s
    · exact ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  · exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- The bounds of the partial sums used throughout. -/
def lo (l r : ℝ) : ℝ := min 0 (min l r)
def up (l r : ℝ) : ℝ := max |min 0 (min l r)| |max 0 (max l r)|

theorem lo_gt (hl : -2 < l) (hr : -2 < r) : -2 < lo l r := lt_min (by norm_num) (lt_min hl hr)

theorem up_nonneg : 0 ≤ up l r := (abs_nonneg _).trans (le_max_left _ _)

/-- What is used of a word. -/
structure Ok (l r : ℝ) (w : Word) : Prop where
  legal : w.legal
  low : ∀ s z, 0 ≤ z → lo l r ≤ w.cum s z
  abs : ∀ s z, 0 ≤ z → |w.cum s z| ≤ up l r

theorem two_ok (hl : -2 < l) (hr : -2 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) : Ok l r (.two l r x y) := by
  refine ⟨⟨(N7_1K.ordered_iff _).2 ⟨⟨List.pairwise_singleton _ _, fun m hm => ?_⟩,
    List.pairwise_singleton _ _, fun m hm => ?_⟩, fun s z _ => ?_⟩, fun s z _ => (two_in l r x y s z).1,
    fun s z _ => ?_⟩
  · rw [List.mem_singleton.1 (show m ∈ [(-x, l)] from hm)]; show -x ≤ 0; linarith
  · rw [List.mem_singleton.1 (show m ∈ [(y, r)] from hm)]; exact hy
  · exact (lo_gt hl hr).trans_le (two_in l r x y s z).1
  · exact abs_le_max_abs_abs (two_in l r x y s z).1 (two_in l r x y s z).2

theorem check_ok {w : Word} (h : Ok l r w) : Ok l r w.check := by
  have key : ∀ s z, 0 ≤ z → ∃ t, 0 ≤ t ∧ w.check.cum s z = w.cum s.opp t := fun s z hz => by
    obtain ⟨t, ht, e⟩ := N7_1K.cum_check w s.opp hz
    rw [show s.opp.opp = s by cases s <;> rfl] at e
    exact ⟨t, ht, e⟩
  refine ⟨N7_1K.legal_check h.legal, fun s z hz => ?_, fun s z hz => ?_⟩
  · obtain ⟨t, ht, e⟩ := key s z hz; rw [e]; exact h.low _ t ht
  · obtain ⟨t, ht, e⟩ := key s z hz; rw [e]; exact h.abs _ t ht

theorem two_one : (Word.two l r x y).atMostOne := N10_6Fin.two_atMostOne

theorem reversal (hk : ordinary k) {w : Word} (hw : w.legal) (h1 : w.atMostOne) : ReversalByPowers k w := by
  rcases hk.2.eq_or_lt with h4 | h4
  · subst h4; exact (N7_1Final.n7_1.2.1 w hw h1).1
  · exact N6_5Fin.Closed.n6_5 k w ⟨hk.1, h4⟩ hw h1

/-- The density of the reversal is positive. -/
theorem powers_pos (hk : ordinary k) {w v : Word} (hv : Ok l r v) (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ c ∂chordal k v, 0 < powers k w c := by
  have hvr := N5_2.ready_of_legal hv.legal
  have hoff : ∀ x : ℝ, x ≠ 0 → ∀ᵐ c ∂chordal k v, realPt x ∉ c.trace := by
    intro x hx
    rcases lt_or_gt_of_ne hx with h | h
    · have := no_real hk (lo_gt hl hr) (up_nonneg (l := l) (r := r)) (s := .left) hvr hv.abs
        (neg_pos.2 h) fun z hz => hv.low _ z hz.1
      simpa [Side.sign] using this
    · have := no_real hk (lo_gt hl hr) (up_nonneg (l := l) (r := r)) (s := .right) hvr hv.abs h
        fun z hz => hv.low _ z hz.1
      simpa [Side.sign] using this
  have hside : ∀ m : Marks, ∀ᵐ c ∂chordal k v, ∀ i : Fin m.length, (m.get i).1 ≠ 0 →
      realPt (-((m.get i).1)⁻¹) ∉ c.trace := fun m => by
    rw [ae_all_iff]
    intro i
    by_cases h : (m.get i).1 = 0
    · exact .of_forall fun c h' => absurd h h'
    · filter_upwards [hoff _ (neg_ne_zero.2 (inv_ne_zero h))] with c hc _ using hc
  filter_upwards [N4_5I.C3a k v hk hvr hv.legal, hside w.left, hside w.right] with c hg h1 h2
  have key : ∀ m : Marks, (∀ i : Fin m.length, (m.get i).1 ≠ 0 → realPt (-((m.get i).1)⁻¹) ∉ c.trace) →
      0 < sideTilt k m c := fun m hm => by
    refine Finset.prod_pos fun i _ => ?_
    show 0 < if (m.get i).1 = 0 then 1 else _
    split_ifs with h
    · exact one_pos
    · exact Real.rpow_pos_of_pos (N6_5Fin.sideD_pos ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1⟩ (hm i h)) _
  exact mul_pos (key _ h2) (key _ h1)

/-- **The reversed chord and the chord of the reversed word have the same null events.** -/
theorem rev_ae (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) {w : Word} (hw : Ok l r w)
    (h1 : w.atMostOne) {p : Curve → Prop} :
    (∀ᵐ c ∂reverseLaw (chordal k w), p c) ↔ ∀ᵐ c ∂chordal k w.check, p c := by
  obtain ⟨hi, hnn, hpos, he⟩ := reversal hk hw.legal h1
  have hP : IsProbabilityMeasure (chordal k w.check) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (check_ok hw).legal.1
  have hfin : weight (chordal k w.check) (powers k w) univ ≠ ⊤ := by
    rw [weight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ((hasFiniteIntegral_iff_ofReal hnn).1 hi.2).ne
  have hm : AEMeasurable (fun c => ENNReal.ofReal (powers k w c)) (chordal k w.check) :=
    hi.aemeasurable.ennreal_ofReal
  have hne : ((weight (chordal k w.check) (powers k w)) univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hfin
  rw [he, normalize, Measure.ae_ennreal_smul_measure_iff hne, weight, ae_withDensity_iff' hm]
  constructor
  · intro h
    filter_upwards [h, powers_pos (w := w) hk (check_ok hw) hl hr] with c h2 h3
    exact h2 (ENNReal.ofReal_pos.2 h3).ne'
  · intro h
    filter_upwards [h] with c h2 _ using h2

/-- **The cost of the reversal**, with one constant for all words of 10.8 and all events. -/
theorem rev_cost (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) :
    ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ ε x y, Pos ε x y → ∀ (A : Set Curve) (p : ℝ), 0 ≤ p →
      (chordal k (Word.two l r x y).check).real A ≤ p →
      (reverseLaw (chordal k (.two l r x y))).real A ≤ C * p ^ δ := by
  obtain ⟨C₀, δ₀, hC₀, hδ₀, hcost⟩ := N10_6Fin.reverse_cost N6_5Fin.Closed.n6_5 hk hl hr
  refine ⟨max C₀ 1, min δ₀ 1, le_max_right _ _, lt_min hδ₀ one_pos, min_le_right _ _,
    fun ε x y hxy A p hp hA => ?_⟩
  have hok := two_ok hl hr hxy.nonneg.1 hxy.nonneg.2
  have i1 : IsProbabilityMeasure (chordal k (.two l r x y)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hok.legal.1
  have i2 : IsProbabilityMeasure (chordal k (Word.two l r x y).check) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (check_ok hok).legal.1
  have i3 : IsProbabilityMeasure (reverseLaw (chordal k (.two l r x y))) :=
    (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 i1
  have hC1 : 1 ≤ max C₀ 1 := le_max_right _ _
  rcases le_or_gt 1 p with h1 | h1
  · calc (reverseLaw (chordal k (.two l r x y))).real A ≤ 1 := measureReal_le_one
      _ ≤ max C₀ 1 * p ^ min δ₀ 1 := by
        have := Real.one_le_rpow h1 (le_min hδ₀.le zero_le_one)
        nlinarith
  rcases hp.eq_or_lt with rfl | hp0
  · -- null events
    have h2 : (chordal k (Word.two l r x y).check) A = 0 := by
      have := le_antisymm hA measureReal_nonneg
      rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at this
    have h3 := (rev_ae hk hl hr hok two_one (p := fun c => c ∉ A)).2 (by
      rw [ae_iff]; simpa using h2)
    have h4 : (reverseLaw (chordal k (.two l r x y))) A = 0 := by
      rw [ae_iff] at h3; simpa using h3
    rw [measureReal_def, h4, ENNReal.toReal_zero]
    have := Real.rpow_nonneg (le_refl (0 : ℝ)) (min δ₀ 1)
    positivity
  have hple : p ^ δ₀ ≤ p ^ min δ₀ 1 := Real.rpow_le_rpow_of_exponent_ge hp0 h1.le (min_le_left _ _)
  have hple' : p ^ (1 : ℝ) ≤ p ^ min δ₀ 1 := Real.rpow_le_rpow_of_exponent_ge hp0 h1.le (min_le_right _ _)
  have hp' : 0 ≤ p ^ min δ₀ 1 := Real.rpow_nonneg hp _
  set M := toMeasurable (chordal k (Word.two l r x y).check) A with hM
  have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
  have hMA : (chordal k (Word.two l r x y).check).real M ≤ p := by
    rw [measureReal_def, hM, measure_toMeasurable]; exact hA
  refine (measureReal_mono (show A ⊆ M from subset_toMeasurable _ _)).trans ?_
  rcases hxy with ⟨rfl, rfl⟩ | hxy
  · have hone : powers k (.two l r 0 0) = fun _ => 1 := by
      funext c
      show sideTilt k [(0, r)] c * sideTilt k [(-0, l)] c = 1
      simp [sideTilt]
    obtain ⟨-, -, -, he⟩ := reversal hk hok.legal two_one
    have he' : reverseLaw (chordal k (.two l r 0 0)) = chordal k (Word.two l r 0 0).check := by
      rw [he, hone, normalize, weight]
      simp
    rw [he']
    refine hMA.trans ?_
    rw [Real.rpow_one] at hple'
    nlinarith
  · refine (hcost ε x y hxy M p hMm hp hMA).trans ?_
    exact mul_le_mul (le_max_left _ _) hple (Real.rpow_nonneg hp _) (by positivity)

end IGBlueprint.Lib.N10_8Fin
