import IGBlueprint.Lib.N16_1FinLeft
import IGBlueprint.Lib.N8_1FinMart
import IGBlueprint.Lib.N8_1FinGiv
import IGBlueprint.Lib.N15_4FinTail

/-!
# Node 16.1: the restart at the first visit of a point of the filled axis

After the first visit of `-x` the rest of an adjacent chord is, in the chart of the remaining domain, a chord
with the weights `b` at `0⁻` and `a` at `ell > 0`.  `rst_ae` and `rst_of` pass almost sure properties in the
two directions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N15_4Fin

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- Weight `b` at `0⁻` and `a` at `ℓ`. -/
def offWord (b ℓ a : ℝ) : Word := ⟨[(0, b)], [(ℓ, a)]⟩

/-- The stop at `-x`. -/
def stopAt (x : ℝ) : PrefixStop := setStop {realPt (-x)}

theorem stopAt_valid (x : ℝ) : (stopAt x).Valid := setStop_valid isClosed_singleton

theorem c0_off {x : ℝ} (hx : 0 < x) : c0 ∉ (stopAt x).hits := by
  rintro ⟨t, ht⟩
  have h : c0.rep t = pt 0 := by rw [← N17_2Chart.run_coe]; exact c0_run t.2
  rw [h] at ht
  have h1 : (0 : ℂ) = ((-x : ℝ) : ℂ) := OnePoint.coe_injective ht
  have := Complex.ofReal_eq_zero.1 h1.symm
  linarith

theorem live_of_visit {x : ℝ} {c : Curve} (h : realPt (-x) ∈ c.trace) (hf : c.finish = pole) :
    c ∈ (stopAt x).live := by
  obtain ⟨t, ht, he⟩ := h
  have h1 : c ∈ (stopAt x).hits := ⟨⟨t, ht⟩, by rw [← N17_2Chart.run_coe]; exact he⟩
  refine ⟨h1, fun e => ?_⟩
  have h2 : ((stopAt x).cut c).finish = realPt (-x) := finish_cut isClosed_singleton h1
  rw [e, hf] at h2
  exact OnePoint.coe_ne_infty _ h2.symm

/-- The cut at the first visit is a segment. -/
theorem first_of_live {x : ℝ} (hx : 0 < x) {a : Stage} (ha : a ∈ GoodSt) (hp : a.path ∈ (stopAt x).live) :
    ∃ t, First a t x ∧ a.segment t = (stopAt x).cut a.path := by
  have hS := stopAt_valid x
  have hpos := ENNReal.toNNReal_pos (hitE_ne_zero hS (c0_off hx) ha) (hitE_lt_top hS ha hp).ne
  have hseg := segment_hitE hS ha hp
  refine ⟨_, ⟨ha, hpos, hx, ?_, fun s hs he => ?_⟩, hseg⟩
  · have h1 : ((stopAt x).cut a.path).finish = realPt (-x) := finish_cut isClosed_singleton hp.1
    rw [← hseg, N6_4Fin.finish_segment ha hpos] at h1
    exact OnePoint.coe_injective h1
  · have hs0 : 0 < s := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      rw [h0, ha.1.1.1] at he
      have := Complex.ofReal_eq_zero.1 he.symm
      linarith
    have hh : a.segment s ∈ (stopAt x).hits := by
      refine ⟨1, ?_⟩
      have e1 : (a.segment s).rep 1 = (a.segment s).finish := (N17_2Chart.run_coe _ 1).symm
      rw [e1, N6_4Fin.finish_segment ha hs0, he]
      rfl
    have := (hitE_le_iff hS ha s).2 hh
    rw [← ENNReal.coe_toNNReal (hitE_lt_top hS ha hp).ne] at this
    exact absurd (ENNReal.coe_le_coe.1 this) (not_le.2 hs)

/-- The data of the cut. -/
def CutAt (K a x : ℝ) (X : Curve) (s : Stage) (t : ℝ≥0) : Prop :=
  First s t x ∧ s.segment t = X ∧ (avoid K ≤ a → Miss s.path)

/-- **The restart.** -/
theorem rst {K b a x : ℝ} (hK : 0 < K) (hb : -2 < b) (ha : -2 < a) (hx : 0 < x)
    (hvis : ∀ᵐ c ∂adjLaw K b a, realPt (-x) ∈ c.trace) :
    ∃ κ : Curve → Measure Curve, Given (adjLaw K b a) (stopAt x).cut (stopAt x).tail κ ∧
      ∀ᵐ c ∂adjLaw K b a, ∃ s t, CutAt K a x ((stopAt x).cut c) s t ∧
        HasLawOn (chordal K (offWord b (ell s t) a)) (fun d => d.map (segChart ((stopAt x).cut c)))
          (κ ((stopAt x).cut c)) := by
  have hw : (Word.adjacent b a).ordered := N3_2.ordered_adj b a
  have hL := sum_min_adj_left hb a
  have hR := sum_min_adj_right b ha
  have hgood := ae_goodSt hK hw hL hR
  have hpath := PathMeasurable.aemeasurable_path hK hw
  have hmiss : ∀ᵐ s ∂stageLaw K (Word.adjacent b a), avoid K ≤ a → Miss s.path := by
    by_cases h : avoid K ≤ a
    · exact (ae_of_ae_map hpath (ae_miss_right hK hb h ha)).mono fun s hs _ => hs
    · exact Eventually.of_forall fun s h' => absurd h' h
  have hc := restart_word hK hw hL hR (stopAt_valid x)
    (R := fun c f ν' => c = c0 ∨ ∃ s t, CutAt K a x c s t ∧ f = segChart c ∧
      ν' = chordal K (offWord b (ell s t) a)) ?_ (Or.inl rfl)
  · have hl : ∀ᵐ c ∂adjLaw K b a, c ∈ (stopAt x).live := by
      filter_upwards [hvis, ae_halfChord hK hb ha] with c h1 h2
      exact live_of_visit h1 h2.2.1
    obtain ⟨κ, hG, hae⟩ := hc
    have hr : (chordal K (Word.adjacent b a)).restrict (stopAt x).live = adjLaw K b a :=
      Measure.restrict_eq_self_of_ae_mem hl
    rw [hr] at hG hae
    refine ⟨κ, hG, ?_⟩
    filter_upwards [ae_of_ae_map hG.1 hae, hl] with c h1 h2
    obtain ⟨U, f, ν', -, -, h3, h4⟩ := h1
    rcases h3 with h3 | ⟨s, t, h5, rfl, rfl⟩
    · exfalso
      have h6 : ((stopAt x).cut c).finish = realPt (-x) := finish_cut isClosed_singleton h2.1
      rw [h3, show c0.finish = pt 0 from c0_run ⟨zero_le_one, le_rfl⟩] at h6
      have h1 : (0 : ℂ) = ((-x : ℝ) : ℂ) := OnePoint.coe_injective h6
      have := Complex.ofReal_eq_zero.1 h1.symm
      linarith
    · exact ⟨s, t, h5, h4⟩
  · filter_upwards [hgood, N6_4Fin.ae_fine hK (N7_1.legal_adj hb ha), ae_wordM hK hw hL hR, hmiss]
      with s h1 h2 h3 h4 hp
    obtain ⟨t, h5, h6⟩ := first_of_live hx h1 hp
    refine Or.inr ⟨s, t, ⟨h5, h6, h4⟩, rfl, ?_⟩
    rw [← h6, ← reword_eq_segWord _ h1 h3 h5.pos, h5.reword h2]
    rfl

/-- **From the whole chord to the chart.** -/
theorem rst_ae {K b a x : ℝ} (hK : 0 < K) (hb : -2 < b) (ha : -2 < a) (hx : 0 < x)
    (hvis : ∀ᵐ c ∂adjLaw K b a, realPt (-x) ∈ c.trace) {p : Curve × Curve → Prop}
    (hp : ∀ᵐ c ∂adjLaw K b a, p ((stopAt x).cut c, (stopAt x).tail c)) :
    ∀ᵐ c ∂adjLaw K b a, ∃ s t, CutAt K a x ((stopAt x).cut c) s t ∧
      ∀ᵐ d ∂chordal K (offWord b (ell s t) a), p ((stopAt x).cut c, d.map (segChart ((stopAt x).cut c))) := by
  have := N3_2.prob_adj hK b a
  obtain ⟨κ, hG, hae⟩ := rst hK hb ha hx hvis
  filter_upwards [hae, N8_1Fin.given_ae hG hp] with c h1 h2
  obtain ⟨s, t, h3, h4, h5⟩ := h1
  rw [← h5] at h2
  exact ⟨s, t, h3, ae_of_ae_map h4 h2⟩

/-- **From the chart to the whole chord.** -/
theorem rst_of {K b a x : ℝ} (hK : 0 < K) (hb : -2 < b) (ha : -2 < a) (hx : 0 < x)
    (hvis : ∀ᵐ c ∂adjLaw K b a, realPt (-x) ∈ c.trace) {E : Set (Curve × Curve)} (hE : MeasurableSet E)
    (h : ∀ s t, First s t x → ∀ᵐ d ∂chordal K (offWord b (ell s t) a),
      (s.segment t, d.map (segChart (s.segment t))) ∈ E) :
    ∀ᵐ c ∂adjLaw K b a, ((stopAt x).cut c, (stopAt x).tail c) ∈ E := by
  have := N3_2.prob_adj hK b a
  obtain ⟨κ, hG, hae⟩ := rst hK hb ha hx hvis
  refine N8_1Fin.ae_of_given hG hE ?_
  filter_upwards [hae] with c h1
  obtain ⟨s, t, h3, h4, h5⟩ := h1
  rw [← h5]
  refine (ae_map_iff h4 (measurable_prodMk_left hE)).2 ?_
  rw [← h3.2.1]
  exact h s t h3.1

end IGBlueprint.Lib.N16_1Fin
