import IGBlueprint.Lib.N11_1FinStpLanA
import IGBlueprint.Lib.N11_1FinStpLanB

/-! # Node 11.1, `Landing`: the curves which agree in the first phase land together

`τ` is the first time at which the first curve leaves the image of the first phase, `x` its boundary point. By
`other` the second curve reaches `x` at a finite time `σ`, at most its lifetime. The first curve goes on after `τ`, so
its weights up to `x` add up to more than `-2`. The heights at `x` are equal, so the same holds for the second word,
and `σ` is before the second lifetime. -/

set_option autoImplicit false
noncomputable section

open Set
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinStpLan

open IGBlueprint IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinStpDefs IGBlueprint.Lib.N11_1FinOne
open IGBlueprint.Lib.N11_1FinStpBase IGBlueprint.Lib.N11_1FinStpHit

variable {k : ℝ} {s : Twin} {a b : Stage} {x : ℝ}

/-- The first landing. -/
theorem exists_lands {w : Word} (h : s.Ok k) (ha : Nice k w a) {S : ℝ≥0} (hS : (S : ℝ≥0∞) < a.life)
    (ht : a.track S ⊆ s.E false '' s.dom) (hn : ¬ a.track S ⊆ s.E false '' (first s).dom) :
    ∃ τ ≤ S, ∃ x, Lands s false a τ x := by
  obtain ⟨F, hF, hF'⟩ := exists_closed h false
  obtain ⟨_, ⟨T, hT, rfl⟩, hT'⟩ := not_subset.1 hn
  obtain ⟨τ, hτT, hτ0, hτF, hbef⟩ :=
    first_hit hF ha.cont (zero_notMem h hF' ha) ((hF' _ (ha.im T)).2 hT')
  have hτS := hτT.trans hT.2
  have hnot := (hF' _ (ha.im τ)).1 hτF
  obtain ⟨z, hz, hze⟩ := ht ⟨τ, ⟨zero_le, hτS⟩, rfl⟩
  rcases dom_cases hz with h0 | ⟨x, hx, rfl⟩
  · exact absurd ⟨z, Or.inl h0, hze⟩ hnot
  · refine ⟨τ, hτS, x, hτ0, (ENNReal.coe_le_coe.2 hτS).trans_lt hS, hx, fun hh => hnot ⟨x, Or.inr ⟨x, hh, rfl⟩, hze⟩,
      hze.symm.trans (E_real x), fun u hu => ?_⟩
    by_contra hh
    exact hbef u hu ((hF' _ (ha.im u)).2 hh)

/-- The second curve goes on after the landing. -/
theorem lt_life (hk : ordinary k) (h : s.Ok k) (ha : Nice k (s.w false) a) (hb : Nice k (s.w true) b) {τ σ : ℝ≥0}
    (hl : Lands s false a τ x) (hσ : 0 < σ) (hσl : (σ : ℝ≥0∞) ≤ b.life) (hσe : b.η σ = ((s.b true x : ℝ) : ℂ))
    (hbef : ∀ v < σ, b.η v ∈ s.E true '' (first s).dom) : (σ : ℝ≥0∞) < b.life := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hl.far (first_ok h).zero
  rcases hx0.lt_or_gt with h0 | h0
  · have h1 := (sum_left ha hl.pos hl.lt.le hl.hit (b_neg h hl.mem h0) fun v hv q hq =>
      above h hl.mem hl.far h0 (hq ▸ hl.before v hv)).1 hl.lt
    refine (sum_left hb hσ hσl hσe (b_neg h hl.mem h0) fun v hv q hq =>
      above h hl.mem hl.far h0 (hq ▸ hbef v hv)).2 ?_
    rwa [← sum_left_eq hk h hl.mem h0]
  · have h1 := (sum_right ha hl.pos hl.lt.le hl.hit (b_pos h hl.mem h0) fun v hv q hq =>
      below h hl.mem hl.far h0 (hq ▸ hl.before v hv)).1 hl.lt
    refine (sum_right hb hσ hσl hσe (b_pos h hl.mem h0) fun v hv q hq =>
      below h hl.mem hl.far h0 (hq ▸ hbef v hv)).2 ?_
    rwa [← sum_right_eq hk h hl.mem h0]

/-- **(A) The curves which agree in the first phase land together.** -/
theorem landing : Landing := by
  intro k s hk h a b ha hb h1 _ S hS ht hn
  obtain ⟨τ, hτS, x, hl⟩ := exists_lands h ha hS ht hn
  obtain ⟨σ, hσ, hσl, hσe, hbef, hsame⟩ :=
    other h ha hb h1 hl ((image_mono (Icc_subset_Icc_right hτS)).trans ht)
  exact ⟨τ, σ, x, hl, ⟨hσ, lt_life hk h ha hb hl hσ hσl hσe hbef, hl.mem, hl.far, hσe, hbef⟩, hsame⟩

end IGBlueprint.Lib.N11_1FinStpLan
