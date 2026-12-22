import IGBlueprint.Arrivals
import IGBlueprint.Lib.N27_3_SignedUnique
import IGBlueprint.Lib.N27_3_Exclusion

/-! 27.3/07: one signed witness with the trichotomy gives the rule. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem rule_of_one {a b : Passage} {k s t d : ℝ} {e : Side}
    (ha : OrdConnected a.I) (ca : ContinuousOn a.pos a.I)
    (hb : OrdConnected b.I) (cb : ContinuousOn b.pos b.I)
    (h : a.signed b k s t e d)
    (hd : e.sign*d ∈ Ioo (-π*chi k) (2*lam k - π*chi k))
    (hn : e.sign*d < 0 → a.crossesAt b s t e)
    (hz : e.sign*d = 0 → a.matchedOut b k s t)
    (hp : 0 < e.sign*d → a.onSide b s t e ∧ a.noCommonNear b s t) :
    a.rule b k s t := by
  have ex := exclusion ha ca hb cb h
  have hr : a.raises b k d := by
    obtain ⟨-, F, -, -, m, n, -, hde⟩ := h
    exact ⟨n - m, hde⟩
  have neg : ∀ E, a.crossesAt b s t E → E = e ∧ e.sign*d < 0 := by
    intro E hE
    obtain ⟨h1, h2, h3⟩ := ex.1 E hE
    refine ⟨h1, ?_⟩
    rcases lt_trichotomy (e.sign*d) 0 with q | q | q
    · exact q
    · exact absurd (hz q) h2
    · exact absurd (hp q).1 h3
  refine ⟨⟨e, d, h⟩, fun E D H => ?_, fun E hE => ?_⟩
  · obtain ⟨rfl, rfl⟩ := signed_unique h H
    refine ⟨hd, hr, ⟨hn, fun q => (neg _ q).2⟩, ⟨hz, fun hm => ?_⟩, ⟨hp, fun q => ?_⟩⟩
    · rcases lt_trichotomy (e.sign*d) 0 with p | p | p
      · exact absurd hm (ex.1 e (hn p)).2.1
      · exact p
      · exact absurd (hp p).2 (ex.2 hm)
    · rcases lt_trichotomy (e.sign*d) 0 with p | p | p
      · exact absurd q.1 (ex.1 e (hn p)).2.2
      · exact absurd q.2 (ex.2 (hz p))
      · exact p
  · obtain ⟨rfl, q⟩ := neg E hE
    exact ⟨d, h, hd.1, q⟩

end IGBlueprint.Lib.N27_3
