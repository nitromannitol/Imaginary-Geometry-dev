import IGBlueprint.Lib.N27_5BankComparison

/-! The exact LocalRule is assembled from the two real cases of the
fresh-visit comparison. Equal residues give the noncrossing alternative
by the signed rule and its strict inequalities. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N27_5LocalConclusion
open N27_5BankComparison

/-- The signed rule, with congruent angular residues, implies the
required local merger or one-sided contact. -/
theorem equal_residue_alternative {k : ℝ} (hk : flowing k) {a b : Passage} {s t : ℝ}
    (h0 : a.raises b k 0) (hr : a.rule b k s t) :
    a.matchedOut b k s t ∨ ∃ e,a.onSide b s t e := by
  obtain ⟨e,d,hs⟩ := hr.1
  have ht := hr.2.1 e d hs
  have hnc := equal_residue_no_cross hk h0 hr e
  have hnonneg : 0≤e.sign*d := le_of_not_gt (fun h=>hnc (ht.2.2.1.1 h))
  rcases eq_or_lt_of_le hnonneg with hzero|hpos
  · exact Or.inl (ht.2.2.2.1.1 hzero.symm)
  · exact Or.inr ⟨e,((ht.2.2.2.2.1 hpos)).1⟩

/-- Exact frozen LocalRule, using the actual graph realization only
in the no-common-incoming-arc case. -/
theorem assemble_localRule {O : Window} {h : Fld O} {k : ℝ} (hk : flowing k)
    (T : GatePair→Set HField) {a b : Passage} {s t : ℝ}
    (hForward : a.sameIn b s t→a.matchedIn b k s t∧a.matchedOut b k s t)
    (hDistinct : ¬a.sameIn b s t→RealizedPair k T h a b s t∧a.rule b k s t)
    (hReverse : ¬∃ u∈a.I,∃ v∈b.I,s<u∧v<t∧a.piece s u=b.piece t v) :
    LocalRule k T h a b s t := by
  refine ⟨hForward,hDistinct,fun h0=>?_,hReverse⟩
  by_cases hi : a.sameIn b s t
  · exact Or.inl (hForward hi).2
  · exact equal_residue_alternative hk h0 (hDistinct hi).2

end IGBlueprint.Lib.N27_5LocalConclusion

#print axioms IGBlueprint.Lib.N27_5LocalConclusion.equal_residue_alternative
#print axioms IGBlueprint.Lib.N27_5LocalConclusion.assemble_localRule
