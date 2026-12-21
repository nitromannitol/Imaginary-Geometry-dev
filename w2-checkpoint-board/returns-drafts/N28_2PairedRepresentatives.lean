import IGBlueprint.Lib.N28_2LocalRuleTransport

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The two actual representative intervals select fresh contact times
at the original physical intersection. A simultaneous fresh-contact
rule for the recruited pair consequently gives the exact local rule
at the possibly repeated original visits. -/
theorem paired_rule_of_agreements {k : ℝ} {T : GatePair → Set HField}
    {O : Window} {h : Fld O} {a b A B : Passage} {s t r w i j R W I J : ℝ}
    (hχ : chi k ≠ 0) (haoff : a.offset = A.offset) (hboff : b.offset = B.offset)
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hA : ContinuousOn A.pos A.I) (hB : ContinuousOn B.pos B.I)
    (hia : OrdConnected a.I) (hib : OrdConnected b.I)
    (hiA : OrdConnected A.I) (hiB : OrdConnected B.I)
    (hpair : a.pairedAt b s t)
    (hrs : r < s) (hsw : s < w) (hrt : Icc r w ⊆ a.I)
    (hIt : i < t) (htJ : t < j) (hij : Icc i j ⊆ b.I)
    (hAf : A.freshInterval R W) (hBf : B.freshInterval I J)
    (hagreeA : a.agreesOn A k r w R W) (hagreeB : b.agreesOn B k i j I J)
    (hrule : ∀ u v, A.freshAt B u v → LocalRule k T h A B u v) :
    LocalRule k T h a b s t := by
  obtain ⟨u,hu,⟨M⟩⟩ := localClock_of_fresh_agreement hrs hsw hrt
    (ha.mono hrt) hpair.1 hAf hagreeA
  obtain ⟨v,hv,⟨N⟩⟩ := localClock_of_fresh_agreement hIt htJ hij
    (hb.mono hij) hpair.2.1 hBf hagreeB
  have hAu := hAf.2.2 u (Ioo_subset_Icc_self hu)
  have hBv := hBf.2.2 v (Ioo_subset_Icc_self hv)
  have hpos : A.pos u = B.pos v := M.pos_center.trans (hpair.2.2.trans N.pos_center.symm)
  exact localRule_of_fresh_representatives M N hχ haoff hboff ha hb hA hB
    hia hib hiA hiB hpair ⟨hAu.1,hBv.1,hpos⟩ (hrule u v ⟨hAu,hBv,hpos⟩)

end IGBlueprint.Lib.N28_2
