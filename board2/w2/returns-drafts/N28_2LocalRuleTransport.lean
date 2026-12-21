import IGBlueprint.Lib.N28_2SharingTransport
import IGBlueprint.Lib.N28_2SideTransport

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The exact two-visit rule transfers from fresh representatives to
the two original physical visits. The complete realized gate, signed
height, incoming and outgoing matches, side and reversed-piece tests
all retain their original frozen meanings. -/
theorem localRule_of_fresh_representatives {k : ℝ} {T : GatePair → Set HField}
    {O : Window} {h : Fld O} {a b A B : Passage} {s t u v : ℝ}
    (M : LocalClockMatch k a A s u) (N : LocalClockMatch k b B t v)
    (hχ : chi k ≠ 0) (haoff : a.offset = A.offset) (hboff : b.offset = B.offset)
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hA : ContinuousOn A.pos A.I) (hB : ContinuousOn B.pos B.I)
    (hia : OrdConnected a.I) (hib : OrdConnected b.I)
    (hiA : OrdConnected A.I) (hiB : OrdConnected B.I)
    (hpair : a.pairedAt b s t) (hPair : A.pairedAt B u v)
    (hr : LocalRule k T h A B u v) : LocalRule k T h a b s t := by
  obtain ⟨M'⟩ := M.symm
  obtain ⟨N'⟩ := N.symm
  have hin : a.sameIn b s t ↔ A.sameIn B u v :=
    ⟨M.sameIn N ha hb hA hB hia hib hiA hiB hpair.1 hpair.2.1,
      M'.sameIn N' hA hB ha hb hiA hiB hia hib hPair.1 hPair.2.1⟩
  have hout : a.matchedOut b k s t ↔ A.matchedOut B k u v :=
    ⟨M.matchedOut N ha hb hA hB hia hib hiA hiB hpair.1 hpair.2.1,
      M'.matchedOut N' hA hB ha hb hiA hiB hia hib hPair.1 hPair.2.1⟩
  have hmatchIn : A.matchedIn B k u v → a.matchedIn b k s t :=
    M'.matchedIn N' hA hB ha hb hiA hiB hia hib hPair.1 hPair.2.1
  have hside (e : Side) : a.onSide b s t e ↔ A.onSide B u v e :=
    M.onSide_iff N hpair hPair e
  have hcross (e : Side) : a.crossesAt b s t e ↔ A.crossesAt B u v e :=
    M.crossesAt_iff N hpair hPair e
  have hsigned (e : Side) (d : ℝ) : a.signed b k s t e d ↔ A.signed B k u v e d :=
    M.signed_iff N hχ haoff hboff hpair hPair e
  have hra (d : ℝ) : a.raises b k d ↔ A.raises B k d := by
    unfold Passage.raises
    rw [haoff,hboff]
  have hno : a.noCommonNear b s t ↔ A.noCommonNear B u v :=
    ⟨M'.noCommonNear N' hA hB ha hb hiA hiB hia hib hPair.1 hPair.2.1,
      M.noCommonNear N ha hb hA hB hia hib hiA hiB hpair.1 hpair.2.1⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro hsame
    obtain ⟨hmatch,hout'⟩ := hr.1 (hin.1 hsame)
    exact ⟨hmatchIn hmatch,hout.2 hout'⟩
  · intro hsame
    obtain ⟨hReal,hrule⟩ := hr.2.1 (fun hh => hsame (hin.2 hh))
    refine ⟨realizedPair_of_local_reparam (fun C w x => M.carries) (fun C w x => N.carries) hReal,?_⟩
    rcases hrule with ⟨⟨e,d,hsg⟩,hAll,hCross⟩
    refine ⟨⟨e,d,(hsigned e d).2 hsg⟩,?_,?_⟩
    · intro e d hsg
      have hh := hAll e d ((hsigned e d).1 hsg)
      dsimp only at hh ⊢
      exact ⟨hh.1,(hra d).2 hh.2.1,hh.2.2.1.trans (hcross e).symm,
        hh.2.2.2.1.trans hout.symm,hh.2.2.2.2.trans (and_congr (hside e).symm hno.symm)⟩
    · intro e hcr
      obtain ⟨d,hsg,hd⟩ := hCross e ((hcross e).1 hcr)
      exact ⟨d,(hsigned e d).2 hsg,hd⟩
  · intro hz
    rcases hr.2.2.1 ((hra 0).1 hz) with hh | ⟨e,hs⟩
    · exact Or.inl (hout.2 hh)
    · exact Or.inr ⟨e,(hside e).2 hs⟩
  · exact M.no_reverse_piece N ha hb hA hB hia hib hiA hiB hpair.1 hpair.2.1 hr.2.2.2

end IGBlueprint.Lib.N28_2
