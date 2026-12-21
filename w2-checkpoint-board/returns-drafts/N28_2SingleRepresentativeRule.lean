import IGBlueprint.Lib.N28_2LocalRuleTransport
import IGBlueprint.Lib.N28_2ClockGerm

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A genuine local physical visit carries the identity local clock. -/
def LocalClockMatch.refl {a : Passage} {s k : ℝ} (h : a.localArc s) : LocalClockMatch k a a s s := by
  classical
  let d := Classical.choose h
  have hd := (Classical.choose_spec h).1
  have hI := (Classical.choose_spec h).2.1
  exact ⟨Icc (s-d) (s+d),id,Icc_mem_nhds (by linarith) (by linarith),hI,rfl,
    hI,fun _ _ _ _ h=>h,continuous_id.continuousOn,fun _ _=>rfl,fun _ _ _ _ _=>rfl⟩

/-- At a possibly repeated conic visit a previously recruited
fresh representative provides the local rule against a newly
recruited fresh helper. The physical helper itself uses identity
clock, so the resulting actual contact retains the original
weighted secants and the full real bank test. -/
theorem matched_out_of_one_representative {a b A : Passage} {k s t u : ℝ}
    (hχ : chi k≠0) (hOffset : a.offset=A.offset)
    (M : LocalClockMatch k a A s u) (hPair : a.pairedAt b s t)
    (hFreshA : A.fresh u) (hFreshB : b.fresh t)
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I) (hA : ContinuousOn A.pos A.I)
    (hia : OrdConnected a.I) (hib : OrdConnected b.I) (hiA : OrdConnected A.I)
    {O : Window} {h : Fld O} {T : GatePair→Set HField}
    (hRule : A.freshAt b u t→LocalRule k T h A b u t)
    (hIn : a.sameIn b s t) : a.matchedOut b k s t := by
  have hPos : A.pos u=b.pos t := M.pos_center.trans hPair.2.2
  have hFresh : A.freshAt b u t := ⟨hFreshA,hFreshB,hPos⟩
  have hTransport := localRule_of_fresh_representatives M (LocalClockMatch.refl hPair.2.1)
    hχ hOffset rfl ha hb hA hb hia hib hiA hib hPair ⟨hFreshA.1,hFreshB.1,hPos⟩ (hRule hFresh)
  exact (hTransport.1 hIn).2

end IGBlueprint.Lib.N28_2
