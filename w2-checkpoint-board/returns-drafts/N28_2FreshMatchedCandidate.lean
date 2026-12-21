import IGBlueprint.Lib.N28_2MatchedIntervalPrefix

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The entire earlier helper history through the matched cut
is contained in the observation window if its recruited history
and the reference segment both stay in that window. -/
theorem earlier_of_matched_prefix {a b : Passage} {r t u v : ℝ} {O : Set ℂ}
    (hrt : r<t) (huv : u<v) (ha : ContinuousOn a.pos (Icc r t))
    (hb : ContinuousOn b.pos (Icc u v)) (hEq : a.piece r t=b.piece u v)
    (hHistory : b.earlier u⊆O) (hTrace : a.pos '' Icc r t⊆O) : b.earlier v⊆O := by
  have hTr : b.pos '' Icc u v=a.pos '' Icc r t := by
    rw [←interval_piece_finiteTrace huv hb,←interval_piece_finiteTrace hrt ha,hEq]
  have hC : IsClosed (b.earlier u ∪ b.pos '' Icc u v) :=
    isClosed_closure.union (isCompact_Icc.image_of_continuousOn hb).isClosed
  have hPast : b.pos '' (b.I∩Iic v)⊆b.earlier u∪b.pos '' Icc u v := by
    rintro _ ⟨s,hs,rfl⟩
    rcases le_or_gt s u with hsu|hus
    · exact Or.inl (subset_closure ⟨s,⟨hs.1,hsu⟩,rfl⟩)
    · exact Or.inr ⟨s,⟨hus.le,hs.2⟩,rfl⟩
  apply (closure_minimal hPast hC).trans
  apply union_subset hHistory
  rwa [hTr]

/-- Actual initial weighted merger followed by the local first
split rule produces the exact directed, fresh and confined
interval data required in the frozen helperAt witness. -/
theorem fresh_matched_candidate {a b : Passage} {k r s t u v : ℝ} {O : Set ℂ}
    (hrs : r<s) (hst : s<t) (huv : u<v) (hIa : Icc r t⊆a.I) (hIb : Icc u v⊆b.I)
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hca : OrdConnected a.I) (hcb : OrdConnected b.I)
    (hia : InjOn a.pos (Icc r t))
    (hla : ∀ x∈Icc r t,a.localArc x) (hlb : ∀ y∈Icc u v,b.localArc y)
    (hStart : ∃ x∈Ioo r t,∃ y∈Ioo u v,a.piece r x=b.piece u y)
    (hFresh : b.fresh u) (hClear : Disjoint (b.earlier u) (a.pos '' Ioc r t))
    (hExit : b.pos v∉a.pos '' Icc r t)
    (hHistory : b.earlier u⊆O) (hTrace : a.pos '' Icc r t⊆O)
    (hNext : ∀ x∈Ioo r t,∀ y∈Ioo u v,a.piece r x=b.piece u y →
      a.pairedAt b x y → b.fresh y → a.sameIn b x y → a.sameOut b x y)
    (hBank : ∀ x∈Ioo r t,∀ y∈Ioo u v,a.pos x=b.pos y →
      b.fresh y → a.sameIn b x y → a.matchedOut b k x y) :
    ∃ w∈Ioo u v,b.freshInterval u w ∧ b.earlier w⊆O ∧ a.agreesOn b k r t u w := by
  have hrt := hrs.trans hst
  obtain ⟨w,hw,hEq,hF⟩ := fresh_prefix_through_cut_of_rule hrt huv hIa hIb ha hb hca hcb hia hla hlb
    hStart hFresh hClear hExit hNext
  have hWi := Icc_subset_Icc_right hw.2.le (a:=u)
  have hOut (x : ℝ) (hx : x∈Ioo r t) (y : ℝ) (hy : y∈Ioo u w) (hPos : a.pos x=b.pos y) :
      a.matchedOut b k x y := by
    have hxi := Ioo_subset_Icc_self hx
    have hyi := Ioo_subset_Icc_self hy
    have hPre := matched_interval_prefix_eq hrt (ha.mono hIa) hia hF hEq hx.1 hy.1 hxi hyi hPos
    have hIn : a.sameIn b x y :=
      ⟨r,hIa ⟨le_rfl,hrt.le⟩,u,hIb ⟨le_rfl,huv.le⟩,hx.1,hy.1,hPre⟩
    exact hBank x hx y ⟨hy.1,hy.2.trans hw.2⟩ hPos (hF.2.2 y hyi) hIn
  refine ⟨w,hw,hF,earlier_of_matched_prefix hrt hw.1 (ha.mono hIa)
    (hb.mono (hWi.trans hIb)) hEq hHistory hTrace,?_⟩
  exact weighted_fresh_prefix hrt (ha.mono hIa) hia hF hEq hla hOut

end IGBlueprint.Lib.N28_2
