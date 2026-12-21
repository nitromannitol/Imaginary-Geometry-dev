import IGBlueprint.Lib.N27_5LastEntry

/-! A forward compact simple tail contained in the opposite incoming
tail must be a reversed directed piece. Once the real bank comparison
excludes reversal, receiver endpoints off that incoming arc are
available arbitrarily close to the designated visit. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function
open scoped Classical

namespace IGBlueprint.Lib.N27_5ReverseTail
open N27_5LastEntry N27_5PieceClock

theorem reverse_piece_of_subset {a b : Passage} {s u v t : ℝ}
    (hsu : s<u) (hvt : v<t)
    (hac : ContinuousOn a.pos (Icc s u)) (hbc : ContinuousOn b.pos (Icc v t))
    (hai : InjOn a.pos (Icc s u)) (hbi : InjOn b.pos (Icc v t))
    (hMatch : a.pos s=b.pos t) (hSub : a.pos '' Icc s u⊆b.pos '' Icc v t) :
    ∃ w∈Ico v t,a.piece s u=b.piece t w := by
  let R := invFunOn b.pos (Icc v t)∘a.pos
  have hMem (x : ℝ) (hx : x∈Icc s u) : a.pos x∈b.pos '' Icc v t :=
    hSub (mem_image_of_mem _ hx)
  have hMap (x : ℝ) (hx : x∈Icc s u) : R x∈Icc v t := invFunOn_mem (hMem x hx)
  have hEq (x : ℝ) (hx : x∈Icc s u) : a.pos x=b.pos (R x) :=
    (invFunOn_eq (hMem x hx)).symm
  have hRc : ContinuousOn R (Icc s u) :=
    (continuousOn_time_inverse isCompact_Icc hbc hbi).comp hac hMem
  have hRi : InjOn R (Icc s u) := by
    intro x hx y hy he
    apply hai hx hy
    rw [hEq _ hx,hEq _ hy,he]
  have hRs : R s=t := by
    unfold R Function.comp_def
    rw [hMatch,hbi.leftInvOn_invFunOn ⟨hvt.le,le_rfl⟩]
  have hRm : StrictAntiOn R (Icc s u) :=
    ContinuousOn.strictAntiOn_of_injOn_Icc hsu.le
      (by rw [hRs];exact (hMap u ⟨hsu.le,le_rfl⟩).2) hRc hRi
  have hRu : R u<t := hRs ▸ hRm ⟨le_rfl,hsu.le⟩ ⟨hsu.le,le_rfl⟩ hsu
  have hRev : StrictMonoOn (fun x=>-R x) (Icc s u) :=
    fun x hx y hy hxy=>neg_lt_neg (hRm hx hy hxy)
  obtain ⟨E,hE⟩ := N27_5CarryPieces.normalize_clock hsu hRc.neg hRev
  let P := rawPiece a s u hsu.le hac
  let Q : RawCurve := ⟨fun q=>pt (b.pos (t+(R u-t)*(q:ℝ))),
    OnePoint.continuous_coe.comp (hbc.comp_continuous
      (continuous_const.add (continuous_const.mul continuous_subtype_val))
      (fun q=>⟨by nlinarith [(hMap u ⟨hsu.le,le_rfl⟩).1,q.2.2,q.2.1],
               by nlinarith [hRu,q.2.1]⟩))⟩
  have hPQ : matchCost P Q=0 := N1_2.matchCost_eq_zero_of E fun q=>by
    change pt (a.pos (s+(u-s)*(q:ℝ)))=
      pt (b.pos (t+(R u-t)*(E q:ℝ)))
    rw [hEq _ ⟨by nlinarith [q.2.1],by nlinarith [q.2.2]⟩]
    apply congrArg pt
    apply congrArg b.pos
    have he := hE q
    dsimp at he
    rw [hRs] at he
    linarith
  refine ⟨R u,⟨(hMap u ⟨hsu.le,le_rfl⟩).1,hRu⟩,?_⟩
  rw [←rawPiece_eq _ _ _ hsu.le hac,
    show b.piece t (R u)=Curve.ofRaw Q from N17_2Chart.ofFun_eq fun q=>rfl]
  exact Quot.sound hPQ

theorem exists_forward_off_incoming {a b : Passage} {s u v t : ℝ}
    (hsu : s<u) (hvt : v<t)
    (haI : Icc s u⊆a.I) (hbI : Icc v t⊆b.I)
    (hac : ContinuousOn a.pos (Icc s u)) (hbc : ContinuousOn b.pos (Icc v t))
    (hai : InjOn a.pos (Icc s u)) (hbi : InjOn b.pos (Icc v t))
    (hMatch : a.pos s=b.pos t)
    (hNoReverse : ¬∃ u∈a.I,∃ v∈b.I,s<u∧v<t∧a.piece s u=b.piece t v) :
    ∃ r∈Ioc s u,a.pos r∉b.pos '' Icc v t := by
  by_contra! h
  have hSub : a.pos '' Icc s u⊆b.pos '' Icc v t := by
    rintro _ ⟨r,hr,rfl⟩
    rcases hr.1.eq_or_lt with he|he
    · rw [←he,hMatch]
      exact mem_image_of_mem _ ⟨hvt.le,le_rfl⟩
    · exact h r ⟨he,hr.2⟩
  obtain ⟨w,hw,hPiece⟩ := reverse_piece_of_subset hsu hvt hac hbc hai hbi hMatch hSub
  exact hNoReverse ⟨u,haI ⟨hsu.le,le_rfl⟩,w,hbI ⟨hw.1,hw.2.le⟩,hsu,hw.2,hPiece⟩

/-- Every sufficiently small right interval contains an open subinterval
of endpoints clear of the compact opposite incoming trace. A rational
helper clock can therefore be selected strictly inside that interval. -/
theorem exists_rational_forward_off_incoming {a b : Passage} {s u v t : ℝ}
    (hsu : s<u) (hvt : v<t)
    (haI : Icc s u⊆a.I) (hbI : Icc v t⊆b.I)
    (hac : ContinuousOn a.pos (Icc s u)) (hbc : ContinuousOn b.pos (Icc v t))
    (hai : InjOn a.pos (Icc s u)) (hbi : InjOn b.pos (Icc v t))
    (hMatch : a.pos s=b.pos t)
    (hNoReverse : ¬∃ u∈a.I,∃ v∈b.I,s<u∧v<t∧a.piece s u=b.piece t v) :
    ∃ q : ℚ,(q:ℝ)∈Ioo s u ∧ a.pos q∉b.pos '' Icc v t := by
  let w := (s+u)/2
  have hsw : s<w := by dsimp [w];linarith
  have hwu : w<u := by dsimp [w];linarith
  obtain ⟨r,hr,hroff⟩ := exists_forward_off_incoming hsw hvt
    (fun x hx=>haI (Icc_subset_Icc_right hwu.le hx)) hbI
    (hac.mono (Icc_subset_Icc_right hwu.le)) hbc
    (hai.mono (Icc_subset_Icc_right hwu.le)) hbi hMatch hNoReverse
  have hr' : r∈Ioo s u := ⟨hr.1,hr.2.trans_lt hwu⟩
  have hK := isCompact_Icc.image_of_continuousOn hbc
  have hOpen : IsOpen (Ioo s u ∩ a.pos ⁻¹' (b.pos '' Icc v t)ᶜ) :=
    (hac.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hK.isClosed.isOpen_compl
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 hOpen r ⟨hr',hroff⟩
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (show r-δ<r+δ by linarith)
  have hq : (q:ℝ)∈ball r δ := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  exact ⟨q,hball hq⟩

end IGBlueprint.Lib.N27_5ReverseTail

#print axioms IGBlueprint.Lib.N27_5ReverseTail.reverse_piece_of_subset
#print axioms IGBlueprint.Lib.N27_5ReverseTail.exists_forward_off_incoming

#print axioms IGBlueprint.Lib.N27_5ReverseTail.exists_rational_forward_off_incoming
