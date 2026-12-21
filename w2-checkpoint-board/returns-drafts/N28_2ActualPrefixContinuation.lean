import IGBlueprint.Lib.N28_2MatchedJoinSimple

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N4_3Rep

/-- Actual directed prefix equality persists until one selected
simple reference interval or the helper horizon ends, whenever a common incoming piece at
a positive interior cut has a common outgoing piece. The contact
rule may depend on the entire current matched prefix. No simplicity
of the unused future helper path is required. -/
theorem actual_prefix_continuation {a b : Passage} {r t u v : ℝ}
    (hrt : r<t) (huv : u<v) (hIa : Icc r t⊆a.I) (hIb : Icc u v⊆b.I)
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hca : OrdConnected a.I) (hcb : OrdConnected b.I)
    (hia : InjOn a.pos (Icc r t))
    (hla : ∀ x∈Icc r t,a.localArc x) (hlb : ∀ y∈Icc u v,b.localArc y)
    (hstart : ∃ x∈Ioo r t,∃ y∈Ioo u v,a.piece r x=b.piece u y)
    (hnext : ∀ x∈Ioo r t,∀ y∈Ioo u v,a.piece r x=b.piece u y → a.pos x=b.pos y → a.sameIn b x y → a.sameOut b x y) :
    ∃ x∈Ioc r t,∃ y∈Ioc u v,(x=t ∨ y=v) ∧ a.piece r x=b.piece u y := by
  let A := fun x => a.piece r (max r (min t x))
  let B := fun y => b.piece u (max u (min v y))
  have hAc : Continuous A := (continuousOn_physical_prefix hrt (ha.mono hIa)).comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    (fun x => ⟨le_max_left _ _,max_le hrt.le (min_le_left _ _)⟩)
  have hBc : Continuous B := (continuousOn_physical_prefix huv (hb.mono hIb)).comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    (fun x => ⟨le_max_left _ _,max_le huv.le (min_le_left _ _)⟩)
  have hA (x : ℝ) (hx : x∈Icc r t) : A x=a.piece r x := by
    simp [A,min_eq_right hx.2,max_eq_right hx.1]
  have hB (y : ℝ) (hy : y∈Icc u v) : B y=b.piece u y := by
    simp [B,min_eq_right hy.2,max_eq_right hy.1]
  let E := (Icc r t ×ˢ Icc u v) ∩ {z : ℝ×ℝ | A z.1=B z.2}
  have hEc : IsCompact E := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq (hAc.comp continuous_fst) (hBc.comp continuous_snd))
  obtain ⟨x₀,hx₀,y₀,hy₀,hinit⟩ := hstart
  have hEm : (x₀,y₀)∈E := ⟨⟨Ioo_subset_Icc_self hx₀,Ioo_subset_Icc_self hy₀⟩,by
    rw [hA _ (Ioo_subset_Icc_self hx₀),hB _ (Ioo_subset_Icc_self hy₀)]; exact hinit⟩
  obtain ⟨⟨x,y⟩,⟨⟨hx,hy⟩,he⟩,hmax⟩ := hEc.exists_isMaxOn ⟨(x₀,y₀),hEm⟩ continuous_fst.continuousOn
  have hxpos : r<x := hx₀.1.trans_le ((isMaxOn_iff.1 hmax) (x₀,y₀) hEm)
  have hEq : a.piece r x=b.piece u y := (hA x hx).symm.trans (he.trans (hB y hy))
  have hxy : a.pos x=b.pos y := by
    have hh := congrArg Curve.finish hEq
    rw [intervalRaw_piece a hx.1 (ha.mono ((Icc_subset_Icc_right hx.2).trans hIa)),
      intervalRaw_piece b hy.1 (hb.mono ((Icc_subset_Icc_right hy.2).trans hIb)),finish_ofRaw,finish_ofRaw] at hh
    exact OnePoint.coe_injective (by simpa [intervalRaw,intervalTime] using hh)
  have hru : a.pos r=b.pos u := by
    have hh := congrArg Curve.start hEq
    rw [intervalRaw_piece a hx.1 (ha.mono ((Icc_subset_Icc_right hx.2).trans hIa)),
      intervalRaw_piece b hy.1 (hb.mono ((Icc_subset_Icc_right hy.2).trans hIb)),start_ofRaw,start_ofRaw] at hh
    exact OnePoint.coe_injective (by simpa [intervalRaw,intervalTime] using hh)
  have hypos : u<y := by
    rcases hy.1.lt_or_eq with h|h
    · exact h
    · subst y
      exact False.elim (hxpos.ne (hia ⟨le_rfl,hrt.le⟩ hx (hru.trans hxy.symm)))
  refine ⟨x,⟨hxpos,hx.2⟩,y,⟨hypos,hy.2⟩,?_,hEq⟩
  by_contra hn
  have hxt : x<t := lt_of_le_of_ne hx.2 (fun h=>hn (Or.inl h))
  have hyv : y<v := lt_of_le_of_ne hy.2 (fun h=>hn (Or.inr h))
  have hsameIn : a.sameIn b x y :=
    ⟨r,hIa ⟨le_rfl,hrt.le⟩,u,hIb ⟨le_rfl,huv.le⟩,hxpos,hypos,hEq⟩
  obtain ⟨x',hx',y',hy',_,_,hnew⟩ := sameOut_short ha hb hca hcb (hla x hx) (hlb y hy)
    (sub_pos.2 hxt) (sub_pos.2 hyv) (hnext x ⟨hxpos,hxt⟩ y ⟨hypos,hyv⟩ hEq hxy hsameIn)
  have hxt' : x'≤t := by linarith [hx'.2]
  have hyv' : y'≤v := by linarith [hy'.2]
  have hX : Icc r x'⊆Icc r t := Icc_subset_Icc_right hxt'
  have hY : Icc u y'⊆Icc u v := Icc_subset_Icc_right hyv'
  have hbi := matched_join_injective hxpos hx'.1 hypos hy'.1 (ha.mono (hX.trans hIa))
    (hb.mono (hY.trans hIb)) (hia.mono hX) (fun z hz=>hlb z (hY hz)) hEq hnew
  have hfull := piece_extend_eq hxpos hx'.1 hypos hy'.1 (ha.mono (hX.trans hIa))
    (hb.mono (hY.trans hIb)) (hia.mono hX) hbi hEq hnew
  have hmem : (x',y')∈E := by
    have hxI : x'∈Icc r t := ⟨hxpos.le.trans hx'.1.le,hxt'⟩
    have hyI : y'∈Icc u v := ⟨hypos.le.trans hy'.1.le,hyv'⟩
    refine ⟨⟨hxI,hyI⟩,?_⟩
    rw [hA _ hxI,hB _ hyI]
    exact hfull
  exact hx'.1.not_ge ((isMaxOn_iff.1 hmax) (x',y') hmem)

end IGBlueprint.Lib.N28_2
