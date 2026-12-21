import IGBlueprint.Lib.N27_5RecruitedChart
import IGBlueprint.Lib.N27_5RecruitAtEntry

/-! A rational observation disk and, only when needed, one attached
rational polygon separate the two last entries. The new domain is
chosen with both genuine fresh tails extending beyond the meeting. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N27_5DistinctEntries
open N27_5FreshCover N27_5LastEntry N27_5AttachedPolygon
open N27_5RationalSquares N27_5RecruitedChart

/-- Continuity at an interior visit gives a positive compact future
interval inside any open observation that contains the visit. -/
theorem exists_right_extension {a : ℝ→ℂ} {r s v : ℝ}
    (hrs : r<s) (hsv : s<v) (hc : ContinuousOn a (Icc r v))
    {O : Set ℂ} (hO : IsOpen O) (hsO : a s∈O) :
    ∃ u∈Ioo s v,a '' Icc s u⊆O := by
  have hAt := hc.continuousAt (Icc_mem_nhds hrs hsv)
  obtain ⟨ε,hε,hεO⟩ := Metric.mem_nhds_iff.1 (hAt (hO.mem_nhds hsO))
  let δ := min ε (v-s)/2
  have hδ : 0<δ := half_pos (lt_min hε (sub_pos.2 hsv))
  have hδε : δ<ε := (half_lt_self (lt_min hε (sub_pos.2 hsv))).trans_le (min_le_left _ _)
  have hδv : δ<v-s := (half_lt_self (lt_min hε (sub_pos.2 hsv))).trans_le (min_le_right _ _)
  refine ⟨s+δ,⟨by linarith,by linarith⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  apply hεO
  rw [mem_ball,Real.dist_eq,abs_lt]
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

/-- The deterministic output of separating the last entries. The
chosen future endpoints remain on the original fresh intervals. -/
structure EntryRegion (a b : Passage) (r R s t v V : ℝ) (c : ℂ) (ρ : ℝ) where
  polygon : Finset SquareIndex
  domain : Set ℂ
  domain_eq : domain = connectedComponentIn (ball c ρ \\ closedUnion polygon) (a.pos s)
  domain_nonempty : a.pos s ∈ domain
  domain_open : IsOpen domain
  base_connected : IsConnected ((pt '' ball c ρ)ᶜ ∪ pt '' closedUnion polygon)
  entryA : ℝ
  entryB : ℝ
  endA : ℝ
  endB : ℝ
  beforeA : r < entryA
  beforeB : R < entryB
  entryA_lt : entryA < s
  entryB_lt : entryB < t
  afterA : s < endA
  afterB : t < endB
  endA_lt : endA < v
  endB_lt : endB < V
  frontA : a.pos entryA ∈ frontier domain
  frontB : b.pos entryB ∈ frontier domain
  distinct : a.pos entryA ≠ b.pos entryB
  tailA : ∀ x∈Ioc entryA endA,a.pos x∈domain
  tailB : ∀ x∈Ioc entryB endB,b.pos x∈domain

/-- If the two incoming pieces have no common directed germ, their
last entries can be made distinct by an attached rational polygon.
Both claims in the equal-entry case use the same original tails. -/
theorem exists_region {a b : Passage} {r R s t v V : ℝ} {c : ℂ} {ρ : ℝ}
    (hρ : 0<ρ) (hrs : r<s) (hsv : s<v) (hRt : R<t) (htV : t<V)
    (ha : a.freshInterval r v) (hb : b.freshInterval R V)
    (har : a.pos r∉closure (ball c ρ)) (hbR : b.pos R∉closure (ball c ρ))
    (hs : a.pos s∈ball c ρ) (hMeet : a.pos s=b.pos t) (hNo : ¬a.sameIn b s t) :
    Nonempty (EntryRegion a b r R s t v V c ρ) := by
  let O := ball c ρ
  have hO : IsOpen O := isOpen_ball
  obtain ⟨haC,haI⟩ := freshInterval_geometry ha
  obtain ⟨hbC,hbI⟩ := freshInterval_geometry hb
  have ht : b.pos t∈O := hMeet ▸ hs
  obtain ⟨e,he,heF,heAfter⟩ := exists_last_entry hrs
    (haC.mono (Icc_subset_Icc_right hsv.le)) hO (fun h=>har (subset_closure h)) hs
  obtain ⟨f,hf,hfF,hfAfter⟩ := exists_last_entry hRt
    (hbC.mono (Icc_subset_Icc_right htV.le)) hO (fun h=>hbR (subset_closure h)) ht
  have hre : r<e := lt_of_le_of_ne he.1 (fun h=>har (h.symm ▸ heF.1))
  have hRf : R<f := lt_of_le_of_ne hf.1 (fun h=>hbR (h.symm ▸ hfF.1))
  obtain ⟨v₀,hv₀,hAv⟩ := exists_right_extension hrs hsv haC hO hs
  by_cases hNe : a.pos e≠b.pos f
  · obtain ⟨V₀,hV₀,hBV⟩ := exists_right_extension hRt htV hbC hO ht
    have hEmpty : closedUnion (∅ : Finset SquareIndex)=∅ := by simp [closedUnion]
    have hEq : connectedComponentIn (O \\ closedUnion ∅) (a.pos s)=O := by
      rw [hEmpty,diff_empty]
      exact subset_antisymm (connectedComponentIn_subset _ _)
        ((convex_ball _ _).isPreconnected.subset_connectedComponentIn hs subset_rfl)
    refine ⟨⟨∅,O,hEq.symm,hs,hO,base_obstacle_connected hρ (Or.inl hEmpty),e,f,v₀,V₀,
      hre,hRf,he.2,hf.2,hv₀.1,hV₀.1,hv₀.2,hV₀.2,heF,hfF,hNe,?_,?_⟩⟩
    · intro x hx
      rcases le_total x s with hxs|hsx
      · exact heAfter x ⟨hx.1,hxs⟩
      · exact hAv (mem_image_of_mem _ ⟨hsx,hx.2⟩)
    · intro x hx
      rcases le_total x t with hxt|htx
      · exact hfAfter x ⟨hx.1,hxt⟩
      · exact hBV (mem_image_of_mem _ ⟨htx,hx.2⟩)
  · let m := (e+s)/2
    have hem : e<m := by dsimp [m];linarith [he.2]
    have hms : m<s := by dsimp [m];linarith [he.2]
    have hAint : Icc m s⊆Icc r v := Icc_subset_Icc (hre.le.trans hem.le) hsv.le
    have hBint : Icc f t⊆Icc R V := Icc_subset_Icc hRf.le htV.le
    obtain ⟨y,hy,hyOther⟩ := exists_off_other_incoming hms hf.2
      (hAint.trans ha.2.1) (hBint.trans hb.2.1) (haC.mono hAint) (hbC.mono hBint)
      (haI.mono hAint) (hbI.mono hBint) hMeet hNo
    let N := O \\ (b.pos '' Icc f t)
    have hN : IsOpen N := hO.sdiff (isCompact_Icc.image_of_continuousOn (hbC.mono hBint)).isClosed
    have hyO : a.pos y∈N := ⟨heAfter y ⟨hem.trans_le hy.1,hy.2.le⟩,hyOther⟩
    have hry : r<y := (hre.trans hem).trans_le hy.1
    obtain ⟨y',hy',hNear⟩ := exists_right_extension hry hy.2
      (haC.mono (Icc_subset_Icc_right hsv.le)) hN hyO
    have hTail : a.pos '' Icc y' v₀⊆O := by
      rintro _ ⟨x,hx,rfl⟩
      rcases le_total x s with hxs|hsx
      · exact heAfter x ⟨(hem.trans_le hy.1).trans (hy'.1.trans_le hx.1),hxs⟩
      · exact hAv (mem_image_of_mem _ ⟨hsx,hx.2⟩)
    have hOther : Disjoint (b.pos '' Icc f t) N := Set.disjoint_left.2 fun z hz hzN=>hzN.2 hz
    have heO : a.pos e∉O := by have h:=heF.2; rwa [hO.interior_eq] at h
    have hfO : b.pos f∉O := by have h:=hfF.2; rwa [hO.interior_eq] at h
    obtain ⟨I,hIc,hAttach,hsIn,hDo,_,_,E,hE,F,hF,hEF,hFF,hDistinct,hAT,hBT⟩ :=
      exists_separate_entries_attached (hem.trans_le hy.1).le hy'.1 hy'.2 hv₀.1.le hf.2
        (haC.mono (Icc_subset_Icc hre.le hv₀.2.le)) (haI.mono (Icc_subset_Icc hre.le hv₀.2.le))
        (hbC.mono hBint) hO heO hfO hTail hNear hOther hMeet
    let D := connectedComponentIn (O \\ closedUnion I) (a.pos s)
    have htD : b.pos t∈D := hMeet ▸ mem_connectedComponentIn hsIn
    obtain ⟨V₀,hV₀,hBV⟩ := exists_right_extension hRt htV hbC hDo htD
    refine ⟨⟨I,D,rfl,mem_connectedComponentIn hsIn,hDo,
      base_obstacle_connected hρ (Or.inr ⟨hIc,hAttach⟩),E,F,v₀,V₀,
      hry.trans_le hE.1,hRf.trans_le hF.1,hE.2.trans hy'.2,hF.2,hv₀.1,hV₀.1,
      hv₀.2,hV₀.2,hEF,hFF,hDistinct,hAT,?_⟩⟩
    intro x hx
    rcases le_total x t with hxt|htx
    · exact hBT x ⟨hx.1,hxt⟩
    · exact hBV (mem_image_of_mem _ ⟨htx,hx.2⟩)

end IGBlueprint.Lib.N27_5DistinctEntries

#print axioms IGBlueprint.Lib.N27_5DistinctEntries.exists_right_extension
#print axioms IGBlueprint.Lib.N27_5DistinctEntries.exists_region
