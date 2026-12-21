import IGBlueprint.Lib.N28_2MatchedPrefixSimple

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N4_3Rep

/-- Two consecutive actual matched pieces have an injective join
whenever the reference join is injective. No simplicity of the
later unused part of the helper is required. -/
theorem matched_join_injective {a b : Passage} {r s t u v w : ℝ}
    (hrs : r<s) (hst : s<t) (huv : u<v) (hvw : v<w)
    (ha : ContinuousOn a.pos (Icc r t)) (hb : ContinuousOn b.pos (Icc u w))
    (hia : InjOn a.pos (Icc r t)) (hlb : ∀ z∈Icc u w,b.localArc z)
    (hpre : a.piece r s=b.piece u v) (hsuf : a.piece s t=b.piece v w) :
    InjOn b.pos (Icc u w) := by
  have hA₀ := Icc_subset_Icc_right hst.le (a:=r)
  have hA₁ := Icc_subset_Icc_left hrs.le (b:=t)
  have hB₀ := Icc_subset_Icc_right hvw.le (a:=u)
  have hB₁ := Icc_subset_Icc_left huv.le (b:=w)
  have hbi₀ := matched_prefix_injective hrs huv (ha.mono hA₀) (hb.mono hB₀) (hia.mono hA₀)
    (fun z hz=>hlb z (hB₀ hz)) hpre
  have hbi₁ := matched_prefix_injective hst hvw (ha.mono hA₁) (hb.mono hB₁) (hia.mono hA₁)
    (fun z hz=>hlb z (hB₁ hz)) hsuf
  have hPreTrace : a.pos '' Icc r s=b.pos '' Icc u v := by
    rw [←interval_piece_finiteTrace hrs (ha.mono hA₀),←interval_piece_finiteTrace huv (hb.mono hB₀),hpre]
  have hPostTrace : a.pos '' Icc s t=b.pos '' Icc v w := by
    rw [←interval_piece_finiteTrace hst (ha.mono hA₁),←interval_piece_finiteTrace hvw (hb.mono hB₁),hsuf]
  have hJoin : a.pos s=b.pos v := by
    have h := congrArg Curve.finish hpre
    rw [intervalRaw_piece a hrs.le (ha.mono hA₀),intervalRaw_piece b huv.le (hb.mono hB₀),
      N4_3Rep.finish_ofRaw,N4_3Rep.finish_ofRaw] at h
    exact OnePoint.coe_injective (by simpa [intervalRaw,intervalTime] using h)
  have hCross (p : ℝ) (hp : p∈Icc u v) (q : ℝ) (hq : q∈Icc v w) (he : b.pos p=b.pos q) : p=q := by
    have hpIm : b.pos p∈a.pos '' Icc r s := by rw [hPreTrace];exact mem_image_of_mem _ hp
    obtain ⟨p₀,hp₀,hpEq⟩ := hpIm
    have hqIm : b.pos q∈a.pos '' Icc s t := by rw [hPostTrace];exact mem_image_of_mem _ hq
    obtain ⟨q₀,hq₀,hqEq⟩ := hqIm
    have h0 := hia (hA₀ hp₀) (hA₁ hq₀) (hpEq.trans (he.trans hqEq.symm))
    have hpS : p₀=s := le_antisymm hp₀.2 (h0.symm ▸ hq₀.1)
    have hpV : p=v := hbi₀ hp ⟨huv.le,le_rfl⟩ (by rw [hpS] at hpEq;exact hpEq.symm.trans hJoin)
    exact hpV.trans (hbi₁ hq ⟨le_rfl,hvw.le⟩ (by rw [hpV] at he;exact he.symm)).symm
  intro p hp q hq he
  rcases le_or_gt p v with hpv|hvp
  · rcases le_or_gt q v with hqv|hvq
    · exact hbi₀ ⟨hp.1,hpv⟩ ⟨hq.1,hqv⟩ he
    · exact hCross p ⟨hp.1,hpv⟩ q ⟨hvq.le,hq.2⟩ he
  · rcases le_or_gt q v with hqv|hvq
    · exact (hCross q ⟨hq.1,hqv⟩ p ⟨hvp.le,hp.2⟩ he.symm).symm
    · exact hbi₁ ⟨hvp.le,hp.2⟩ ⟨hvq.le,hq.2⟩ he

end IGBlueprint.Lib.N28_2
