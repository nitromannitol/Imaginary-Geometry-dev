import IGBlueprint.Lib.N4_6LiftDense
import IGBlueprint.Lib.N4_6PrefixGeom

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4

open IGBlueprint

/-- A simple alive capacity prefix cannot contain a nontrivial real interval.
An interior tip between the two endpoint visits separates its real trace
into disjoint closed pieces, contradicting connectedness of the interval. -/
theorem no_real_interval {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0=0)
    (hi : InjOn a.η {s | (s:ℝ≥0∞)<a.life}) {t : ℝ≥0} (ht : (t:ℝ≥0∞)<a.life)
    {x y : ℝ} (hxy : x<y) : ¬ Complex.ofReal '' Icc x y ⊆ a.track t := by
  intro hsub
  obtain ⟨u,hu,hux⟩ := hsub ⟨x,⟨le_rfl,hxy.le⟩,rfl⟩
  obtain ⟨v,hv,hvy⟩ := hsub ⟨y,⟨hxy.le,le_rfl⟩,rfl⟩
  have huv : u≠v := fun h => hxy.ne (Complex.ofReal_injective (by rw [←hux,←hvy,h]))
  have hmx : min u v < max u v := min_lt_max.mpr huv
  have hmax : ((max u v:ℝ≥0):ℝ≥0∞)<a.life := (ENNReal.coe_le_coe.2 (max_le hu.2 hv.2)).trans_lt ht
  obtain ⟨m,hm,hmH⟩ := N4_6LiftDense.exists_interior_between hg hW h0 hmx hmax
  have hmT : m ≤ t := hm.2.le.trans (max_le hu.2 hv.2)
  let L : Set ℝ := Complex.ofReal ⁻¹' (a.η '' Icc 0 m)
  let R : Set ℝ := Complex.ofReal ⁻¹' (a.η '' Icc m t)
  have hc := N4_3Start.eta_continuous hg
  have hLc : IsClosed L := (isCompact_Icc.image hc).isClosed.preimage Complex.continuous_ofReal
  have hRc : IsClosed R := (isCompact_Icc.image hc).isClosed.preimage Complex.continuous_ofReal
  have hd : Disjoint L R := by
    apply disjoint_left.2
    rintro z ⟨p,hp,hpz⟩ ⟨q,hq,hqz⟩
    have heq := hi ((ENNReal.coe_le_coe.2 (hp.2.trans hmT)).trans_lt ht)
      ((ENNReal.coe_le_coe.2 hq.2).trans_lt ht) (hpz.trans hqz.symm)
    have hpm : p=m := le_antisymm hp.2 (by rw [heq]; exact hq.1)
    rw [←hpm,hpz] at hmH
    change 0 < (z:ℂ).im at hmH
    simp at hmH
  have hcover : Icc x y ⊆ L ∪ R := by
    intro z hz
    obtain ⟨p,hp,hpz⟩ := hsub ⟨z,hz,rfl⟩
    rcases le_or_gt p m with h | h
    · exact Or.inl ⟨p,⟨hp.1,h⟩,hpz⟩
    · exact Or.inr ⟨p,⟨h.le,hp.2⟩,hpz⟩
  have hnon : (Icc x y ∩ Lᶜ).Nonempty ∧ (Icc x y ∩ Rᶜ).Nonempty := by
    rcases lt_or_gt_of_ne huv with h | h
    · rw [min_eq_left h.le,max_eq_right h.le] at hm
      have hxL : x∈L := ⟨u,⟨hu.1,hm.1.le⟩,hux⟩
      have hyR : y∈R := ⟨v,⟨hm.2.le,hv.2⟩,hvy⟩
      exact ⟨⟨y,⟨hxy.le,le_rfl⟩,fun hyL=>disjoint_left.1 hd hyL hyR⟩,
        ⟨x,⟨le_rfl,hxy.le⟩,fun hxR=>disjoint_left.1 hd hxL hxR⟩⟩
    · rw [min_eq_right h.le,max_eq_left h.le] at hm
      have hyL : y∈L := ⟨v,⟨hv.1,hm.1.le⟩,hvy⟩
      have hxR : x∈R := ⟨u,⟨hm.2.le,hu.2⟩,hux⟩
      exact ⟨⟨x,⟨le_rfl,hxy.le⟩,fun hxL=>disjoint_left.1 hd hxL hxR⟩,
        ⟨y,⟨hxy.le,le_rfl⟩,fun hyR=>disjoint_left.1 hd hyL hyR⟩⟩
  have hcov : Icc x y ⊆ Lᶜ ∪ Rᶜ := fun z _=>by
    by_contra hz
    simp only [mem_union,mem_compl_iff,not_or,not_not] at hz
    exact disjoint_left.1 hd hz.1 hz.2
  obtain ⟨z,hz,hnL,hnR⟩ := isPreconnected_Icc Lᶜ Rᶜ hLc.isOpen_compl hRc.isOpen_compl hcov hnon.1 hnon.2
  exact (hcover hz).elim hnL hnR

end IGBlueprint.Lib.N15_4
