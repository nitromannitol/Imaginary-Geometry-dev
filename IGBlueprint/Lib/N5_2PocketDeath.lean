import IGBlueprint.Lib.N2_6Close
import IGBlueprint.Lib.N2_7Life
import IGBlueprint.Lib.N2_8Four
import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.N61_1L
import IGBlueprint.Lib.N2_4Swallow

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N2_6 IGBlueprint.Lib.N2_7Life
open InteractingSLE

/-- A separated extreme whose total weight is at or below the
continuation threshold must be swallowed no later than the lifetime.
In particular the stage cannot have infinite lifetime when the
opposite total is admissible. -/
theorem ae_finite_life_of_right_total {q : ℝ} (hq : 0<q) {w : Word} (hw : w.ready)
    {i : Fin w.right.length} (hi : 0 < w.xR i) (hmax : ∀ j : Fin w.right.length,j ≤ i)
    (hr : w.total .right≤ -2) (hl : -2<w.total .left) :
    ∀ᵐ a ∂stageLaw q w,a.life<⊤ := by
  have hgreat : IsGreatest (w.sites .right) (w.xR i) := ⟨mem_sites_right.2 ⟨i,rfl⟩,
    fun x hx=>by obtain ⟨j,rfl⟩ := mem_sites_right.1 hx; exact hw.1.2.2.1 (hmax j)⟩
  have hsw := n2_6_full q w hq hw (show w.total .right<avoid q by unfold avoid; linarith) hl _ hgreat
  obtain ⟨e,X,hR,hLaw⟩ := isStageLaw_stageLaw hq hw.1
  rw [←hLaw.2] at hsw ⊢
  apply (ae_map_iff hR.1.aemeasurable (measurableSet_lt measurable_life measurable_const)).2
  have hc := ae_contact hR
  obtain ⟨hm,⟨F,B,hP,hE⟩,hgen⟩ := hR
  filter_upwards [ae_of_ae_map hm.aemeasurable hsw,hc,hE.2.2.2.2] with ω hsw hc hp
  by_contra h
  have htop : (X ω).life=⊤ := le_antisymm le_top (le_of_not_gt h)
  obtain ⟨t,ht⟩ := hsw.resolve_left hi.ne' |>.resolve_right (fun h=>h.1.ne htop)
  have hcollision := (hc i hi t ht).1
  have ht' : (t:ℝ≥0∞)<(X ω).life := by simp [htop]
  have hfp := hp.isForcePath
  have hall (j : Fin w.right.length) : (X ω).V .right j t=(X ω).W t :=
    le_antisymm ((hfp.monotone_vR ht' (hmax j)).trans_eq hcollision) (hfp.w_le_vR ht' j)
  apply hfp.not_threshold ht'
  right
  have he : (univ.filter fun j : Fin w.right.length => (X ω).V .right j t=(X ω).W t)=Finset.univ := by
    ext j
    simp [hall]
  change (∑ j ∈ Finset.univ.filter (fun j : Fin w.right.length => (X ω).V .right j t=(X ω).W t),w.ρR j) ≤ -2
  rw [he]
  exact hr

/-- A terminal threshold on the right, with every smaller prefix
and the entire opposite side admissible, requires collision of the
outermost right mark. -/
theorem right_threshold_at_extreme {w : Word} (hw : w.ordered)
    {i : Fin w.right.length} (hmax : ∀ j : Fin w.right.length,j ≤ i)
    (hL : ∀ r,0≤r → -2<w.cum .left r) (hR : w.nearerLegal .right (w.xR i))
    {W : ℝ} {VL : Fin w.left.length → ℝ} {VR : Fin w.right.length → ℝ}
    (hLa : Antitone VL) (hLw : ∀ i,VL i≤W) (hRm : Monotone VR) (hwR : ∀ i,W≤VR i)
    (htL : ∀ i j,w.xL i=w.xL j → VL i=VL j)
    (htR : ∀ i j,w.xR i=w.xR j → VR i=VR j)
    (hthr : ForceWord.ThresholdCondition w.ρL w.ρR W VL VR) : VR i=W := by
  have hleft : -2<∑ j ∈ univ.filter (fun j=>VL j=W),w.ρL j := by
    have hs := IGBlueprint.Lib.N61_1.side_sum (fun j=>-w.xL j) (fun j=>-VL j) w.ρL (-W)
      (fun j k hjk=>neg_le_neg (hw.1 hjk)) (fun j k hjk=>neg_le_neg (hLa hjk))
      (fun j=>neg_le_neg (hLw j)) (fun j k h=>congrArg Neg.neg (htL j k (neg_inj.1 h))) (fun j=>?_ )
    · simpa only [neg_inj] using hs
    · have h := hL (-w.xL j) (neg_nonneg.2 (hw.2.1 j))
      have he : w.cum .left (-w.xL j)=∑ k : Fin w.left.length,if -w.xL k≤ -w.xL j then w.ρL k else 0 := by
        unfold Word.cum
        apply Finset.sum_congr rfl
        intro l _
        change (if |w.xL l|≤ -w.xL j then w.ρL l else 0)=_
        rw [abs_of_nonpos (hw.2.1 l)]
      rwa [he] at h
  have hright : ∑ j ∈ univ.filter (fun j=>VR j=W),w.ρR j≤ -2 := hthr.resolve_left (not_le.2 hleft)
  by_contra hne
  let S := univ.filter (fun j : Fin w.right.length=>VR j=W)
  have hSne : S.Nonempty := by
    by_contra h
    have he : S=∅ := Finset.not_nonempty_iff_eq_empty.1 h
    change ∑ j∈S,w.ρR j≤ -2 at hright
    rw [he,Finset.sum_empty] at hright
    norm_num at hright
  let j := S.max' hSne
  have hj : VR j=W := (mem_filter.1 (max'_mem S hSne)).2
  have hxji : w.xR j < w.xR i := by
    refine lt_of_le_of_ne (hw.2.2.1 (hmax j)) ?_
    intro he
    exact hne ((htR j i he).symm.trans hj)
  have hs : S=univ.filter (fun k : Fin w.right.length=>w.xR k≤w.xR j) := by
    ext k
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      exact hw.2.2.1 (le_max' S k (mem_filter.2 ⟨mem_univ _,h⟩))
    · intro h
      rcases le_total k j with hk|hk
      · exact le_antisymm ((hRm hk).trans_eq hj) (hwR k)
      · exact (htR k j (le_antisymm h (hw.2.2.1 hk))).trans hj
  change ∑ k ∈ S,w.ρR k≤ -2 at hright
  rw [hs,Finset.sum_filter] at hright
  have hh := hR (w.xR j) (hw.2.2.2 j) (by rwa [abs_of_nonneg (hw.2.2.2 i)])
  have he : w.cum .right (w.xR j)=∑ k : Fin w.right.length,if w.xR k≤w.xR j then w.ρR k else 0 := by
    unfold Word.cum
    apply Finset.sum_congr rfl
    intro k _
    change (if |w.xR k|≤w.xR j then w.ρR k else 0)=_
    rw [abs_of_nonneg (hw.2.2.2 k)]
  rw [he] at hh
  linarith

end IGBlueprint.Lib.N5_2
