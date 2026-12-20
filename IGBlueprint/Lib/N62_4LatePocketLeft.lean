import IGBlueprint.Lib.N62_4LatePocket

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N62_4
open N1_1 N4_5B N4_5C N4_5D N5_3 N3_2 InteractingSLE.WangWu

/-- An arbitrarily late genuine skipped negative probe lies in an actual
bounded pocket whose entire original base is farther than an earlier
negative record. The closing time of the pocket is strictly before the
target. -/
theorem left_late_pocket {c : Curve} (hc : N4_5I.Good c)
    {x y T : ℝ} (hy0 : y<0) (hyx : x<y)
    (hY : c.run T=realPt y) (hT : T∈Icc 0 1)
    (hskip : SideOvershot .left c x) :
    ∃ p : Pocket,p.ofChord c ∧ p.side=.left ∧ realPt x∈p.base ∧
      T≤p.first ∧ p.last<1 ∧ (∀ z∈p.base,(value z).re<y) ∧
      ∃ a b, Exc c p.first p.last a b ∧ a≤y ∧ b<a ∧ points p.dom=jordanIn (J c p.first p.last a b) := by
  have hx0 : x<0 := hyx.trans hy0
  have hskip' : realPt x∉c.trace ∧ ∃ z<x,realPt z∈c.trace := by
    change Overshot (cmap iso_mirror c) (-x) at hskip
    constructor
    · intro hxmem
      apply hskip.1
      obtain ⟨t,ht,he⟩ := hxmem
      refine ⟨t,ht,?_⟩
      rw [N1_3.run_cmap iso_mirror c t,he,N5_4.mirror_realPt]
    · obtain ⟨z,hz,hmem⟩ := hskip.2
      refine ⟨-z,by linarith,?_⟩
      obtain ⟨t,ht,he⟩ := hmem
      refine ⟨t,ht,?_⟩
      apply N15_3S.mirror_injective
      have he' : mirror (c.run t)=realPt z := by
        rw [←N1_3.run_cmap iso_mirror c t]
        exact he
      rw [he',N15_3S.mirror_realPt]
  obtain ⟨z,hxz,hz⟩ := hskip'.2
  obtain ⟨u,v,a,b,he,ha,hab,hxgap⟩ := left_gap hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hx0 hskip'.1 ⟨z,hxz.le,hz⟩
  have habx : b<x ∧ x<a := by
    obtain ⟨t,ht,htx⟩ := hxgap
    have htx' : a+(b-a)*t=x := Complex.ofReal_injective htx
    constructor <;> nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 hab) ht.1,mul_neg_of_neg_of_pos (sub_neg.2 hab) (sub_pos.2 ht.2)]
  have hya : a≤y := by
    by_contra! h
    have hyb := habx.1.trans hyx
    let t := (y-a)/(b-a)
    have ht : t∈Ioo 0 1 := ⟨div_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 hab),(div_lt_one_of_neg (sub_neg.2 hab)).2 (by linarith)⟩
    have heq : a+(b-a)*t=y := by dsimp [t]; field_simp [sub_ne_zero.2 hab.ne]; ring
    exact he.gap t ht (heq.symm ▸ ⟨T,hT,hY⟩)
  have hTu : T≤u := by
    rcases hya.eq_or_lt with h|h
    · subst y
      exact (hc.1 hT ⟨he.u0,he.uv.le.trans he.v1.le⟩ (hY.trans he.ru.symm)).le
    · exact (times_lt hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.2 hT ⟨he.u0,he.uv.le.trans he.v1.le⟩ hY he.ru
        (by rw [abs_of_neg hy0,abs_of_nonpos ha]; linarith) (mul_nonneg_of_nonpos_of_nonpos hy0.le ha)).le
  obtain ⟨p,hpSide,hpu,hpv,hpd,hp⟩ := exists_pocket_left he ha hab
  have hChord : halfChord c := ⟨hc.2.1,hc.2.2.1,hc.2.2.2.1⟩
  have hbase := N5_3.height_base ⟨hc.1,hChord⟩ hp hpSide
  have hbx : realPt x∈p.base := by
    have hxh : heightOf (realPt x)∈heightOf '' p.base := by
      rw [hbase,hpu,hpv,he.ru,he.rv]
      exact ⟨height_radius_order (by rw [abs_of_nonpos ha,abs_of_neg hx0]; linarith [habx.2]),height_radius_order
        (by rw [abs_of_neg hx0,abs_of_neg (hab.trans_le ha)]; linarith [habx.1])⟩
    obtain ⟨z,hz,heq⟩ := hxh
    have hzS : z∈sideShore .left := side_base hp hpSide hz
    have hxS : realPt x∈sideShore .left := subset_closure ⟨x,by simpa [Side.ray,Side.sign] using hx0,rfl⟩
    exact (shore_height_inj hzS hxS heq) ▸ hz
  refine ⟨p,hp,hpSide,hbx,hpu ▸ hTu,hpv ▸ he.v1,?_,?_⟩
  · intro z hz
    have hzH : heightOf z∈Ioo (heightOf (realPt a)) (heightOf (realPt b)) := by
      rw [←he.ru,←he.rv,←hpu,←hpv,←hbase]
      exact mem_image_of_mem _ hz
    have hzRay : z∈Side.left.physicalRay := hpSide ▸ hp.2.2.2.2.2.1 hz
    obtain ⟨q,hq,hqz⟩ := hzRay
    have hq0 : q<0 := by simpa [Side.ray,Side.sign] using hq
    have haq : q<a := by
      by_contra! h
      have hqA : |q|≤|a| := by rw [abs_of_neg hq0,abs_of_nonpos ha]; linarith
      have hh : heightOf (realPt q)≤heightOf (realPt a) := by
        rcases hqA.eq_or_lt with heq|hlt
        · have : q=a := by
            rw [abs_of_neg hq0,abs_of_nonpos ha] at heq
            linarith
          rw [this]
        · exact (height_radius_order hlt).le
      exact hzH.1.not_ge (hqz ▸ hh)
    rw [←hqz]
    exact haq.trans_le hya
  · exact ⟨a,b,by rwa [hpu,hpv],hya,hab,by rwa [hpu,hpv]⟩

end IGBlueprint.Lib.N62_4
