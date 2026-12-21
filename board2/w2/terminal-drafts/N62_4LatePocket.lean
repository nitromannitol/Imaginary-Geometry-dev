import IGBlueprint.Lib.N62_4GoodTerminal
import IGBlueprint.Lib.N5_3GeneralPaste
import IGBlueprint.Lib.N4_5D
import IGBlueprint.Lib.N4_5C

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N62_4
open N4_5B N4_5D N5_3 N3_2 InteractingSLE.WangWu

/-- The bounded component inside an excursion Jordan curve whose entire
boundary lies outside a closed ball cannot enter that ball. The ball
is connected and contains its real center, outside the upper-half-plane
Jordan interior. -/
theorem jordan_pocket_outside_ball {c : Curve} {u v a b R : ℝ} (h : Exc c u v a b)
    (hR : 0≤R) (hJfar : Disjoint (J c u v a b) (closedBall (0:ℂ) R)) :
    Disjoint (jordanIn (J c u v a b)) (closedBall (0:ℂ) R) := by
  let K := J c u v a b
  have hK := isJordan h
  have hsub : closedBall (0:ℂ) R⊆Kᶜ := fun z hz hzK => disjoint_left.1 hJfar hzK hz
  have h0 : (0:ℂ)∈closedBall (0:ℂ) R := mem_closedBall_self hR
  refine disjoint_left.2 fun z hz hzB => ?_
  have hconn := (convex_closedBall (0:ℂ) R).isPreconnected.subset_connectedComponentIn hzB hsub h0
  rw [connectedComponentIn_eq_jordanIn hK hz.1 hz.2] at hconn
  have hh := jordanIn_sub h hconn
  change 0<(0:ℂ).im at hh
  simpa using hh

/-- An arbitrarily late genuine skipped positive probe lies in an actual
bounded pocket whose entire original base is farther than an earlier
positive record. The closing time of the pocket is strictly before the
target. -/
theorem right_late_pocket {c : Curve} (hc : N4_5I.Good c)
    {x y T : ℝ} (hy0 : 0<y) (hyx : y<x)
    (hY : c.run T=realPt y) (hT : T∈Icc 0 1)
    (hskip : Overshot c x) :
    ∃ p : Pocket,p.ofChord c ∧ p.side=.right ∧ realPt x∈p.base ∧
      T≤p.first ∧ p.last<1 ∧ (∀ z∈p.base,y<(value z).re) ∧
      ∃ a b, Exc c p.first p.last a b ∧ y≤a ∧ a<b ∧ points p.dom=jordanIn (J c p.first p.last a b) := by
  have hx0 : 0<x := hy0.trans hyx
  obtain ⟨z,hxz,hz⟩ := hskip.2
  obtain ⟨u,v,a,b,he,ha,hab,hxgap⟩ := right_gap hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hx0 hskip.1 ⟨z,hxz.le,hz⟩
  have habx : a<x ∧ x<b := by
    obtain ⟨t,ht,htx⟩ := hxgap
    have htx' : a+(b-a)*t=x := Complex.ofReal_injective htx
    constructor <;> nlinarith [mul_pos (sub_pos.2 hab) ht.1,mul_pos (sub_pos.2 hab) (sub_pos.2 ht.2)]
  have hya : y≤a := by
    by_contra! h
    have hyb := hyx.trans habx.2
    let t := (y-a)/(b-a)
    have ht : t∈Ioo 0 1 := ⟨div_pos (sub_pos.2 h) (sub_pos.2 hab),(div_lt_one (sub_pos.2 hab)).2 (by linarith)⟩
    have heq : a+(b-a)*t=y := by dsimp [t]; field_simp [sub_ne_zero.2 hab.ne']; ring
    exact he.gap t ht (heq.symm ▸ ⟨T,hT,hY⟩)
  have hTu : T≤u := by
    rcases hya.eq_or_lt with h|h
    · subst y
      exact (hc.1 hT ⟨he.u0,he.uv.le.trans he.v1.le⟩ (hY.trans he.ru.symm)).le
    · exact (times_lt hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.2 hT ⟨he.u0,he.uv.le.trans he.v1.le⟩ hY he.ru
        (by rw [abs_of_pos hy0,abs_of_nonneg ha]; exact h) (mul_nonneg hy0.le ha)).le
  obtain ⟨p,hpSide,hpu,hpv,hpd,hp⟩ := exists_pocket he ha hab
  have hChord : halfChord c := ⟨hc.2.1,hc.2.2.1,hc.2.2.2.1⟩
  have hbase := N5_3.height_base ⟨hc.1,hChord⟩ hp hpSide
  have hbx : realPt x∈p.base := by
    have hxh : heightOf (realPt x)∈heightOf '' p.base := by
      rw [hbase,hpu,hpv,he.ru,he.rv]
      exact ⟨height_radius_order (by simpa [abs_of_nonneg ha,abs_of_pos hx0] using habx.1),height_radius_order
        (by simpa [abs_of_pos hx0,abs_of_pos (ha.trans_lt hab)] using habx.2)⟩
    obtain ⟨z,hz,heq⟩ := hxh
    have hzS : z∈sideShore .right := side_base hp hpSide hz
    have hxS : realPt x∈sideShore .right := subset_closure ⟨x,by simpa [Side.ray,Side.sign] using hx0,rfl⟩
    exact (shore_height_inj hzS hxS heq) ▸ hz
  refine ⟨p,hp,hpSide,hbx,hpu ▸ hTu,hpv ▸ he.v1,?_,?_⟩
  · intro z hz
    have hzH : heightOf z∈Ioo (heightOf (realPt a)) (heightOf (realPt b)) := by
      rw [←he.ru,←he.rv,←hpu,←hpv,←hbase]
      exact mem_image_of_mem _ hz
    have hzRay : z∈Side.right.physicalRay := hpSide ▸ hp.2.2.2.2.2.1 hz
    obtain ⟨q,hq,hqz⟩ := hzRay
    have hq0 : 0<q := by simpa [Side.ray,Side.sign] using hq
    have haq : a<q := by
      by_contra! h
      have hqA : |q|≤|a| := by rwa [abs_of_pos hq0,abs_of_nonneg ha]
      have hh : heightOf (realPt q)≤heightOf (realPt a) := by
        rcases hqA.eq_or_lt with heq|hlt
        · have : q=a := by rwa [abs_of_pos hq0,abs_of_nonneg ha] at heq
          rw [this]
        · exact (height_radius_order hlt).le
      exact hzH.1.not_ge (hqz ▸ hh)
    rw [←hqz]
    exact hya.trans_lt haq
  · exact ⟨a,b,by rwa [hpu,hpv],hya,hab,by rwa [hpu,hpv]⟩

end IGBlueprint.Lib.N62_4
