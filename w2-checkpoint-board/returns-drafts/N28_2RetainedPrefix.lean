import IGBlueprint.Lib.N28_2PrefixLoops
import IGBlueprint.Lib.N30_1PastRadial
import IGBlueprint.Lib.N22_1RayLift

set_option autoImplicit false
noncomputable section

open Set
open scoped NNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The genuine retained circle gap and ordered visits through a
finite cut depend only on the marked driver and force prefix. -/
theorem retained_of_marked_prefix {a b : PlaneRay} {T s t : ℝ}
    (hs : s≤t) (ht : t≤T) (hU : EqOn a.U b.U (Iic T)) (hX : EqOn a.X b.X (Iic T))
    (hret : a.retained s t) : b.retained s t := by
  let d := (t-s).toNNReal
  have hd : (d:ℝ)=t-s := Real.coe_toNNReal _ (sub_nonneg.2 hs)
  have hsT := hs.trans ht
  have hw : a.w s=b.w s := by unfold PlaneRay.w; rw [hU hsT]
  have hW : EqOn (a.inward s).W (b.inward s).W (Icc 0 d) := by
    intro q hq
    have hqT : s+(q:ℝ)≤T := by
      have hq' : (q:ℝ)≤d := hq.2
      rw [hd] at hq'
      linarith
    change a.w s-(a.U (s+q)-a.U s)=b.w s-(b.U (s+q)-b.U s)
    rw [hw,hU hsT,hU hqT]
  have hdom : (a.inward s).dom d=(b.inward s).dom d := (N30_1PastRadial.radial_congr_past hW).1
  have htip : EqOn (a.inward s).tip (b.inward s).tip (Icc 0 d) := fun q hq =>
    (N30_1PastRadial.radial_congr_past (hW.mono (Icc_subset_Icc_right hq.2))).2.2.2
  have htrace : (a.inward s).trace d=(b.inward s).trace d := htip.image_eq
  unfold PlaneRay.retained at hret ⊢
  change ∃ ε∈Ioo (0:ℝ) fullTurn,
    (∀ x∈Ioo 0 ε, let z := cis (a.w s-(if a.X s=0 then Side.left else Side.right).sign*x);
      z∈closure ((a.inward s).dom d) ∧ z∉(a.inward s).trace d) ∧ _ at hret
  have hC : {q∈Ioc 0 d | (a.inward s).tip q∈circle} =
      {q∈Ioc 0 d | (b.inward s).tip q∈circle} := by
    ext q
    simp only [mem_setOf_eq]
    constructor <;> rintro ⟨hq,hc⟩ <;> refine ⟨hq,?_⟩
    · rwa [← htip (Ioc_subset_Icc_self hq)]
    · rwa [htip (Ioc_subset_Icc_self hq)]
  obtain ⟨ε,hε,hGap,x,hMono,hOrder⟩ := hret
  refine ⟨ε,hε,?_,x,?_,?_⟩
  · simpa only [← hw,← hX hsT,← hdom,← htrace] using hGap
  · exact hC ▸ hMono
  · intro q hq
    have hqa : q∈{q∈Ioc 0 d | (a.inward s).tip q∈circle} := hC.symm ▸ hq
    have hh := hOrder q hqa
    simpa only [hw,hX hsT,htip (Ioc_subset_Icc_self hq.1)] using hh

/-- Translating the absolute deck leaves the retained circular
coordinates and the entire finite post-closure order unchanged. -/
theorem retained_addIndex {a : PlaneRay} (i : ℤ) {s t : ℝ} (h : a.retained s t) :
    (a.addIndex i).retained s t := by
  have he : a.addIndex i=N22_1.liftRay a i := rfl
  have hw : (a.addIndex i).w s=a.w s := by
    unfold PlaneRay.w
    rw [he,N22_1.liftRay_frac]
  have hR : (a.addIndex i).inward s=a.inward s := by rw [he,N22_1.liftRay_inward]
  unfold PlaneRay.retained at h ⊢
  simpa only [hR,hw,show (a.addIndex i).X s=a.X s from rfl] using h

end IGBlueprint.Lib.N28_2
