import IGBlueprint.Lib.N77_2FinCov
import IGBlueprint.Lib.N29_6FinEnds

/-! Repeated points of a ray with a simple logarithm close loops. The proofs are those of the libraries of nodes 28.1 and 29.6, read
with the hypotheses `Rep` only. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin
open IGBlueprint.Lib.N29_6Fin (Reps mem_trace)

variable {e : PlaneRay}

/-- **The tip has one access** in the exterior chart. -/
theorem access_unique (h : Rep e) (s : ℝ) {z : ℂ} (hz : z ∈ circle) (he : e.inv s (pt z) = pt (e.η s)) :
    z = cis (e.w s) := by
  have hg := h.gen
  obtain ⟨c,hc,hint⟩ := early_tip_mem hg h.ne (le_refl s)
  let d : ℝ≥0 := ⟨s-c,by linarith⟩
  have hcd : (c : ℝ)+(d : ℝ) = s := by change (c : ℝ)+(s-c) = s; ring
  let W := (e.inward (c : ℝ)).W
  have hA : AllGen W := inward_allGen hg (c : ℝ)
  have hf := (N24_5Ray.atTip_of_generated hg (c : ℝ)).1.1
  obtain ⟨-,h1,h2⟩ := step_at hg (c : ℝ) d
  rw [hcd] at h1 h2
  change e.inv c (pt (radialTip W d)) = _ at h1
  have hzc : z ∈ closure D := by
    rw [D,closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.2 (mem_sphere_zero_iff_norm.1 hz).le
  have h3 := h2 z hzc
  change _ = e.inv c (pt (radialInv W d z)) at h3
  rw [he,←h1] at h3
  have htip : radialTip W d ∈ D := hint d (by rw [hcd]; exact ⟨le_rfl,le_rfl⟩)
  have hy : radialInv W d z ∈ closure D := RadSew.radialInv_mem_closure hA.cont (hA.gen0 d).1 hzc
  have hyD : radialInv W d z ∈ D := by
    refine (closure_D_cases hy).resolve_right fun hy2 => ?_
    have hb := ArcNonconstancy.mapsTo_frontier hf (mem_image_of_mem pt hy2)
    rw [←h3] at hb
    have hm := hf.1.2.2.1.mapsTo (mem_image_of_mem pt htip)
    rw [frontier,hf.1.2.1.1.interior_eq] at hb
    exact hb.2 hm
  have h4 : radialInv W d z = radialTip W d := OnePoint.coe_injective
    (hf.1.2.2.1.injOn (mem_image_of_mem pt hyD) (mem_image_of_mem pt htip) h3.symm)
  obtain ⟨θ,-,rfl⟩ := exists_angle 0 hz
  have h5 : Complex.exp (Complex.I*radialCoverInv W d θ) = Complex.exp (Complex.I*radialCoverTip W d) := by
    rw [radialCoverTip_exp hA.cont (hA.gen0 d),←h4]
    exact ((radialCoverInv_spec hA.cont (hA.gen0 d)).2.2.2.2.2.1 (θ : ℂ) (by simp)).trans (by rw [N28_1Fin.cis_eq_exp,mul_comm])
  obtain ⟨m,hm⟩ := deck_eq_of_cover_exp_eq h5
  have h6 := access_tip_unique hA (coverTip_injective h c).injOn hm
  obtain ⟨k,hk⟩ := shift_inward e c d
  have h7 := hk 0
  rw [hcd,inward_W0] at h7
  simp only [shiftW,add_zero] at h7
  rw [h6,cis_add_turn]
  rw [show W d = e.w s+2*π*k from h7,cis_add_turn]

/-- **A repeat closes a loop** around zero, and nothing earlier is seen from
outside any more. -/
theorem domain_of_repeat (h : Rep e) {u t : ℝ} (hut : u < t) (he : e.η u = e.η t) :
    0 ∉ e.η '' Icc u t ∧ pt 0 ∉ unboundedComp (e.η '' Icc u t) ∧ e.domain t = unboundedComp (e.η '' Icc u t) := by
  have hg := h.gen
  have hηc := N24_5.continuous_η_of_generated hg
  obtain ⟨l,hl,hli,hle⟩ := h.lift
  refine ⟨fun ⟨r,_,hr⟩ => h.ne r hr,zero_notMem_unbounded hut.le hηc.continuousOn hl.continuousOn
    (fun t _ => hle t) he (hli.ne hut.ne),?_⟩
  let C := e.η '' Icc u t
  let d : ℝ≥0 := ⟨t-u,(sub_pos.2 hut).le⟩
  have hd : u+(d : ℝ) = t := by change u+(t-u) = t; ring
  have hd0 : 0 < d := NNReal.coe_pos.1 (sub_pos.2 hut)
  have hCt : C ⊆ e.trace t := (image_mono fun x hx => hx.2).trans (subset_insert _ _)
  have h1 : e.domain t ⊆ unboundedComp C := connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono hCt))
  refine h1.antisymm ?_
  let W := (e.inward u).W
  have hA : AllGen W := inward_allGen hg u
  have hf := (N24_5Ray.atTip_of_generated hg t).1.1
  have hO : IsOpen (e.domain t) := hf.1.2.1.1
  -- the reciprocal strand is a loop as well
  have hcirc : radialTip W d ∈ circle := tip_circle_of_trace hg (mem_trace_of_eq hut he)
  obtain ⟨-,hs1,hs2⟩ := step_at hg u d
  rw [hd] at hs1 hs2
  change e.inv u (pt (radialTip W d)) = _ at hs1
  have htipd : radialTip W d = cis (e.w u) := access_unique h u hcirc (by rw [hs1,he])
  have htip0 : radialTip W 0 = cis (e.w u) := by
    rw [←radialCoverTip_exp hA.cont (hA.gen0 0),radialCoverTip_zero hA.cont (hA.gen0 0),
      show W 0 = e.w u from inward_W0 e u,N28_1Fin.cis_eq_exp,mul_comm]
  have hhide : ∀ p ∈ circle, p ∉ radialTip W '' Icc 0 d → p ∉ closure (radialDomain W d) := by
    intro p hp hpn
    have h2 := circle_notMem_closure_of_loop (γ := fun t : ℝ => radialTip W t.toNNReal)
      (l := fun t : ℝ => Complex.I*radialCoverTip W t.toNNReal) (a := 0) (b := d) d.coe_nonneg
      (hA.tip0.comp continuous_real_toNNReal).continuousOn
      (continuous_const.mul ((continuous_coverTip hA).comp continuous_real_toNNReal)).continuousOn
      (fun t _ => radialCoverTip_exp hA.cont (hA.gen0 _))
      (by simp only [Real.toNNReal_zero,Real.toNNReal_coe]; rw [htip0,htipd])
      (fun h3 => by
        simp only [Real.toNNReal_zero,Real.toNNReal_coe] at h3
        exact hd0.ne (coverTip_injective h u (mul_left_cancel₀ Complex.I_ne_zero h3)))
      (fun t _ => tip_closure hg u _) hp (by rwa [image_real_param])
    rwa [image_real_param,←(hA.gen0 d).2.2.2.2.2] at h2
  -- frontier points of the later domain are visited during the loop
  have hfr : frontier (e.domain t) ⊆ pt '' C := by
    intro x hx
    obtain ⟨z,hz,hzx,hzD⟩ := domain_subset_closure_image hg t hx
    rw [hs2 z hz] at hzx
    let y := radialInv W d z
    change e.inv u (pt y) = x at hzx
    have hyc : y ∈ closure (radialDomain W d) :=
      (((hA.gen0 d).2.2.1.mapsTo).closure_of_continuousOn (hA.gen0 d).1) hz
    have hyD : y ∈ closure D := RadSew.radialInv_mem_closure hA.cont (hA.gen0 d).1 hz
    have hy : y ∈ radialTip W '' Icc 0 d := by
      by_contra hn
      rcases closure_D_cases hyD with h2 | h2
      · have hK : IsCompact (radialTip W '' Icc 0 d) := isCompact_Icc.image hA.tip0
        have h3 := mem_component_of_closure hK (by rwa [(hA.gen0 d).2.2.2.2.2] at hyc) ⟨h2,hn⟩
        rw [←(hA.gen0 d).2.2.2.2.2] at h3
        obtain ⟨z',hz',hzy⟩ := (hA.gen0 d).2.2.1.surjOn h3
        have h4 := hs2 z' (subset_closure hz')
        change _ = e.inv u (pt (radialInv W d z')) at h4
        rw [hzy,hzx] at h4
        have h5 := hf.1.2.2.1.mapsTo (mem_image_of_mem pt hz')
        rw [h4] at h5
        rw [frontier,hO.interior_eq] at hx
        exact hx.2 h5
      · exact hhide y h2 hn hyc
    obtain ⟨r,hr,hry⟩ := hy
    have h2 := (step_at hg u r).2.1
    change e.inv u (pt (radialTip W r)) = _ at h2
    rw [hry,hzx] at h2
    have hrd : (r : ℝ) ≤ d := NNReal.coe_le_coe.2 hr.2
    exact ⟨_,⟨u+r,⟨by linarith [r.coe_nonneg],by rw [←hd]; linarith⟩,rfl⟩,h2.symm⟩
  -- the larger domain has no frontier point inside
  have hC : IsPreconnected (unboundedComp C) := isPreconnected_connectedComponentIn
  have hpole : pole ∈ e.domain t := mem_connectedComponentIn (fun ⟨z,_,hz⟩ => OnePoint.coe_ne_infty z hz)
  have hnf : ∀ y ∈ unboundedComp C, y ∉ frontier (e.domain t) := fun y hy1 hy2 =>
    connectedComponentIn_subset _ _ hy1 (hfr hy2)
  have hcase : ∀ y ∈ unboundedComp C, y ∈ e.domain t ∨ y ∈ (closure (e.domain t))ᶜ := by
    intro y hy
    by_contra! hn
    exact hnf y hy ⟨not_not.1 hn.2,by rw [hO.interior_eq]; exact hn.1⟩
  intro x hx
  by_contra hxn
  obtain ⟨y,-,hy1,hy2⟩ := hC _ _ hO isClosed_closure.isOpen_compl hcase ⟨pole,h1 hpole,hpole⟩
    ⟨x,hx,(hcase x hx).resolve_left hxn⟩
  exact hy2 (subset_closure hy1)

end IGBlueprint.Lib.N77_2Fin
