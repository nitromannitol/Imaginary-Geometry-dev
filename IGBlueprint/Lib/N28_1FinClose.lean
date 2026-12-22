import IGBlueprint.S28Loops
import IGBlueprint.Lib.N28_1FinGood
import IGBlueprint.Lib.N28_1FinRetain

/-! Repeated points of the plane ray: they are collisions, they close loops,
and simple stretches started at a collision are retained. Only definitions
are used from the statement file. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin

variable {e : PlaneRay}

theorem isCompact_trace (hg : e.generated) (s : ℝ) : IsCompact (e.trace s) := by
  rw [←N24_5Ray.image_arcFun e s]
  exact isCompact_Icc.image_of_continuousOn (N24_5Ray.continuousOn_arcFun hg s)

theorem isClosed_pt_trace (hg : e.generated) (s : ℝ) : IsClosed (pt '' e.trace s) :=
  ((isCompact_trace hg s).image OnePoint.continuous_coe).isClosed

theorem step_at (hg : e.generated) (s : ℝ) (v : ℝ≥0) : e.step s v :=
  (hg (s+v)).2.2.2 s (by linarith [v.coe_nonneg]) |>.2.2.2 v le_rfl

theorem tip_closure (hg : e.generated) (s : ℝ) (v : ℝ≥0) : radialTip (e.inward s).W v ∈ closure D :=
  N23_1Fin.tip_mem_closure (inward_allGen hg s).cont ((inward_allGen hg s).gen0 v)

theorem closure_D_cases {z : ℂ} (hz : z ∈ closure D) : z ∈ D ∨ z ∈ circle := by
  rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hz
  rcases hz.lt_or_eq with h | h
  · exact Or.inl (mem_ball_zero_iff.2 h)
  · exact Or.inr (mem_sphere_zero_iff_norm.2 h)

theorem notMem_trace_of_tip (hg : e.generated) {s : ℝ} {v : ℝ≥0} (h : radialTip (e.inward s).W v ∈ D) :
    e.η (s+v) ∉ e.trace s := by
  intro hm
  have hf := (N24_5Ray.atTip_of_generated hg s).1.1
  have h1 := hf.1.2.2.1.mapsTo (mem_image_of_mem pt h)
  have h2 := (step_at hg s v).2.1
  change e.inv s (pt (radialTip (e.inward s).W v)) = _ at h2
  rw [h2] at h1
  exact connectedComponentIn_subset _ _ h1 (mem_image_of_mem pt hm)

theorem tip_circle_of_trace (hg : e.generated) {s : ℝ} {v : ℝ≥0} (h : e.η (s+v) ∈ e.trace s) :
    radialTip (e.inward s).W v ∈ circle :=
  (closure_D_cases (tip_closure hg s v)).resolve_left fun h1 => notMem_trace_of_tip hg h1 h

theorem trace_of_tip_circle (hg : e.generated) {s : ℝ} {v : ℝ≥0} (h : radialTip (e.inward s).W v ∈ circle) :
    e.η (s+v) ∈ e.trace s := by
  have hf := (N24_5Ray.atTip_of_generated hg s).1.1
  have hb := ArcNonconstancy.mapsTo_frontier hf (mem_image_of_mem pt h)
  have h2 := (step_at hg s v).2.1
  change e.inv s (pt (radialTip (e.inward s).W v)) = _ at h2
  rw [h2] at hb
  by_contra hn
  exact frontier_component_subset (isClosed_pt_trace hg s).isOpen_compl _ hb fun ⟨z,hz,he⟩ =>
    hn (OnePoint.coe_injective he ▸ hz)

/-- From early cuts, the tips over a compact window are interior. -/
theorem early_tip_mem (hg : e.generated) (hne : ∀ t, e.η t ≠ 0) {s t : ℝ} (hst : s ≤ t) :
    ∃ c : ℚ, (c : ℝ) < s ∧ ∀ v : ℝ≥0, (c : ℝ)+v ∈ Icc s t → radialTip (e.inward (c : ℝ)).W v ∈ D := by
  have hηc := N24_5.continuous_η_of_generated hg
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hst) hηc.norm.continuousOn
  have hpos : 0 < ‖e.η u‖ := norm_pos_iff.2 (hne u)
  have hsmall : ∀ᶠ r in atBot, ‖e.η r‖ < ‖e.η u‖ := by
    have h := (hg 0).1.norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds hpos)
  obtain ⟨R,hR⟩ := eventually_atBot.1 hsmall
  obtain ⟨c,-,hc2⟩ := exists_rat_btwn (show min R s-1 < min R s by linarith)
  refine ⟨c,hc2.trans_le (min_le_right _ _),fun v hv => ?_⟩
  refine (closure_D_cases (tip_closure hg _ v)).resolve_right fun h => ?_
  rcases trace_of_tip_circle hg h with h1 | ⟨r,hr,h1⟩
  · exact hne _ h1
  · have h2 := hR r (le_trans hr (hc2.trans_le (min_le_left _ _)).le)
    rw [h1] at h2
    exact (not_lt_of_ge (hmin hv)) h2

/-- **The tip has one access** in the exterior chart. -/
theorem access_unique (h : GoodPlane e) (s : ℝ) {z : ℂ} (hz : z ∈ circle) (he : e.inv s (pt z) = pt (e.η s)) :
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
    exact ((radialCoverInv_spec hA.cont (hA.gen0 d)).2.2.2.2.2.1 (θ : ℂ) (by simp)).trans (by rw [cis_eq_exp,mul_comm])
  obtain ⟨m,hm⟩ := deck_eq_of_cover_exp_eq h5
  have h6 := access_tip_unique hA (inward_coverTip_injective h c).injOn hm
  obtain ⟨k,hk⟩ := shift_inward e c d
  have h7 := hk 0
  rw [hcd,inward_W0] at h7
  simp only [shiftW,add_zero] at h7
  rw [h6,cis_add_turn]
  rw [show W d = e.w s+2*π*k from h7,cis_add_turn]

/-! ### Repeats -/

theorem mem_trace_of_eq {u t : ℝ} (hut : u < t) (h : e.η u = e.η t) :
    e.η (u+((⟨t-u,(sub_pos.2 hut).le⟩ : ℝ≥0) : ℝ)) ∈ e.trace u := by
  rw [show u+((⟨t-u,(sub_pos.2 hut).le⟩ : ℝ≥0) : ℝ) = t by change u+(t-u) = t; ring,←h]
  exact mem_insert_of_mem _ ⟨u,mem_Iic.2 le_rfl,rfl⟩

/-- A repeat, or any contact with the earlier trace, is a collision of the
separator with the driver. -/
theorem collision_of_trace (h : GoodPlane e) {s t : ℝ} (hst : s < t) (ht : e.η t ∈ e.trace s) :
    e.X t = 0 ∨ e.X t = fullTurn := by
  let d : ℝ≥0 := ⟨t-s,(sub_pos.2 hst).le⟩
  have hd : s+(d : ℝ) = t := by change s+(t-s) = t; ring
  have hd0 : 0 < d := NNReal.coe_pos.1 (sub_pos.2 hst)
  have hc := tip_circle_of_trace h.gen (s := s) (v := d) (by rwa [hd])
  have h1 := contact_collision (inward_allGen h.gen s) (inward_forceEq (h.passive s)) (inward_sideRule h s) hd0 hc
  unfold gapOf at h1
  rw [hd] at h1
  unfold fullTurn
  rcases h1 with h1 | h1
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

theorem collision_of_repeat (h : GoodPlane e) {u t : ℝ} (hut : u < t) (he : e.η u = e.η t) :
    e.X t = 0 ∨ e.X t = fullTurn :=
  collision_of_trace h hut (he ▸ mem_insert_of_mem _ ⟨u,mem_Iic.2 le_rfl,rfl⟩)

theorem domain_subset_closure_image (hg : e.generated) (t : ℝ) {x : Sph} (hx : x ∈ frontier (e.domain t)) :
    ∃ z ∈ closure D, e.inv t (pt z) = x ∧ z ∉ D := by
  have hf := (N24_5Ray.atTip_of_generated hg t).1.1
  have hO : IsOpen (e.domain t) := hf.1.2.1.1
  have hcl : closure disc = pt '' closure D := by
    refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_)
      (image_closure_subset_closure_image OnePoint.continuous_coe)
    have : IsCompact (closure D) := by rw [D,closure_ball _ one_ne_zero]; exact isCompact_closedBall _ _
    exact (this.image OnePoint.continuous_coe).isClosed
  have hK : IsCompact (e.inv t '' closure disc) := by
    have : IsCompact (closure disc) := isClosed_closure.isCompact
    exact this.image_of_continuousOn hf.2
  have h1 : closure (e.domain t) ⊆ e.inv t '' closure disc := by
    refine closure_minimal ?_ hK.isClosed
    intro y hy
    obtain ⟨z,hz,hzy⟩ := hf.1.2.2.1.surjOn hy
    exact ⟨z,subset_closure hz,hzy⟩
  obtain ⟨y,hy,hyx⟩ := h1 (frontier_subset_closure hx)
  rw [hcl] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  refine ⟨z,hz,hyx,fun hzD => ?_⟩
  have h2 := hf.1.2.2.1.mapsTo (mem_image_of_mem pt hzD)
  rw [hyx] at h2
  rw [frontier,hO.interior_eq] at hx
  exact hx.2 h2

/-- **A repeat closes a loop** around zero, and nothing earlier is seen from
outside any more. -/
theorem domain_of_repeat (h : GoodPlane e) {u t : ℝ} (hut : u < t) (he : e.η u = e.η t) :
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
      show W 0 = e.w u from inward_W0 e u,cis_eq_exp,mul_comm]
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
        exact hd0.ne (inward_coverTip_injective h u (mul_left_cancel₀ Complex.I_ne_zero h3)))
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

/-- A first repeat closes in the sense of the statement. -/
theorem closes_of_repeat (h : GoodPlane e) {u t : ℝ} (hut : u < t) (he : e.η u = e.η t) (hi : InjOn e.η (Ico u t)) :
    e.closes u t := ⟨hut,he,hi,domain_of_repeat h hut he⟩

theorem inward_tip_injOn (hg : e.generated) {s t : ℝ} (hst : s < t) (hi : InjOn e.η (Icc s t)) :
    InjOn (radialTip (e.inward s).W) (Icc 0 (t-s).toNNReal) := by
  have hd : ((t-s).toNNReal : ℝ) = t-s := Real.coe_toNNReal _ (sub_pos.2 hst).le
  intro a ha b hb hab
  have h1 := (step_at hg s a).2.1
  have h2 := (step_at hg s b).2.1
  change e.inv s (pt (radialTip (e.inward s).W a)) = _ at h1
  change e.inv s (pt (radialTip (e.inward s).W b)) = _ at h2
  rw [hab,h2] at h1
  have ha' := NNReal.coe_le_coe.2 ha.2
  have hb' := NNReal.coe_le_coe.2 hb.2
  rw [hd] at ha' hb'
  have h3 := hi ⟨by linarith [b.coe_nonneg],by linarith⟩ ⟨by linarith [a.coe_nonneg],by linarith⟩ (OnePoint.coe_injective h1)
  exact NNReal.coe_injective (by linarith)

/-- **Simple stretches from a collision are retained.** -/
theorem retained_of_collision (h : GoodPlane e) {s t : ℝ} (hst : s < t) (hX : e.X s = 0 ∨ e.X s = fullTurn)
    (hi : InjOn e.η (Icc s t)) : e.retained s t := by
  have h1 : (if e.X s = 0 then Side.left else Side.right).sign = 1 ∧ gapOf e s 0 = 0 ∨
      (if e.X s = 0 then Side.left else Side.right).sign = -1 ∧ gapOf e s 0 = 2*π := by
    unfold gapOf
    rw [NNReal.coe_zero,add_zero]
    rcases hX with h0 | h0
    · right
      rw [ite_eq_left h0,h0]
      exact ⟨rfl,sub_zero _⟩
    · left
      have hpi := Real.pi_pos
      rw [ite_eq_right (show ¬ e.X s = 0 by rw [h0]; unfold fullTurn; positivity),h0]
      exact ⟨rfl,by unfold fullTurn; ring⟩
  have h2 := radial_retained (inward_allGen h.gen s) (inward_forceEq (h.passive s)) (inward_sideRule h s)
    (d := (t-s).toNNReal) (Real.toNNReal_pos.2 (sub_pos.2 hst)) (inward_tip_injOn h.gen hst hi) h1
  rw [inward_W0] at h2
  exact h2

end IGBlueprint.Lib.N28_1Fin
