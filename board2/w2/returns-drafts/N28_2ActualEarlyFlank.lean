import IGBlueprint.Lib.N28_2LateInterval

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- At a nonzero real opening contact the radial point is exactly
the closed Möbius chart image, with no ambiguity at its pole. -/
theorem opening_f_of_real_inv {o : Opening} {z : ℂ} {t : ℝ}
    (hZ : 0<o.z.im) (ht : t≠0) (h : o.inv z=(t:ℂ)) : o.f (t:ℂ)=z := by
  have hn : z≠o.poleImage := by
    intro he
    rw [he,Opening.inv,sub_self,div_zero] at h
    exact ht (Complex.ofReal_eq_zero.1 h.symm)
  have he := (div_eq_iff (sub_ne_zero.2 hn)).1 h
  have hden : (t:ℂ)-star o.z≠0 := by
    intro h0
    have him := congrArg Complex.im (sub_eq_zero.1 h0)
    simp at him
    linarith
  unfold Opening.f
  apply (div_eq_iff hden).2
  linear_combination he

/-- Genuine charged-side real hits arbitrarily close to the opening
zero force the physical old-circle hits to approach the early time
flank at arbitrarily small positive oriented circle angles. -/
theorem actual_early_flank {a : PlaneRay} {u s T : ℝ} (hg : a.geometricTo T)
    (hclose : a.closes u s) (hsT : s<T) {A : Passage}
    (hI : Icc u T⊆A.I) (hA : ContinuousOn A.pos A.I)
    (hPos : EqOn A.pos a.η (Icc u T)) (hArc : A.localArc s)
    {w v ρ : ℝ} {z : ℂ} {R b : ℝ} (hR : 0<R) (hz : 8*R<z.im)
    (hw : cis w=cis (a.w s))
    (hHit : let o := PlaneTurn.before w v ρ z R b
      let e := if a.X s=0 then Side.left else Side.right
      ∀ δ>0,∀ ε>0,∃ t∈Ioc s T,∃ q∈e.ray,t<s+δ ∧ |q|<ε ∧
        o.inv ((a.inward s).tip (t-s).toNNReal)=(q:ℂ)) :
    let e := if a.X s=0 then Side.left else Side.right
    ∀ ε>0,∃ v∈Ioo u (min s (u+ε)),∃ x∈Ioo 0 ε,
      pt (a.η v)=a.inv s (pt (cis (a.w s+e.sign*x))) := by
  intro e ε hε
  let δ := min ε (fullTurn/2)
  have hδ : 0<δ := lt_min hε (by unfold fullTurn; positivity)
  have hus := hclose.1
  have hSub : Icc u s⊆Icc u T := Icc_subset_Icc_right hsT.le
  have hEq : A.pos u=A.pos s := by rw [hPos (hSub ⟨le_rfl,hus.le⟩),hPos (hSub ⟨hus.le,le_rfl⟩),hclose.2.1]
  have hInj : InjOn A.pos (Ico u s) := by
    intro q hq r hr he
    apply hclose.2.2.1 hq hr
    rw [←hPos (hSub (Ico_subset_Icc_self hq)),←hPos (hSub (Ico_subset_Icc_self hr))]
    exact he
  obtain ⟨d,hd,hFlank⟩ := early_flank_of_localArc hus (hSub.trans hI) hA hEq hInj hArc ε hε
  obtain ⟨r,hr,hAngle⟩ := opening_charged_angles w v ρ z R b hR hz e δ hδ
  obtain ⟨t,ht,q,hq,htd,hqr,hqEq⟩ := hHit d hd r hr
  let o := PlaneTurn.before w v ρ z R b
  have hq₀ : q≠0 := by intro he; simp [Side.ray,he] at hq
  obtain ⟨x,hx,hxEq⟩ := hAngle q hq hqr
  have hF := opening_f_of_real_inv (show 0<o.z.im by dsimp [o,PlaneTurn.before]; linarith) hq₀ hqEq
  have hraw : (a.inward s).tip (t-s).toNNReal=cis (a.w s+e.sign*x) := by
    rw [←hF,hxEq,N21_2.cis_add,N21_2.cis_add,hw]
  have htClock : s+((t-s).toNNReal:ℝ)=t := by rw [Real.coe_toNNReal _ (sub_nonneg.2 ht.1.le)]; ring
  have hStep := (hg.2.2.2 s hsT.le).2.2.2 (t-s).toNNReal (by rw [htClock]; exact ht.2)
  have hPhysical : pt (a.η t)=a.inv s (pt (cis (a.w s+e.sign*x))) := by
    rw [←hraw, hStep.2.1,htClock]
  have hgs := N30_1PastGeometry.geometricTo_mono hg hsT.le
  have hC := closure_chart_circle hgs hclose
  have hxC : cis (a.w s+e.sign*x)∈circle := SectorSeparation.cis_mem_circle _
  obtain ⟨_,⟨q,hq,rfl⟩,he⟩ := hC ▸ mem_image_of_mem (a.inv s) (mem_image_of_mem pt hxC)
  have hyt : a.η q=a.η t := OnePoint.coe_injective (he.trans hPhysical.symm)
  have hqt : A.pos t=A.pos q := by rw [hPos ⟨hus.le.trans ht.1.le,ht.2⟩,hPos (hSub hq),hyt]
  have hqU := hFlank t ⟨ht.1,htd⟩ q hq hqt
  have hxTurn : x∈Ioo 0 fullTurn := ⟨hx.1,hx.2.trans_le ((min_le_right _ _).trans (by unfold fullTurn; linarith [Real.pi_pos]))⟩
  have hqNe : a.η q≠a.η s := by
    intro h
    have hi := closure_chart_injective hgs hclose
    have hcl (t : ℝ) : pt (cis t)∈closure disc := by
      rw [N20_0.closure_disc_eq_image]
      exact mem_image_of_mem _ (by rw [Metric.closure_ball _ one_ne_zero]; exact Metric.sphere_subset_closedBall (SectorSeparation.cis_mem_circle _))
    have hbase : a.inv s (pt (cis (a.w s)))=pt (a.η s) := ((hgs.2.2.2 s le_rfl).2.1).2
    have hCis := OnePoint.coe_injective (hi (hcl _) (hcl _) (he.symm.trans ((congrArg pt h).trans hbase.symm)))
    have hs : e.sign=1 ∨ e.sign=(-1) := by cases e <;> norm_num [Side.sign]
    rcases hs with hs|hs <;> have hE := SectorSeparation.eq_of_cis_eq hCis (by rw [hs]; unfold fullTurn at hxTurn; linarith [hxTurn.1,hxTurn.2]) (by rw [hs]; unfold fullTurn at hxTurn; linarith [hxTurn.1,hxTurn.2]) <;> rw [hs] at hE <;> linarith [hxTurn.1]
  have hqL : u<q := lt_of_le_of_ne hq.1 (fun h=>hqNe (by rw [←h,hclose.2.1]))
  have hqR : q<s := lt_of_le_of_ne hq.2 (fun h=>hqNe (by rw [h]))
  exact ⟨q,⟨hqL,lt_min hqR hqU⟩,x,⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩,he⟩

end IGBlueprint.Lib.N28_2
