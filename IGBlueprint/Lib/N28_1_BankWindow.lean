import IGBlueprint.Lib.N28_1_BankCover

/-! Propagate the original bank through an actual short relative
radial window with simple global trace, including the first window
whose starting force gap is zero. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1BankWindow
open N23_1 RadSew N28_1BankState N28_1RightContacts N28_1BankSew
open N28_1BankTraversal N28_1BankCover

theorem bank_step_of_small_window {W g : Angle} {s t : ℝ≥0} {pole y T : ℝ} {k : ℤ}
    (h : BankState W g s) (hW : Continuous W)
    (hg : ∀ r≤ s+t,diskGenerated W r) (hI : InjOn (radialTip W) (Icc 0 (s+t)))
    (ht : 0<t) (htT : (t:ℝ)<T)
    (hgeom : RadialWindowGeometry (shiftW W s) pole y (g s) T)
    (hread : RadialWindowForceRead (shiftW W s) (shiftW g s) T)
    (hc : ContinuousOn (radialTip (shiftW W s)) {r : ℝ≥0 | (r:ℝ)≤T})
    (hy : y∈Icc (π/2) (3*π/2)) (hpole : pole=W s+y+2*π*k)
    (hgap : g s∈Icc (0:ℝ) (2*π)) (hendgap : g (s+t)∈Ioo (0:ℝ) (2*π))
    (htsmall : (t:ℝ)≤(1/100:ℝ)^2)
    (hosc : ∀ r≤t,|W (s+r)-W s|≤1/100)
    (hmotion : |W (s+t)+g (s+t)-(W s+g s)|<π/2) : BankState W g (s+t) := by
  obtain ⟨l,b,x,c,hl,hb,hm,hj,hr,hrest,hcm,hcOld⟩ := h
  let U := shiftW W s
  let L := radialCoverTip U
  let f := W s+g s
  let f' := W (s+t)+g (s+t)
  have hUc := continuous_shiftW hW s
  have hU0 : U 0=W s := by simp [U,shiftW]
  have hUt : U t=W (s+t) := rfl
  have hU0' : shiftW W s 0=W s := hU0
  have hUt' : shiftW W s t=W (s+t) := rfl
  have hgen (r : ℝ≥0) (h : r≤t) : diskGenerated U r := hgeom.1 r ((NNReal.coe_le_coe.2 h).trans htT.le)
  have hc' : ContinuousOn (radialTip U) (Iic t) := hc.mono (fun r h=>(NNReal.coe_le_coe.2 h).trans htT.le)
  have hc'' : ContinuousOn (radialTip U) (Icc 0 t) := hc'.mono Icc_subset_Iic_self
  have hi : InjOn (radialTip U) (Icc 0 t) := hgeom.2.1.mono (fun r h=>(NNReal.coe_le_coe.2 h.2).trans htT.le)
  have hosc' (r : ℝ≥0) (h : r≤t) : |U r-U 0|≤1/100 := by simpa [U,shiftW] using hosc r h
  have hL := continuousOn_radialCoverTip_short hUc hgen hc' (κ:=1/100) (by norm_num) (by norm_num) htsmall hosc'
  have hcap (r : ℝ≥0) (h : r≤t) : |(L r).re-W s|<π/4 := by
    have hsmall := radialCoverTip_small hUc (hgen r h) (κ:=1/100) (by norm_num) (by norm_num)
      ((NNReal.coe_le_coe.2 h).trans htsmall) (fun a ha=>hosc' a (ha.trans h))
    have h' := (Complex.abs_re_le_norm (L r-(U 0:ℂ))).trans hsmall
    rw [Complex.sub_re,Complex.ofReal_re,hU0] at h'
    linarith [Real.pi_gt_three]
  have hphys (r : ℝ≥0) (h : r≤t) : dist (radialTip U r) (cis (W s))<1/2 := by
    rw [←hU0]
    apply radialTip_small_cap (hgen r h) (by norm_num)
    · exact ((NNReal.coe_le_coe.2 h).trans htsmall).trans_lt (by norm_num)
    · intro a ha
      rw [dist_eq_norm]
      exact (N20_1T.norm_cis_sub_le _ _).trans ((hosc' a.toNNReal ((Real.toNNReal_le_iff_le_coe.2 ha.2).trans h)).trans (by norm_num))
  have hnear : ∀ z∈D,‖radialInv U t z-z‖≤20*(1/100) :=
    N29_1.radialInv_near_of_osc hUc (by norm_num) (by norm_num) htsmall
      (fun a ha=>hosc' a.toNNReal (Real.toNNReal_le_iff_le_coe.2 ha.2))
  have hε : (20*(1/100):ℝ)≤1/4 := by norm_num
  have hEnd : 0<(L t).im := short_window_end_interior (g:=shiftW g s) (k:=k)
    hUc ht htT (by simpa [shiftW] using hgeom) hread hy (by rw [hU0];exact hpole)
    (by simpa [shiftW] using hgap) hendgap hc'' (by rw [hU0];exact hcap) (by rw [hU0];exact hphys)
  obtain ⟨hcontacts,horder⟩ := contacts_right_of_simple hW hg htT hgeom hy hpole hgap hcap hI hrest
  obtain ⟨τ,hτt,hτc,hlast⟩ := exists_last_circle_contact hUc hgen hc''
  have hτreal := cover_real_of_radial_circle hUc (hgen τ hτt) hτc
  have hτlt : τ<t := lt_of_le_of_ne hτt (fun h=>hEnd.ne' (h ▸ hτreal))
  have hTail (r : ℝ≥0) (h : r∈Ioc τ t) : 0<(L r).im := by
    have hn := radialCoverTip_im_nonneg hUc (hgen r h.2)
    refine lt_of_le_of_ne hn ?_
    intro he
    have hcircle : radialTip U r∈circle := by
      rw [radialTip_eq_cis_of_cover_real hUc (hgen r h.2) he.symm]
      exact mem_sphere_zero_iff_norm.2 (norm_cis _)
    exact (not_le_of_gt h.1) (hlast r h.2 hcircle)
  let a := if τ=0 then f else (L τ).re
  have hleft : W s≤f := by dsimp [f];linarith [hgap.1]
  have hfa : f≤a := by
    by_cases hz : τ=0
    · simp [a,hz]
    · rw [show a=(L τ).re from if_neg hz];exact ((hcontacts τ ⟨bot_lt_iff_ne_bot.2 hz,hτt⟩ hτreal).1).1.le
  have hab : a<b := by
    by_cases hz : τ=0
    · simpa [a,hz,f] using hb.1
    · rw [show a=(L τ).re from if_neg hz];exact ((hcontacts τ ⟨bot_lt_iff_ne_bot.2 hz,hτt⟩ hτreal).1).2
  have hright (hp : 0<τ) : W s<(L τ).re := hleft.trans_lt ((hcontacts τ ⟨hp,hτt⟩ hτreal).1).1
  have hreal (r : ℝ≥0) (h : r≤t) (hre : (L r).im=0) : W s≤(L r).re := by
    rcases eq_or_lt_of_le (zero_le (a:=r)) with h0|hp
    · rw [←h0,show L 0=(U 0:ℂ) from radialCoverTip_zero hUc (hgen 0 zero_le),Complex.ofReal_re,hU0]
    · exact hleft.trans ((hcontacts r ⟨hp,h⟩ hre).1).1.le
  have hrealτ (r : ℝ≥0) (h : r≤τ) (hre : (L r).im=0) : (L r).re∈Icc (W s) (L τ).re := by
    refine ⟨hreal r (h.trans hτt) hre,?_⟩
    rcases eq_or_lt_of_le h with he|he
    · rw [he]
    · exact (horder τ ⟨(bot_le).trans_lt he,hτt⟩ hτreal r he hre).le
  have hpread := hread t τ htT hτt hτc hlast
  replace hpread : radialInv U t (cis f')=(if τ=0 then cis f else radialTip U τ) := by
    simpa only [U,f,f',shiftW,add_zero] using hpread
  have hread' : radialInv U t (cis f')=cis a := by
    by_cases hz : τ=0
    · simpa [a,hz] using hpread
    · rw [if_neg hz,radialTip_eq_cis_of_cover_real hUc (hgen τ hτt) hτreal] at hpread
      simpa [a,hz] using hpread
  have hsep : |f'-a|<π := by
    by_cases hz : τ=0
    · simpa [a,hz,f,f'] using hmotion.trans (by linarith [Real.pi_pos] : π/2<π)
    · have hgap' : |f-a|<π/4 := by
        rw [abs_of_nonpos (sub_nonpos.2 hfa)]
        have hcap' := (abs_lt.1 (hcap τ hτt)).2
        rw [show a=(L τ).re from if_neg hz]
        linarith
      calc
        |f'-a|=|(f'-f)+(f-a)| := by ring_nf
        _≤|f'-f|+|f-a| := abs_add_le ..
        _<π := by linarith [hmotion,hgap',Real.pi_pos]
  have hforce := radialCoverInv_real_read hUc (hgen t le_rfl) hε hnear hread' hsep
  have hCover := actual_bank_cover hUc hgen ht hτlt hc'' (hL.mono Icc_subset_Iic_self) hi
    (by rw [hU0'];exact hcap) hτreal (by rw [hU0'];exact hright) (by rw [hU0'];exact hrealτ)
    hTail (fun r hr=>by rw [hU0'];exact hphys r (hr.trans hτt)) (by rw [hU0'];exact hleft) hfa
    (by rw [hU0'];exact hab.trans_le hb.2) rfl hε hnear
  have hf' : f'∈Ioo (U t) (U t+2*π) := by rw [hUt];dsimp [f'];constructor <;> linarith [hendgap.1,hendgap.2]
  obtain ⟨hRoute,q,hq,hqEnd,hR,hM,hImg⟩ := traversal_of_cover hUc hgen hτt
    (hL.mono Icc_subset_Iic_self) (by rw [hU0'];exact hcap) (by rw [hU0'];exact hleft) hfa
    (by rw [hU0'];exact hab.trans_le hb.2) hf' rfl hTail hEnd (by rw [hU0'];exact hreal) hforce hCover.1 hCover.2
  exact bank_step_of_route hW hg hgen hgap hendgap hl hb hm hj hr hrest hcm hcOld hτt hτc hlast rfl
    (fun r hr h=> (hcontacts r hr h).1) horder (by simpa [hUt'] using hq.2.le) hq.1
    (by simpa [hU0',hUt'] using hRoute) (by simpa [hUt'] using hCover.1)
    (by simpa [hU0'] using hR) hM (by simpa [hU0'] using hImg) (by simpa only [f',a,f,Complex.ofReal_add] using hforce) (by simpa [hU0'] using hqEnd)

end IGBlueprint.Lib.N28_1BankWindow
