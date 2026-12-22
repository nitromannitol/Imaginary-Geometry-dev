import IGBlueprint.Lib.N24_3NormalizedLogContinuity

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3

/-- Locally uniform convergence of nonvanishing phases determines
the real logarithm branch on a connected compact collar once its
value converges at one fixed interior access. This works for
nonzero absolute winding as well as for normalized logs at zero. -/
theorem anchored_log_moving_limit {K : Set ℂ} (hK : IsCompact K)
    (hKconn : IsPreconnected K) {w : ℂ} (hw : w∈K)
    {E : ℕ→ℂ→ℂ} {E₀ : ℂ→ℂ} {L : ℕ→ℂ→ℂ} {L₀ : ℂ→ℂ}
    (hL : ∀ n,ContinuousOn (L n) K) (hL₀ : ContinuousOn L₀ K)
    (hExp : ∀ n z,z∈K→ Complex.exp (L n z)=E n z)
    (hExp₀ : ∀ z∈K,Complex.exp (L₀ z)=E₀ z)
    (hlim : TendstoUniformlyOn E E₀ atTop K)
    (hanchor : Tendsto (fun n=>L n w) atTop (𝓝 (L₀ w)))
    {z : ℕ→ℂ} {z₀ : ℂ} (hz : ∀ᶠ n in atTop,z n∈K) (hz₀ : z₀∈K)
    (hzlim : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n=>L n (z n)) atTop (𝓝 (L₀ z₀)) := by
  have hE₀c : ContinuousOn E₀ K := (Complex.continuous_exp.comp_continuousOn hL₀).congr
    (fun z hz=>(hExp₀ z hz).symm)
  have hEc (n : ℕ) : ContinuousOn (E n) K := (Complex.continuous_exp.comp_continuousOn (hL n)).congr
    (fun z hz=>(hExp n z hz).symm)
  have hn (z : ℂ) (hz : z∈K) : E₀ z≠0 := by rw [←hExp₀ z hz];exact Complex.exp_ne_zero _
  obtain ⟨c,hc,hcB⟩ := hK.exists_forall_le' (continuous_norm.comp_continuousOn hE₀c)
    (fun z hz=>norm_pos_iff.2 (hn z hz))
  have hclose : ∀ᶠ n in atTop,∀ z∈K,E n z/E₀ z∈Complex.slitPlane := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hlim) (c/2) (half_pos hc)] with n h z hz
    have hb := h z hz
    rw [dist_eq_norm,norm_sub_rev] at hb
    have hnear : ‖E n z/E₀ z-1‖<1 := by
      rw [show E n z/E₀ z-1=(E n z-E₀ z)/E₀ z by field_simp [hn z hz],
        norm_div,div_lt_iff₀ (norm_pos_iff.2 (hn z hz)),one_mul]
      exact hb.trans ((half_lt_self hc).trans_le (hcB z hz))
    apply Complex.mem_slitPlane_iff.2
    left
    have hreal := Complex.abs_re_le_norm (E n z/E₀ z-1)
    rw [Complex.sub_re,Complex.one_re] at hreal
    linarith [(abs_lt.1 (hreal.trans_lt hnear)).1]
  let R (n : ℕ) (v : ℂ) := Complex.log (E n v/E₀ v)
  let shift (n : ℕ) := L n w-L₀ w-R n w
  have heq : ∀ᶠ n in atTop,∀ v∈K,L n v=L₀ v+R n v+shift n := by
    filter_upwards [hclose] with n hSlit
    let G (v : ℂ) := L₀ v+R n v+shift n
    have hGc : ContinuousOn G K :=
      (hL₀.add (((hEc n).div hE₀c hn).clog hSlit)).add continuousOn_const
    have hRexp (v : ℂ) (hv : v∈K) : Complex.exp (R n v)=E n v/E₀ v :=
      Complex.exp_log (Complex.slitPlane_ne_zero (hSlit v hv))
    have hshift : Complex.exp (shift n)=1 := by
      dsimp [shift]
      rw [Complex.exp_sub,Complex.exp_sub,hExp n w hw,hExp₀ w hw,hRexp w hw]
      exact div_self (Complex.slitPlane_ne_zero (hSlit w hw))
    have hGe (v : ℂ) (hv : v∈K) : Complex.exp (G v)=Complex.exp (L n v) := by
      dsimp [G]
      rw [Complex.exp_add,Complex.exp_add,hExp₀ v hv,hRexp v hv,hshift,mul_one,hExp n v hv]
      field_simp [hn v hv]
    have hGw : G w=L n w := by dsimp [G,shift];ring
    haveI : PreconnectedSpace K := Subtype.preconnectedSpace (s:=K) hKconn
    have h := Complex.isCoveringMap_exp.eq_of_comp_eq hGc.domRestrict (hL n).domRestrict
      (funext fun v=>Subtype.ext (hGe v v.2)) ⟨w,hw⟩ hGw
    exact fun v hv=>(congrFun h ⟨v,hv⟩).symm
  have hlogone : ContinuousAt Complex.log (1:ℂ) := continuousAt_clog Complex.one_mem_slitPlane
  have hRlim {v : ℕ→ℂ} {v₀ : ℂ} (hv : ∀ᶠ n in atTop,v n∈K) (hv₀ : v₀∈K)
      (hvv : Tendsto v atTop (𝓝 v₀)) : Tendsto (fun n=>R n (v n)) atTop (𝓝 0) := by
    have hv' := tendsto_nhdsWithin_iff.2 ⟨hvv,hv⟩
    have hEm := hlim.tendsto_comp (hE₀c v₀ hv₀) hv'
    have hh := hEm.div ((hE₀c v₀ hv₀).tendsto.comp hv') (hn v₀ hv₀)
    rw [div_self (hn v₀ hv₀)] at hh
    simpa only [R,Complex.log_one,Function.comp_def,Pi.div_def] using hlogone.tendsto.comp hh
  have hshiftlim : Tendsto shift atTop (𝓝 0) := by
    simpa [shift] using (hanchor.sub_const (L₀ w)).sub
      (hRlim (Eventually.of_forall fun _=>hw) hw tendsto_const_nhds)
  have hL₀lim := (hL₀ z₀ hz₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hzlim,hz⟩)
  have h := (hL₀lim.add (hRlim hz hz₀ hzlim)).add hshiftlim
  simp only [add_zero] at h
  exact h.congr' (by filter_upwards [heq,hz] with n hn hz;exact (hn _ hz).symm)

end IGBlueprint.Lib.N24_3
