import IGBlueprint.Lib.N24_3JointArgument
import InteractingSLE.Foundations.Loewner.HullKernel

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint InteractingSLE

/-- The normalized analytic logarithm is continuous in a uniformly
convergent nonvanishing family on a closed centered disk. The
principal logarithm is applied only to the ratio near one, so the
absolute integer branch is retained at zero. -/
theorem normalized_log_moving_limit {F : ℕ→ℂ→ℂ} {F₀ : ℂ→ℂ}
    {L : ℕ→ℂ→ℂ} {L₀ : ℂ→ℂ} {r : ℝ} (hr : 0< r)
    (hL : ∀ n,ContinuousOn (L n) (closedBall 0 r))
    (hL₀ : ContinuousOn L₀ (closedBall 0 r))
    (hLz : ∀ n,L n 0=0) (hL₀z : L₀ 0=0)
    (hExp : ∀ n z,z∈closedBall 0 r→ Complex.exp (L n z)=F n z)
    (hExp₀ : ∀ z∈closedBall 0 r,Complex.exp (L₀ z)=F₀ z)
    (hlim : TendstoUniformlyOn F F₀ atTop (closedBall 0 r))
    {w : ℕ→ℂ} {w₀ : ℂ} (hw : ∀ᶠ n in atTop,w n∈closedBall 0 r)
    (hw₀ : w₀∈closedBall 0 r) (hwlim : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun n=>L n (w n)) atTop (𝓝 (L₀ w₀)) := by
  let K := closedBall (0:ℂ) r
  have hF₀c : ContinuousOn F₀ K := (Complex.continuous_exp.comp_continuousOn hL₀).congr
    (fun z hz=>(hExp₀ z hz).symm)
  have hFc (n : ℕ) : ContinuousOn (F n) K := (Complex.continuous_exp.comp_continuousOn (hL n)).congr
    (fun z hz=>(hExp n z hz).symm)
  have hn (z : ℂ) (hz : z∈K) : F₀ z≠0 := by rw [←hExp₀ z hz];exact Complex.exp_ne_zero _
  obtain ⟨c,hc,hcB⟩ := (isCompact_closedBall (0:ℂ) r).exists_forall_le'
    (continuous_norm.comp_continuousOn hF₀c) (fun z hz=>norm_pos_iff.2 (hn z hz))
  have hclose : ∀ᶠ n in atTop,∀ z∈K,F n z/F₀ z∈Complex.slitPlane := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hlim) (c/2) (half_pos hc)] with n hn' z hz
    have hb := hn' z hz
    rw [dist_eq_norm,norm_sub_rev] at hb
    have hnear : ‖F n z/F₀ z-1‖<1 := by
      rw [show F n z/F₀ z-1=(F n z-F₀ z)/F₀ z by field_simp [hn z hz],
        norm_div,div_lt_iff₀ (norm_pos_iff.2 (hn z hz)),one_mul]
      exact hb.trans ((half_lt_self hc).trans_le (hcB z hz))
    apply Complex.mem_slitPlane_iff.2
    left
    have hreal := Complex.abs_re_le_norm (F n z/F₀ z-1)
    rw [Complex.sub_re,Complex.one_re] at hreal
    have hlt := abs_lt.1 (hreal.trans_lt hnear)
    linarith [hlt.1]
  have hEq : ∀ᶠ n in atTop,∀ z∈K,L n z=L₀ z+Complex.log (F n z/F₀ z) := by
    filter_upwards [hclose] with n hSlit
    let G (z : ℂ) := L₀ z+Complex.log (F n z/F₀ z)
    have hGc : ContinuousOn G K := hL₀.add (((hFc n).div hF₀c hn).clog hSlit)
    have hGe (z : ℂ) (hz : z∈K) : Complex.exp (G z)=Complex.exp (L n z) := by
      dsimp [G]
      rw [Complex.exp_add,hExp₀ z hz,Complex.exp_log (Complex.slitPlane_ne_zero (hSlit z hz)),
        hExp n z hz]
      field_simp [hn z hz]
    have h0 : (0:ℂ)∈K := mem_closedBall_self hr.le
    have hzero : G 0=L n 0 := by
      dsimp [G];rw [←hExp n 0 h0,←hExp₀ 0 h0,hLz,hL₀z]
      simp
    haveI : PreconnectedSpace K := Subtype.preconnectedSpace (s:=K)
      (convex_closedBall (0:ℂ) r).isPreconnected
    have he : (fun z : K=>G z)=(fun z : K=>L n z) :=
      Complex.isCoveringMap_exp.eq_of_comp_eq hGc.domRestrict (hL n).domRestrict
        (funext fun z=>Subtype.ext (hGe z z.2)) ⟨0,h0⟩ hzero
    exact fun z hz=>(congrFun he ⟨z,hz⟩).symm
  have hwlim' : Tendsto w atTop (𝓝[K] w₀) := tendsto_nhdsWithin_iff.2
    ⟨hwlim,hw⟩
  have hFmov := hlim.tendsto_comp (hF₀c w₀ hw₀) hwlim'
  have hF₀mov := (hF₀c w₀ hw₀).tendsto.comp hwlim'
  have hRatio : Tendsto (fun n=>F n (w n)/F₀ (w n)) atTop (𝓝 (1:ℂ)) := by
    simpa only [div_self (hn w₀ hw₀),Pi.div_def,Function.comp_def] using hFmov.div hF₀mov (hn w₀ hw₀)
  have hLog := (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp hRatio
  have hsum := ((hL₀ w₀ hw₀).tendsto.comp hwlim').add hLog
  simp only [Complex.log_one,add_zero] at hsum
  exact hsum.congr' ((hEq.and hw).mono fun n hn=>(hn.1 (w n) hn.2).symm)

end IGBlueprint.Lib.N24_3
