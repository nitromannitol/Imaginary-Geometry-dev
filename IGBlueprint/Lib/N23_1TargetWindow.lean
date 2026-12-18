import IGBlueprint.Lib.N23_1ChartEvent
import IGBlueprint.Lib.RadWinC

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1

open IGBlueprint IGBlueprint.Lib SW WinDet ChartProc ChartInst

/-- The canonical Cayley coordinate of a boundary target is real. -/
theorem im_mob_eq_zero {A C : ℝ} {p z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ = 1) : (mob A C p z).im = 0 := by
  unfold mob
  rw [Complex.add_im,Complex.ofReal_im,add_zero,Complex.im_ofReal_mul,Complex.div_im]
  have h : (Complex.I * (p + z)).im * (p - z).re - (Complex.I * (p + z)).re * (p - z).im =
      Complex.normSq p - Complex.normSq z := by
    simp only [Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.normSq_apply]
    ring
  rw [← sub_div,h]
  simp only [← Complex.sq_norm,hp,hz,sub_self,zero_div,mul_zero]

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ}
  {p : Prm} {w g : ℝ≥0 → Ω → ℝ}

/-- The initially chosen boundary target in the actual canonical
chordal coordinates. -/
def targetCoord (p : Prm) (w g : ℝ≥0 → Ω → ℝ) (Z : Ω → ℂ) (ω : Ω) : ℝ :=
  (mob (a0F p w g ω) (Ct p (a0F p w g) w 0 ω) (cis p.x) (Z ω)).re

theorem measurable_targetCoord (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgm : StronglyAdapted 𝓗 g) (hε : 0 < p.ε) (hεπ : p.ε < π)
    {Z : Ω → ℂ} (hZ : Measurable[𝓗 0] Z) :
    Measurable[𝓗 0] (targetCoord p w g Z) := by
  have ha := measurable_a0F (p := p) hwm hgm
  have hC := measurable_Ct hwm hwc ha hε hεπ 0
  unfold targetCoord mob
  exact Complex.measurable_re.comp
    (((Complex.measurable_ofReal.comp ha).mul
      ((measurable_const.mul (measurable_const.add hZ)).div (measurable_const.sub hZ))).add
      (Complex.measurable_ofReal.comp hC))

/-- Clear canonical chart data determine a deterministic radial/chordal
window, with its initial driving point normalized to zero. -/
theorem canonical_window {ω : Ω}
    (hc : Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (ha : 0 < a0F p w g ω) {T : ℝ} (hT : 0 < T)
    (hy : ∀ r ∈ Icc 0 T, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4*p.ε) (2*π-4*p.ε)) :
    let W : Angle := fun t => w t ω
    let f := rp w ω
    let y := y0 p w ω
    let A0 := a0F p w g ω
    let A := Ap A0 p.ε y f
    let C := Cp A0 p.ε y f
    let u := up A0 p.ε y f
    let θ := θp p.x p.ε y f
    IsWindow W T θ A C u ∧ chordDriver A C θ W u T 0 = 0 ∧
      chordDriver A C θ W u T = chD A0 p.ε y f T ∧ θ 0 = p.x ∧
      ∀ r ∈ Icc 0 T, zc θ W r = Zp p.ε y f r := by
  let W : Angle := fun t => w t ω
  let f := rp w ω
  let y := y0 p w ω
  let A0 := a0F p w g ω
  let A := Ap A0 p.ε y f
  let C := Cp A0 p.ε y f
  let u := up A0 p.ε y f
  let θ := θp p.x p.ε y f
  have hf : Continuous f := hc.comp continuous_real_toNNReal
  have hk : p.x - f 0 - y = 2*π*p.k := by
    dsimp [f,y,rp,y0]
    rw [Real.toNNReal_zero]; ring
  have hwf : ∀ r, 0 ≤ r → f r = W r.toNNReal := fun _ _ => rfl
  have hin : ∀ r ∈ Icc 0 T, Yp p.ε y f r ∈ Icc p.ε (2*π-p.ε) := fun r hr =>
    ⟨by linarith [(hy r hr).1],by linarith [(hy r hr).2]⟩
  have hwin : IsWindow W T θ A C u := isWindow_of_inside hc hf hwf hk hε hεπ ha hT.le hin
  have hzEq : ∀ r ∈ Icc 0 T, zc θ W r = Zp p.ε y f r :=
    fun r hr => zc_eq_of_inside hwf hk hr.1 (hin r hr)
  have h0 : chordDriver A C θ W u T 0 = 0 := by
    rw [hwin.chordDriver_zero,wch,hzEq 0 ⟨le_rfl,hT.le⟩]
    change Ap A0 p.ε y f 0 * _ + Cp A0 p.ε y f 0 = _
    rw [Ap_zero,Cp_zero]; ring
  have hcd : chordDriver A C θ W u T = chD A0 p.ε y f T := by
    funext v
    have hmem : max 0 (min T (invClock u T v)) ∈ Icc (0 : ℝ) T :=
      ⟨le_max_left _ _,max_le hT.le (min_le_left _ _)⟩
    rw [chordDriver,wch,hzEq _ hmem,chD]
  have hθ0 : θ 0 = p.x := θp_zero hf hε hεπ
  exact ⟨hwin,h0,hcd,hθ0,hzEq⟩

/-- If a canonical chordal window avoids its real target, its actual
radial trace avoids the corresponding original boundary point over
the full smaller radial capacity interval. -/
theorem radial_avoids_of_canon {ω : Ω} {Z : Ω → ℂ}
    (hc : Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (ha : 0 < a0F p w g ω) {cap : ℝ≥0} {T : ℝ} (hT : 0 < T) (hTc : T < cap)
    (hy : ∀ r ∈ Icc 0 T, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4*p.ε) (2*π-4*p.ε))
    (hz : Z ω ∈ circle) (hzp : Z ω ≠ cis p.x) (hz0 : Z ω ≠ cis (w 0 ω))
    (hCanon : CanonWPolarity p cap (a0F p w g) w (targetCoord p w g Z) ω) :
    ∀ r : ℝ≥0, (r : ℝ) ≤ T → diskGenerated (fun t => w t ω) r ∧ radialTip (fun t => w t ω) r ≠ Z ω := by
  let W : Angle := fun t => w t ω
  let f := rp w ω
  let y := y0 p w ω
  let A0 := a0F p w g ω
  let A := Ap A0 p.ε y f
  let C := Cp A0 p.ε y f
  let u := up A0 p.ε y f
  let θ := θp p.x p.ε y f
  obtain ⟨hwin,h0,hcd,hθ0,hzEq⟩ := canonical_window hc hε hεπ ha hT hy
  change IsWindow W T θ A C u at hwin
  change chordDriver A C θ W u T 0 = 0 at h0
  change chordDriver A C θ W u T = chD A0 p.ε y f T at hcd
  change θ 0 = p.x at hθ0
  change ∀ r ∈ Icc 0 T, zc θ W r = Zp p.ε y f r at hzEq
  have hp0 : cis p.x ≠ 0 := Complex.exp_ne_zero _
  have hsep : Real.sin ((p.x-W 0)/2) ≠ 0 := by
    have h := hwin.sep 0 ⟨le_rfl,hT.le⟩
    rwa [hθ0,Real.toNNReal_zero] at h
  have hstart : mob A0 (C 0) (cis p.x) (cis (W 0)) = 0 := by
    rw [mob_eq,cay_cis hsep]
    have hzz := hzEq 0 ⟨le_rfl,hT.le⟩
    rw [zc,hθ0,Real.toNNReal_zero] at hzz
    rw [hzz]
    change (A0 : ℂ)*(Zp p.ε y f 0 : ℂ) + (Cp A0 p.ε y f 0 : ℂ) = 0
    rw [Cp_zero]
    push_cast
    ring
  have hreal : (targetCoord p w g Z ω : ℂ) = mob A0 (C 0) (cis p.x) (Z ω) := by
    apply Complex.ext
    · rfl
    · exact (im_mob_eq_zero (SW.norm_cis' p.x)
        (mem_sphere_zero_iff_norm.1 hz)).symm
  have hY0 : targetCoord p w g Z ω ≠ 0 := by
    intro hy0
    rw [hy0,Complex.ofReal_zero] at hreal
    have hm := hreal.symm.trans hstart.symm
    apply hz0
    have he := congrArg (mobInv A0 (C 0) (cis p.x)) hm
    rwa [mobInv_mob ha.ne' hp0 (sub_ne_zero.2 hzp.symm),
      mobInv_mob ha.ne' hp0 (cis_sub_ne hsep)] at he
  obtain ⟨η,hη,hηc,hpol⟩ := hCanon hY0 T hT.le hTc hy
  rw [← hcd] at hη
  intro r hr
  refine ⟨hwin.diskGenerated_of_window h0 hη hηc hT hr,?_⟩
  intro he
  have hv : u r ∈ Icc 0 (u T) := clock_mem hT.le hwin.strictMonoOn_u hwin.u_zero ⟨r.coe_nonneg,hr⟩
  have htip := hwin.radialTip_eq h0 hη hηc hr
  rw [hθ0,show A 0 = A0 from Ap_zero] at htip
  change radialTip (fun t => w t ω) r = _ at htip
  have him := hwin.trace_mem_Hbar h0 hη hηc hv
  have hqI : ((η (u r) - C 0)/A0+Complex.I) ≠ 0 := by
    intro hh
    have hh' := congrArg Complex.im hh
    rw [Complex.add_im,im_q,Complex.I_im,Complex.zero_im] at hh'
    have hn : 0 ≤ (η (u r)).im/A0 := div_nonneg him ha.le
    linarith
  have hread : η (u r) = (targetCoord p w g Z ω : ℂ) := by
    rw [← mob_mobInv ha.ne' hp0 hqI,← htip,he,hreal]
  exact hpol _ hv hread

end IGBlueprint.Lib.N23_1
