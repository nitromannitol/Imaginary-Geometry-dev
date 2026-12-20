import IGBlueprint.Lib.N23_1ChartEvent
import IGBlueprint.Lib.N23_1TargetWindow

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib ChartInst ChartPath ChartProc WinDet SW GapPath

/-- The actual short radial arc is simple. Its circle contacts,
read in the original chordal coordinate, have the same strict
one-sided record order as the canonical chordal trace. -/
theorem radial_contact_of_window {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ}
    (hw : IsWindow W T θ A C u) (hc0 : chordDriver A C θ W u T 0 = 0)
    {η : ℝ → ℂ} (hη : InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ W u T) (u T) η)
    (hηc : ContinuousOn η (Icc 0 (u T))) {s : Side} {x : ℝ}
    (hcontact : WinHyp.ContactOrder s x η (u T)) (hT : 0 < T) :
    (∀ r : ℝ≥0, (r : ℝ) ≤ T → diskGenerated W r) ∧
    InjOn (radialTip W) {r : ℝ≥0 | (r : ℝ) ≤ T} ∧
    (∀ r : ℝ≥0, (r : ℝ) ≤ T → radialTip W r ≠ cis (θ 0)) ∧
    ∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ T → radialTip W r ∈ circle →
      s.sign*x < s.sign*(mob (A 0) (C 0) (cis (θ 0)) (radialTip W r)).re ∧
      ∀ v : ℝ≥0, v < r → radialTip W v ∈ circle →
        s.sign*(mob (A 0) (C 0) (cis (θ 0)) (radialTip W v)).re <
          s.sign*(mob (A 0) (C 0) (cis (θ 0)) (radialTip W r)).re := by
  let M : ℂ → ℂ := mob (A 0) (C 0) (cis (θ 0))
  have hmem (r : ℝ≥0) (hr : (r : ℝ) ≤ T) : u r ∈ Icc 0 (u T) :=
    hw.u_mem ⟨r.coe_nonneg,hr⟩
  have hread (r : ℝ≥0) (hr : (r : ℝ) ≤ T) : M (radialTip W r) = η (u r) := by
    dsimp [M]
    rw [hw.radialTip_eq hc0 hη hηc hr]
    exact hw.mob0_mobInv0 hc0 hη hηc (hw.trace_mem_Hbar hc0 hη hηc (hmem r hr))
  refine ⟨fun r hr => hw.diskGenerated_of_window hc0 hη hηc hT hr,?_,?_,?_⟩
  · intro r hr v hv he
    have hηeq := (hread r hr).symm.trans ((congrArg M he).trans (hread v hv))
    have hclock := hcontact.1 (hmem r hr) (hmem v hv) hηeq
    exact NNReal.coe_injective (hw.strictMonoOn_u.injOn ⟨r.coe_nonneg,hr⟩ ⟨v.coe_nonneg,hv⟩ hclock)
  · intro r hr h
    rw [hw.radialTip_eq hc0 hη hηc hr] at h
    have hA := hw.A0_pos hc0
    have hq : (η (u r) - C 0) / A 0 + Complex.I ≠ 0 := by
      intro hzero
      have hh := congrArg Complex.im hzero
      rw [Complex.add_im,im_q,Complex.I_im,Complex.zero_im] at hh
      have hnonneg : 0 ≤ (η (u r)).im := hw.trace_mem_Hbar hc0 hη hηc (hmem r hr)
      linarith [div_nonneg hnonneg hA.le]
    unfold mobInv at h
    have he : ((η (u r) - C 0) / A 0 - Complex.I) / ((η (u r) - C 0) / A 0 + Complex.I) = 1 := by
      apply mul_left_cancel₀ (cis_ne_zero (θ 0))
      rwa [mul_one]
    rw [div_eq_iff hq,one_mul] at he
    have hi := congrArg Complex.im he
    simp only [Complex.sub_im,Complex.add_im,Complex.I_im] at hi
    linarith
  · intro r hr0 hr hrc
    have hclock : 0 < u r := by
      have h := hw.strictMonoOn_u ⟨le_rfl,hT.le⟩ ⟨r.coe_nonneg,hr⟩ (by exact_mod_cast hr0)
      rwa [hw.u_zero] at h
    have him : (η (u r)).im = 0 := by
      rw [← hread r hr]
      exact im_mob_eq_zero (SW.norm_cis' _) (mem_sphere_zero_iff_norm.1 hrc)
    obtain ⟨hforce,hrecord⟩ := hcontact.2 (u r) ⟨hclock,(hmem r hr).2⟩ him
    refine ⟨by change s.sign*x < s.sign*(M (radialTip W r)).re; rwa [hread r hr],fun v hvr hvc => ?_⟩
    have hvT : (v : ℝ) ≤ T := (NNReal.coe_le_coe.2 hvr.le).trans hr
    have hvlt := hw.strictMonoOn_u ⟨v.coe_nonneg,hvT⟩ ⟨r.coe_nonneg,hr⟩
      (NNReal.coe_lt_coe.2 hvr)
    have hvim : (η (u v)).im = 0 := by
      rw [← hread v hvT]
      exact im_mob_eq_zero (SW.norm_cis' _) (mem_sphere_zero_iff_norm.1 hvc)
    change s.sign*(M (radialTip W v)).re < s.sign*(M (radialTip W r)).re
    rw [hread v hvT,hread r hr]
    exact hrecord (u v) ⟨(hmem v hvT).1,hvlt⟩ hvim

/-- The record order in an actual radial window, in an unscaled
Cayley coordinate from its initial pole. -/
def RadialWindowGeometry (W : Angle) (pole y gap T : ℝ) : Prop :=
  (∀ r : ℝ≥0, (r : ℝ) ≤ T → diskGenerated W r) ∧
  InjOn (radialTip W) {r : ℝ≥0 | (r : ℝ) ≤ T} ∧
  (∀ r : ℝ≥0, (r : ℝ) ≤ T → radialTip W r ≠ cis pole) ∧
  ∃ s : Side, 0 < s.sign*Real.sin ((y-gap)/2) ∧
    ∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ T → radialTip W r ∈ circle →
      s.sign*Real.cot ((y-gap)/2) < s.sign*(cay (cis pole) (radialTip W r)).re ∧
      ∀ v : ℝ≥0, v < r → radialTip W v ∈ circle →
        s.sign*(cay (cis pole) (radialTip W v)).re < s.sign*(cay (cis pole) (radialTip W r)).re

/-- The actual local radial contact theorem in the original coordinates. -/
theorem radial_geometry_of_canon {Ω : Type} {p : Prm} {w g : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (ha : 0 < a0F p w g ω) {cap : ℝ≥0} {T : ℝ} (hT : 0 < T) (hTc : T < cap)
    (hy : ∀ r ∈ Icc 0 T, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4*p.ε) (2*π-4*p.ε))
    (hCanon : CanonWGeometry p cap (a0F p w g) w g ω) :
    RadialWindowGeometry (fun t => w t ω) p.x (y0 p w ω) (g 0 ω) T := by
  let W : Angle := fun t => w t ω
  let f := rp w ω
  let y := y0 p w ω
  let A0 := a0F p w g ω
  let A := Ap A0 p.ε y f
  let C := Cp A0 p.ε y f
  let u := up A0 p.ε y f
  let θ := θp p.x p.ε y f
  obtain ⟨hwin,h0,hcd,hθ0,-⟩ := canonical_window hc hε hεπ ha hT hy
  change IsWindow W T θ A C u at hwin
  change chordDriver A C θ W u T 0 = 0 at h0
  change chordDriver A C θ W u T = chD A0 p.ε y f T at hcd
  change θ 0 = p.x at hθ0
  obtain ⟨η,hη,hηc,s,hs,hcontact⟩ := hCanon T hT.le hTc hy
  change InteractingSLE.IsLoewnerTraceLT (chD A0 p.ε y f T) (u T) η at hη
  rw [←hcd] at hη
  obtain ⟨hg,hinj,hpole,hrecord⟩ := radial_contact_of_window hwin h0 hη hηc hcontact hT
  have hA0 : A 0 = A0 := Ap_zero
  have hforce : Vh A0 p.ε y f (rp g ω) 0 = A0*Real.cot ((y-g 0 ω)/2)+C 0 := by
    rw [Vh,show Ap A0 p.ε y f 0 = A0 from Ap_zero,bb]
    rw [show Yp p.ε y f 0 = y from WinDet.Yp_zero (hc.comp continuous_real_toNNReal) hε hεπ, rp_zero]
  have hm (z : ℂ) : (mob (A 0) (C 0) (cis (θ 0)) z).re = A0*(cay (cis p.x) z).re+C 0 := by
    rw [hA0,hθ0,mob_eq,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]
  have hcancel (a b : ℝ) (h : s.sign*(A0*a+C 0) < s.sign*(A0*b+C 0)) : s.sign*a < s.sign*b := by
    apply lt_of_mul_lt_mul_left (a := A0) _ ha.le
    ring_nf at h ⊢
    linarith only [h]
  refine ⟨hg,hinj,?_ ,s,hs,?_⟩
  · intro r hr
    simpa only [hθ0] using hpole r hr
  · intro r hr0 hr hrc
    obtain ⟨hf,hrc'⟩ := hrecord r hr0 hr hrc
    change s.sign*Vh A0 p.ε y f (rp g ω) 0 < _ at hf
    rw [hforce,hm] at hf
    refine ⟨hcancel _ _ hf,fun v hvr hvc => ?_⟩
    have hv := hrc' v hvr hvc
    rw [hm,hm] at hv
    exact hcancel _ _ hv

end IGBlueprint.Lib.N23_1
