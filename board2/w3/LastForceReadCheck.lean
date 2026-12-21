import IGBlueprint.Lib.N23_1CanonForceImpression
import IGBlueprint.Lib.N23_1RadialContact

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib ChartPath ChartProc ChartInst WinDet SW InteractingSLE.MartChar.RealFlow

/-- The initial chart takes a real access onto the original circle. -/
theorem mobInv_real_mem_circle {A C : ℝ} {p : ℂ} (hp : ‖p‖ = 1) (b : ℝ) :
    mobInv A C p (b : ℂ) ∈ circle := by
  let q := ((b : ℂ)-C)/A
  have hq : q.im = 0 := by rw [im_q]; simp
  have hqI : q+Complex.I ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    simp [hq] at he
  have he : ‖q-Complex.I‖ = ‖q+Complex.I‖ := by
    have hs : ‖q-Complex.I‖ ^ 2 = ‖q+Complex.I‖ ^ 2 := by
      rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
      simp [hq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hs
  apply mem_sphere_zero_iff_norm.2
  change ‖p*((q-Complex.I)/(q+Complex.I))‖ = 1
  rw [norm_mul,hp,one_mul,norm_div,he,div_self (norm_ne_zero_iff.2 hqI)]

/-- For a right-contact window the final force impression is the last
positive-time original-circle contact. The real maximum in the chordal
force formula is attained there, by clock inversion and the strict
contact record. -/
theorem radial_right_force_eq_last_contact {Ω : Type} {p : Prm} {w g : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (hA : 0 < a0F p w g ω) {T : ℝ} (hT : 0 < T)
    (hy : ∀ r ∈ Icc 0 T, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4*p.ε) (2*π-4*p.ε))
    (hgap : GapOn (rp w ω) (rp g ω) T) (hs : 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0))
    {η : ℝ → ℂ}
    (hη : IsLoewnerTraceLT (chD (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) T)
      (up (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) T) η)
    (hηc : ContinuousOn η (Icc 0 (up (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) T)))
    (hcontact : WinHyp.ContactOrder .right
      (Vh (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0)
      η (up (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) T))
    {t τ : ℝ≥0} (ht : (t : ℝ) < T) (hτ : 0 < τ) (hτt : τ ≤ t)
    (hcircle : radialTip (fun r => w r ω) τ ∈ circle)
    (hlast : ∀ r ≤ t, radialTip (fun r => w r ω) r ∈ circle → r ≤ τ) :
    radialInv (fun r => w r ω) t (cis (w t ω+g t ω)) = radialTip (fun r => w r ω) τ := by
  let W : Angle := fun t => w t ω
  let f := rp w ω
  let y := y0 p w ω
  let A0 := a0F p w g ω
  let A := Ap A0 p.ε y f
  let C := Cp A0 p.ε y f
  let u := up A0 p.ε y f
  let θ := θp p.x p.ε y f
  let V := Vh A0 p.ε y f (rp g ω)
  let D' := chD A0 p.ε y f T
  obtain ⟨hwin,h0,hcd,hθ0,-⟩ := canonical_window hc hε hεπ hA hT hy
  change IsWindow W T θ A C u at hwin
  change chordDriver A C θ W u T 0 = 0 at h0
  change chordDriver A C θ W u T = D' at hcd
  change θ 0 = p.x at hθ0
  have hη' : IsLoewnerTraceLT (chordDriver A C θ W u T) (u T) η := hcd.symm ▸ hη
  have hA0 : A 0 = A0 := Ap_zero
  have htI : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg,ht.le⟩
  have hτI : (τ : ℝ) ∈ Icc 0 T := ⟨τ.coe_nonneg,(NNReal.coe_le_coe.2 hτt).trans ht.le⟩
  have him (r : ℝ≥0) (hr : (r : ℝ) ≤ T) (hcirc : radialTip W r ∈ circle) : (η (u r)).im = 0 := by
    have hrI : (r : ℝ) ∈ Icc 0 T := ⟨r.coe_nonneg,hr⟩
    have he := hwin.radialTip_eq h0 hη' hηc hr
    have hr' := hwin.mob0_mobInv0 h0 hη' hηc (hwin.trace_mem_Hbar h0 hη' hηc (hwin.u_mem hrI))
    rw [←he] at hr'
    rw [←hr']
    exact im_mob_eq_zero (norm_cis _) (mem_sphere_zero_iff_norm.1 hcirc)
  let m := (η (u τ)).re
  have hmread : η (u τ) = (m : ℂ) := Complex.ext (by simp [m]) (by simpa using him τ hτI.2 hcircle)
  have hτu : 0 < u τ := by
    have h := hwin.strictMonoOn_u ⟨le_rfl,hT.le⟩ hτI (NNReal.coe_pos.2 hτ)
    rwa [hwin.u_zero] at h
  have hτuT : u τ ≤ u T := (hwin.u_mem hτI).2
  obtain ⟨hmV,hmrec⟩ := hcontact.2 (u τ) ⟨hτu,hτuT⟩ (him τ hτI.2 hcircle)
  have hmV' : V 0 < m := by simpa [Side.sign,V,m] using hmV
  have hm0 : 0 ≤ m := by
    have hh := hmrec 0 ⟨le_rfl,hτu⟩ (by rw [hη.1]; simp)
    simpa [Side.sign,hη.1,m] using hh.le
  have hmax : ∀ v ∈ Icc 0 (u t), ∀ b : ℝ, η v = b → b ≤ m := by
    intro v hv b he
    let r := (invClock u t v).toNNReal
    have hr := invClock_spec t.coe_nonneg ((hwin.restrict htI).continuousOn_u) hwin.u_zero hv
    have hrcoe : (r : ℝ) = invClock u t v := Real.coe_toNNReal _ hr.1.1
    have hrt : r ≤ t := NNReal.coe_le_coe.1 (by rw [hrcoe]; exact hr.1.2)
    have hru : u r = v := by rw [hrcoe,hr.2]
    have hrc : radialTip W r ∈ circle := by
      rw [hwin.radialTip_eq h0 hη' hηc ((NNReal.coe_le_coe.2 hrt).trans ht.le),hru,he]
      exact mobInv_real_mem_circle (norm_cis _) b
    have hrτ := hlast r hrt hrc
    rcases lt_or_eq_of_le hrτ with hlt | heq
    · have hlt' := hwin.strictMonoOn_u ⟨r.coe_nonneg,(NNReal.coe_le_coe.2 hrt).trans ht.le⟩ hτI (NNReal.coe_lt_coe.2 hlt)
      rw [hru] at hlt'
      have hh := hmrec v ⟨hv.1,hlt'⟩ (by rw [he]; simp)
      simpa [Side.sign,he,m] using hh.le
    · rw [heq] at hru
      have hh := congrArg Complex.re (hru ▸ hmread)
      simpa [he] using hh.le
  have hhit : ∃ v ∈ Icc 0 (u t), η v = (m : ℂ) :=
    ⟨u τ,⟨hτu.le,hwin.strictMonoOn_u.monotoneOn hτI htI (NNReal.coe_le_coe.2 hτt)⟩,hmread⟩
  have hforce := radial_right_force_impression hc hε hεπ hA hT hy hgap hs hη hηc ht hm0 hmax hhit
  change radialInv W t (cis (w t ω+g t ω)) = mobInv A0 (C 0) (cis p.x) ((max (V 0) m : ℝ) : ℂ) at hforce
  rw [max_eq_right hmV'.le] at hforce
  rw [hwin.radialTip_eq h0 hη' hηc hτI.2,hmread,hA0,hθ0]
  exact hforce

end IGBlueprint.Lib.N23_1

#print axioms IGBlueprint.Lib.N23_1.mobInv_real_mem_circle
#print axioms IGBlueprint.Lib.N23_1.radial_right_force_eq_last_contact
