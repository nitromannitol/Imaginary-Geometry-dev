import IGBlueprint.Lib.N23_1CanonForceImpression
import InteractingSLE.Spec.Supplement.SB2VoCol
import InteractingSLE.Spec.Supplement.CounterflowNoReturnBack
import IGBlueprint.Lib.N23_1RadialContact

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory InteractingSLE
open QuantumZipper (H Hbar fwdMapInv)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib ChartPath ChartProc ChartInst WinDet SW InteractingSLE.MartChar.RealFlow

/-- The finite-horizon boundary extension commutes with reflection. -/
theorem extendFrom_fwdMapInv_neg_LT {W : ℝ → ℝ} {η : ℝ → ℂ} {T t : ℝ}
    (hη : IsLoewnerTraceLT W T η) (hW : Continuous W) (hW0 : W 0 = 0)
    (ht : 0 ≤ t) (htT : t < T) {x : ℂ} (hx : x ∈ QuantumZipper.Hbar) :
    extendFrom QuantumZipper.H (fwdMapInv (-W) t) (LP.reflectC x) = LP.reflectC (extendFrom QuantumZipper.H (fwdMapInv W t) x) := by
  have hlim := (hη.hasBdryLimits hW hW0 ht htT).tendsto hx
  have hRx : LP.reflectC x ∈ closure QuantumZipper.H := by
    rw [InteractingSLE.closure_H]
    show (0 : ℝ) ≤ (LP.reflectC x).im
    have : (0 : ℝ) ≤ x.im := hx
    simpa [LP.reflectC] using this
  refine extendFrom_eq hRx ?_
  have h2 := (LP.continuous_reflectC.tendsto _).comp
    (hlim.comp (CfNoReturn.tendsto_reflectC_nhdsWithin_H x))
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hRw : LP.reflectC w ∈ QuantumZipper.H := by
    have : (0 : ℝ) < w.im := hw
    show (0 : ℝ) < (LP.reflectC w).im
    simpa [LP.reflectC] using this
  simp only [Function.comp]
  have he := CfNoReturn.fwdMapInv_neg hW hW0 ht hRw
  rw [LP.reflectC_reflectC] at he
  rw [he]

/-- The left real coordinate is read by reflecting the right force
formula, including a surviving force point. -/
theorem chordal_left_force_impression {W : ℝ → ℝ} {η : ℝ → ℂ} {T t x a : ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0) (hη : IsLoewnerTraceLT W T η)
    (ht : 0 ≤ t) (htT : t < T) (hx : x ≤ 0) (ha : 0 ≤ a)
    (hmax : ∀ s ∈ Icc 0 t, ∀ b : ℝ, η s = b → -b ≤ a)
    (hhit : ∃ s ∈ Icc 0 t, η s = ((-a : ℝ) : ℂ)) :
    extendFrom QuantumZipper.H (fwdMapInv W t) ((-rightImg (-W) (-x) t-W t : ℝ) : ℂ) =
      ((-max (-x) a : ℝ) : ℂ) := by
  have hη' := Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
  have hmax' (s : ℝ) (hs : s ∈ Icc 0 t) (b : ℝ) (hb : LP.reflectC (η s) = b) : b ≤ a := by
    have he := congrArg LP.reflectC hb
    rw [LP.reflectC_reflectC,LP.reflectC_ofReal] at he
    simpa using hmax s hs (-b) he
  have hhit' : ∃ s ∈ Icc 0 t, LP.reflectC (η s) = (a : ℂ) := by
    obtain ⟨s,hs,he⟩ := hhit
    refine ⟨s,hs,?_⟩
    rw [he,LP.reflectC_ofReal,neg_neg]
  have h := chordal_right_force_impression hW.neg (by simp [hW0]) hη' ht htT (neg_nonneg.2 hx) ha hmax' hhit'
  let c : ℝ := -rightImg (-W) (-x) t-W t
  have hr := extendFrom_fwdMapInv_neg_LT hη hW hW0 ht htT (x := (c : ℂ))
    (show (c : ℂ) ∈ QuantumZipper.Hbar from by show 0 ≤ (c : ℂ).im; simp)
  rw [LP.reflectC_ofReal] at hr
  have he : (-c : ℝ) = rightImg (-W) (-x) t-(-W) t := by dsimp [c]; simp; ring
  change extendFrom QuantumZipper.H (fwdMapInv (-W) t) ((rightImg (-W) (-x) t-(-W) t : ℝ) : ℂ) = (max (-x) a : ℝ) at h
  rw [he,h] at hr
  have hh := congrArg LP.reflectC hr
  rw [LP.reflectC_ofReal,LP.reflectC_reflectC] at hh
  exact hh.symm

/-- The geometric real force impression with either orientation. -/
theorem chordal_signed_force_impression {W : ℝ → ℝ} {η : ℝ → ℂ} {T t x a : ℝ} (s : Side)
    (hW : Continuous W) (hW0 : W 0 = 0) (hη : IsLoewnerTraceLT W T η)
    (ht : 0 ≤ t) (htT : t < T) (hx : 0 ≤ s.sign*x) (ha : 0 ≤ a)
    (hmax : ∀ r ∈ Icc 0 t, ∀ b : ℝ, η r = b → s.sign*b ≤ a)
    (hhit : ∃ r ∈ Icc 0 t, η r = ((s.sign*a : ℝ) : ℂ)) :
    extendFrom QuantumZipper.H (fwdMapInv W t)
      ((s.sign*rightImg (fun r => s.sign*W r) (s.sign*x) t-W t : ℝ) : ℂ) =
      ((s.sign*max (s.sign*x) a : ℝ) : ℂ) := by
  cases s with
  | right =>
    simp only [Side.sign,one_mul] at hx hmax hhit ⊢
    exact chordal_right_force_impression hW hW0 hη ht htT hx ha hmax hhit
  | left =>
    simp only [Side.sign,neg_one_mul] at hx hmax hhit ⊢
    exact chordal_left_force_impression hW hW0 hη ht htT (by linarith) ha hmax hhit

/-- The force impression in a cleared canonical radial window, for either force side. -/
theorem radial_signed_force_impression {Ω : Type} {p : Prm} {w g : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (hA : 0 < a0F p w g ω) {T : ℝ} (hT : 0 < T)
    (hy : ∀ r ∈ Icc 0 T, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4*p.ε) (2*π-4*p.ε))
    (hgap : GapOn (rp w ω) (rp g ω) T) {s : Side} (hs : 0 < s.sign*Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0))
    {η : ℝ → ℂ}
    (hη : IsLoewnerTraceLT (chD (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) T)
      (up (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) T) η)
    (hηc : ContinuousOn η (Icc 0 (up (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) T)))
    {t : ℝ≥0} (ht : (t : ℝ) < T) {m : ℝ} (hm : 0 ≤ m)
    (hmax : ∀ v ∈ Icc 0 (up (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) t), ∀ b : ℝ, η v = b → s.sign*b ≤ m)
    (hhit : ∃ v ∈ Icc 0 (up (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) t), η v = ((s.sign*m : ℝ) : ℂ)) :
    radialInv (fun r => w r ω) t (cis (w t ω+g t ω)) =
      mobInv (a0F p w g ω) (Cp (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) 0) (cis p.x)
        ((s.sign*max (s.sign*Vh (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) m : ℝ) : ℂ) := by
  let W : Angle := fun t => w t ω
  let f := rp w ω
  let y := y0 p w ω
  let A0 := a0F p w g ω
  let A := Ap A0 p.ε y f
  let C := Cp A0 p.ε y f
  let u := up A0 p.ε y f
  let θ := θp p.x p.ε y f
  let D' := chD A0 p.ε y f T
  obtain ⟨hwin,h0,hcd,hθ0,hze⟩ := canonical_window hc hε hεπ hA hT hy
  change IsWindow W T θ A C u at hwin
  change chordDriver A C θ W u T 0 = 0 at h0
  change chordDriver A C θ W u T = D' at hcd
  change θ 0 = p.x at hθ0
  change ∀ r ∈ Icc 0 T, zc θ W r = Zp p.ε y f r at hze
  have hDc : Continuous D' := hcd ▸ hwin.continuous_chordDriver
  have hD0 : D' 0 = 0 := by rw [←hcd]; exact h0
  have hin : Inside p.ε y f T := fun r hr => ⟨by linarith [(hy r hr).1],by linarith [(hy r hr).2]⟩
  have hf : Continuous f := hc.comp continuous_real_toNNReal
  have htI : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg,ht.le⟩
  let V := Vh A0 p.ε y f (rp g ω)
  let Ds := fun r => s.sign*D' r
  have hv (r : ℝ) (hr : r ∈ Icc 0 T) : s.sign*V r = rightImg Ds (s.sign*V 0) (u r) :=
    canonical_force_eq_rightImg hf hε hεπ hT.le hA hgap hin hs hDc hD0 hr
  have hforce : 0 ≤ s.sign*V 0 := by
    have hh := le_rightImg (show Continuous Ds from continuous_const.mul hDc) (s.sign*V 0) (t := 0) le_rfl
    have he := hv 0 ⟨le_rfl,hT.le⟩
    rw [show u 0 = 0 from up_zero] at he
    rw [← he] at hh
    simpa [Ds,hD0] using hh
  have huT := hwin.u_mem htI
  have hlt : u t < u T := hwin.strictMonoOn_u htI ⟨hT.le,le_rfl⟩ ht
  have hpoint := chordal_signed_force_impression s hDc hD0 hη huT.1 hlt hforce hm hmax hhit
  change extendFrom QuantumZipper.H (fwdMapInv D' (u t))
    ((s.sign*rightImg Ds (s.sign*V 0) (u t)-D' (u t) : ℝ) : ℂ) = _ at hpoint
  have hread : s.sign*rightImg Ds (s.sign*V 0) (u t) = V t := by
    rw [← hv t htI]
    cases s <;> simp [Side.sign]
  have hDrv : D' (u t) = Wh A0 p.ε y f t := by
    rw [←hcd,hwin.chordDriver_clock htI,wch,hze t htI]
    rfl
  rw [hread,hDrv] at hpoint
  have hsin : Real.sin (bb p.ε y f (rp g ω) 0) ≠ 0 := by
    intro h; rw [h,mul_zero] at hs; exact (lt_irrefl 0) hs
  have ⟨hne,hmob⟩ := canonical_force_mob hc hε hεπ hT.le hgap hin hsin ht.le
  change cis (θ t) ≠ cis (w t ω+g t ω) at hne
  change mob (A t) (C t-wch A C θ W t) (cis (θ t)) (cis (w t ω+g t ω)) = _ at hmob
  change IsLoewnerTraceLT D' (u T) η at hη
  rw [←hcd] at hη hpoint
  have he := radialInv_eq_boundary_of_window hwin h0 hη hηc ht.le
    (mem_sphere_zero_iff_norm.2 (norm_cis _)) hne
  change radialInv W t (cis (w t ω+g t ω)) = mobInv (A 0) (C 0) (cis (θ 0)) _ at he
  rw [hmob,hpoint,hθ0,show A 0 = A0 from Ap_zero] at he
  exact he


end IGBlueprint.Lib.N23_1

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
theorem radial_signed_force_eq_last_contact {Ω : Type} {p : Prm} {w g : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (hA : 0 < a0F p w g ω) {T : ℝ} (hT : 0 < T)
    (hy : ∀ r ∈ Icc 0 T, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4*p.ε) (2*π-4*p.ε))
    (hgap : GapOn (rp w ω) (rp g ω) T) {s : Side} (hs : 0 < s.sign*Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0))
    {η : ℝ → ℂ}
    (hη : IsLoewnerTraceLT (chD (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) T)
      (up (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) T) η)
    (hηc : ContinuousOn η (Icc 0 (up (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) T)))
    (hcontact : WinHyp.ContactOrder s
      (Vh (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0)
      η (up (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) T))
    {t τ : ℝ≥0} (ht : (t : ℝ) < T) (hτt : τ ≤ t)
    (hcircle : radialTip (fun r => w r ω) τ ∈ circle)
    (hlast : ∀ r ≤ t, radialTip (fun r => w r ω) r ∈ circle → r ≤ τ) :
    radialInv (fun r => w r ω) t (cis (w t ω+g t ω)) = (if τ = 0 then cis (w 0 ω+g 0 ω) else radialTip (fun r => w r ω) τ) := by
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
  let m := s.sign*(η (u τ)).re
  have hmread : η (u τ) = ((s.sign*m : ℝ) : ℂ) := by
    apply Complex.ext
    · cases s <;> simp [m,Side.sign]
    · simpa using him τ hτI.2 hcircle
  have hτuT : u τ ≤ u T := (hwin.u_mem hτI).2
  have hτu : 0 ≤ u τ := (hwin.u_mem hτI).1
  have hτupos (hτ : 0 < τ) : 0 < u τ := by
    have h := hwin.strictMonoOn_u ⟨le_rfl,hT.le⟩ hτI (NNReal.coe_pos.2 hτ)
    rwa [hwin.u_zero] at h
  have hmV (hτ : 0 < τ) : s.sign*V 0 < m :=
    (hcontact.2 (u τ) ⟨hτupos hτ,hτuT⟩ (him τ hτI.2 hcircle)).1
  have hmrec (hτ : 0 < τ) := (hcontact.2 (u τ) ⟨hτupos hτ,hτuT⟩ (him τ hτI.2 hcircle)).2
  have hmzero (hτ : τ = 0) : m = 0 := by simp [m,hτ,hwin.u_zero,hη.1]
  have hm0 : 0 ≤ m := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ τ) with h | h
    · rw [hmzero h.symm]
    · have hh := hmrec h 0 ⟨le_rfl,hτupos h⟩ (by rw [hη.1]; simp)
      simpa [hη.1,m] using hh.le
  have hmax : ∀ v ∈ Icc 0 (u t), ∀ b : ℝ, η v = b → s.sign*b ≤ m := by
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
      have hh := hmrec (zero_le.trans_lt hlt) v ⟨hv.1,hlt'⟩ (by rw [he]; simp)
      simpa [he,m] using hh.le
    · rw [heq] at hru
      rw [← hru] at he
      have hh := congrArg Complex.re he
      dsimp [m]
      rw [hh,Complex.ofReal_re]
  have hhit : ∃ v ∈ Icc 0 (u t), η v = ((s.sign*m : ℝ) : ℂ) :=
    ⟨u τ,⟨hτu,hwin.strictMonoOn_u.monotoneOn hτI htI (NNReal.coe_le_coe.2 hτt)⟩,hmread⟩
  have hforce := radial_signed_force_impression hc hε hεπ hA hT hy hgap hs hη hηc ht hm0 hmax hhit
  change radialInv W t (cis (w t ω+g t ω)) = mobInv A0 (C 0) (cis p.x) ((s.sign*max (s.sign*V 0) m : ℝ) : ℂ) at hforce
  by_cases hτ : τ = 0
  · rw [if_pos hτ]
    have hDc : Continuous D' := hcd ▸ hwin.continuous_chordDriver
    have hD0 : D' 0 = 0 := by rw [←hcd]; exact h0
    have hin : Inside p.ε y f T := fun r hr => ⟨by linarith [(hy r hr).1],by linarith [(hy r hr).2]⟩
    have hforce0 := canonical_force_eq_rightImg (hc.comp continuous_real_toNNReal) hε hεπ hT.le hA hgap hin hs hDc hD0
      (r := 0) ⟨le_rfl,hT.le⟩
    change s.sign*V 0 = rightImg (fun r => s.sign*D' r) (s.sign*V 0) (u 0) at hforce0
    have hh := le_rightImg (show Continuous (fun r => s.sign*D' r) from continuous_const.mul hDc) (s.sign*V 0) (t := 0) le_rfl
    rw [hwin.u_zero] at hforce0
    rw [← hforce0,hD0,mul_zero] at hh
    have hsign : s.sign*(s.sign*V 0) = V 0 := by cases s <;> simp [Side.sign]
    rw [hmzero hτ,max_eq_left hh,hsign] at hforce
    have hsin : Real.sin (bb p.ε y f (rp g ω) 0) ≠ 0 := by
      intro h; rw [h,mul_zero] at hs; exact (lt_irrefl 0) hs
    obtain ⟨hneq,hmob⟩ := canonical_force_mob hc hε hεπ hT.le hgap hin hsin (t := 0) (by simpa using hT.le)
    change cis (θ 0) ≠ cis (w 0 ω+g 0 ω) at hneq
    change mob (A 0) (C 0-wch A C θ W 0) (cis (θ 0)) (cis (w 0 ω+g 0 ω)) =
      ((V 0-Wh A0 p.ε y f 0 : ℝ) : ℂ) at hmob
    have hwch0 : wch A C θ W 0 = 0 := by rw [←hwin.chordDriver_zero]; exact h0
    have hWh0 : Wh A0 p.ε y f 0 = 0 := by
      have he := hwin.chordDriver_clock (left_mem_Icc.2 hT.le)
      rw [hwin.u_zero,h0] at he
      obtain ⟨-, -, -, -, hze⟩ := canonical_window hc hε hεπ hA hT hy
      change ∀ r ∈ Icc 0 T, zc θ W r = Zp p.ε y f r at hze
      rw [wch,hze 0 ⟨le_rfl,hT.le⟩] at he
      exact he.symm
    rw [hwch0,sub_zero,hWh0,sub_zero,hA0,hθ0] at hmob
    rw [←hmob,mobInv_mob hA.ne' (cis_ne_zero _) (sub_ne_zero.2 (by simpa only [hθ0] using hneq))] at hforce
    exact hforce
  · rw [if_neg hτ]
    rw [max_eq_right (hmV (lt_of_le_of_ne zero_le (Ne.symm hτ))).le] at hforce
    rw [hwin.radialTip_eq h0 hη' hηc hτI.2,hmread,hA0,hθ0]
    exact hforce


/-- The right-contact specialization of the signed force impression. -/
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
  simpa only [if_neg hτ.ne'] using radial_signed_force_eq_last_contact hc hε hεπ hA hT hy hgap
    (s := .right) (by simpa [Side.sign] using hs) hη hηc hcontact ht hτt hcircle hlast

end IGBlueprint.Lib.N23_1

#print axioms IGBlueprint.Lib.N23_1.radial_signed_force_eq_last_contact
#print axioms IGBlueprint.Lib.N23_1.radial_right_force_eq_last_contact
