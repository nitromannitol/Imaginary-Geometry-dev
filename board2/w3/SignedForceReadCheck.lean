import IGBlueprint.Lib.N23_1CanonForceImpression
import InteractingSLE.Spec.Supplement.SB2VoCol
import InteractingSLE.Spec.Supplement.CounterflowNoReturnBack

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
#print axioms IGBlueprint.Lib.N23_1.extendFrom_fwdMapInv_neg_LT
#print axioms IGBlueprint.Lib.N23_1.chordal_left_force_impression
#print axioms IGBlueprint.Lib.N23_1.chordal_signed_force_impression
#print axioms IGBlueprint.Lib.N23_1.radial_signed_force_impression
