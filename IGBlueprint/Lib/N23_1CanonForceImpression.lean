import IGBlueprint.Lib.N23_1ChartForceRead
import IGBlueprint.Lib.N23_1ForceImpression

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib ChartPath ChartProc ChartInst WinDet SW InteractingSLE.MartChar.RealFlow

/-- The actual radial force's circle point is read in the canonical
chart through its instantaneous centred chordal force position. -/
theorem canonical_force_mob {Ω : Type} {p : Prm} {w g : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π) {T : ℝ} (hT : 0 ≤ T)
    (hgap : GapOn (rp w ω) (rp g ω) T) (hin : Inside p.ε (y0 p w ω) (rp w ω) T)
    (hs : Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) ≠ 0)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    let W : Angle := fun t => w t ω
    let f := rp w ω
    let y := y0 p w ω
    let A0 := a0F p w g ω
    let A := Ap A0 p.ε y f
    let C := Cp A0 p.ε y f
    let θ := θp p.x p.ε y f
    cis (θ t) ≠ cis (w t ω+g t ω) ∧
      mob (A t) (C t-wch A C θ W t) (cis (θ t)) (cis (w t ω+g t ω)) =
        ((Vh A0 p.ε y f (rp g ω) t-Wh A0 p.ε y f t : ℝ) : ℂ) := by
  let W : Angle := fun t => w t ω
  let f := rp w ω
  let y := y0 p w ω
  let A0 := a0F p w g ω
  let A := Ap A0 p.ε y f
  let C := Cp A0 p.ε y f
  let θ := θp p.x p.ε y f
  have hf : Continuous f := hc.comp continuous_real_toNNReal
  have hk : p.x-f 0-y = 2*π*p.k := by dsimp [f,y,rp,y0]; rw [Real.toNNReal_zero]; ring
  have hwf : ∀ r, 0 ≤ r → f r = W r.toNNReal := fun _ _ => rfl
  have htI : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg,ht⟩
  have hbb := sin_bb_ne hf hε hεπ hT hgap hin hs htI
  have hangle : (θ t-(w t ω+g t ω))/2 = bb p.ε y f (rp g ω) t + p.k*π := by
    dsimp [θ]
    rw [θp,show p.x-f 0-y = 2*π*p.k from hk,bb]
    simp only [f,rp,Real.toNNReal_coe]
    ring
  have hsep : Real.sin ((θ t-(w t ω+g t ω))/2) ≠ 0 := by
    rw [hangle,sin_add_int_mul_pi_ne]
    exact hbb
  have hne : cis (θ t) ≠ cis (w t ω+g t ω) := sub_ne_zero.1 (cis_sub_ne hsep)
  have hZ : zc θ W t = Zp p.ε y f t := zc_eq_of_inside hwf hk htI.1 (hin t htI)
  have hcay := cay_cis hsep
  rw [hangle,cot_add_int_mul_pi] at hcay
  refine ⟨hne,?_⟩
  change mob (A t) (C t-wch A C θ W t) (cis (θ t)) (cis (w t ω+g t ω)) = _
  rw [mob_eq,hcay,wch,hZ]
  change (A t : ℂ)*(Real.cot (bb p.ε y f (rp g ω) t) : ℂ)+(C t-(A t*Zp p.ε y f t+C t) : ℝ) = _
  rw [Vh,Wh]
  push_cast
  ring

/-- With a cleared canonical window and a right-side force, the
actual radial inverse reads the current force at the rightmost
swallowed real coordinate of the chordal trace, or its initial site
if that site survives. -/
theorem radial_right_force_impression {Ω : Type} {p : Prm} {w g : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (hA : 0 < a0F p w g ω) {T : ℝ} (hT : 0 < T)
    (hy : ∀ r ∈ Icc 0 T, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4*p.ε) (2*π-4*p.ε))
    (hgap : GapOn (rp w ω) (rp g ω) T) (hs : 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0))
    {η : ℝ → ℂ}
    (hη : IsLoewnerTraceLT (chD (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) T)
      (up (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) T) η)
    (hηc : ContinuousOn η (Icc 0 (up (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) T)))
    {t : ℝ≥0} (ht : (t : ℝ) < T) {m : ℝ} (hm : 0 ≤ m)
    (hmax : ∀ v ∈ Icc 0 (up (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) t), ∀ b : ℝ, η v = b → b ≤ m)
    (hhit : ∃ v ∈ Icc 0 (up (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) t), η v = m) :
    radialInv (fun r => w r ω) t (cis (w t ω+g t ω)) =
      mobInv (a0F p w g ω) (Cp (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) 0) (cis p.x)
        ((max (Vh (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) m : ℝ) : ℂ) := by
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
  have hv : V t = rightImg D' (V 0) (u t) := by
    have hh := canonical_force_eq_rightImg hf hε hεπ hT.le hA hgap hin
      (s := .right) (by simpa only [Side.sign,one_mul] using hs) hDc hD0 htI
    simpa only [Side.sign,one_mul] using hh
  have hforce : 0 ≤ V 0 := by
    have h := canonical_force_eq_rightImg hf hε hεπ hT.le hA hgap hin
      (s := .right) (by simpa only [Side.sign,one_mul] using hs) hDc hD0 ⟨le_rfl,hT.le⟩
    simp only [Side.sign,one_mul,up_zero] at h
    change V 0 = _ at h
    rw [h]
    have hh := le_rightImg hDc (V 0) (t := 0) le_rfl
    rwa [hD0] at hh
  have huT := hwin.u_mem htI
  have hlt : u t < u T := hwin.strictMonoOn_u htI ⟨hT.le,le_rfl⟩ ht
  have hpoint := chordal_right_force_impression hDc hD0 hη huT.1 hlt hforce hm hmax hhit
  change extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv D' (u t))
    ((rightImg D' (V 0) (u t)-D' (u t) : ℝ) : ℂ) = _ at hpoint
  have hDrv : D' (u t) = Wh A0 p.ε y f t := by
    rw [←hcd,hwin.chordDriver_clock htI,wch,hze t htI]
    rfl
  rw [←hv,hDrv] at hpoint
  have ⟨hne,hmob⟩ := canonical_force_mob hc hε hεπ hT.le hgap hin hs.ne' ht.le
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
