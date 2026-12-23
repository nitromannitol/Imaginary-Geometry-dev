import IGBlueprint.Lib.N62_6FinSym
import IGBlueprint.Lib.N62_6FinClk
import IGBlueprint.Lib.N62_6FinMrg
import IGBlueprint.Lib.N63_6FinAft
import IGBlueprint.Lib.N37_4FinLawPul
import IGBlueprint.Lib.N27_5FinHRTip
import IGBlueprint.Lib.N28_2FinJoint

/-!
# Node 62.6: frames

`Frame`: on the open set `O` the map `F` with the argument `A` carries the field `h` to the field `g`; on the side `σ` of `0` the real points are
genuine. `Frame.match_at`: common symmetric charts at a genuine point. `keeps_abs`: the lines of `g` and `h` from corresponding genuine points
near `y` run along each other as long as the first one stays in a fixed half-disk at `y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N65_1Fin (Agr points_hv hv_le)
open IGBlueprint.Lib.N63_6Fin (Sym)

structure Frame (k : ℝ) (Ψ : SphereMap) (F : ℂ → ℂ) (A : ℂ → ℝ) (O : Set ℂ) (σ : Side) (g h : HField) : Prop where
  op : IsOpen O
  val : ∀ z ∈ O, 0 ≤ z.im → Ψ (pt z) = pt (F z)
  hol : DifferentiableOn ℂ F (H ∩ O)
  cont : ContinuousOn F ({z | 0 ≤ z.im} ∩ O)
  inj : InjOn F ({z | 0 ≤ z.im} ∩ O)
  up : ∀ z ∈ O, 0 < z.im → 0 < (F z).im
  real : ∀ x : ℝ, (x:ℂ) ∈ O → 0 < σ.sign * x → (F x).im = 0
  bank : ∀ x : ℝ, (x:ℂ) ∈ O → σ.sign * x < 0 → 0 < (F x).im
  off : (0:ℂ) ∉ O
  lift : Lift (H ∩ O) F A
  zero : ∀ x : ℝ, (x:ℂ) ∈ O → 0 < σ.sign * x → Tendsto A (𝓝[H ∩ O] (x:ℂ)) (𝓝 0)
  field : restrictField (win (H ∩ O)) g = pullAdd (win (H ∩ O)) F (fun v => -chi k * A v) h

variable {k φ : ℝ} {Ψ : SphereMap} {F : ℂ → ℂ} {A : ℂ → ℝ} {O B : Set ℂ} {σ : Side} {g h h' : HField}

namespace Frame

theorem maps (Fr : Frame k Ψ F A O σ g h) : MapsTo F (H ∩ O) H := fun z hz => Fr.up z hz.2 hz.1

theorem inj' (Fr : Frame k Ψ F A O σ g h) : InjOn F (H ∩ O) := by
  refine Fr.inj.mono ?_
  rintro z ⟨hz, hz'⟩
  exact ⟨le_of_lt (show 0 < z.im from hz), hz'⟩

theorem cor (Fr : Frame k Ψ F A O σ g h) : ContinuousOn (fun v => -chi k * A v) (H ∩ O) := continuousOn_const.mul Fr.lift.1

/-- The fields on a smaller window. -/
theorem on (Fr : Frame k Ψ F A O σ g h) {W : Window} (hW : points W ⊆ H ∩ O) :
    restrictField W g = pullAdd W F (fun v => -chi k * A v) h := by
  have h1 : W ≤ win (H ∩ O) := by
    show points W ⊆ points (win (H ∩ O))
    rw [points_hv Fr.op]; exact hW
  have hp := points_hv Fr.op
  rw [← N28_2Fin.restrict_restrict h1 (hv_le Fr.op), Fr.field]
  exact N27_5FinHR.restrict_pull h1 (by rw [hp]; exact Fr.hol) (by rw [hp]; exact Fr.inj') (by rw [hp]; exact Fr.maps) (by rw [hp]; exact Fr.cor) h

/-- Another field which agrees with `h` on an open set which contains the image. -/
theorem agr (Fr : Frame k Ψ F A O σ g h) (hB : IsOpen B) (ha : Agr B h h') (hm : MapsTo F (H ∩ O) B) : Frame k Ψ F A O σ g h' := by
  refine { Fr with field := ?_ }
  rw [Fr.field]
  have hp := points_hv Fr.op
  have := ha.coord hB (W := win (H ∩ O)) (f := F) (a := A) (chi k) (by rw [hp]; exact Fr.hol) (by rw [hp]; exact Fr.inj')
    (by rw [hp]; exact fun z hz => ⟨Fr.maps hz, hm hz⟩) (by rw [hp]; exact Fr.lift.1)
  exact this

/-- **Common symmetric charts at a genuine point.** -/
theorem match_at (Fr : Frame k Ψ F A O σ g h) {y R : ℝ} (hR : 0 < R) (hb : ball (y:ℂ) R ⊆ O) (hs : ∀ u : ℝ, (u:ℂ) ∈ ball (y:ℂ) R → 0 < σ.sign * u) :
    ∃ L' θ', Match k φ y (F y).re g h (fun w => (R:ℂ)*w) (fun _ => (Real.log R : ℂ)) L' θ' Ψ ∧
      ∀ u : ℝ, |u| < 1 → (F y).re + (L' u).re = (F ((y + R*u : ℝ) : ℂ)).re ∧ (F ((y + R*u : ℝ) : ℂ)).im = 0 := by
  have hy : (y:ℂ) ∈ ball (y:ℂ) R := mem_ball_self hR
  have hsub : H ∩ ball (y:ℂ) R ⊆ H ∩ O := inter_subset_inter_right _ hb
  have hre : ∀ z ∈ ball (y:ℂ) R, z.im = 0 → z = (z.re : ℂ) := fun z _ h => Complex.ext (by simp) (by simpa using h)
  have hr : ∀ z ∈ ball (y:ℂ) R, z.im = 0 → (F z).im = 0 := fun z hz h => by
    have e := hre z hz h
    rw [e] at hz ⊢
    exact Fr.real _ (hb hz) (hs _ hz)
  obtain ⟨L', θ', hS, hv, ha⟩ := exists_sym hR (Fr.hol.mono hsub) (Fr.cont.mono (inter_subset_inter_right _ hb)) hr (fun z hz h => Fr.up z (hb hz) h)
    (Fr.inj.mono (inter_subset_inter_right _ hb)) ⟨Fr.lift.1.mono hsub, fun z hz => Fr.lift.2 z (hsub hz)⟩
    ((Fr.zero y (hb hy) (hs y hy)).mono_left (nhdsWithin_mono _ hsub))
  have hjb : ∀ w : ℂ, ‖w‖ < 1 → (y:ℂ) + R*w ∈ ball (y:ℂ) R := fun w hw => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]; nlinarith [norm_nonneg w]
  have hji : ∀ w : ℂ, ((y:ℂ) + R*w).im = R * w.im := fun w => by
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
  refine ⟨L', θ', ⟨N63_6Fin.scale_sym hR, hS, ?_, fun w h1 h2 => ?_⟩, fun u hu => ?_⟩
  · have hcap : points (hCap 1) = halfDisk 1 := N63_6Fin.cap_points 1
    set W : Window := win (H ∩ ball (y:ℂ) R) with hWdef
    have hWp : points W = H ∩ ball (y:ℂ) R := points_hv isOpen_ball
    set j : ℂ → ℂ := fun w => (y:ℂ) + R*w with hj
    have hjd : Differentiable ℂ j := by fun_prop
    have hRC : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
    have hjj : InjOn j (points (hCap 1)) := fun a _ b _ h => mul_left_cancel₀ hRC (add_left_cancel h)
    have hjm : MapsTo j (points (hCap 1)) (points W) := by
      rw [hcap, hWp]
      exact fun w hw => ⟨by show 0 < ((y:ℂ) + R*w).im; rw [hji]; exact mul_pos hR hw.1, hjb w (mem_ball_zero_iff.1 hw.2)⟩
    have hWH : W ≤ hWin := hv_le isOpen_ball
    have hmv : ∀ t : ℝ, MapsTo (fun z : ℂ => z + (t:ℂ)) (points hWin) (points hWin) := fun t z hz => (N27_3K4.add_mem t).2 hz
    have hup : ∀ (Q : ℂ → ℂ), MapsTo Q (halfDisk 1) QuantumZipper.H → MapsTo Q (points (hCap 1)) (points hWin) := fun Q hQ => by rw [hcap]; exact hQ
    have hsd : halfDisk 1 ⊆ ball (0:ℂ) 1 := inter_subset_right
    have c1 : ContinuousOn (fun z => -chi k * ((θ' z).im)) (points (hCap 1)) := by
      rw [hcap]; exact continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (hS.thol.continuousOn.mono hsd))
    have e1 : coordField (hCap 1) (fun w => (R:ℂ)*w) (fun _ => ((Real.log R : ℂ)).im) (chi k) (mvf k y φ g) =
        pullAdd (hCap 1) j (fun _ => φ * chi k) g := by
      unfold coordField mvf
      rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hCap 1) (by fun_prop) (fun _ _ _ _ h => add_right_cancel h) (hmv y)
        continuousOn_const (by fun_prop) (fun a _ b _ h => mul_left_cancel₀ hRC h) (hup _ (N63_6Fin.scale_sym hR).maps) continuousOn_const]
      refine N4_6FieldRead.pullAdd_congr_on _ (fun z _ => add_comm _ _) fun z _ => ?_
      show φ * chi k + -chi k * ((Real.log R : ℝ):ℂ).im = _
      rw [Complex.ofReal_im, mul_zero, add_zero]
    have e2 : coordField (hCap 1) L' (fun u => (θ' u).im) (chi k) (mvf k (F y).re φ h) =
        pullAdd (hCap 1) (fun w => F (j w)) (fun w => -chi k * A (j w) + φ * chi k) h := by
      unfold coordField mvf
      rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hCap 1) (by fun_prop) (fun _ _ _ _ h => add_right_cancel h) (hmv _)
        continuousOn_const (by rw [hcap]; exact hS.hol.mono hsd) (by rw [hcap]; exact hS.inj.mono hsd) (hup _ hS.maps) c1]
      refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => ?_) fun z hz => ?_
      · rw [hcap] at hz
        show L' z + ((F y).re : ℂ) = F (j z)
        rw [add_comm]; exact hv z (le_of_lt hz.1) (mem_ball_zero_iff.1 hz.2)
      · rw [hcap] at hz
        show φ * chi k + -chi k * (θ' z).im = _
        rw [ha z hz, add_comm]
    rw [e1, e2, N37_4Fin.pull_restrict hjd.differentiableOn hjj continuousOn_const hWH hjm,
      Fr.on (by rw [hWp]; exact hsub), N4_6FieldCompose.pullAdd_comp (U := hWin) (V := W) (W := hCap 1) (by rw [hWp]; exact Fr.hol.mono hsub)
        (by rw [hWp]; exact Fr.inj'.mono hsub) (by rw [hWp]; exact Fr.maps.mono_left hsub) (by rw [hWp]; exact Fr.cor.mono hsub)
        hjd.differentiableOn hjj hjm continuousOn_const]
    rfl
  · show Ψ (pt ((y:ℂ) + R*w)) = pt (((F y).re:ℂ) + L' w)
    rw [hv w h1 h2]; exact Fr.val _ (hb (hjb w h2)) (by rw [hji]; exact mul_nonneg hR.le h1)
  · have h1 : ‖(u:ℂ)‖ < 1 := by rwa [Complex.norm_real]
    have h2 := hv u (Complex.ofReal_im u).ge h1
    have h3 : (y:ℂ) + R*(u:ℂ) = ((y + R*u : ℝ) : ℂ) := by push_cast; ring
    rw [h3] at h2
    refine ⟨by rw [← h2, Complex.add_re, Complex.ofReal_re], Fr.real _ (hb ?_) (hs _ ?_)⟩ <;> (rw [← h3]; exact hjb _ h1)

end Frame

/-- The closed half-disk at `y`. -/
def hdat (y ρ : ℝ) : Set ℂ := {w | 0 ≤ w.im ∧ ‖w - y‖ ≤ ρ}

theorem hdat_near {y R u : ℝ} (hR : 0 < R) (hu : |u| ≤ 1/100) {w : ℂ} (hw : w ∈ hdat y (9/10*R)) : ∃ z ∈ near u (19/20), w = y + R*z := by
  have hRC : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have h1 : 0 < 1 - |u| := by linarith
  have h1C : ((1 - |u| : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
  refine ⟨(w - y)/R, ⟨((w - y)/R - u)/((1 - |u| : ℝ):ℂ), ⟨?_, ?_⟩, ?_⟩, by field_simp; ring⟩
  · rw [Complex.div_ofReal_im, Complex.sub_im, Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_im, sub_zero, sub_zero]
    exact div_nonneg (div_nonneg hw.1 hR.le) h1.le
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h1.le, div_le_iff₀ h1]
    have h2 : ‖(w - y)/(R:ℂ)‖ ≤ 9/10 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_iff₀ hR]; exact hw.2
    have h3 := norm_sub_le ((w - y)/(R:ℂ)) (u:ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h3
    linarith
  · show (u:ℂ) + ((1 - |u| : ℝ):ℂ)*(((w - y)/R - u)/((1 - |u| : ℝ):ℂ)) = _
    rw [mul_div_cancel₀ _ h1C]; ring

/-- **Lines from corresponding genuine points near `y`.** -/
theorem keeps_abs {U : Set (Word × (Curve × HField))} (hU : Marked k U) (Fr : Frame k Ψ F A O σ g h) {b d : Steps} {y R : ℝ} (hR : 0 < R)
    (hb : ball (y:ℂ) R ⊆ O) (hs : ∀ u : ℝ, (u:ℂ) ∈ ball (y:ℂ) R → 0 < σ.sign * u) {ξ v : ℝ} (hξ : |ξ - y| ≤ R/100) (hv : v = (F ξ).re)
    (mg : (b.word k ξ φ, (chd b k ξ φ g, mvf k ξ φ g)) ∈ U) (mh : (d.word k v φ, (chd d k v φ h, mvf k v φ h)) ∈ U)
    (hl : (d.line k v φ h).run 1 ∉ pt '' (F '' hdat y (9/10*R))) :
    Keeps Ψ (pt '' hdat y (9/10*R)) (b.line k ξ φ g) (d.line k v φ h) := by
  intro r hr hin
  obtain ⟨L', θ', M, h1⟩ := Fr.match_at (φ := φ) hR hb hs
  set u : ℝ := (ξ - y)/R with hu
  have hu1 : |u| ≤ 1/100 := by
    rw [hu, abs_div, abs_of_pos hR, div_le_iff₀ hR]; linarith
  have hu2 : u ∈ Ioo (-1:ℝ) 1 := abs_lt.1 (hu1.trans_lt (by norm_num))
  have hyu : y + R*u = ξ := by rw [hu, mul_div_cancel₀ _ hR.ne']; ring
  obtain ⟨h2, -⟩ := h1 u (hu1.trans_lt (by norm_num))
  rw [hyu] at h2
  obtain ⟨t', ht', hl'⟩ := chart_lines hU M hu2 (ξ := ξ) (v := v) (by
      show ξ = y + ((R:ℂ)*(u:ℂ)).re
      rw [← Complex.ofReal_mul, Complex.ofReal_re, hyu]) (by rw [hv]; exact h2.symm) mg mh (r := 19/20) ⟨by norm_num, by norm_num⟩ (t := r)
    ⟨hr.1, hr.2.le⟩ (by
      rintro p hp
      obtain ⟨w, hw, rfl⟩ := hin hp
      obtain ⟨z, hz, e⟩ := hdat_near hR hu1 hw
      exact ⟨z, hz, congrArg pt e.symm⟩)
  refine ⟨t', lt_of_le_of_ne ht'.2 fun e => hl ?_, hl'⟩
  subst e
  rw [← hl'.top]
  obtain ⟨w, hw, h3⟩ := hin ⟨r, ⟨hr.1, le_rfl⟩, rfl⟩
  show Ψ ((b.line k ξ φ g).run r) ∈ _
  rw [← h3]
  refine ⟨F w, ⟨w, hw, rfl⟩, (Fr.val w (hb ?_) hw.1).symm⟩
  rw [mem_ball_iff_norm]; linarith [hw.2]

/-- The lines seen from other roots. -/
theorem keeps_move {X L : Curve} {Z : Set Sph} (hX : X.Simple) (hL : L.Simple) (ξ v : ℝ) (h : Keeps Ψ Z X L) :
    Keeps (translate (-(v:ℂ)) ∘ Ψ ∘ translate (ξ:ℂ)) (translate (-(ξ:ℂ)) '' Z) (X.map (translate (-(ξ:ℂ)))) (L.map (translate (-(v:ℂ)))) := by
  obtain ⟨κ, hκ⟩ := exists_mv hX (-(ξ:ℂ))
  obtain ⟨κ', hκ'⟩ := exists_mv hL (-(v:ℂ))
  intro r hr hin
  obtain ⟨u, hu, rfl⟩ := hκ.surj ⟨hr.1, hr.2.le⟩
  have hu1 : u < 1 := (hκ.lt_one hu).1 hr.2
  have h2 := hκ.image_run h01 hu
  rw [hκ.zero] at h2
  rw [h2] at hin
  obtain ⟨q, hq, hl⟩ := h u ⟨hu.1, hu1⟩ fun p hp => by
    obtain ⟨p', hp', e⟩ := hin ⟨p, hp, rfl⟩
    rwa [← N5_2L.translate_injective _ e]
  have hq' : q ∈ Icc (0:ℝ) 1 := ⟨hl.let_, hq.le⟩
  refine ⟨κ' q, (hκ'.lt_one hq').2 hq, ?_⟩
  have h3 := hκ'.lkR h01 hq' hl
  rw [hκ'.zero] at h3
  have h4 := (hκ.lkL (g := translate (-(v:ℂ)) ∘ Ψ ∘ translate (ξ:ℂ)) (γ := (L.map (translate (-(v:ℂ)))).run) (t₀ := 0) (t₁ := κ' q) h01 hu).2 (by
    have e : ((translate (-(v:ℂ)) ∘ Ψ ∘ translate (ξ:ℂ)) ∘ translate (-(ξ:ℂ))) ∘ X.run = translate (-(v:ℂ)) ∘ Ψ ∘ X.run := by
      funext s; show translate _ (Ψ (translate (ξ:ℂ) (translate (-(ξ:ℂ)) _))) = _
      rw [trn_forth]; rfl
    rw [e]; exact h3)
  rw [hκ.zero] at h4
  exact h4

end IGBlueprint.Lib.N62_6Fin
