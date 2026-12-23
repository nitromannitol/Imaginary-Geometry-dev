import IGBlueprint.Lib.N79_1FedPtdStp
import IGBlueprint.Lib.N79_1FedTafZst

/-!
# `DoorRun` of node 79.1: the cap, read in the door

`DoorCh`: the chart `Ψ` of the cap into the half disc of the door, `f ∘ Ψ` is the logarithmic coordinate `Υ` of the cap. `exists_doorCh`: it exists near each real point which `f` reaches.
`DoorCh.field`: the field in the door is the field of the cap, read by the inverse of `Ψ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N79_1FedPtd

open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1Fed.Cha IGBlueprint.Lib.N79_1Fed.Taf
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N47_2FinLaw (argMul)

variable {q st c ε c' ε' x₁ δ ξ : ℝ} {o : Opening} {f Υ Ψ : ℂ → ℂ} {a A : ℂ → ℝ}

/-- The chart `Ψ` of the cap `o` near `x₁` into the disc of the chart `f`. -/
structure DoorCh (o : Opening) (c ε : ℝ) (f Υ Ψ : ℂ → ℂ) (x₁ δ : ℝ) : Prop where
  cap : CapCh o Υ x₁ δ
  good : N79_1Fed.Cha.Good Ψ x₁ δ
  maps : ∀ z ∈ ball (x₁ : ℂ) δ, Ψ z ∈ ball ((-c : ℝ) : ℂ) (2 * ε)
  comp : ∀ z ∈ ball (x₁ : ℂ) δ, f (Ψ z) = Υ z

/-- A chart takes only real points to real points. -/
theorem good_real {x r : ℝ} (h : N79_1Fed.Cha.Good f x r) {z : ℂ} (hz : z ∈ ball (x : ℂ) r) (h0 : (f z).im = 0) : z.im = 0 := by
  rcases lt_trichotomy z.im 0 with h1 | h1 | h1
  · have := N79_1FedCon.low h.cht hz h1; linarith
  · exact h1
  · have := h.cht.up z hz h1; linarith

theorem exists_doorCh (hf : N79_1Fed.Cha.Good f (-c) (2 * ε)) (hc : CapCh o Υ x₁ δ) (hξ : (ξ : ℂ) ∈ ball ((-c : ℝ) : ℂ) (2 * ε)) (e : Υ x₁ = f ξ) :
    ∃ Ψ δ', 0 < δ' ∧ δ' ≤ δ ∧ DoorCh o c ε f Υ Ψ x₁ δ' ∧ Ψ x₁ = ξ := by
  have hx : (x₁ : ℂ) ∈ ball (x₁ : ℂ) δ := mem_ball_self hc.good.cht.pos
  have hop : IsOpen (f '' ball ((-c : ℝ) : ℂ) (2 * ε)) := N24_3Fin.isOpen_image isOpen_ball hf.cht.diff hf.cht.inj
  obtain ⟨σ, hσ, hsub⟩ := Metric.isOpen_iff.1 hop (Υ x₁) (e ▸ mem_image_of_mem f hξ)
  have hct : ContinuousAt Υ x₁ := hc.good.cht.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 hct σ hσ
  have hδ' : 0 < min δ η := lt_min hc.good.cht.pos hη
  have hc' := hc.shrink hδ' (min_le_left _ _)
  set δ' := min δ η
  set b := bk f (-c) (2 * ε) with hb
  have him : ∀ z ∈ ball (x₁ : ℂ) δ', ∃ u ∈ ball ((-c : ℝ) : ℂ) (2 * ε), f u = Υ z := fun z hz =>
    hsub (hη' ((mem_ball.1 hz).trans_le (min_le_right _ _)))
  have hbs : ∀ z ∈ ball (x₁ : ℂ) δ', b (Υ z) ∈ ball ((-c : ℝ) : ℂ) (2 * ε) ∧ f (b (Υ z)) = Υ z ∧ HasDerivAt b (deriv f (b (Υ z)))⁻¹ (Υ z) := fun z hz => by
    obtain ⟨u, hu, eu⟩ := him z hz
    have h1 : b (Υ z) = u := by rw [← eu]; exact bk_left hf hu
    have h2 := SmallGammaGeodesics.CC.hasDerivAt_leftInv isOpen_ball hf.cht.diff hf.cht.inj (fun z hz => bk_left hf hz) ⟨u, hu, eu⟩
    rw [h1]; exact ⟨hu, eu, by rw [← h1]; exact h2⟩
  have hd : ∀ z ∈ ball (x₁ : ℂ) δ', HasDerivAt (fun z => b (Υ z)) ((deriv f (b (Υ z)))⁻¹ * deriv Υ z) z := fun z hz =>
    (hbs z hz).2.2.comp z (hc'.good.cht.diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hreal : ∀ t : ℝ, |t - x₁| < δ' → (b (Υ t)).im = 0 := fun t ht => by
    have ht' := N79_1Fed.Cha.real_mem.2 ht
    refine good_real hf (hbs t ht').1 ?_
    rw [(hbs t ht').2.1]; exact hc'.good.cht.real t ht
  refine ⟨fun z => b (Υ z), δ', hδ', min_le_left _ _, ⟨hc', ⟨⟨hδ', fun z hz => (hd z hz).differentiableAt.differentiableWithinAt, ?_, hreal, ?_⟩, ?_, ?_⟩,
    fun z hz => (hbs z hz).1, fun z hz => (hbs z hz).2.1⟩, by show b (Υ x₁) = ξ; rw [e]; exact bk_left hf hξ⟩
  · intro z hz w hw h
    refine hc'.good.cht.inj hz hw ?_
    rw [← (hbs z hz).2.1, ← (hbs w hw).2.1]; exact congrArg f h
  · intro z hz h0
    refine hf.low _ (hbs z hz).1 ?_
    rw [(hbs z hz).2.1]; exact hc'.good.cht.up z hz h0
  · intro z hz h0
    refine hc'.good.low z hz ?_
    rw [← (hbs z hz).2.1]; exact hf.cht.up _ (hbs z hz).1 h0
  · intro t ht
    have ht' := N79_1Fed.Cha.real_mem.2 ht
    rw [(hd t ht').deriv]
    obtain ⟨d1, d2⟩ := hc'.good.der t ht
    have e1 : b (Υ t) = (((b (Υ t)).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hreal t ht])
    have h3 := (hbs t ht').1
    rw [e1] at h3 ⊢
    obtain ⟨d3, d4⟩ := hf.der _ (N79_1Fed.Cha.real_mem.1 h3)
    set u := deriv f (((b (Υ t)).re : ℝ) : ℂ)
    have e2 : u = ((u.re : ℝ) : ℂ) := Complex.ext rfl (by simp [d4])
    have e3 : deriv Υ t = (((deriv Υ t).re : ℝ) : ℂ) := Complex.ext rfl (by simp [d2])
    rw [e2, e3, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact ⟨by rw [Complex.ofReal_re]; exact mul_pos (inv_pos.2 d3) d1, Complex.ofReal_im _⟩

/-- **The field in the door is the field of the cap.** -/
theorem DoorCh.field (L : DoorCh o c ε f Υ Ψ x₁ δ) (hv : o.valid) (hf : Into c ε f a) {C : ℝ} (hs : o.a.strength q = st) (hcal : o.calibration q 0 C = 0)
    (a1 : ContinuousOn A (ball (x₁ : ℂ) δ)) (a2 : ∀ z ∈ ball (x₁ : ℂ) δ, ArgOf (A z) (deriv Ψ z)) (a3 : ∀ t : ℝ, |t - x₁| < δ → A t = 0) (hε : 0 < ε')
    (hc : ∀ ζ : ℂ, ‖ζ + c'‖ < 2 * ε' → ζ ∈ Ψ '' ball (x₁ : ℂ) δ) (φ : DiskField) :
    discRead q st c' ε' f a φ = coordField (halfDisc c' ε') (bk Ψ x₁ δ) (fun ζ => -A (bk Ψ x₁ δ ζ)) (chi q) (o.localField q 0 C φ) := by
  have hR := hv.2.1
  have hxB : (x₁ : ℂ) ∈ ball (x₁ : ℂ) δ := mem_ball_self L.good.cht.pos
  have hlt : ∀ ζ ∈ points (halfDisc c' ε'), 0 < ζ.im ∧ ‖ζ + c'‖ < 2 * ε' := fun ζ hζ => ⟨(mem_hd.1 hζ).1, by linarith [(mem_hd.1 hζ).2]⟩
  have hin : ∀ ζ ∈ points (halfDisc c' ε'), bk Ψ x₁ δ ζ ∈ ball (x₁ : ℂ) δ ∧ 0 < (bk Ψ x₁ δ ζ).im ∧ Ψ (bk Ψ x₁ δ ζ) = ζ := fun ζ hζ => by
    obtain ⟨h1, h2, -⟩ := bk_spec L.good hc (hlt ζ hζ).2
    exact ⟨h1, L.good.low _ h1 (by rw [h2]; exact (hlt ζ hζ).1), h2⟩
  -- the argument of the logarithmic coordinate
  have b1 : ContinuousOn (fun z => a (Ψ z) + A z) (ball (x₁ : ℂ) δ) := (hf.cont.comp L.good.cht.diff.continuousOn L.maps).add a1
  have b2 : ∀ z ∈ ball (x₁ : ℂ) δ, ArgOf (a (Ψ z) + A z) (deriv Υ z) := fun z hz => by
    have h1 := (hf.good.cht.diff.differentiableAt (isOpen_ball.mem_nhds (L.maps z hz))).hasDerivAt.comp z
      (L.good.cht.diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 : deriv Υ z = deriv f (Ψ z) * deriv Ψ z := by
      refine (h1.congr_of_eventuallyEq ?_).deriv
      filter_upwards [isOpen_ball.mem_nhds hz] with u hu using (L.comp u hu).symm
    rw [h2]; exact argMul (hf.arg _ (L.maps z hz)) (a2 z hz)
  have b3 : a (Ψ x₁) + A x₁ = 0 := by
    have h1 := L.good.cht.real x₁ (by simpa using L.good.cht.pos)
    have h2 : Ψ x₁ = (((Ψ x₁).re : ℝ) : ℂ) := Complex.ext rfl (by simp [h1])
    have h3 := L.maps x₁ hxB
    rw [h2] at h3 ⊢
    rw [hf.zero _ (N79_1Fed.Cha.real_mem.1 h3), a3 x₁ (by simpa using L.good.cht.pos), add_zero]
  have f1 : DifferentiableOn ℂ (bk Ψ x₁ δ) (points (halfDisc c' ε')) := fun ζ hζ =>
    (bk_spec L.good hc (hlt ζ hζ).2).2.2.differentiableAt.differentiableWithinAt
  have f2 : InjOn (bk Ψ x₁ δ) (points (halfDisc c' ε')) := fun a ha b hb e => by rw [← (hin a ha).2.2, ← (hin b hb).2.2, e]
  have f3 : MapsTo (bk Ψ x₁ δ) (points (halfDisc c' ε')) (points (hCap (2 * o.R))) := fun ζ hζ =>
    cap_pts.2 ⟨(hin ζ hζ).2.1, by linarith [L.cap.sub _ (hin ζ hζ).1]⟩
  have f4 : ContinuousOn (fun ζ => -chi q * -A (bk Ψ x₁ δ ζ)) (points (halfDisc c' ε')) :=
    continuousOn_const.mul (a1.comp f1.continuousOn fun ζ hζ => (hin ζ hζ).1).neg
  have hcapB : points (hCap (2 * o.R)) ⊆ ball (0 : ℂ) (3 * o.R) := fun z hz => mem_ball_zero_iff.2 (by linarith [(cap_pts.1 hz).2])
  have hconf := N24_1.opening_full_disk o (im_pos hv)
  have hcapH : points (hCap (2 * o.R)) ⊆ points hWin := fun z hz => (cap_pts.1 hz).1
  have g1 : DifferentiableOn ℂ o.f (points (hCap (2 * o.R))) := hconf.1.mono hcapH
  have g2 : InjOn o.f (points (hCap (2 * o.R))) := hconf.2.injOn.mono hcapH
  have g3 : MapsTo o.f (points (hCap (2 * o.R))) (points dWin) := hconf.2.mapsTo.mono_left hcapH
  have g4 : ContinuousOn (fun z => o.correction q 0 z - o.calibration q 0 C) (points (hCap (2 * o.R))) :=
    ((N24_1.continuousOn_correction o hR hv.2.2.1 q 0).mono hcapB).sub continuousOn_const
  have e1 := N4_6FieldCompose.pullAdd_comp g1 g2 g3 g4 f1 f2 f3 f4 φ
  unfold discRead coordField Opening.localField
  simp only at e1 ⊢
  refine Eq.trans ?_ e1.symm
  have key : ∀ ζ ∈ points (halfDisc c' ε'), f ζ = capT o (bk Ψ x₁ δ ζ) := fun ζ hζ => by
    obtain ⟨b1, b2, b3⟩ := hin ζ hζ
    rw [← L.cap.eq _ b1 b2.le, ← L.comp _ b1, b3]
  refine N79_1PosSta.pull_congr (fun ζ hζ => ?_) (fun ζ hζ => ?_) φ
  · obtain ⟨c1, c2, c3⟩ := hin ζ hζ
    show Complex.exp (Complex.I * f ζ) = o.f (bk Ψ x₁ δ ζ)
    rw [← cap_exp hv (L.cap.ball3 hv c1), key ζ hζ]
  · obtain ⟨c1, c2, c3⟩ := hin ζ hζ
    have h6 := L.cap.turning hv b1 b2 b3 c1 c2
    have h7 := key ζ hζ
    rw [← h7] at h6
    set z := bk Ψ x₁ δ ζ with hz
    have h8 : (o.lift z).im = (f ζ).re := by rw [h7, cap_re]
    show st * (f ζ).re - chi q * ((f ζ).re + π / 2 + a ζ) = o.correction q 0 z - o.calibration q 0 C + -chi q * -A z
    rw [hcal]
    unfold Opening.correction
    rw [hs, h6, h8, c3]
    ring

end IGBlueprint.Lib.N79_1FedPtd
