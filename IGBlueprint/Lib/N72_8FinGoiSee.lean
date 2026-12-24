import IGBlueprint.Lib.N72_8FinGoiDefs
import IGBlueprint.Lib.N72_6FinCar

/-!
# Node 72.8, `GoInner`: from the walk to the plane of the banks

`proj_facts`, `corr_cont`: the projection and the added function on a window. `plane_congr`: two samples whose fields agree in `U` have the same field in the plane of the
banks. `Ride.image`: a ride of the walk goes with the chart of a clear walk to a ride of the curve, in the field of the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Goi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_6Fin.Car (padd passage_eq chart_facts proj_val turn_neg)
open IGBlueprint.Lib.N72_6Fin (cone_pt)
open IGBlueprint.Lib.N72_5Fin (passageField)
open IGBlueprint.Lib.N46_3Fin (dpts)

theorem ne0 {z : ℂ} (hz : z ∈ H) : z ≠ 0 := fun e => by rw [e] at hz; exact lt_irrefl (0 : ℝ) hz

/-- The projection in the plane of the banks. -/
theorem proj_plane {z : ℂ} (hz : z ∈ H) : localCoord coneProjection z = Complex.exp (coverTurn z) := by
  show value (coneProjection (pt z)) = _
  rw [cone_pt (ne0 hz)]; rfl

variable {p : ConeProfile} {x y : DiskPair} {W : Window}

theorem proj_facts (hW : points W ⊆ H) : DifferentiableOn ℂ (localCoord coneProjection) (points W) ∧
    MapsTo (localCoord coneProjection) (points W) (points dWin) := by
  constructor
  · refine (DifferentiableOn.cexp (f := coverTurn) ?_).congr fun z hz => proj_plane (hW hz)
    exact (differentiableOn_const _).div differentiableOn_id fun y hy => ne0 (hW hy)
  · intro z hz
    rw [dpts, proj_plane (hW hz)]
    show _ ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact turn_neg (hW hz)

theorem corr_cont : ContinuousOn (corr p) H := by
  have c1 : ContinuousOn coverTurn H := continuousOn_const.div continuousOn_id fun y hy => ne0 hy
  have c2 : ContinuousOn Complex.arg H := N57_2Fin.arg_contH
  exact ((continuousOn_const.sub (continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.mul c2)).add (Complex.continuous_im.comp_continuousOn c1)))).sub
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn c1))).add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn c1))

/-- **Two samples whose fields agree in `U` have the same field in the plane**, on a window over `U`. -/
theorem plane_congr (hW : points W ⊆ H) (hi : InjOn (localCoord coneProjection) (points W)) {U : Window}
    (h : restrictField (U ⊓ dWin) (p.signed x) = restrictField (U ⊓ dWin) (p.signed y)) (hU : MapsTo (localCoord coneProjection) (points W) (points U)) :
    plane p x W = plane p y W := by
  obtain ⟨h1, h2⟩ := proj_facts hW
  have hle : U ⊓ dWin ≤ dWin := inf_le_right
  have h3 : restrictField (U ⊓ dWin) x.2 = restrictField (U ⊓ dWin) y.2 := by
    have e : ∀ x : DiskPair, p.signed x = x.2 + regular dWin (fun z => insertion (p.circular.strength p.K) (-p.b) (z - 0)) := fun _ => rfl
    rw [e x, e y, N4_1.restrictField_add hle, N4_1.restrictField_add hle] at h
    exact add_right_cancel h
  have hc := (corr_cont (p := p)).mono hW
  have hm : MapsTo (localCoord coneProjection) (points W) (points (U ⊓ dWin)) := fun z hz => ⟨hU hz, h2 hz⟩
  show pullAdd W _ _ (-x.2) = pullAdd W _ _ (-y.2)
  rw [← N25_6Fin.pullAdd_restr h1 hi hm hle hc (-x.2), ← N25_6Fin.pullAdd_restr h1 hi hm hle hc (-y.2)]
  congr 1
  refine DFunLike.ext _ _ fun φ => ?_
  have h4 := DFunLike.congr_fun h3 φ
  rw [N2_3R.restrictField_apply hle, N2_3R.restrictField_apply hle] at h4 ⊢
  show -(x.2 _) = -(y.2 _)
  rw [h4]

variable {C : Set Sample} {θ : ℝ} {R B : Curve} {G : HField} {w₀ : ℝ} {f : SphereMap} {af : ℂ → ℝ} {V : Window} {κ' : ℝ → ℝ} {q w : ℝ}

/-- **The ride goes with the chart to the plane of the banks.** -/
theorem rides_image (hr : Rides C (dual p.K) θ G R w₀) (hf1 : ∀ z ∈ H, f (pt z) = pt (localCoord f z)) (hfd : DifferentiableOn ℂ (localCoord f) H)
    (hfm : MapsTo (localCoord f) H H) (hfi : InjOn (localCoord f) H) (hpi : InjOn (localCoord (coneProjection ∘ f)) H) (haf : Lift H (localCoord f) af)
    (hV : points V ⊆ H) (hG : restrictField V G = restrictField V (passageField p x f af)) (hW : points W ⊆ H)
    (hWi : InjOn (localCoord coneProjection) (points W)) (hRV : ∀ z, R.run w₀ = pt z → z ∈ points V ∧ localCoord f z ∈ points W)
    (hw₀ : w₀ ∈ Ioo q w) (k1 : ContinuousOn κ' (Icc q w)) (k2 : MonotoneOn κ' (Icc q w)) (k3 : MapsTo κ' (Icc q w) (Ioo 0 1))
    (k4 : ∀ v ∈ Icc q w, B.run (κ' v) = f (R.run v)) : Rides C (dual p.K) θ (plane p x W) B (κ' w₀) := by
  obtain ⟨v, X, h, φ, a, s₀, ρ, ε, κ, r⟩ := hr
  set z₀ := X.η s₀.toNNReal with hz₀
  have hεs : s₀ ∈ Icc (s₀ - ε) (s₀ + ε) := ⟨by linarith [r.eps], by linarith [r.eps]⟩
  have hzb : z₀ ∈ ball z₀ ρ := mem_ball_self r.rad
  have hφH : MapsTo φ (ball z₀ ρ) H := fun z hz => by
    have := r.maps hz
    exact this
  -- the smaller disc
  obtain ⟨m1, m2⟩ := hRV (φ z₀) (by rw [← r.at_]; exact (r.run s₀ hεs).2)
  have c1 : ContinuousAt φ z₀ := (r.diff.differentiableAt (isOpen_ball.mem_nhds hzb)).continuousAt
  have c2 : ContinuousAt (localCoord f) (φ z₀) := (hfd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hφH hzb))).continuousAt
  have e1 : ∀ᶠ z in 𝓝 z₀, φ z ∈ points V ∧ localCoord f (φ z) ∈ points W :=
    (c1.eventually (V.isOpen.mem_nhds m1)).and ((c2.comp c1).eventually (W.isOpen.mem_nhds m2))
  obtain ⟨ρ₁, hρ₁, e2⟩ := Metric.eventually_nhds_iff_ball.1 e1
  set ρ' := min ρ ρ₁ with hρ'
  have hρ0 : 0 < ρ' := lt_min r.rad hρ₁
  have hsub : ball z₀ ρ' ⊆ ball z₀ ρ := ball_subset_ball (min_le_left _ _)
  have e3 : ∀ z ∈ ball z₀ ρ', φ z ∈ points V ∧ localCoord f (φ z) ∈ points W := fun z hz => e2 z (ball_subset_ball (min_le_right _ _) hz)
  -- the shorter piece
  have hηc : ContinuousAt (fun s : ℝ => X.η s.toNNReal) s₀ := (r.reg.cont.comp continuous_real_toNNReal).continuousAt
  have hκc : ContinuousAt κ s₀ := r.cont.continuousAt (Icc_mem_nhds (by linarith [r.eps]) (by linarith [r.eps]))
  have e4 : ∀ᶠ s in 𝓝 s₀, X.η s.toNNReal ∈ ball z₀ ρ' ∧ κ s ∈ Ioo q w :=
    (hηc.eventually (isOpen_ball.mem_nhds (mem_ball_self hρ0))).and (hκc.eventually (by rw [r.at_]; exact Ioo_mem_nhds hw₀.1 hw₀.2))
  obtain ⟨δ, hδ, e5⟩ := Metric.eventually_nhds_iff_ball.1 e4
  set ε' := min ε (δ / 2) with hε'
  have hε0 : 0 < ε' := lt_min r.eps (half_pos hδ)
  have hεε : ε' ≤ ε := min_le_left _ _
  have hεδ : ε' ≤ δ / 2 := min_le_right _ _
  have hI : Icc (s₀ - ε') (s₀ + ε') ⊆ Icc (s₀ - ε) (s₀ + ε) := Icc_subset_Icc (by linarith) (by linarith)
  have e6 : ∀ s ∈ Icc (s₀ - ε') (s₀ + ε'), X.η s.toNNReal ∈ ball z₀ ρ' ∧ κ s ∈ Ioo q w := fun s hs =>
    e5 s (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hκI : MapsTo κ (Icc (s₀ - ε') (s₀ + ε')) (Icc q w) := fun s hs => Ioo_subset_Icc_self (e6 s hs).2
  have hrun : ∀ s ∈ Icc (s₀ - ε') (s₀ + ε'), B.run (κ' (κ s)) = pt (localCoord f (φ (X.η s.toNNReal))) := fun s hs => by
    rw [k4 _ (hκI hs), (r.run s (hI hs)).2, hf1 _ (hφH (hsub (e6 s hs).1))]
  -- the field
  have hpts : points (win (ball z₀ ρ')) = ball z₀ ρ' := isOpen_ball.interior_eq
  have hpts0 : points (win (ball z₀ ρ)) = ball z₀ ρ := isOpen_ball.interior_eq
  have hle : win (ball z₀ ρ') ≤ win (ball z₀ ρ) := by
    show points (win (ball z₀ ρ')) ⊆ points (win (ball z₀ ρ)); rw [hpts, hpts0]; exact hsub
  have hup : win (ball z₀ ρ) ≤ hWin := by
    show points (win (ball z₀ ρ)) ⊆ points hWin
    rw [hpts0]; exact r.up
  have hHp : points hWin = H := rfl
  have hVle : V ≤ hWin := by show points V ⊆ points hWin; rw [hHp]; exact hV
  have hd' : DifferentiableOn ℂ φ (points (win (ball z₀ ρ'))) := by rw [hpts]; exact r.diff.mono hsub
  have hi' : InjOn φ (points (win (ball z₀ ρ'))) := by rw [hpts]; exact r.inj.mono hsub
  have ha' : ContinuousOn a (points (win (ball z₀ ρ'))) := by rw [hpts]; exact r.lift.1.mono hsub
  have hχa : ContinuousOn (fun z => -chi (dual p.K) * a z) (points (win (ball z₀ ρ'))) := continuousOn_const.mul ha'
  have hmV : MapsTo φ (points (win (ball z₀ ρ'))) (points V) := by rw [hpts]; exact fun z hz => (e3 z hz).1
  have hmW : MapsTo (localCoord f ∘ φ) (points (win (ball z₀ ρ'))) (points W) := by rw [hpts]; exact fun z hz => (e3 z hz).2
  have hφ' : MapsTo φ (points (win (ball z₀ ρ'))) H := fun z hz => hV (hmV hz)
  obtain ⟨g1, g2⟩ := proj_facts hW
  have hpv : ∀ z ∈ H, localCoord (coneProjection ∘ f) z = localCoord coneProjection (localCoord f z) := fun z hz => by
    show value (coneProjection (f (pt z))) = value (coneProjection (pt (localCoord f z))); rw [hf1 z hz]
  have q2 : DifferentiableOn ℂ (localCoord (coneProjection ∘ f)) (points hWin) := by
    rw [hHp]
    refine (DifferentiableOn.cexp (f := fun z => coverTurn (localCoord f z)) ?_).congr fun z hz => proj_val hf1 hfm hz
    exact (differentiableOn_const _).div hfd fun y hy => ne0 (hfm hy)
  have q3 : MapsTo (localCoord (coneProjection ∘ f)) (points hWin) (points dWin) := fun z hz => by
    rw [hHp] at hz
    rw [dpts, proj_val hf1 hfm hz]
    show _ ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact turn_neg (hfm hz)
  have hdc : DifferentiableOn ℂ (localCoord f ∘ φ) (points (win (ball z₀ ρ'))) := hfd.comp hd' hφ'
  have hic : InjOn (localCoord f ∘ φ) (points (win (ball z₀ ρ'))) := hfi.comp hi' hφ'
  have hac : ContinuousOn (fun z => af (φ z) + a z) (points (win (ball z₀ ρ'))) := (haf.1.comp hd'.continuousOn hφ').add ha'
  have hχc : ContinuousOn (fun z => -chi (dual p.K) * (af (φ z) + a z)) (points (win (ball z₀ ρ'))) := continuousOn_const.mul hac
  have key : coordField (win (ball z₀ ρ')) φ a (chi (dual p.K)) G =
      coordField (win (ball z₀ ρ')) (localCoord f ∘ φ) (fun z => af (φ z) + a z) (chi (dual p.K)) (plane p x W) := by
    show pullAdd _ φ (fun z => -chi (dual p.K) * a z) G = pullAdd _ (localCoord f ∘ φ) (fun z => -chi (dual p.K) * (af (φ z) + a z)) (pullAdd W _ _ (-x.2))
    rw [← N25_6Fin.pullAdd_restr hd' hi' hmV hVle hχa G, hG,
      N25_6Fin.pullAdd_restr hd' hi' hmV hVle hχa, passage_eq,
      N4_6FieldCompose.pullAdd_comp q2 (by rw [hHp]; exact hpi) q3 (by rw [hHp]; exact N72_6Fin.Car.padd_cont hfd hfm haf.1) hd' hi' (fun z hz => hVle (hmV hz))
        hχa,
      N4_6FieldCompose.pullAdd_comp g1 hWi g2 ((corr_cont (p := p)).mono hW) hdc hic hmW hχc]
    refine N21_2Fin.pullAdd_congr_window _ (fun z hz => hpv _ (hφ' hz)) fun z hz => ?_
    simp only [padd, corr, Function.comp_apply]
    ring
  have hfld : restrictField (win (ball z₀ ρ')) h =
      shift (coordField (win (ball z₀ ρ')) (localCoord f ∘ φ) (fun z => af (φ z) + a z) (chi (dual p.K)) (plane p x W)) (θ * chi (dual p.K)) := by
    rw [← key, ← N21_2.restrictField_trans hle hup h, r.fld, N29_12Fin.restrict_shift hle]
    congr 1
    exact N21_2.restrictField_pullAdd hle (by rw [hpts0]; exact r.diff) (by rw [hpts0]; exact r.inj) (by rw [hpts0]; exact r.maps)
      (by rw [hpts0]; exact continuousOn_const.mul r.lift.1) G
  refine ⟨v, X, h, localCoord f ∘ φ, fun z => af (φ z) + a z, s₀, ρ', ε', κ' ∘ κ,
    { ready := r.ready, reg := r.reg, rad := hρ0, eps := hε0, low := hεε.trans_lt r.low
      high := (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt r.high
      good := r.good.mono fun s hs hs' => hs ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      up := hsub.trans r.up
      diff := by rw [← hpts]; exact hdc
      inj := by rw [← hpts]; exact hic
      maps := by rw [← hpts]; exact hmW
      lift := N14_1.lift_comp_on isOpen_ball QuantumZipper.isOpen_H hfd (r.diff.mono hsub) (hφH.mono_left hsub) haf ⟨r.lift.1.mono hsub, fun z hz => r.lift.2 z (hsub hz)⟩
      fld := hfld
      cont := k1.comp (r.cont.mono hI) hκI
      mono := fun s hs s' hs' hss => ?_
      mem := fun s hs => k3 (hκI hs)
      at_ := congrArg κ' r.at_
      run := fun s hs => ⟨(e6 s hs).1, hrun s hs⟩ }⟩
  refine lt_of_le_of_ne (k2 (hκI hs) (hκI hs') (r.mono.monotoneOn (hI hs) (hI hs') hss.le)) fun e => ?_
  have h1 : pt (localCoord f (φ (X.η s.toNNReal))) = pt (localCoord f (φ (X.η s'.toNNReal))) := by rw [← hrun s hs, ← hrun s' hs']; exact congrArg B.run e
  have h2 := hic (by rw [hpts]; exact (e6 s hs).1) (by rw [hpts]; exact (e6 s' hs').1) (OnePoint.coe_injective h1)
  have hl : ∀ o ∈ Icc (s₀ - ε') (s₀ + ε'), ((o.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ X.life := fun o ho =>
    ((ENNReal.ofReal_le_ofReal (hI ho).2).trans_lt r.high).le
  have h3 := r.reg.inj (hl s hs) (hl s' hs') h2
  have h4 : (0 : ℝ) ≤ s := by linarith [(hI hs).1, r.low]
  have h5 : (0 : ℝ) ≤ s' := by linarith [(hI hs').1, r.low]
  exact hss.ne ((Real.toNNReal_eq_toNNReal_iff h4 h5).1 h3)

end IGBlueprint.Lib.N72_8Fin.Goi
