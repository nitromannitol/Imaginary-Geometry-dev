import IGBlueprint.Lib.N72_8FinLanAng

/-!
# Node 72.8, `OldRay`: which angles are right

`cal_read`: the angle on a sheet, for a GIVEN argument `ω` over the window of the frame which reads the field. `cal_uniq`: two right angles at one point differ by full turns.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ory

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_8Fin.Lan
open Goi (plane corr corr_cont proj_facts proj_plane ne0)

variable {p : ConeProfile}

/-- The argument `ω` over the window of the frame reads the field of the disc. -/
structure Reads (p : ConeProfile) (e : N72_2Fin.Frame) (ω : ℂ → ℝ) : Prop where
  cont : ContinuousOn ω (points e.overlap)
  arg : ∀ z ∈ points e.overlap, ArgOf (ω z) z
  read : ∀ h : DiskField, coordField e.overlap (localCoord (InverseOn e.chart (closure half))) e.θ (chi p.K) (e.field h) =
      restrictField e.overlap h + regular e.overlap (fun z => p.circular.strength p.K * ω z - p.b * Real.log ‖z‖)

/-- **The right angle on each sheet**, for a given argument. (ADAPTED COPY of `Lan.cal_turn`, where the argument is only one which exists.) -/
theorem cal_read (hf : N72_3Fin.Fit p) {e : N72_2Fin.Frame} (he : e.Good p) {ω : ℂ → ℝ} (R : Reads p e ω) (x : DiskPair) (s : Side) {P : ℂ} (hP : P ∈ H)
    (hPo : localCoord coneProjection P ∈ points e.overlap) {j₀ : ℤ} (hj₀ : (coverTurn P).im = ω (localCoord coneProjection P) + 2 * π * j₀) :
    Cal p e x s (ang p s j₀ j₀) P := by
  have hp : p.good := hf.1
  have hK := N72_6Fin.Gen.K_pos hp
  obtain ⟨-, -, hwm⟩ := he.window
  obtain ⟨hG1, hG2, hG3, hG4⟩ := he.hol
  obtain ⟨hω, hA, hread⟩ := R
  set π' := localCoord coneProjection with hπ'
  set G := localCoord (InverseOn e.chart (closure half)) with hG
  have hcp : ∀ z ∈ H, coneProjection (pt z) = pt (π' z) := fun z hz => by
    rw [hπ', proj_plane hz]; exact N72_6Fin.cone_pt (ne0 hz)
  have hGpt : ∀ y ∈ points e.overlap, InverseOn e.chart (closure half) (pt y) = pt (G y) ∧ G y ∈ H := fun y hy => by
    obtain ⟨w, hw, e1⟩ := hwm ⟨y, hy, rfl⟩
    have e2 : G y = w := by show value (InverseOn e.chart (closure half) (pt y)) = w; rw [← e1]; rfl
    rw [e2]; exact ⟨e1.symm, hw⟩
  obtain ⟨δ, hδ, bH, bi, bO, j, hj⟩ := ang_ball hω hA hP hPo
  obtain rfl : j = j₀ := by
    have h1 := (hj P (mem_ball_self hδ)).symm.trans hj₀
    exact_mod_cast mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (add_left_cancel h1)
  set B := ball P δ with hB
  have hBo : IsOpen B := isOpen_ball
  have hWp : points (win B) = B := hBo.interior_eq
  have dπ : DifferentiableOn ℂ π' B := by have := (proj_facts (W := win B) (by rw [hWp]; exact bH)).1; rwa [hWp] at this
  have hneg := N47_2FinLaw.conf_neginv
  set J : ℂ → ℂ := fun z => -(G (π' z))⁻¹ with hJ
  have hJH : ∀ z ∈ B, J z ∈ H := fun z hz => hneg.maps (hGpt _ (bO hz)).2
  have hJd : DifferentiableOn ℂ J B := hneg.hol.comp (hG1.comp dπ bO) fun z hz => (hGpt _ (bO hz)).2
  have hJi : InjOn J B := fun z hz w hw h => bi hz hw (hG2 (bO hz) (bO hw) (hneg.inj (hGpt _ (bO hz)).2 (hGpt _ (bO hw)).2 h))
  obtain ⟨F, F1, F2, F3⟩ := N30_1FinKoebe.lim_inverse hBo hJd hJi
  set D := J '' B with hD
  have hDo : IsOpen D := QuantumZipper.CA.isOpen_image_of_injOn' hBo hJd hJi
  have hDH : D ⊆ H := by rintro _ ⟨z, hz, rfl⟩; exact hJH z hz
  have hDp : points (win D) = D := hDo.interior_eq
  have hFi : InjOn F D := fun a ha b hb h => by rw [← (F2 a ha).2, ← (F2 b hb).2, h]
  have hFB : MapsTo F D B := fun w hw => (F2 w hw).1
  have hGw : ∀ w ∈ D, -w⁻¹ = G (π' (F w)) := fun w hw => by
    conv_lhs => rw [← (F2 w hw).2]
    show -(-(G (π' (F w)))⁻¹)⁻¹ = _
    rw [inv_neg, neg_neg, inv_inv]
  set α : ℂ → ℝ := fun w => -(e.θ (π' (F w)) + (coverTurn (F w)).im + π / 2 - 2 * (F w).arg - 2 * (π - w.arg)) with hα
  have cF : ContinuousOn F D := F1.continuousOn
  have cπF : ContinuousOn (fun w => π' (F w)) D := dπ.continuousOn.comp cF hFB
  have cθ : ContinuousOn (fun w => e.θ (π' (F w))) D := hG3.comp cπF fun w hw => bO (hFB hw)
  have cω : ContinuousOn (fun w => ω (π' (F w))) D := hω.comp cπF fun w hw => bO (hFB hw)
  have cH : ContinuousOn Complex.arg H := N57_2Fin.arg_contH
  have cA : ContinuousOn (fun w => (F w).arg) D := cH.comp cF fun w hw => bH (hFB hw)
  have cT : ContinuousOn (fun w => coverTurn (F w)) D :=
    ContinuousOn.comp (t := H) (fun z hz => (turn_deriv hz).continuousAt.continuousWithinAt) cF fun w hw => bH (hFB hw)
  have hαc : ContinuousOn α D := ((((cθ.add (Complex.continuous_im.comp_continuousOn cT)).add continuousOn_const).sub (continuousOn_const.mul cA)).sub
    (continuousOn_const.mul (continuousOn_const.sub (cH.mono hDH)))).neg
  refine ⟨D, F, α, win B, ⟨hDo, hDH, F1, hFi, by rwa [hWp], by rwa [hWp], by rwa [hWp], ⟨hαc, ?_⟩, ?_, ?_⟩, J P, ⟨P, mem_ball_self hδ, rfl⟩, F3 P (mem_ball_self hδ)⟩
  · intro w hw
    have hz := hFB hw
    have hne := (hGpt _ (bO hz)).2
    have dG : HasDerivAt G (deriv G (π' (F w))) (π' (F w)) := (hG1.differentiableAt (e.overlap.isOpen.mem_nhds (bO hz))).hasDerivAt
    have dp : HasDerivAt π' (deriv π' (F w)) (F w) := (dπ.differentiableAt (hBo.mem_nhds hz)).hasDerivAt
    have dF : HasDerivAt F (deriv F w) w := (F1.differentiableAt (hDo.mem_nhds hw)).hasDerivAt
    have dN : HasDerivAt N7_1F.J (deriv N7_1F.J (G (π' (F w)))) (G (π' (F w))) := (hasDerivAt_inv (ne0 hne)).neg.differentiableAt.hasDerivAt
    have h1 := (dN.comp (F w) (dG.comp (F w) dp)).comp w dF
    have h2 : HasDerivAt (fun w => w) 1 w := hasDerivAt_id w
    have h3 := (h1.congr_of_eventuallyEq (eventuallyEq_of_mem (hDo.mem_nhds hw) fun y hy => ((F2 y hy).2).symm)).unique h2
    have h4 : ArgOf (-(2 * (G (π' (F w))).arg) + (e.θ (π' (F w)) + ((coverTurn (F w)).im + (π / 2 - 2 * (F w).arg))))
        (deriv N7_1F.J (G (π' (F w))) * (deriv G (π' (F w)) * deriv π' (F w))) :=
      N4_5X.argOf_mul (N9_5Fin.argOf_J' (ne0 hne)) (N4_5X.argOf_mul (hG4 _ (bO hz)) (proj_arg (bH hz)))
    have h5 := N27_1Fin.argOf_inv' h4
    rw [← eq_inv_of_mul_eq_one_right h3, ← hGw w hw, N72_6Fin.Car.arg_ninv (hDH hw)] at h5
    convert h5 using 1
    simp only [hα]; ring
  · intro w hw
    have hz := hFB hw
    obtain ⟨h1, h2⟩ := hGpt _ (bO hz)
    unfold tof
    rw [hcp _ (bH hz), h1, N72_6Fin.Fib.exch_pt h2]
    exact congrArg pt (F2 w hw).2
  · set κ := chi (dual p.K) with hκ
    have hK' : chi p.K = -κ := by rw [hκ, N72_4Fin.chi_neg hK, neg_neg]
    set m : ℂ → ℝ := fun z => p.circular.strength p.K * ω z - p.b * Real.log ‖z‖ with hm
    have hmc : ContinuousOn m (points e.overlap) := (continuousOn_const.mul hω).sub (continuousOn_const.mul
      (continuousOn_id.norm.log fun z hz => norm_ne_zero_iff.2 (hA z hz).1))
    have hWD : win D ≤ hWin := fun w hw => hDH (by have : w ∈ points (win D) := hw; rwa [hDp] at this)
    have hOW : e.overlap ≤ dWin := he.sub
    have mF : MapsTo (fun w => π' (F w)) (points (win D)) (points e.overlap) := by rw [hDp]; exact fun w hw => bO (hFB hw)
    have dF' : DifferentiableOn ℂ (fun w => π' (F w)) (points (win D)) := by rw [hDp]; exact dπ.comp F1 hFB
    have iF' : InjOn (fun w => π' (F w)) (points (win D)) := by rw [hDp]; exact bi.comp hFi hFB
    have mG : MapsTo G (points e.overlap) (points hWin) := fun y hy => (hGpt y hy).2
    set β : ℂ → ℝ := fun w => κ * (2 * w.arg - π) + κ * e.θ (π' (F w)) with hβ
    have cβ : ContinuousOn β (points (win D)) := by
      rw [hDp]; exact (continuousOn_const.mul ((continuousOn_const.mul (cH.mono hDH)).sub continuousOn_const)).add (continuousOn_const.mul cθ)
    have cχ : ContinuousOn (fun z => chi p.K * e.θ z) (points e.overlap) := continuousOn_const.mul hG3
    have f1 : pullAdd e.overlap G (fun z => chi p.K * e.θ z) (-(e.field x.2)) = restrictField e.overlap (-x.2) + regular e.overlap (fun z => -m z) := by
      rw [N34_5FinDsk.pull_neg hG1 hG2 mG cχ]
      have := hread x.2
      unfold coordField at this
      simp only [neg_mul] at this
      rw [this]
      refine N25_2.fld_ext fun φ => ?_
      have h1 : ∀ h : DiskField, restrictField e.overlap h φ = h (asTest dWin φ) := fun h => N2_3R.restrictField_apply hOW h φ
      show -(restrictField e.overlap x.2 φ + regular e.overlap m φ) = restrictField e.overlap (-x.2) φ + regular e.overlap (fun z => -m z) φ
      rw [h1, h1, N25_2.regular_apply (hmc.locallyIntegrableOn e.overlap.isOpen.measurableSet), N25_2.regular_apply (f := fun z => -m z) (hmc.neg.locallyIntegrableOn e.overlap.isOpen.measurableSet)]
      simp only [neg_mul, integral_neg]
      show _ = -(x.2 _) + _
      ring
    have f2 : restrictField (win D) (out p e x) = pullAdd (win D) (fun w => π' (F w)) (fun w => β w - m (π' (F w))) (-x.2) := by
      have cb : ContinuousOn (fun z : ℂ => chi (dual p.K) * (2 * z.arg - π)) (points hWin) :=
        continuousOn_const.mul ((continuousOn_const.mul cH).sub continuousOn_const)
      unfold out centeredOut
      rw [N21_2.restrictField_pullAdd (U := hWin) (V := hWin) hWD hneg.hol hneg.inj hneg.maps cb]
      simp only [sub_eq_add_neg]
      rw [← N72_4Fin.pull_reg (m := fun z => -m z) hOW dF' iF' mF cβ hmc.neg, ← f1, N4_6FieldCompose.pullAdd_comp hG1 hG2 mG cχ dF' iF' mF cβ]
      refine N14_1.pullAdd_congrOn (fun w hw => ?_) (fun w hw => ?_) _
      · rw [hDp] at hw; exact hGw w hw
      · simp only [hβ, hK']; ring
    have cc : ContinuousOn (fun w => corr p (F w) + -κ * α w) (points (win D)) := by
      rw [hDp]; exact (corr_cont.comp cF fun w hw => bH (hFB hw)).add (continuousOn_const.mul hαc)
    have f3 : pullAdd (win D) F (fun w => -κ * α w) (plane p x (win B)) = pullAdd (win D) (fun w => π' (F w)) (fun w => corr p (F w) + -κ * α w) (-x.2) := by
      obtain ⟨g1, g2⟩ := proj_facts (W := win B) (by rw [hWp]; exact bH)
      unfold plane
      rw [N4_6FieldCompose.pullAdd_comp g1 (by rwa [hWp]) g2 (by rw [hWp]; exact corr_cont.mono bH) (by rwa [hDp]) (by rwa [hDp]) (by rwa [hDp, hWp])
        (by rw [hDp]; exact continuousOn_const.mul hαc)]
      rfl
    unfold coordField
    rw [ang_val hp, N21_2.pullAdd_shift_window (by rwa [hDp]) (by rwa [hDp]) (by rwa [hDp, hWp]) (by rw [hDp]; exact continuousOn_const.mul hαc), f3, f2]
    have f4 := N21_2Fin.pullAdd_shift dF' iF' (fun w hw => hOW (mF hw)) cc 0 (-(p.circular.strength p.K * (2 * π * j)))
      (g' := fun w => β w - m (π' (F w))) (fun w hw => ?_) (-x.2)
    · rw [zero_sub, neg_neg] at f4
      rw [← f4, show shift (-x.2) 0 = -x.2 from N25_2.fld_ext fun φ => by rw [N25_2Pin.shift_apply]; ring]
    · rw [hDp] at hw
      have hz := bH (hFB hw)
      have h1 : Real.log ‖π' (F w)‖ = (coverTurn (F w)).re := by rw [hπ', proj_plane hz, Complex.norm_exp, Real.log_exp]
      have h2 := hj _ (hFB hw)
      simp only [hβ, hm, hα, corr, h1, h2, period, ← hκ]
      ring

section Uniq

variable {e : N72_2Fin.Frame} {x : DiskPair} {s : Side} {θ θ' : ℝ} {D D' : Set ℂ} {F F' : ℂ → ℂ} {α α' : ℂ → ℝ} {W W' : Window}

/-- The field of the frame near a point, read in a chart. -/
theorem cht_read (c : Cht p e x s θ D F α W) {B : Set ℂ} (hB : IsOpen B) (hBD : B ⊆ D) : restrictField (win B) (out p e x) =
    shift (pullAdd (win B) (fun w => localCoord coneProjection (F w)) (fun w => corr p (F w) + -chi (dual p.K) * α w) (-x.2)) ((s.θ - θ) * chi (dual p.K)) := by
  have hDp : points (win D) = D := c.opn.interior_eq
  have hBp : points (win B) = B := hB.interior_eq
  have hWD : win D ≤ hWin := fun w hw => c.up (by have : w ∈ points (win D) := hw; rwa [hDp] at this)
  have hle : win B ≤ win D := fun w hw => by
    have h1 : w ∈ points (win B) := hw
    rw [hBp] at h1
    show w ∈ points (win D)
    rw [hDp]; exact hBD h1
  have dF : DifferentiableOn ℂ F (points (win D)) := by rw [hDp]; exact c.diff
  have iF : InjOn F (points (win D)) := by rw [hDp]; exact c.inj
  have mF : MapsTo F (points (win D)) (points W) := by rw [hDp]; exact c.maps
  have cα : ContinuousOn (fun z => -chi (dual p.K) * α z) (points (win D)) := by rw [hDp]; exact continuousOn_const.mul c.lift.1
  obtain ⟨g1, g2⟩ := proj_facts c.half
  have hs : points (win B) ⊆ points (win D) := hle
  rw [← N28_2Fin.restrict_restrict hle hWD, c.fld]
  unfold coordField
  rw [N21_2.restrictField_pullAdd hle dF iF mF cα, N21_2.pullAdd_shift_window (dF.mono hs) (iF.mono hs) (mF.mono_left hs) (cα.mono hs)]
  unfold plane
  rw [N4_6FieldCompose.pullAdd_comp g1 c.proj g2 (corr_cont.mono c.half) (dF.mono hs) (iF.mono hs) (mF.mono_left hs) (cα.mono hs)]
  rfl

/-- A shift of a field over a window which is not empty is determined. -/
theorem shift_uniq {U : Window} (hU : (points U).Nonempty) {h : Fld U} {a b : ℝ} (e : shift h a = shift h b) : a = b := by
  obtain ⟨φ, hφ⟩ := N25_2Pin.exists_mass_one hU
  have h1 := DFunLike.congr_fun e φ
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, hφ] at h1
  linarith

/-- **Two right angles at one point differ by full turns.** -/
theorem cal_uniq (hk : 0 < chi (dual p.K)) {P : ℂ} (h : Cal p e x s θ P) (h' : Cal p e x s θ' P) : ∃ n : ℤ, θ' = θ + 2 * π * n := by
  obtain ⟨D, F, α, W, c, z, hz, hF⟩ := h
  obtain ⟨D', F', α', W', c', z', hz', hF'⟩ := h'
  have e1 : z' = z := by
    have h1 := c.sec z hz
    have h2 := c'.sec z' hz'
    rw [hF] at h1; rw [hF', h1] at h2
    exact (OnePoint.coe_injective h2).symm
  subst e1
  obtain ⟨o, -⟩ := cht_inv c
  have c1 : ContinuousAt F' z' := (c'.diff.differentiableAt (c'.opn.mem_nhds hz')).continuousAt
  have hev : ∀ᶠ w in 𝓝 z', F' w ∈ F '' D := c1.eventually (o.mem_nhds (by rw [hF', ← hF]; exact mem_image_of_mem _ hz))
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hev.and ((eventually_mem_set.2 (c.opn.mem_nhds hz)).and (eventually_mem_set.2 (c'.opn.mem_nhds hz'))))
  set B := ball z' δ with hB
  have hBo : IsOpen B := isOpen_ball
  have hBp : points (win B) = B := hBo.interior_eq
  have hFF : ∀ w ∈ B, F' w = F w := fun w hw => by
    obtain ⟨⟨v, hv, h2⟩, h3, h4⟩ := h1 w hw
    have h5 := c'.sec w h4
    rw [← h2, c.sec v hv] at h5
    rw [← h2, OnePoint.coe_injective h5]
  have hαα : ∃ n : ℤ, ∀ w ∈ B, α' w = α w + 2 * π * n := by
    have hd : ∀ w ∈ B, ArgOf (α' w) (deriv F w) := fun w hw => by
      have h2 := c'.lift.2 w (h1 w hw).2.2
      rwa [(eventuallyEq_of_mem (hBo.mem_nhds hw) hFF).deriv_eq] at h2
    have hd0 : ∀ w ∈ B, ArgOf (α w) (deriv F w) := fun w hw => c.lift.2 w (h1 w hw).2.1
    have m0 : z' ∈ B := mem_ball_self hδ
    obtain ⟨n, hn⟩ := N72_4Fin.arg_int (hd z' m0) (hd0 z' m0)
    refine ⟨n, fun w hw => ?_⟩
    refine N27_1Fin.lift_unique (X := ℂ) (S := B) (a := α') (b := fun w => α w + 2 * π * n) (w := fun w => deriv F w) (convex_ball _ _).isPreconnected (c'.lift.1.mono fun w hw => (h1 w hw).2.2)
      ((c.lift.1.mono fun w hw => (h1 w hw).2.1).add continuousOn_const) hd (fun w hw => ?_) m0 hn w hw
    have h2 := hd0 w hw
    refine ⟨h2.1, ?_⟩
    rw [mul_comm (2 * π) (n : ℝ), N21_2.cis_add, show cis ((n : ℝ) * (2 * π)) = 1 by simpa [mul_comm] using N21_2.cis_int n, mul_one]
    exact h2.2
  obtain ⟨n, hn⟩ := hαα
  refine ⟨-n, ?_⟩
  have r1 := cht_read c hBo fun w hw => (h1 w hw).2.1
  have r2 := cht_read c' hBo fun w hw => (h1 w hw).2.2
  rw [r1] at r2
  have hBH : points (win B) ⊆ H := by rw [hBp]; exact fun w hw => c.up (h1 w hw).2.1
  have fB : ∀ {q : ℂ → Prop}, (∀ w ∈ B, q w) → ∀ w ∈ points (win B), q w := fun h => by rw [hBp]; exact h
  have cF : DifferentiableOn ℂ F B := c.diff.mono fun w hw => (h1 w hw).2.1
  have mW : MapsTo F B (points W) := fun w hw => c.maps (h1 w hw).2.1
  obtain ⟨g1, g2⟩ := proj_facts c.half
  have dG : DifferentiableOn ℂ (fun w => localCoord coneProjection (F w)) (points (win B)) := by rw [hBp]; exact g1.comp cF mW
  have iG : InjOn (fun w => localCoord coneProjection (F w)) (points (win B)) := by
    rw [hBp]; exact c.proj.comp (c.inj.mono fun w hw => (h1 w hw).2.1) mW
  have mG : MapsTo (fun w => localCoord coneProjection (F w)) (points (win B)) (points dWin) := by rw [hBp]; exact g2.comp mW
  have cA : ContinuousOn (fun w => corr p (F w) + -chi (dual p.K) * α w) (points (win B)) := by
    rw [hBp]
    exact (corr_cont.comp cF.continuousOn fun w hw => c.half (mW hw)).add (continuousOn_const.mul (c.lift.1.mono fun w hw => (h1 w hw).2.1))
  have r3 : pullAdd (win B) (fun w => localCoord coneProjection (F' w)) (fun w => corr p (F' w) + -chi (dual p.K) * α' w) (-x.2) =
      shift (pullAdd (win B) (fun w => localCoord coneProjection (F w)) (fun w => corr p (F w) + -chi (dual p.K) * α w) (-x.2)) (-chi (dual p.K) * (2 * π * n)) := by
    have h4 := N21_2Fin.pullAdd_shift dG iG mG cA 0 (chi (dual p.K) * (2 * π * n)) (g' := fun w => corr p (F w) + -chi (dual p.K) * α' w)
      (fB fun w hw => by simp only [hn w hw]; ring) (-x.2)
    rw [N25_2Pin.shift_zero] at h4
    rw [show -chi (dual p.K) * (2 * π * n) = 0 - chi (dual p.K) * (2 * π * n) by ring, ← h4]
    exact N14_1.pullAdd_congrOn (fB fun w hw => by simp only [hFF w hw]) (fB fun w hw => by simp only [hFF w hw]) _
  rw [r3, N21_2Fin.shift_shift] at r2
  have h5 := shift_uniq ⟨z', by rw [hBp]; exact mem_ball_self hδ⟩ r2
  have h6 : chi (dual p.K) * (θ' - (θ + 2 * π * ((-n : ℤ) : ℝ))) = 0 := by push_cast; linear_combination h5
  rcases mul_eq_zero.1 h6 with h7 | h7
  · exact absurd h7 hk.ne'
  · linarith

end Uniq

end IGBlueprint.Lib.N72_8Fin.Ory
