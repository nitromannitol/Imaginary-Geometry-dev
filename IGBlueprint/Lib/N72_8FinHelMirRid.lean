import IGBlueprint.Lib.N72_8FinHelMirFld
import IGBlueprint.Lib.N72_8FinMirStg
import IGBlueprint.Lib.N69_2FinResB
import IGBlueprint.Lib.N47_2FinWalPth
import IGBlueprint.Lib.N9_4FinMirA

/-!
# Node 72.8, `MirStep'`: rides under the mirror

`reg_mir`: the mirrored strand is regular for the mirrored word. `later_mir`: the restart of the mirrored strand is the mirrored restart. `rides_mir`: a ride of the mirrored curve
in a mirrored field, with restarts in `bothOf C`, is a ride of the curve with restarts in `C` and the opposite angle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Mi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (reflStage reflStage_reflStage generated_refl)
open IGBlueprint.Lib.N8_4Fin (mir)
open IGBlueprint.Lib.N43_3Fin (flip flip_apply sigma_H)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_8Fin (Sample later later_gen later_rst)
open IGBlueprint.Lib.N69_2Fin (bothOf)
open IGBlueprint.Lib.N62_4 (futureStage)
open IGBlueprint.Lib.N72_6Fin.Mir (star2)

variable {v : Word} {X Z : Stage} {T : ℝ≥0}

theorem rightImage_of_left {w : ℝ≥0 → ℝ} {x : ℝ} {v : ℝ≥0 → ℝ} (h : InteractingSLE.IsLeftForceImage w x v) :
    InteractingSLE.IsRightForceImage (fun t => -w t) (-x) (fun t => -v t) := by
  obtain ⟨hw, hw0, hx, hv⟩ := InteractingSLE.Certify2426.isLeftForceImage_iff.1 h
  refine InteractingSLE.Certify2426.isRightForceImage_iff.2 ⟨hw.neg, by simp [hw0], by linarith, fun t => ?_⟩
  rw [hv t, neg_neg]

/-- **The mirrored strand is regular for the mirrored word.** -/
theorem reg_mir (h : Reg v X) : Reg v.swap (reflStage X) := by
  refine ⟨N15_3.frozen_swap h.fr, generated_refl h.gen, by show -X.W 0 = 0; rw [h.zero, neg_zero], fun t ht => ⟨fun i => ?_, fun i => ?_⟩, fun a ha b hb e => h.inj ha hb ?_⟩
  · obtain ⟨u, hu, he⟩ := (h.tr t ht).2 (Fin.cast (N15_3.len_swap_left v) i)
    refine ⟨fun r => -u r, by rw [N15_3.xL_swap]; exact N1_1.leftImage_of_right hu, fun r hr => ?_⟩
    show -X.V .right i.val r = -u r
    rw [← he hr]; rfl
  · obtain ⟨u, hu, he⟩ := (h.tr t ht).1 (Fin.cast (N15_3.len_swap_right v) i)
    refine ⟨fun r => -u r, by rw [N15_3.xR_swap]; exact rightImage_of_left hu, fun r hr => ?_⟩
    show -X.V .left i.val r = -u r
    rw [← he hr]; rfl
  · have h1 : -star (X.η a) = -star (X.η b) := e
    exact star_injective (neg_injective h1)

/-- **A restart under the mirror.** -/
theorem rst_mir (h : Rst X Z T) : Rst (reflStage X) (reflStage Z) T where
  ga := generated_refl h.ga
  gb := generated_refl h.gb
  Wa := h.Wa.neg
  Wb := h.Wb.neg
  a0 := by show -X.W 0 = 0; rw [h.a0, neg_zero]
  b0 := by show -Z.W 0 = 0; rw [h.b0, neg_zero]
  pos := h.pos
  lt := h.lt
  life := h.life
  shift s hs := by show -Z.W s = -X.W (T + s) - -X.W T; rw [h.shift s hs]; ring
  inj a ha b hb e := h.inj ha hb (star_injective (neg_injective (show -star (X.η a) = -star (X.η b) from e)))

/-- **The later path of the mirrored strand.** -/
theorem lifted_mir (h : Rst X Z T) : (reflStage X).liftedFuture T = (X.liftedFuture T).map mirror := by
  have h' := rst_mir h
  rw [N4_6Lifted.liftedFuture_eq h.ga h.gb h.Wa h.Wb h.a0 h.b0 h.pos h.lt h.life h.shift,
    N4_6Lifted.liftedFuture_eq h'.ga h'.gb h'.Wa h'.Wb h'.a0 h'.b0 h'.pos h'.lt h'.life h'.shift, mir_eq]
  exact pathM_refl (PathMeasurable.good_of_generated h.gb)

/-- The trace read off the driver of a generated stage. (ADAPTED COPY of `N2_3.ctrace_eq`.) -/
theorem ctrace_gen {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) : StageLaw.ctrace a.toDrive = a.η := by
  have hdt : (InteractingSLE.LP.drivingTrace (a.life, a.W)).2 = fun t : ℝ≥0 => a.η (min (t : ℝ≥0∞) a.life).toNNReal :=
    congrArg Prod.snd (InteractingSLE.LP.drivingTrace_eq hg.1 hW.continuousOn h0 fun _ _ => rfl)
  unfold StageLaw.ctrace
  rw [hdt, StageLaw.creg_eq (InteractingSLE.Exist.continuous_trace_min hg.1.2.1)]
  funext t
  exact N2_3.eta_min hg t

/-- **The restarted stage under the mirror.** -/
theorem later_mir (h : Rst X (later X v T) T) : later (reflStage X) v.swap T = reflStage (later X v T) := by
  have h' := rst_mir h
  have hl : ∀ s, (v.swap.atSide s).length = (v.atSide s.opp).length := fun s => by
    cases s
    · exact N15_3.len_swap_left v
    · exact N15_3.len_swap_right v
  refine N1_2.stage_ext (funext fun u => ?_) (funext fun s => funext fun i => funext fun u => ?_) rfl ?_
  · show -X.W (T + u) - -X.W T = -(X.W (T + u) - X.W T); ring
  · show (if i < (v.swap.atSide s).length then -X.V s.opp i (T + u) - -X.W T else 0) = -(if i < (v.atSide s.opp).length then X.V s.opp i (T + u) - X.W T else 0)
    rw [hl]
    split_ifs <;> ring
  · rw [← ctrace_gen h'.gb h'.Wb h'.b0]
    show StageLaw.ctrace (N62_4.futureDrive (reflStage X) T) = _
    unfold StageLaw.ctrace
    have e : (N62_4.futureDrive (reflStage X) T).W = (reflStage (later X v T)).W := funext fun u => by
      show StageLaw.reg (reflStage X).W (T + u) - StageLaw.reg (reflStage X).W T = _
      rw [StageLaw.reg_eq h'.Wa]
      show -X.W (T + u) - -X.W T = -(X.W (T + u) - X.W T); ring
    rw [e]; rfl

variable {C : Set Sample} {k θ : ℝ} {W W' : Window} {g : Fld W} {g' : Fld W'} {A : Curve} {t : ℝ}

theorem ball_mir {P : ℂ} {ρ : ℝ} {z : ℂ} : z ∈ ball (-star P) ρ ↔ -star z ∈ ball P ρ := by
  rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, show -star z - P = -star (z - -star P) by simp; ring, norm_neg, norm_star]

theorem ball_rd2 (P : ℂ) (ρ : ℝ) : Rd2 (win (ball P ρ)) (win (ball (-star P) ρ)) := fun z => by
  show z ∈ interior _ ↔ -star z ∈ interior _
  rw [isOpen_ball.interior_eq, isOpen_ball.interior_eq]; exact ball_mir

/-- **A ride of the mirrored curve is a ride of the curve.** -/
theorem rides_mir (hV : Rd2 W W') (hg : ∀ φ, g' φ = -g (rT hV φ)) (h : Goi.Rides (bothOf C) k θ g (mir A) t) : Goi.Rides C k (-θ) g' A t := by
  obtain ⟨v, X, h, φ, a, s₀, ρ, ε, κ, R⟩ := h
  have hη : ∀ s, (reflStage X).η s = -star (X.η s) := fun _ => rfl
  have hM : ∀ {z}, z ∈ ball (-star (X.η s₀.toNNReal)) ρ → -star z ∈ ball (X.η s₀.toNNReal) ρ := fun hz => ball_mir.1 hz
  have hb : points (win (ball (X.η s₀.toNNReal) ρ)) = ball (X.η s₀.toNNReal) ρ := isOpen_ball.interior_eq
  have hb' : points (win (ball (-star (X.η s₀.toNNReal)) ρ)) = ball (-star (X.η s₀.toNNReal)) ρ := isOpen_ball.interior_eq
  have hB := ball_rd2 (X.η s₀.toNNReal) ρ
  have hup : ball (-star (X.η s₀.toNNReal)) ρ ⊆ H := fun z hz => by have := sigma_H (R.up (hM hz)); rwa [star2] at this
  have hder : ∀ z, deriv (fun z => -star (φ (-star z))) z = star (deriv φ (-star z)) := fun z => N43_5Fin.deriv_mirror φ z
  have hdiff : DifferentiableOn ℂ (fun z => -star (φ (-star z))) (ball (-star (X.η s₀.toNNReal)) ρ) := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun v => φ (-v)) (star z) :=
      (R.diff.differentiableAt (isOpen_ball.mem_nhds (hM hz))).comp _ differentiableAt_id.neg
    have h3 : DifferentiableAt ℂ (fun v => star (φ (-star v))) z := by
      have := h1.star_star
      rw [star_star] at this
      exact this
    exact h3.neg.differentiableWithinAt
  have hinj : InjOn (fun z => -star (φ (-star z))) (ball (-star (X.η s₀.toNNReal)) ρ) := fun z hz w hw e =>
    star_injective (neg_injective (R.inj (hM hz) (hM hw) (star_injective (neg_injective e))))
  have hmaps : MapsTo (fun z => -star (φ (-star z))) (ball (-star (X.η s₀.toNNReal)) ρ) (points W') := fun z hz => (hV _).2 (by
    rw [star2]; exact R.maps (hM hz))
  have hlift : Lift (ball (-star (X.η s₀.toNNReal)) ρ) (fun z => -star (φ (-star z))) fun z => -a (-star z) := by
    refine ⟨(R.lift.1.comp N43_3Fin.sigma.continuous.continuousOn fun z hz => hM hz).neg, fun z hz => ?_⟩
    rw [hder]
    obtain ⟨m1, m2⟩ := R.lift.2 _ (hM hz)
    refine ⟨star_ne_zero.2 m1, ?_⟩
    rw [norm_star]
    conv_lhs => rw [m2]
    show (starRingEnd ℂ) _ = _
    rw [map_mul, Complex.conj_ofReal, N20_2.cis_neg_eq_conj]
  refine ⟨v.swap, reflStage X, flip h, fun z => -star (φ (-star z)), fun z => -a (-star z), s₀, ρ, ε, κ, N9_4Fin.ready_swap.2 R.ready, reg_mir R.reg, R.rad, R.eps, R.low, R.high, ?_,
    hup, hdiff, hinj, hmaps, hlift, ?_, R.cont, R.mono, R.mem, R.at_, fun s hs => ?_⟩
  · filter_upwards [R.good] with s hs hsI
    obtain ⟨h1, h2⟩ := hs hsI
    refine ⟨by rw [later_mir h1]; exact rst_mir h1, ?_⟩
    rw [reword_refl, lifted_mir h1, active_refl R.reg (reg_mir R.reg) h1.lt.le]
    exact h2.2
  · -- the field
    have hBH : win (ball (X.η s₀.toNNReal) ρ) ≤ hWin := fun z hz => R.up (hb ▸ hz)
    have hBH' : win (ball (-star (X.η s₀.toNNReal)) ρ) ≤ hWin := fun z hz => hup (hb' ▸ hz)
    show restrictField (win (ball (-star (X.η s₀.toNNReal)) ρ)) (flip h) = shift (coordField (win (ball (-star (X.η s₀.toNNReal)) ρ)) _ _ (chi k) g') (-θ * chi k)
    refine ContinuousLinearMap.ext fun ψ => ?_
    refine (N29_8Prop.restrict_apply hBH' (flip h) (φ := asTest hWin ψ) fun z => N4_7.asTest_apply hBH' ψ z).trans ?_
    rw [flip_apply, ← N29_8Prop.restrict_apply hBH h (ψ := rT hB ψ) fun z => by rw [N43_3Fin.mir_apply, N4_7.asTest_apply hBH', rT_apply], R.fld,
      N25_2Pin.shift_apply]
    refine Eq.trans ?_ (N25_2Pin.shift_apply _ _ ψ).symm
    have h1 := pull_mir (ρ := fun z => -star z) (m := 0) (c' := fun z => -chi k * -a (-star z)) (c := fun z => -chi k * a z) (rT hV) (fun _ _ => rfl) (fun z => star2 z)
      (fun φ => by rw [hg, zero_mul, add_zero]) (by rw [hb]; exact R.diff) (by rw [hb]; exact R.inj) (by rw [hb]; exact R.maps)
      (by rw [hb]; exact continuousOn_const.mul R.lift.1) (by rw [hb']; exact hdiff) (by rw [hb']; exact hinj) (by rw [hb']; exact hmaps)
      (by rw [hb']; exact continuousOn_const.mul hlift.1) hB (fun _ _ => rfl) (fun z _ => by rw [hder, norm_star]) (fun z _ => by ring) ψ
    have h2 : mass (rT hB ψ) = mass ψ := by
      have := int_rT hB (fun _ => 1) ψ
      simp only [one_mul] at this
      exact this
    unfold coordField
    rw [h1, h2]; ring
  · obtain ⟨h1, h2⟩ := R.run s hs
    refine ⟨ball_mir.2 (by rw [hη, star2]; exact h1), ?_⟩
    rw [N9_4Fin.mir_run] at h2
    have h3 := congrArg mirror h2
    rw [N1_1.mirror_mirror, N1_1.mirror_pt] at h3
    show A.run (κ s) = pt (-star (φ (-star (-star (X.η s.toNNReal)))))
    rw [h3, star2]

end IGBlueprint.Lib.N72_8Fin.Mi
