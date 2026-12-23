import IGBlueprint.Lib.N72_6FinWlkCal
import IGBlueprint.Lib.N27_1FinRdB
import IGBlueprint.Lib.N62_8FinStTur

/-!
# Node 72.7, `CriticalStep`: the turn of a chart at a corner

`Flat F θ c`: a chart of the closed half-plane into itself, real on the line left of the corner `c`, with turn `0` there. `corner_turn`: the joint lift of its increments from the
corner is the difference of the two principal arguments. `Plate` of 27.4 does not serve: it goes to infinity at infinity, and the charts here are bounded.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_2 (dd)
open IGBlueprint.Lib.N72_6Fin (dd_ne dd_same dd_mul up_sub conv_H conv_Hbar)
open QuantumZipper (Hbar)

/-- A chart which is flat on the left of the corner `c`. -/
structure Flat (F : ℂ → ℂ) (θ : ℂ → ℝ) (c : ℝ) : Prop where
  cont : ContinuousOn F Hbar
  hol : DifferentiableOn ℂ F H
  inj : InjOn F Hbar
  up : MapsTo F H H
  lift : Lift H F θ
  real : ∀ y : ℝ, y ≤ c → (F y).im = 0
  flat : ∀ y : ℝ, y < c → Tendsto θ (𝓝[H] (y : ℂ)) (𝓝 0)

variable {F : ℂ → ℂ} {θ : ℂ → ℝ} {c : ℝ} {J : ℂ → ℂ → ℝ}

theorem flat_nz (h : Flat F θ c) {z w : ℂ} (hz : z ∈ Hbar) (hw : w ∈ H) : dd F z w ≠ 0 := by
  by_cases e : z = w
  · rw [e, dd_same]; exact (h.lift.2 w hw).1
  · rw [dd_ne e]; exact div_ne_zero (sub_ne_zero.2 fun h1 => e (h.inj hz (up_sub hw) h1.symm)) (sub_ne_zero.2 (Ne.symm e))

theorem flat_cont (h : Flat F θ c) : ContinuousOn (fun p : ℂ × ℂ => dd F p.1 p.2) (Hbar ×ˢ H) := fun p hp => by
  by_cases he : p.1 = p.2
  · have hm : p ∈ H ×ˢ H := ⟨he ▸ hp.2, hp.2⟩
    exact ((N4_2.continuousOn_dd N59_2Fin.isOpen_uh h.hol).continuousAt ((N59_2Fin.isOpen_uh.prod N59_2Fin.isOpen_uh).mem_nhds hm)).continuousWithinAt
  have c1 : ContinuousOn (fun z : ℂ × ℂ => F z.1) (Hbar ×ˢ H) := h.cont.comp continuousOn_fst fun _ h => h.1
  have c2 : ContinuousOn (fun z : ℂ × ℂ => F z.2) (Hbar ×ˢ H) := h.cont.comp continuousOn_snd fun _ h => up_sub h.2
  refine (((c2 p hp).sub (c1 p hp)).div (continuousWithinAt_snd.sub continuousWithinAt_fst) (sub_ne_zero.2 (Ne.symm he))).congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)] with z hz using dd_ne hz

/-- **The joint lift of the increments.** -/
theorem flat_joint (h : Flat F θ c) : ∃ J : ℂ → ℂ → ℝ, ContinuousOn (Function.uncurry J) (Hbar ×ˢ H) ∧
    (∀ z ∈ Hbar, ∀ w ∈ H, ArgOf (J z w) (dd F z w)) ∧ ∀ w ∈ H, J w w = θ w := by
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  obtain ⟨a, a1, a2, a3⟩ := N5_3LiftBase.exists_arg_lift_convex (conv_Hbar.prod conv_H) (flat_cont h) (fun p hp => flat_nz h hp.1 hp.2)
    (z₀ := (Complex.I, Complex.I)) ⟨up_sub hI, hI⟩ (a₀ := θ Complex.I) (by dsimp only; rw [dd_same]; exact h.lift.2 _ hI)
  refine ⟨fun z w => a (z, w), a1, fun z hz w hw => a3 (z, w) ⟨hz, hw⟩, fun w hw => ?_⟩
  exact N5_3LiftBase.arg_lifts_eqOn (D := H) conv_H.isPreconnected (f := deriv F) (a := fun w => a (w, w)) (b := θ)
    (a1.comp (f := fun w : ℂ => (w, w)) (by fun_prop) fun w hw => ⟨up_sub hw, hw⟩) h.lift.1
    (fun z hz => by have := a3 (z, z) ⟨up_sub hz, hz⟩; dsimp only at this; rwa [dd_same] at this) h.lift.2 hI a2 hw

/-- A derivative with positive real part gives increments with positive real part. -/
theorem dd_pos {N : Set ℂ} (hN : Convex ℝ N) (hO : IsOpen N) (hF : DifferentiableOn ℂ F N) (hp : ∀ z ∈ N, 0 < (deriv F z).re) {z w : ℂ} (hz : z ∈ N) (hw : w ∈ N) :
    0 < (dd F z w).re := by
  by_cases e : z = w
  · rw [e, dd_same]; exact hp w hw
  have hwz : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm e)
  set γ : ℝ → ℂ := fun s => z + s * (w - z) with hγ
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ N := fun s hs => by
    have := hN hz hw (sub_nonneg.2 hs.2) hs.1 (by ring)
    convert this using 1
    rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (F (γ s) / (w - z)).re) (deriv F (γ s)).re s := fun s hs => by
    have h1 : HasDerivAt γ (w - z) s := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (w - z)).const_add z
      rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at this
      exact this
    have h2 := ((hF.differentiableAt (hO.mem_nhds (hm s hs))).hasDerivAt.comp s h1).div_const (w - z)
    rw [mul_div_cancel_right₀ _ hwz] at h2
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h2
  obtain ⟨s, hs, h1⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => (F (γ s) / (w - z)).re) (fun s => (deriv F (γ s)).re) zero_lt_one
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => hd s ⟨hs.1.le, hs.2.le⟩
  have h2 := hp _ (hm s ⟨hs.1.le, hs.2.le⟩)
  rw [h1] at h2
  have g0 : γ 0 = z := by simp [hγ]
  have g1 : γ 1 = w := by simp [hγ]
  rw [g0, g1, sub_zero, div_one, ← Complex.sub_re, ← sub_div] at h2
  rwa [dd_ne e]

theorem arg_open {z : ℂ} (h : z ∈ H) : z.arg ∈ Ioo 0 π := by
  have h' : 0 < z.im := h
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h'.le) fun e => ?_, Complex.arg_lt_pi_iff.2 (Or.inr h'.ne')⟩
  rw [(Complex.arg_eq_zero_iff.1 e.symm).2] at h'; exact lt_irrefl _ h'

theorem sub_up {w : ℂ} (hw : w ∈ H) {q : ℂ} (hq : q.im = 0) : w - q ∈ H := by
  show 0 < (w - q).im
  rw [Complex.sub_im, hq, sub_zero]; exact hw

theorem arg_cont {X : Type*} [TopologicalSpace X] {f : X → ℂ} {s : Set X} (hf : ContinuousOn f s) (h : ∀ x ∈ s, f x ∈ H) : ContinuousOn (fun x => (f x).arg) s := fun x hx =>
  (Complex.continuousAt_arg (Or.inr (ne_of_gt (show 0 < (f x).im from h x hx)))).comp_continuousWithinAt (hf x hx)

/-- **The joint lift from the corner** is the difference of the principal arguments. -/
theorem corner_turn (h : Flat F θ c) (j1 : ContinuousOn (Function.uncurry J) (Hbar ×ˢ H)) (j2 : ∀ z ∈ Hbar, ∀ w ∈ H, ArgOf (J z w) (dd F z w))
    (j3 : ∀ w ∈ H, J w w = θ w) {w : ℂ} (hw : w ∈ H) : J c w = (F w - F c).arg - (w - c).arg := by
  have hp := Real.pi_pos
  have hr : ∀ y : ℝ, (y : ℂ) ∈ Hbar := fun y => (by simp : (0 : ℝ) ≤ (y : ℂ).im)
  have hri : ∀ y : ℝ, (y : ℂ).im = 0 := fun y => Complex.ofReal_im y
  -- the difference is a lift too
  have key : ∀ y : ℝ, y ≤ c → ∀ w ∈ H, ArgOf ((F w - F y).arg - (w - y).arg) (dd F y w) := fun y hy w hw => by
    have h1 := sub_up (h.up hw) (h.real y hy)
    have h2 := sub_up hw (hri y)
    have n1 : F w - F y ≠ 0 := fun e => by rw [e] at h1; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from h1)
    have n2 : w - (y : ℂ) ≠ 0 := fun e => by rw [e] at h2; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from h2)
    rw [dd_ne (sub_ne_zero.1 n2).symm]
    exact N27_1Fin.argOf_div' (N27_3Fin.argOf_arg n1) (N27_3Fin.argOf_arg n2)
  -- near a real point left of the corner
  set y₀ : ℝ := c - 1 with hy₀
  have hyc : y₀ < c := by rw [hy₀]; linarith
  obtain ⟨δ, hδ, hN⟩ := Metric.mem_nhdsWithin_iff.1 ((h.flat y₀ hyc).eventually (Ioo_mem_nhds (show -(1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)))
  set N : Set ℂ := ball (y₀ : ℂ) δ ∩ H with hNd
  have hNc : Convex ℝ N := (convex_ball _ _).inter conv_H
  have hNo : IsOpen N := isOpen_ball.inter N59_2Fin.isOpen_uh
  have hNH : N ⊆ H := inter_subset_right
  have hθ : ∀ z ∈ N, |θ z| < 1 := fun z hz => abs_lt.2 (hN hz)
  have hre : ∀ z ∈ N, 0 < (deriv F z).re := fun z hz => by
    obtain ⟨n1, n2⟩ := h.lift.2 z (hNH hz)
    rw [n2, show (‖deriv F z‖ : ℂ) * cis (θ z) = ((‖deriv F z‖ : ℝ) : ℂ) * Complex.exp ((θ z : ℝ) * Complex.I) from rfl, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos (norm_pos_iff.2 n1) (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 (hθ z hz)).1, Real.pi_gt_three], by linarith [(abs_lt.1 (hθ z hz)).2, Real.pi_gt_three]⟩)
  obtain ⟨w₀, hw₀⟩ : N.Nonempty := by
    refine ⟨(y₀ : ℂ) + (δ / 2 : ℝ) * Complex.I, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith
    · show 0 < ((y₀ : ℂ) + (δ / 2 : ℝ) * Complex.I).im
      simp [hδ]
  -- the lift stays small there
  have hJN : ∀ z ∈ N, |J z w₀| < π / 2 := fun z hz => by
    have e := N5_3LiftBase.arg_lifts_eqOn (D := N) hNc.isPreconnected (f := fun z => dd F z w₀) (a := fun z => J z w₀) (b := fun z => (dd F z w₀).arg)
      (j1.comp (f := fun z : ℂ => (z, w₀)) (by fun_prop) fun z hz => ⟨up_sub (hNH hz), hNH hw₀⟩)
      (fun z hz => by
        have c1 : ContinuousWithinAt (fun z => dd F z w₀) N z :=
          ((flat_cont h).comp (f := fun z : ℂ => (z, w₀)) (by fun_prop) fun z hz => ⟨up_sub (hNH hz), hNH hw₀⟩) z hz
        exact ContinuousAt.comp_continuousWithinAt (f := fun z => dd F z w₀) (Complex.continuousAt_arg (Or.inl (dd_pos hNc hNo (h.hol.mono hNH) hre hz hw₀))) c1)
      (fun z hz => j2 z (up_sub (hNH hz)) w₀ (hNH hw₀)) (fun z hz => N27_3Fin.argOf_arg (flat_nz h (up_sub (hNH hz)) (hNH hw₀))) hw₀ (by
        show J w₀ w₀ = (dd F w₀ w₀).arg
        have h1 : ArgOf (dd F w₀ w₀).arg (dd F w₀ w₀) := N27_3Fin.argOf_arg (flat_nz h (up_sub (hNH hw₀)) (hNH hw₀))
        have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (dd_pos hNc hNo (h.hol.mono hNH) hre hw₀ hw₀))
        refine N62_8Fin.argOf_pi (j2 _ (up_sub (hNH hw₀)) _ (hNH hw₀)) h1 ?_
        rw [j3 _ (hNH hw₀)]
        have h3 := abs_lt.1 (hθ _ hw₀)
        have h4 := abs_lt.1 h2
        rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three]) hz
    have e' : J z w₀ = (dd F z w₀).arg := e
    rw [e']
    exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (dd_pos hNc hNo (h.hol.mono hNH) hre hz hw₀))
  have hJ0 : |J y₀ w₀| ≤ π / 2 := by
    have c1 : ContinuousWithinAt (fun z : ℂ => J z w₀) N y₀ :=
      (j1.comp (f := fun z : ℂ => (z, w₀)) (s := Hbar) (by fun_prop) fun z hz => ⟨hz, hNH hw₀⟩).continuousWithinAt (hr y₀) |>.mono fun z hz => up_sub (hNH hz)
    have hcl : (y₀ : ℂ) ∈ closure N := by
      refine Metric.mem_closure_iff.2 fun ε hε => ⟨(y₀ : ℂ) + ((min δ ε) / 2 : ℝ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith [min_le_left δ ε]
      · show 0 < ((y₀ : ℂ) + ((min δ ε) / 2 : ℝ) * Complex.I).im
        simp [hδ, hε]
      · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith [min_le_right δ ε]
    have : (𝓝[N] (y₀ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    exact le_of_tendsto (c1.tendsto.abs) (eventually_nhdsWithin_of_forall fun z hz => (hJN z hz).le)
  have e0 : J y₀ w₀ = (F w₀ - F y₀).arg - (w₀ - y₀).arg := by
    refine N62_8Fin.argOf_pi (j2 _ (hr y₀) _ (hNH hw₀)) (key y₀ hyc.le _ (hNH hw₀)) ?_
    have a1 := arg_open (sub_up (h.up (hNH hw₀)) (h.real y₀ hyc.le))
    have a2 := arg_open (sub_up (hNH hw₀) (hri y₀))
    have a3 := abs_le.1 hJ0
    rw [abs_lt]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  -- along the line to the corner
  have hrc : ContinuousOn (fun y : ℝ => (y : ℂ)) (Icc y₀ c) := Complex.continuous_ofReal.continuousOn
  have e1 : J c w₀ = (F w₀ - F c).arg - (w₀ - c).arg :=
    N5_3LiftBase.arg_lifts_eqOn (D := Icc y₀ c) isPreconnected_Icc (f := fun y : ℝ => dd F y w₀) (a := fun y : ℝ => J y w₀) (b := fun y : ℝ => (F w₀ - F y).arg - (w₀ - y).arg)
      (j1.comp (f := fun y : ℝ => ((y : ℂ), w₀)) (by fun_prop) fun y _ => ⟨hr y, hNH hw₀⟩)
      ((arg_cont (continuousOn_const.sub (h.cont.comp hrc fun y _ => hr y)) fun y hy => sub_up (h.up (hNH hw₀)) (h.real y hy.2)).sub
        (arg_cont (continuousOn_const.sub hrc) fun y _ => sub_up (hNH hw₀) (hri y)))
      (fun y _ => j2 _ (hr y) _ (hNH hw₀)) (fun y hy => key y hy.2 _ (hNH hw₀)) (z₀ := y₀) ⟨le_rfl, hyc.le⟩ e0 ⟨hyc.le, le_rfl⟩
  exact N5_3LiftBase.arg_lifts_eqOn (D := H) conv_H.isPreconnected (f := fun w => dd F c w) (a := fun w => J c w) (b := fun w => (F w - F c).arg - (w - c).arg)
    (j1.comp (f := fun w : ℂ => ((c : ℂ), w)) (by fun_prop) fun w hw => ⟨hr c, hw⟩)
    ((arg_cont ((h.cont.mono fun _ => up_sub).sub continuousOn_const) fun w hw => sub_up (h.up hw) (h.real c le_rfl)).sub
      (arg_cont (continuousOn_id.sub continuousOn_const) fun w hw => sub_up hw (hri c)))
    (fun w hw => j2 _ (hr c) _ hw) (fun w hw => key c le_rfl _ hw) (hNH hw₀) e1 hw

end IGBlueprint.Lib.N72_7Fin
