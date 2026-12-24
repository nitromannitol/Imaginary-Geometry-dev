import IGBlueprint.Lib.N72_7FinCrtTrn
import IGBlueprint.Lib.N72_3FinLapUni
import IGBlueprint.Lib.N45_1FinBound
import IGBlueprint.Lib.N72_5FinTrn
import IGBlueprint.Lib.N21_1DiskLog

/-!
# Node 72.7, `NearStep`: the turn of the lifted chart

`em W T` is the chart of the domain after the collision, lifted to turns. `mm`: the argument of its derivative, from the two logarithms which are real at the origin.
`exists_tw`: the joint argument `M` of its increments, with `mm` on the diagonal; it goes to `0` when one point goes to infinity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Fnr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N4_2 (dd)
open IGBlueprint.Lib.N72_6Fin (dd_ne dd_same dd_mul up_sub conv_H conv_Hbar)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin.Lap (em em_cont em_diff em_exp em_near em_nonneg em_pos)
open QuantumZipper (H Hbar)

/-- The pairs of the closed half-plane which are no real point twice. -/
def Pr : Set (ℂ × ℂ) := {p | 0 ≤ p.1.im ∧ 0 ≤ p.2.im ∧ (p.1 ≠ p.2 ∨ 0 < p.1.im)}

/-- A set which is star-shaped about `z₀` has arguments. -/
theorem exists_star {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {z₀ : E} (hS : ∀ z ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • z₀ + s • z ∈ S)
    {f : E → ℂ} (hf : ContinuousOn f S) (hn : ∀ z ∈ S, f z ≠ 0) (hz₀ : z₀ ∈ S) {a₀ : ℝ} (ha : ArgOf a₀ (f z₀)) :
    ∃ a : E → ℝ, ContinuousOn a S ∧ a z₀ = a₀ ∧ ∀ z ∈ S, ArgOf (a z) (f z) := by
  let I := unitInterval
  let G : I × S → E := fun p => (1 - (p.1 : ℝ)) • z₀ + (p.1 : ℝ) • (p.2 : E)
  have hG (p : I × S) : G p ∈ S := hS _ p.2.2 _ p.1.2
  have hcG : Continuous G := by unfold G; fun_prop
  have hfc : Continuous (f ∘ G) := hf.comp_continuous hcG hG
  have hU : Continuous (fun p : I × S => N4_2.unit (f (G p))) := by
    have h := hfc.div (Complex.continuous_ofReal.comp hfc.norm) fun p => by
      change (‖f (G p)‖ : ℂ) ≠ 0
      exact_mod_cast norm_ne_zero_iff.2 (hn (G p) (hG p))
    refine continuous_induced_rng.2 (h.congr fun p => ?_)
    exact (N4_2.coe_unit (hn (G p) (hG p))).symm
  let U : C(I × S, Circle) := ⟨fun p => N4_2.unit (f (G p)), hU⟩
  let A₀ : C(S, ℝ) := ContinuousMap.const S a₀
  have hU0 : ∀ x : S, U (0, x) = Circle.exp (A₀ x) := by
    intro x
    change N4_2.unit (f ((1 - (0 : ℝ)) • z₀ + (0 : ℝ) • (x : E))) = Circle.exp a₀
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact (N4_2.exp_eq_unit ha).symm
  let L := Circle.isCoveringMap_exp.liftHomotopy U A₀ hU0
  have hL (p : I × S) : Circle.exp (L p) = U p := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts U A₀ hU0) p
  have hzL : L (1, ⟨z₀, hz₀⟩) = a₀ := by
    have he : (fun r : I => L (r, ⟨z₀, hz₀⟩)) = fun _ : I => a₀ := by
      refine Circle.isCoveringMap_exp.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const ?_ 0 ?_
      · funext r
        change Circle.exp (L (r, ⟨z₀, hz₀⟩)) = Circle.exp a₀
        rw [hL]
        have e : G (r, ⟨z₀, hz₀⟩) = z₀ := by
          change (1 - (r : ℝ)) • z₀ + (r : ℝ) • z₀ = z₀
          rw [← add_smul, sub_add_cancel, one_smul]
        change N4_2.unit (f (G (r, ⟨z₀, hz₀⟩))) = Circle.exp a₀
        rw [e, N4_2.exp_eq_unit ha]
      · exact Circle.isCoveringMap_exp.liftHomotopy_zero U A₀ hU0 ⟨z₀, hz₀⟩
    exact congrFun he 1
  classical
  let a : E → ℝ := fun z => if hz : z ∈ S then L (1, ⟨z, hz⟩) else 0
  have ha' (z : S) : a z = L (1, z) := by simp [a, z.2]
  refine ⟨a, ?_, (ha' ⟨z₀, hz₀⟩).trans hzL, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (L.continuous.comp (continuous_const.prodMk continuous_id)).congr fun z => (ha' z).symm
  · apply N5_3LiftBase.argOf_of_exp_eq_unit (hn z hz)
    rw [ha' ⟨z, hz⟩, hL]
    change N4_2.unit (f (G (1, ⟨z, hz⟩))) = N4_2.unit (f z)
    simp [G]

theorem argOf_re {a : ℝ} {z : ℂ} (h : ArgOf a z) : z.re = ‖z‖ * Real.cos a := by
  conv_lhs => rw [h.2]
  rw [show (‖z‖ : ℂ) * cis a = ((‖z‖ : ℝ) : ℂ) * Complex.exp ((a : ℝ) * Complex.I) from rfl, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- An argument stays small as long as the real part is positive. -/
theorem small_on {X : Type*} [TopologicalSpace X] {C : Set X} (hC : IsPreconnected C) {M : X → ℝ} {f : X → ℂ} (hM : ContinuousOn M C)
    (ha : ∀ p ∈ C, ArgOf (M p) (f p)) (hr : ∀ p ∈ C, 0 < (f p).re) {p₀ : X} (h₀ : p₀ ∈ C) (h : |M p₀| < π / 2) : ∀ p ∈ C, |M p| < π / 2 := by
  have hc : ∀ p ∈ C, 0 < Real.cos (M p) := fun p hp => by
    have h1 := hr p hp
    rw [argOf_re (ha p hp)] at h1
    exact pos_of_mul_pos_right h1 (norm_nonneg _)
  have ho : (M '' C).OrdConnected := (hC.image M hM).ordConnected
  have h0 := abs_lt.1 h
  intro p hp
  by_contra hn
  rcases le_abs.1 (not_lt.1 hn) with h1 | h1
  · obtain ⟨u, hu, e⟩ := ho.out ⟨p₀, h₀, rfl⟩ ⟨p, hp, rfl⟩ ⟨h0.2.le, h1⟩
    have := hc u hu; rw [e, Real.cos_pi_div_two] at this; exact lt_irrefl _ this
  · obtain ⟨u, hu, e⟩ := ho.out ⟨p, hp, rfl⟩ ⟨p₀, h₀, rfl⟩ ⟨by linarith, h0.1.le⟩
    have := hc u hu; rw [e, Real.cos_neg, Real.cos_pi_div_two] at this; exact lt_irrefl _ this

/-- A small argument is the principal one. -/
theorem argOf_small {a : ℝ} {z : ℂ} (h : ArgOf a z) (ha : |a| < π / 2) : a = z.arg := by
  have h0 := abs_lt.1 ha
  have hp := Real.pi_pos
  rw [h.2, show (‖z‖ : ℂ) * cis a = ((‖z‖ : ℝ) : ℂ) * Complex.exp ((a : ℝ) * Complex.I) from rfl, Complex.arg_real_mul _ (norm_pos_iff.2 h.1), Complex.arg_exp_mul_I,
    toIocMod_eq_self Real.two_pi_pos |>.2 ⟨by linarith, by linarith⟩]

/-- The increments of an injective function are continuous on the pairs. -/
theorem dd_cont {F : ℂ → ℂ} (hc : ContinuousOn F Hbar) (hd : DifferentiableOn ℂ F H) : ContinuousOn (fun p : ℂ × ℂ => dd F p.1 p.2) Pr := fun p hp => by
  by_cases he : p.1 = p.2
  · have hm : p ∈ H ×ˢ H := by
      have h1 : 0 < p.1.im := hp.2.2.resolve_left fun h => h he
      exact ⟨h1, he ▸ h1⟩
    exact ((N4_2.continuousOn_dd N59_2Fin.isOpen_uh hd).continuousAt ((N59_2Fin.isOpen_uh.prod N59_2Fin.isOpen_uh).mem_nhds hm)).continuousWithinAt
  have c1 : ContinuousOn (fun z : ℂ × ℂ => F z.1) Pr := hc.comp continuousOn_fst fun _ h => h.1
  have c2 : ContinuousOn (fun z : ℂ × ℂ => F z.2) Pr := hc.comp continuousOn_snd fun _ h => h.2.1
  refine (((c2 p hp).sub (c1 p hp)).div (continuousWithinAt_snd.sub continuousWithinAt_fst) (sub_ne_zero.2 (Ne.symm he))).congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)] with z hz using dd_ne hz

theorem dd_nz {F : ℂ → ℂ} (hi : InjOn F Hbar) (hd : ∀ z ∈ H, deriv F z ≠ 0) {p : ℂ × ℂ} (hp : p ∈ Pr) : dd F p.1 p.2 ≠ 0 := by
  by_cases e : p.1 = p.2
  · rw [← e, dd_same]; exact hd _ (hp.2.2.resolve_left fun h => h e)
  · rw [dd_ne e]; exact div_ne_zero (sub_ne_zero.2 fun h1 => e (hi hp.1 hp.2.1 h1.symm)) (sub_ne_zero.2 (Ne.symm e))

theorem pr_star {z₀ : ℂ} (h : 0 < z₀.im) : ∀ p ∈ Pr, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • (z₀, z₀) + s • p ∈ Pr := fun p hp s hs => by
  rcases hs.2.lt_or_eq with h1 | h1
  · have e : ∀ u : ℂ, ((1 - s) • z₀ + s • u).im = (1 - s) * z₀.im + s * u.im := fun u => by simp
    have h2 : 0 < (1 - s) * z₀.im := mul_pos (by linarith) h
    have h3 : 0 < ((1 - s) • z₀ + s • p.1).im := by rw [e]; have := mul_nonneg hs.1 hp.1; linarith
    refine ⟨h3.le, ?_, Or.inr h3⟩
    show 0 ≤ ((1 - s) • z₀ + s • p.2).im
    rw [e]; have := mul_nonneg hs.1 hp.2.1; linarith
  · rw [h1, sub_self, zero_smul, one_smul, zero_add]; exact hp

/-! ### The chart -/

variable {W : Angle} {T : ℝ≥0}

/-- The point of the disc at the turn `z`. -/
def om (W : Angle) (T : ℝ≥0) (z : ℂ) : ℂ := cis (W T) * Complex.exp (2 * π * Complex.I * z)

def ld (W : Angle) (T : ℝ≥0) : ℂ → ℂ := logDeriv D (radialInv W T) (-(T : ℝ))
def lr (W : Angle) (T : ℝ≥0) : ℂ → ℂ := logRatio D (radialInv W T) (-(T : ℝ))

/-- The argument of the derivative of `em`. -/
def mm (W : Angle) (T : ℝ≥0) (z : ℂ) : ℝ := (ld W T (om W T z) - lr W T (om W T z)).im

theorem om_norm (z : ℂ) : ‖om W T z‖ = Real.exp (-(2 * π * z.im)) := by
  unfold om
  rw [norm_mul, show ‖cis (W T)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul, Complex.norm_exp]
  congr 1
  rw [show (2 * π * Complex.I * z : ℂ) = ((2 * π : ℝ) : ℂ) * (Complex.I * z) by push_cast; ring, Complex.re_ofReal_mul]
  simp

theorem om_ne (z : ℂ) : om W T z ≠ 0 := norm_pos_iff.1 (by rw [om_norm]; exact Real.exp_pos _)

theorem om_mem {z : ℂ} (hz : z ∈ H) : om W T z ∈ D := mem_ball_zero_iff.2 (by
  rw [om_norm, Real.exp_lt_one_iff]
  exact neg_neg_of_pos (mul_pos Real.two_pi_pos hz))

theorem om_diff : Differentiable ℂ (om W T) := by unfold om; fun_prop

variable (g : AllGen W)
include g

theorem ld_spec : DifferentiableOn ℂ (ld W T) D ∧ ld W T 0 = ((-(T : ℝ) : ℝ) : ℂ) ∧ ∀ z ∈ D, Complex.exp (ld W T z) = deriv (radialInv W T) z :=
  N21_1Pair.radialInv_logDeriv_spec (RadSew.contW g.cont T)

theorem lr_spec : DifferentiableOn ℂ (lr W T) D ∧ lr W T 0 = ((-(T : ℝ) : ℝ) : ℂ) ∧
    ∀ z ∈ D, Complex.exp (lr W T z) = if z = 0 then deriv (radialInv W T) 0 else radialInv W T z / z :=
  logRatio_radialInv (RadSew.contW g.cont T)

theorem em_dv {z : ℂ} (hz : z ∈ H) : deriv (em W T) z = 2 * π * Complex.exp (ld W T (om W T z) - lr W T (om W T z)) := by
  have hw := om_mem (W := W) (T := T) hz
  have hw0 := om_ne (W := W) (T := T) z
  have h1 := ((em_diff (T := T) g).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).hasDerivAt
  have h2 : HasDerivAt (fun u => Complex.exp (Complex.I * em W T u)) (Complex.exp (Complex.I * em W T z) * (Complex.I * deriv (em W T) z)) z := (h1.const_mul Complex.I).cexp
  have h3 : HasDerivAt (om W T) (om W T z * (2 * π * Complex.I)) z := by
    have := (((hasDerivAt_id z).const_mul (2 * π * Complex.I : ℂ)).cexp).const_mul (cis (W T))
    refine this.congr_deriv ?_
    unfold om; simp only [id, mul_one]; ring
  have hF : HasDerivAt (radialInv W T) (deriv (radialInv W T) (om W T z)) (om W T z) :=
    ((g.gen0 T).2.1.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have h4 := (hF.comp z h3).congr_of_eventuallyEq (show (fun u => Complex.exp (Complex.I * em W T u)) =ᶠ[𝓝 z] radialInv W T ∘ om W T from by
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with u hu using em_exp g (le_of_lt hu))
  have h5 := h2.unique h4
  have h6 : Complex.exp (Complex.I * em W T z) = radialInv W T (om W T z) := em_exp g (le_of_lt hz)
  have h7 := (lr_spec (T := T) g).2.2 _ hw
  rw [ite_eq_right hw0] at h7
  have h8 := (ld_spec (T := T) g).2.2 _ hw
  have h9 : Complex.exp (lr W T (om W T z)) ≠ 0 := Complex.exp_ne_zero _
  have h10 : radialInv W T (om W T z) = Complex.exp (lr W T (om W T z)) * om W T z := by rw [h7, div_mul_cancel₀ _ hw0]
  rw [h6, h10, ← h8] at h5
  rw [Complex.exp_sub, mul_div_assoc', eq_div_iff h9]
  have h11 : (om W T z * Complex.I) ≠ 0 := mul_ne_zero hw0 Complex.I_ne_zero
  refine mul_left_cancel₀ h11 ?_
  linear_combination h5

theorem em_nz {z : ℂ} (hz : z ∈ H) : deriv (em W T) z ≠ 0 := by
  rw [em_dv g hz]; exact mul_ne_zero N72_3Fin.Lap.two_pi_ne (Complex.exp_ne_zero _)

theorem mm_arg {z : ℂ} (hz : z ∈ H) : ArgOf (mm W T z) (deriv (em W T) z) := by
  rw [em_dv g hz, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring]
  exact N72_5Fin.argOf_exp Real.two_pi_pos _

theorem mm_cont : ContinuousOn (mm W T) H :=
  Complex.continuous_im.comp_continuousOn (((ld_spec g).1.sub (lr_spec g).1).continuousOn.comp om_diff.continuous.continuousOn fun _ h => om_mem h)

/-- High up the turn is small. -/
theorem mm_high : ∃ Y : ℝ, 0 < Y ∧ ∀ z : ℂ, Y < z.im → |mm W T z| < π / 2 ∧ 0 < (deriv (em W T) z).re := by
  have h0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have h1 : ContinuousAt (fun u => (ld W T u - lr W T u).im) 0 :=
    Complex.continuous_im.continuousAt.comp (((ld_spec (T := T) g).1.sub (lr_spec (T := T) g).1).continuousOn.continuousAt (isOpen_ball.mem_nhds h0))
  have h2 : (ld W T 0 - lr W T 0).im = 0 := by rw [(ld_spec (T := T) g).2.1, (lr_spec (T := T) g).2.1, sub_self]; rfl
  obtain ⟨δ, hδ, h3⟩ := Metric.continuousAt_iff.1 h1 (π / 2) (by positivity)
  have h4 : Tendsto (fun y : ℝ => Real.exp (-(2 * π * y))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop Real.two_pi_pos)
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (h4.eventually (gt_mem_nhds hδ))
  refine ⟨max Y 1, by positivity, fun z hz => ?_⟩
  have hzH : z ∈ H := show (0 : ℝ) < z.im from lt_trans (by positivity) hz
  have h5 : |mm W T z| < π / 2 := by
    have := h3 (x := om W T z) (by rw [dist_zero_right, om_norm]; exact hY _ ((le_max_left _ _).trans hz.le))
    rwa [h2, Real.dist_eq, sub_zero] at this
  refine ⟨h5, ?_⟩
  rw [argOf_re (mm_arg g hzH)]
  exact mul_pos (norm_pos_iff.2 (em_nz g hzH)) (Real.cos_pos_of_mem_Ioo (abs_lt.1 h5))

/-- **The joint turn of the lifted chart.** -/
theorem exists_tw (hi : InjOn (em W T) Hbar) : ∃ M : ℂ × ℂ → ℝ, ContinuousOn M Pr ∧ (∀ p ∈ Pr, ArgOf (M p) (dd (em W T) p.1 p.2)) ∧ (∀ z ∈ H, M (z, z) = mm W T z) ∧
    ∀ w ∈ Hbar, Tendsto (fun z => M (z, w)) (cocompact ℂ ⊓ 𝓟 Hbar) (𝓝 0) := by
  obtain ⟨Y, hY, hh⟩ := mm_high (T := T) g
  obtain ⟨C, hC⟩ := em_near (T := T) g
  set z₀ : ℂ := ((Y + 1 : ℝ) : ℂ) * Complex.I with hz₀
  have e0 : z₀.im = Y + 1 := by simp [hz₀]
  have h0 : z₀ ∈ H := show (0 : ℝ) < z₀.im by rw [e0]; linarith
  have hp0 : (z₀, z₀) ∈ Pr := ⟨le_of_lt h0, le_of_lt h0, Or.inr h0⟩
  have hc := dd_cont (em_cont (T := T) g) (em_diff g)
  obtain ⟨M, m1, m2, m3⟩ := exists_star (f := fun p : ℂ × ℂ => dd (em W T) p.1 p.2) (pr_star h0) hc (fun p hp => dd_nz hi (fun z hz => em_nz g hz) hp) hp0 (a₀ := mm W T z₀) (by
    dsimp only; rw [dd_same]; exact mm_arg g h0)
  have hdg : ∀ z ∈ H, M (z, z) = mm W T z := fun z hz =>
    N5_3LiftBase.arg_lifts_eqOn (D := H) conv_H.isPreconnected (f := deriv (em W T)) (a := fun w => M (w, w)) (b := mm W T)
      (m1.comp (f := fun w : ℂ => (w, w)) (by fun_prop) fun w hw => ⟨le_of_lt hw, le_of_lt hw, Or.inr hw⟩) (mm_cont g)
      (fun z hz => by have := m3 (z, z) ⟨le_of_lt hz, le_of_lt hz, Or.inr hz⟩; dsimp only at this; rwa [dd_same] at this) (fun z hz => mm_arg g hz) h0 m2 hz
  refine ⟨M, m1, m3, hdg, fun w hw => ?_⟩
  -- high pairs
  set N : Set ℂ := {z | Y < z.im} with hN
  have hNo : IsOpen N := isOpen_lt continuous_const Complex.continuous_im
  have hNc : Convex ℝ N := convex_halfSpace_im_gt Y
  have hNH : N ⊆ H := fun z hz => show (0 : ℝ) < z.im from hY.trans hz
  have hNP : N ×ˢ N ⊆ Pr := fun p hp => ⟨le_of_lt (hNH hp.1), le_of_lt (hNH hp.2), Or.inr (hNH hp.1)⟩
  have b1 : ∀ p ∈ N ×ˢ N, |M p| < π / 2 := small_on (hNc.prod hNc).isPreconnected (m1.mono hNP) (fun p hp => m3 p (hNP hp))
    (fun p hp => N72_7Fin.dd_pos hNc hNo ((em_diff g).mono hNH) (fun z hz => (hh z hz).2) hp.1 hp.2) (p₀ := (z₀, z₀)) ⟨by show Y < z₀.im; rw [e0]; linarith, by show Y < z₀.im; rw [e0]; linarith⟩
    (by rw [m2]; exact (hh z₀ (by rw [e0]; linarith)).1)
  -- far pairs
  have b2 : ∀ z ∈ Hbar, ∀ w ∈ Hbar, z ≠ w → ‖dd (em W T) z w - 2 * π‖ ≤ 2 * C / ‖w - z‖ := fun z hz w hw hne => by
    have hs : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have e : dd (em W T) z w - 2 * π = ((em W T w - 2 * π * w) - (em W T z - 2 * π * z)) / (w - z) := by rw [dd_ne hne]; field_simp; ring
    rw [e, norm_div]
    gcongr
    exact (norm_sub_le _ _).trans (by linarith [hC z hz, hC w hw])
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  have b3 : ∀ z ∈ Hbar, ∀ w ∈ Hbar, C < ‖w - z‖ → |M (z, w)| < π / 2 := fun z hz w hw hd => by
    have hne : z ≠ w := fun e => by rw [e, sub_self, norm_zero] at hd; linarith
    set r : ℝ → ℂ × ℂ := fun τ => (z + τ * Complex.I, w + τ * Complex.I) with hr
    have im1 : ∀ (u : ℂ) (τ : ℝ), (u + τ * Complex.I).im = u.im + τ := fun u τ => by simp
    have hrP : ∀ τ : ℝ, 0 ≤ τ → r τ ∈ Pr := fun τ hτ => ⟨by show 0 ≤ (z + τ * Complex.I).im; rw [im1]; exact add_nonneg hz hτ,
      by show 0 ≤ (w + τ * Complex.I).im; rw [im1]; exact add_nonneg hw hτ, Or.inl fun e => hne (add_right_cancel e)⟩
    have hcr : Continuous r := by unfold r; fun_prop
    have h1 := small_on (C := Ici (0 : ℝ)) isPreconnected_Ici (M := fun τ => M (r τ)) (f := fun τ => dd (em W T) (r τ).1 (r τ).2) (m1.comp hcr.continuousOn fun τ hτ => hrP τ hτ)
      (fun τ hτ => m3 _ (hrP τ hτ)) (fun τ hτ => by
        have h2 := b2 _ (hrP τ hτ).1 _ (hrP τ hτ).2.1 fun e => hne (add_right_cancel e)
        have h3 : (r τ).2 - (r τ).1 = w - z := by simp [hr]
        rw [h3] at h2
        have h4 : 2 * C / ‖w - z‖ < 2 * π := by
          rw [div_lt_iff₀ (hC0.trans_lt hd)]
          nlinarith [Real.pi_gt_three, hC0.trans_lt hd]
        have h5 := (Complex.abs_re_le_norm _).trans_lt (h2.trans_lt h4)
        rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.sub_re, Complex.ofReal_re] at h5
        linarith [(abs_lt.1 h5).1]) (p₀ := Y + 1) (show (0 : ℝ) ≤ Y + 1 by linarith) (b1 _ ⟨by show Y < (z + ((Y + 1 : ℝ) : ℂ) * Complex.I).im; rw [im1]; have : 0 ≤ z.im := hz; linarith,
          by show Y < (w + ((Y + 1 : ℝ) : ℂ) * Complex.I).im; rw [im1]; have : 0 ≤ w.im := hw; linarith⟩) 0 (le_refl (0 : ℝ))
    simpa [hr] using h1
  -- the limit
  have t1 : Tendsto (fun z : ℂ => ‖w - z‖) (cocompact ℂ ⊓ 𝓟 Hbar) atTop := by
    refine Tendsto.mono_left ?_ inf_le_left
    refine tendsto_atTop_mono (fun z => ?_) (tendsto_atTop_add_const_right _ (-‖w‖) (tendsto_norm_cocompact_atTop (E := ℂ)))
    have := norm_sub_norm_le z w
    rw [norm_sub_rev] at this; linarith
  have hin : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 Hbar, z ∈ Hbar := mem_inf_of_right (mem_principal_self _)
  have t2 : Tendsto (fun z => dd (em W T) z w) (cocompact ℂ ⊓ 𝓟 Hbar) (𝓝 (2 * π)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (t1.const_div_atTop (2 * C))
    filter_upwards [hin, t1.eventually (eventually_gt_atTop 0)] with z hz h1
    exact b2 z hz w hw fun e => by rw [e, sub_self, norm_zero] at h1; exact lt_irrefl _ h1
  have h2p : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
  have t3 := (Complex.continuousAt_arg (x := (2 * π : ℂ)) (by rw [h2p]; exact Complex.ofReal_mem_slitPlane.2 Real.two_pi_pos)).tendsto.comp t2
  rw [h2p, Complex.arg_ofReal_of_nonneg Real.two_pi_pos.le] at t3
  refine t3.congr' ?_
  filter_upwards [hin, t1.eventually (eventually_gt_atTop C)] with z hz h1
  exact (argOf_small (m3 (z, w) ⟨hz, hw, Or.inl fun e => by rw [show z = w from e, sub_self, norm_zero] at h1; linarith⟩) (b3 z hz w hw h1)).symm

end IGBlueprint.Lib.N72_7Fin.Fnr
