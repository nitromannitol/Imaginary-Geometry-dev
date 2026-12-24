import IGBlueprint.Lib.N80_3FinCfdLog
import IGBlueprint.Lib.N80_3FinColPts
import IGBlueprint.Lib.N80_3FinClkInn

/-!
# Node 80.3, the field in the collar: `armLift` and `armTurn`

`arm_data`: with the map `A` of the inner edge and the good logarithm `L` of `A'`, `armLift = - A + i c` and `armTurn = π + Im L`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Cfd

open N77_4Cht (openStrip Equiv')
open Edg Clk Col

local notation "per" => N77_4Cht.period

variable {I : AnnularCut} {e : PlaneRay}

/-- What the collar needs from the inner edge. -/
structure Arm (I : AnnularCut) (e : PlaneRay) (A L : ℂ → ℂ) : Prop where
  uni : Uni I.modulus A
  dif : DifferentiableOn ℂ L (openStrip I.modulus)
  log : ∀ w ∈ openStrip I.modulus, exp (L w) = deriv A w
  lim : ∀ y : ℝ, Tendsto L (𝓝[openStrip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 (Real.log (deriv (bdry I.modulus A) y) : ℂ))
  gq : ∀ w ∈ openStrip I.modulus, exp (-A w) = gq e I.time (Pl I w)
  lift : ∀ w ∈ openStrip I.modulus, armLift I e w = -A w + (e.w I.time + bdry I.modulus A I.driver : ℝ) * Complex.I
  unit : exp ((e.w I.time + bdry I.modulus A I.driver : ℝ) * Complex.I) = 1
  turn : ∀ w ∈ openStrip I.modulus, armTurn I e w = π + (L w).im

theorem argOf_neg_exp (z : ℂ) : ArgOf (π + z.im) (-exp z) := by
  refine ⟨neg_ne_zero.2 (exp_ne_zero _), ?_⟩
  rw [norm_neg, norm_exp, cis, ofReal_exp, ← exp_add]
  have : (z.re : ℂ) + ((π + z.im : ℝ) : ℂ) * Complex.I = z + π * Complex.I := by
    conv_rhs => rw [← re_add_im z]
    push_cast; ring
  rw [this, exp_add, exp_pi_mul_I, mul_neg_one]

theorem arm_data (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (ht : I.readsTip e) (hm : 1 ≤ I.modulus) :
    ∃ A L : ℂ → ℂ, Arm I e A L := by
  obtain ⟨A, hA, hAe⟩ := inner_uni hI he hst hm
  obtain ⟨L, hL, hLe, hLl⟩ := exists_turn hA hm
  have hS : I.openStrip = openStrip I.modulus := rfl
  have := near_edge hm I.driver
  set c : ℝ := e.w I.time + bdry I.modulus A I.driver with hc
  have hval : ∀ w ∈ openStrip I.modulus, value (e.j I.time (I.logPoint w)) = exp (-A w) := fun w hw => by
    rw [hAe w hw, Clk.gq, (pt_Pl hI hw).1]
  have hlim := hA.pre.tendsto hm I.driver
  have hunit : exp ((c : ℂ) * Complex.I) = 1 := by
    have h1 : Tendsto (fun w => exp (-A w)) (𝓝[openStrip I.modulus] ((I.driver : ℂ) * Complex.I)) (𝓝 (cis (e.w I.time))) :=
      Tendsto.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using hval w hw) ht
    have h2 := tendsto_nhds_unique h1 ((continuous_exp.tendsto _).comp hlim.neg)
    have h3 : (c : ℂ) * Complex.I = (e.w I.time : ℂ) * Complex.I - -(bdry I.modulus A I.driver * Complex.I) := by
      rw [hc]; push_cast; ring
    rw [h3, exp_sub, ← h2]
    exact div_self (exp_ne_zero _)
  have hlc : Tendsto (fun w => -A w + (c : ℂ) * Complex.I) (𝓝[I.openStrip] ((I.driver : ℂ) * Complex.I)) (𝓝 (e.w I.time * Complex.I)) := by
    have h3 : (e.w I.time : ℂ) * Complex.I = -(bdry I.modulus A I.driver * Complex.I) + (c : ℂ) * Complex.I := by
      rw [hc]; push_cast; ring
    rw [h3]; exact hlim.neg.add_const _
  -- the lift
  have hsp : DifferentiableOn ℂ (armLift I e) I.openStrip ∧
      (∀ w ∈ I.openStrip, exp (armLift I e w) = value (e.j I.time (I.logPoint w))) ∧
      Tendsto (armLift I e) (𝓝[I.openStrip] (I.driver*Complex.I)) (𝓝 (e.w I.time*Complex.I)) := by
    unfold armLift
    refine Classical.epsilon_spec (p := fun L => DifferentiableOn ℂ L I.openStrip ∧
      (∀ w ∈ I.openStrip, exp (L w) = value (e.j I.time (I.logPoint w))) ∧
      Tendsto L (𝓝[I.openStrip] (I.driver*Complex.I)) (𝓝 (e.w I.time*Complex.I))) ⟨fun w => -A w + (c : ℂ) * Complex.I, ?_, ?_, hlc⟩
    · exact hA.dif.neg.add_const _
    · intro w hw
      rw [exp_add, hunit, mul_one, hval w hw]
  have hlift : ∀ w ∈ openStrip I.modulus, armLift I e w = -A w + (c : ℂ) * Complex.I := by
    obtain ⟨k, hk⟩ := log_const hm (c := fun w => armLift I e w - (-A w + (c : ℂ) * Complex.I)) (hsp.1.sub (hA.dif.neg.add_const _))
      fun w hw => by
        rw [exp_sub, hsp.2.1 w hw, exp_add, hunit, mul_one, hval w hw]; exact div_self (exp_ne_zero _)
    have h1 : Tendsto (fun w => armLift I e w - (-A w + (c : ℂ) * Complex.I)) (𝓝[openStrip I.modulus] ((I.driver : ℂ) * Complex.I)) (𝓝 (k * per)) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using (hk w hw).symm)
    have h2 := tendsto_nhds_unique h1 (hsp.2.2.sub hlc)
    intro w hw
    have h3 := hk w hw
    rw [h2, sub_self] at h3
    exact sub_eq_zero.1 h3
  have hder : ∀ w ∈ openStrip I.modulus, deriv (armLift I e) w = -exp (L w) := fun w hw => by
    have hn := (isOpen_strip I.modulus).mem_nhds hw
    have h1 : armLift I e =ᶠ[𝓝 w] fun w => -A w + (c : ℂ) * Complex.I := by filter_upwards [hn] with z hz using hlift z hz
    rw [h1.deriv_eq, hLe w hw]
    exact ((hA.dif.differentiableAt hn).hasDerivAt.neg.add_const _).deriv
  -- the turn
  have hlt : Tendsto (fun w => π + (L w).im) (𝓝[I.openStrip] ((I.driver : ℂ) * Complex.I)) (𝓝 π) := by
    have h1 := ((continuous_im.tendsto _).comp (hLl I.driver)).const_add π
    rw [ofReal_im, add_zero] at h1
    exact h1
  have hcL : ContinuousOn (fun w => π + (L w).im) I.openStrip := continuousOn_const.add (continuous_im.comp_continuousOn hL.continuousOn)
  have hts : Lift I.openStrip (armLift I e) (armTurn I e) ∧ Tendsto (armTurn I e) (𝓝[I.openStrip] (I.driver*Complex.I)) (𝓝 π) := by
    unfold armTurn
    refine Classical.epsilon_spec (p := fun a => Lift I.openStrip (armLift I e) a ∧ Tendsto a (𝓝[I.openStrip] (I.driver*Complex.I)) (𝓝 π))
      ⟨fun w => π + (L w).im, ⟨hcL, fun w hw => ?_⟩, hlt⟩
    rw [hder w hw]; exact argOf_neg_exp _
  refine ⟨A, L, hA, hL, hLe, hLl, hAe, hlift, hunit, fun w hw => ?_⟩
  have h1 := N79_2.const_of_two_pi (convex_strip I.modulus).isPreconnected (h := fun w => armTurn I e w - (π + (L w).im))
    (hts.1.1.sub hcL) fun w hw => by
      refine N79_2.argOf_sub (hts.1.2 w hw) ?_
      rw [hder w hw]; exact argOf_neg_exp _
  have h2 : Tendsto (fun w => armTurn I e w - (π + (L w).im)) (𝓝[openStrip I.modulus] ((I.driver : ℂ) * Complex.I))
      (𝓝 (armTurn I e w - (π + (L w).im))) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using h1 w hw z hz)
  have h3 := tendsto_nhds_unique h2 (hts.2.sub hlt)
  rw [sub_self] at h3
  exact sub_eq_zero.1 h3

end IGBlueprint.Lib.N80_3Fin.Cfd
