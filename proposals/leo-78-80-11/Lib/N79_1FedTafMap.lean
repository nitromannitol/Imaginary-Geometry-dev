import IGBlueprint.Lib.N79_1FedTafLog
import IGBlueprint.Lib.N27_6FinDia
import IGBlueprint.Lib.N29_5FinLog
import IGBlueprint.Lib.N79_1FedStyRay

/-!
# `follows_edge` of node 79.1: the map of the cover after a time `s` into the strip

`cmap`: the point of the strip under a point of the cover after the time `s`. `Chr`: its properties on a half disc `D` at a real point `ξ`, with a
turning of secants. `Chr.field`: the disk field read in the cover after `s` is the angular field of the strip read by `cmap`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed.Taf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed.Cha
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverLog)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2FinLaw (argMul isOpen_H convex_H)

variable {p : PairParameters} {I : AnnularCut} {J : ℂ → ℂ} {N : Set ℂ} {α : ℝ → ℝ} {d ξ ρ : ℝ} {r : Radial} {s : ℝ≥0}

/-- The upper half of a disc at a real point. -/
def Dh (ξ ρ : ℝ) : Set ℂ := H ∩ ball (ξ : ℂ) ρ
def Eh (ξ ρ : ℝ) : Set ℂ := {z | 0 ≤ z.im} ∩ ball (ξ : ℂ) ρ

theorem Dh_open : IsOpen (Dh ξ ρ) := isOpen_H.inter isOpen_ball
theorem Dh_convex : Convex ℝ (Dh ξ ρ) := convex_H.inter (convex_ball _ _)
theorem Dh_sub : Dh ξ ρ ⊆ Eh ξ ρ := fun z h => ⟨show (0:ℝ) ≤ z.im from le_of_lt h.1, h.2⟩
theorem Eh_sub : Eh ξ ρ ⊆ closure (Dh ξ ρ) := fun z hz => by
  have h1 : z ∈ closure (H : Set ℂ) := by
    have : (H : Set ℂ) = Complex.im ⁻¹' Ioi 0 := rfl
    rw [this, Complex.closure_preimage_im, closure_Ioi]; exact hz.1
  have := isOpen_ball.inter_closure (s := ball (ξ : ℂ) ρ) (t := H) ⟨hz.2, h1⟩
  rwa [inter_comm] at this

/-- The point of the strip under a point of the cover after the time `s`. -/
def cmap (J : ℂ → ℂ) (r : Radial) (s : ℝ≥0) (ζ : ℂ) : ℂ := J (radialCoverInv r.W s ζ)

/-- The argument of the derivative of the map. -/
def cturn (I : AnnularCut) (J : ℂ → ℂ) (r : Radial) (s : ℝ≥0) (ζ : ℂ) : ℝ :=
  ζ.re + π / 2 + (logDeriv D (radialInv r.W s) (-(s : ℝ)) (Complex.exp (Complex.I * ζ))).im - refTurn I (cmap J r s ζ)

/-- The map on a half disc. -/
structure Chr (I : AnnularCut) (J : ℂ → ℂ) (r : Radial) (s : ℝ≥0) (ξ ρ : ℝ) (T : ℂ → ℂ → ℝ) : Prop where
  pos : 0 < ρ
  cont : ContinuousOn (cmap J r s) (Eh ξ ρ)
  diff : DifferentiableOn ℂ (cmap J r s) (Dh ξ ρ)
  inj : InjOn (cmap J r s) (Dh ξ ρ)
  maps : ∀ ζ ∈ Dh ξ ρ, cmap J r s ζ ∈ I.openStrip
  read : ∀ ζ ∈ Dh ξ ρ, stubMap I (cmap J r s ζ) = radialInv r.W s (Complex.exp (Complex.I * ζ)) ∧
    refArg I (cmap J r s ζ) = (radialCoverInv r.W s ζ).re
  tcont : ContinuousOn (cturn I J r s) (Dh ξ ρ)
  pair : PairLift (Dh ξ ρ) (cmap J r s) T
  diag : ∀ z ∈ Dh ξ ρ, Tendsto (T z) (𝓝[≠] z) (𝓝 (cturn I J r s z))

theorem exp_disc {ζ : ℂ} (h : 0 < ζ.im) : Complex.exp (Complex.I * ζ) ∈ D := by
  show _ ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, Complex.norm_exp]
  have : (Complex.I * ζ).re = -ζ.im := by simp
  rw [this, Real.exp_lt_one_iff]; linarith

/-- **The map on a small half disc.** -/
theorem exists_chr (hA : AllGen r.W) (E : Edge I J N α d) (hξ : (radialCoverInv r.W s ξ).im < d) :
    ∃ ρ > 0, (∃ T, Chr I J r s ξ ρ T) ∧ ∀ ζ ∈ Eh ξ ρ, (radialCoverInv r.W s ζ).im < d := by
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := radialCoverInv_spec hA.cont (hA.gen0 s)
  have hc0 : ContinuousWithinAt (fun ζ => (radialCoverInv r.W s ζ).im) {z : ℂ | 0 ≤ z.im} ξ :=
    Complex.continuous_im.continuousAt.comp_continuousWithinAt (c1 ξ (by simp))
  obtain ⟨ρ, hρ, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hc0.eventually_lt_const hξ)
  have hd : ∀ ζ ∈ Eh ξ ρ, (radialCoverInv r.W s ζ).im < d := fun ζ hζ => h1 ⟨hζ.2, hζ.1⟩
  refine ⟨ρ, hρ, ?_, hd⟩
  have hNE : ∀ ζ ∈ Eh ξ ρ, radialCoverInv r.W s ζ ∈ N := fun ζ hζ => E.sub _ (c3 hζ.1) (hd ζ hζ)
  have hup : ∀ ζ ∈ Dh ξ ρ, 0 < (radialCoverInv r.W s ζ).im := fun ζ hζ => c4 hζ.1
  have hin := fun ζ (hζ : ζ ∈ Dh ξ ρ) => E.inside _ (hNE ζ (Dh_sub hζ)) (hup ζ hζ)
  have k1 : ContinuousOn (cmap J r s) (Eh ξ ρ) := E.cont.comp (c1.mono fun z hz => hz.1) hNE
  have k2 : DifferentiableOn ℂ (cmap J r s) (Dh ξ ρ) := fun ζ hζ =>
    ((E.diff (hup ζ hζ) (hd ζ (Dh_sub hζ))).comp ζ (c2.differentiableAt (isOpen_H.mem_nhds hζ.1))).differentiableWithinAt
  have k3 : InjOn (cmap J r s) (Dh ξ ρ) := fun a ha b hb e => c5 ha.1 hb.1 (E.inj (hNE a (Dh_sub ha)) (hNE b (Dh_sub hb)) e)
  have k4 : ∀ ζ ∈ Dh ξ ρ, stubMap I (cmap J r s ζ) = radialInv r.W s (Complex.exp (Complex.I * ζ)) := fun ζ hζ =>
    (hin ζ hζ).2.trans (c6 ζ (le_of_lt hζ.1))
  -- the turning
  obtain ⟨l1, -, l3⟩ := N21_1Pair.radialInv_logDeriv_spec (RadSew.contW hA.cont s)
  have hexp : DifferentiableOn ℂ (fun ζ : ℂ => Complex.exp (Complex.I * ζ)) (Dh ξ ρ) := by fun_prop
  have t1 : ContinuousOn (cturn I J r s) (Dh ξ ρ) := by
    refine ((Complex.continuous_re.continuousOn.add continuousOn_const).add ?_).sub (E.turn.1.comp k2.continuousOn fun ζ hζ => (hin ζ hζ).1)
    exact Complex.continuous_im.comp_continuousOn (l1.continuousOn.comp hexp.continuousOn fun ζ hζ => exp_disc hζ.1)
  have t2 : ∀ ζ ∈ Dh ξ ρ, ArgOf (cturn I J r s ζ) (deriv (cmap J r s) ζ) := fun ζ hζ => by
    have hM := (k2.differentiableAt (Dh_open.mem_nhds hζ)).hasDerivAt
    have h1 := HasDerivAt.comp ζ ((E.hol.differentiableAt ((strip_open I).mem_nhds (hin ζ hζ).1)).hasDerivAt) hM
    have h2 := HasDerivAt.comp ζ (h := fun u : ℂ => Complex.exp (Complex.I * u))
      (((hA.gen0 s).2.1.differentiableAt (isOpen_ball.mem_nhds (exp_disc hζ.1))).hasDerivAt) (((hasDerivAt_id ζ).const_mul Complex.I).cexp)
    have h3 := (h1.congr_of_eventuallyEq (f₁ := radialInv r.W s ∘ fun u : ℂ => Complex.exp (Complex.I * u)) (by
      filter_upwards [Dh_open.mem_nhds hζ] with u hu using (k4 u hu).symm)).unique h2
    have b1 : ArgOf (ζ.re + π / 2) (Complex.exp (Complex.I * id ζ) * (Complex.I * 1)) := by
      have h4 := N27_1Fin.argOf_im (L := Complex.I * ζ) (w := Complex.exp (Complex.I * ζ)) rfl
      have h5 := N27_1Fin.argOf_im (L := ((π / 2 : ℝ) : ℂ) * Complex.I) (w := Complex.I) (by
        rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I])
      rw [show (Complex.I * ζ).im = ζ.re by simp] at h4
      rw [show (((π / 2 : ℝ) : ℂ) * Complex.I).im = π / 2 by simp] at h5
      rw [mul_one]; exact argMul h4 h5
    have b2 := argMul b1 (N27_1Fin.argOf_im (l3 _ (exp_disc hζ.1)))
    have b3 : ArgOf (refTurn I (cmap J r s ζ)) (deriv (stubMap I) (cmap J r s ζ)) := E.turn.2 _ (hin ζ hζ).1
    have hne := b3.1
    have e : deriv (cmap J r s) ζ = Complex.exp (Complex.I * id ζ) * (Complex.I * 1) * deriv (radialInv r.W s) (Complex.exp (Complex.I * ζ)) /
        deriv (stubMap I) (cmap J r s ζ) := by
      rw [eq_div_iff hne, mul_comm (deriv (cmap J r s) ζ)]
      refine h3.trans ?_
      simp only [id]; ring
    rw [e, div_eq_mul_inv]
    have := argMul b2 (N47_2FinLaw.argInv b3)
    rw [← sub_eq_add_neg] at this; exact this
  -- the secants
  have hne : (Dh ξ ρ).Nonempty := by
    refine ⟨ξ + ((ρ / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · show 0 < Complex.im _
      simp; linarith
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  obtain ⟨T₀, hT₀⟩ := N29_5Fin.exists_pairLift Dh_convex Dh_open hne le_rfl subset_closure k2 k2.continuousOn k3
  obtain ⟨β, hβ, hdg⟩ := N27_6Fin.diag_lift Dh_open k2 k3 hT₀
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff (t2 z₀ hz₀) (hβ.2 z₀ hz₀)
  have hconst : ∀ z ∈ Dh ξ ρ, cturn I J r s z = β z + n * fullTurn := fun z hz => by
    have := N29_1.connected_turn_constant Dh_convex.isPreconnected (t1.sub hβ.1)
      (fun z hz => N27_1Fin.argOf_diff (t2 z hz) (hβ.2 z hz)) hz hz₀
    simp only [Pi.sub_apply] at this
    linarith
  have hct : ∀ (x : ℝ) (z : ℂ), ArgOf x z → ArgOf (x + n * fullTurn) z := fun x z h => by
    refine ⟨h.1, h.2.trans ?_⟩
    congr 1
    unfold cis fullTurn
    rw [show ((x + n * (2 * π) : ℝ) : ℂ) * Complex.I = (x : ℂ) * Complex.I + n * (2 * π * Complex.I) by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨fun a b => T₀ a b + n * fullTurn, hρ, k1, k2, k3, fun ζ hζ => (hin ζ hζ).1, fun ζ hζ =>
    ⟨k4 ζ hζ, E.arg (hup ζ hζ) (hd ζ (Dh_sub hζ))⟩, t1, ⟨hT₀.1.add continuousOn_const, fun a ha b hb hab => ?_⟩, fun z hz => ?_⟩
  · obtain ⟨h1, h2⟩ := hT₀.2 a ha b hb hab
    exact ⟨hct _ _ h1, by show T₀ a b + _ = T₀ b a + _; rw [h2]⟩
  · rw [hconst z hz]
    exact (hdg z hz).add_const _

end IGBlueprint.Lib.N79_1Fed.Taf
