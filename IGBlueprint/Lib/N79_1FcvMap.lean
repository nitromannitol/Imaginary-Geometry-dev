import IGBlueprint.Lib.N79_1FcvInv
import IGBlueprint.Lib.N79_1FcvArg
import IGBlueprint.Lib.N79_1FcvFor
import IGBlueprint.Lib.N79_1FslLin

/-!
# `HeightStep` of 79.1, part 5: the map between the two covers

`GG`: from the cover of the path at the time `t` through the chart of the stub into the cover of the second line at the time `a`. It is a conformal map of the half plane
into itself and a translation at the top (`near`); `argA` is the argument of its derivative (`argA_arg`), small at the top (`argA_high`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fcv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N79_1Fsl (Along)
open RadSew

variable {p : PairParameters} {v : ℝ} {k : Smp p} {r : Radial} {T : ℝ≥0 → ℝ} {n : ℤ} {t : ℝ≥0} {a : ℝ}

/-- The point in the cover of the stub. -/
def zet (p : PairParameters) (v : ℝ) (k : Smp p) (r : Radial) (t : ℝ≥0) (x : ℂ) : ℂ := radialCoverInv r.W t x + (off p v k : ℂ)

/-- The logarithm of the point, on the sheet of the second line. -/
def PP (p : PairParameters) (v : ℝ) (k : Smp p) (r : Radial) (t : ℝ≥0) (n : ℤ) (x : ℂ) : ℂ := deck (-n) (Psi (one p k) 1 (zet p v k r t x))

/-- The map into the cover of the second line. -/
def GG (p : PairParameters) (v : ℝ) (k : Smp p) (r : Radial) (t : ℝ≥0) (n : ℤ) (a : ℝ) (x : ℂ) : ℂ := pse (two p k) a (PP p v k r t n x)

/-- The outside of the path goes to the outside of the second line up to `a`. -/
def Out (p : PairParameters) (v : ℝ) (k : Smp p) (r : Radial) (t : ℝ≥0) (a : ℝ) : Prop := ∀ z ∈ r.dom t \ {0}, chart p v k z ∈ (two p k).exterior a

variable (h : Along p v k r T n)
include h

theorem zet_H {x : ℂ} (hx : x ∈ H) : zet p v k r t x ∈ H := by
  have h1 : 0 < (radialCoverInv r.W t x).im := (radialCoverInv_spec h.flow.cont (h.flow.gen t)).2.2.2.1 hx
  show 0 < (zet p v k r t x).im
  simpa [zet] using h1

theorem chart_zet {x : ℂ} (hx : x ∈ H) : chart p v k (r.inv t (cexp (I * x))) = cexp (Psi (one p k) 1 (zet p v k r t x)) := by
  rw [← N79_1Fogeo.chart_cover (v := v) h.one.gen (vis_of_pos h.one.gen 1 (zet_H h hx)), zet, cis_off,
    (radialCoverInv_spec h.flow.cont (h.flow.gen t)).2.2.2.2.2.1 x (le_of_lt hx)]
  rfl

theorem inv_dom {x : ℂ} (hx : x ∈ H) : r.inv t (cexp (I * x)) ∈ r.dom t \ {0} := by
  refine ⟨(radialInv_spec (contW h.flow.cont t) (N23_1Fin.exp_mem_D_iff.2 hx)).1, fun h0 => ?_⟩
  have h1 := (radialCoverInv_spec h.flow.cont (h.flow.gen t)).2.2.2.2.2.1 x (le_of_lt hx)
  exact Complex.exp_ne_zero _ (h1.trans h0)

theorem PP_mem (ho : Out p v k r t a) {x : ℂ} (hx : x ∈ H) : PP p v k r t n x ∈ Ds (two p k) a := by
  show cexp (deck (-n) (Psi (one p k) 1 (zet p v k r t x))) ∈ (two p k).exterior a
  rw [N29_5Fin.exp_deck, ← chart_zet h hx]
  exact ho _ (inv_dom h hx)

theorem GG_spec (ho : Out p v k r t a) {x : ℂ} (hx : x ∈ H) : GG p v k r t n a x ∈ H ∧ Psi (two p k) a (GG p v k r t n a x) = PP p v k r t n x :=
  pse_mem h.two.gen (PP_mem h ho hx)

theorem zet_deriv {x : ℂ} (hx : x ∈ H) : HasDerivAt (zet p v k r t) (deriv (radialCoverInv r.W t) x) x :=
  (((radialCoverInv_spec h.flow.cont (h.flow.gen t)).2.1.differentiableAt (H_open.mem_nhds hx)).hasDerivAt).add_const _

theorem PP_deriv {x : ℂ} (hx : x ∈ H) :
    HasDerivAt (PP p v k r t n) (deriv (Psi (one p k) 1) (zet p v k r t x) * deriv (radialCoverInv r.W t) x) x := by
  have h1 := ((Psi_diff h.one.gen 1).differentiableAt (H_open.mem_nhds (zet_H (t := t) h hx))).hasDerivAt
  exact (h1.comp x (zet_deriv h hx)).add_const _

theorem GG_diff (ho : Out p v k r t a) : DifferentiableOn ℂ (GG p v k r t n a) H := fun x hx =>
  ((pse_diff h.two.gen (PP_mem h ho hx)).comp x (PP_deriv h hx).differentiableAt).differentiableWithinAt

theorem GG_deriv (ho : Out p v k r t a) {x : ℂ} (hx : x ∈ H) :
    deriv (Psi (two p k) a) (GG p v k r t n a x) * deriv (GG p v k r t n a) x = deriv (Psi (one p k) 1) (zet p v k r t x) * deriv (radialCoverInv r.W t) x := by
  have h1 := ((Psi_diff h.two.gen a).differentiableAt (H_open.mem_nhds (GG_spec h ho hx).1)).hasDerivAt
  have h2 := ((GG_diff h ho).differentiableAt (H_open.mem_nhds hx)).hasDerivAt
  exact ((h1.comp x h2).congr_of_eventuallyEq (f₁ := PP p v k r t n)
    (eventuallyEq_of_mem (H_open.mem_nhds hx) fun u hu => ((GG_spec h ho hu).2).symm)).unique (PP_deriv h hx)

theorem GG_inj (ho : Out p v k r t a) : InjOn (GG p v k r t n a) H := fun x hx y hy he => by
  have h1 := (GG_spec h ho hx).2.symm.trans ((congrArg (Psi (two p k) a) he).trans (GG_spec h ho hy).2)
  have h2 := Psi_inj h.one.gen 1 (zet_H h hx) (zet_H h hy) (N79_1Fsl.deck_cancel h1)
  exact (radialCoverInv_spec h.flow.cont (h.flow.gen t)).2.2.2.2.1 hx hy (add_right_cancel h2)

/-- At the top the inverse cover map is a translation. -/
theorem zet_far : ∀ ε > 0, ∃ R > 0, ∀ x : ℂ, R ≤ x.im → ‖zet p v k r t x - x - ((off p v k : ℂ) + I * ((t : ℝ) : ℂ))‖ ≤ ε := fun ε hε => by
  have hW := h.flow.cont
  have hc := (trajInt_continuousOn (contW hW t)).continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos : (0 : ℂ) ∈ D))
  obtain ⟨q, hq, hb⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨max 1 (1 - Real.log q), lt_max_of_lt_left one_pos, fun x hx => ?_⟩
  have hxH : x ∈ H := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hx)
  have h1 := hb (show dist (cexp (I * x)) 0 < q by
    rw [dist_zero_right, Complex.norm_exp, ← Real.lt_log_iff_exp_lt hq]
    have : (I * x).re = -x.im := by simp
    rw [this]; linarith [(le_max_right 1 (1 - Real.log q)).trans hx])
  rw [trajInt_zero (contW hW t), dist_eq_norm] at h1
  have e : zet p v k r t x - x - ((off p v k : ℂ) + I * ((t : ℝ) : ℂ)) = I * (trajInt r.W t (cexp (I * x)) - ((t : ℝ) : ℂ)) := by
    rw [zet, cover_eq hW (h.flow.gen t) hxH]; ring
  rw [e, norm_mul, Complex.norm_I, one_mul]
  exact h1.le

/-- The map goes up at the top. -/
theorem GG_up (ho : Out p v k r t a) (M : ℝ) : ∃ R > 0, ∀ x : ℂ, R ≤ x.im → M ≤ (GG p v k r t n a x).im := by
  have h1 := (N21_3.tendsto_jCoord (gen_disk h.two.gen a)).eventually (Metric.ball_mem_nhds 0 (Real.exp_pos (-M)))
  rw [← Metric.cobounded_eq_cocompact] at h1
  obtain ⟨N, -, hN⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.1 h1
  obtain ⟨R₁, h1p, hR₁⟩ := Psi_infty h.one.gen 1 one_pos
  obtain ⟨R₂, h2p, hR₂⟩ := zet_far (t := t) h 1 one_pos
  refine ⟨max R₂ (max (R₁ + 1) (|N| + 2)), lt_max_of_lt_left h2p, fun x hx => ?_⟩
  have a1 := (le_max_left _ _).trans hx
  have a2 := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have a3 := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxH : x ∈ H := lt_of_lt_of_le h2p a1
  have b1 := (Complex.abs_im_le_norm _).trans (hR₂ x a1)
  have e1 : (zet p v k r t x - x - ((off p v k : ℂ) + I * ((t : ℝ) : ℂ))).im = (zet p v k r t x).im - x.im - t := by simp
  rw [e1] at b1
  have b2 : x.im - 1 ≤ (zet p v k r t x).im := by linarith [(abs_le.1 b1).1, t.coe_nonneg]
  have b3 := (Complex.abs_re_le_norm _).trans (hR₁ (zet p v k r t x) (by linarith))
  have e2 : (Psi (one p k) 1 (zet p v k r t x) - (((1 : ℝ) : ℂ) - I * zet p v k r t x)).re = (Psi (one p k) 1 (zet p v k r t x)).re - 1 - (zet p v k r t x).im := by
    simp; ring
  rw [e2] at b3
  have b4 : |N| < (PP p v k r t n x).re := by
    have : (PP p v k r t n x).re = (Psi (one p k) 1 (zet p v k r t x)).re := by simp [PP, deck]
    rw [this]; linarith [(abs_le.1 b3).1]
  obtain ⟨c1, c2⟩ := GG_spec h ho hxH
  obtain ⟨-, c4⟩ := N29_8Fin.ext_Psi h.two.gen a c1
  have c5 : cexp (PP p v k r t n x) ∈ (closedBall (0 : ℂ) N)ᶜ := by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, Complex.norm_exp]
    linarith [Real.add_one_le_exp (PP p v k r t n x).re, le_abs_self N]
  have c6 : ‖(two p k).jCoord a (cexp (PP p v k r t n x))‖ < Real.exp (-M) := mem_ball_zero_iff.1 (hN c5)
  rw [← c2, c4, Complex.norm_exp, Real.exp_lt_exp] at c6
  have : (I * GG p v k r t n a x).re = -(GG p v k r t n a x).im := by simp
  rw [this] at c6
  linarith

/-- **The map is conformal, into the half plane, and a translation at the top.** -/
theorem near (ho : Out p v k r t a) : Near (GG p v k r t n a) := by
  refine ⟨GG_diff h ho, GG_inj h ho, fun x hx => (GG_spec h ho hx).1,
    ((off p v k : ℂ) + I * ((t : ℝ) : ℂ)) + I * (((1 : ℝ) : ℂ) - (a : ℂ) + deck (-n) 0), fun ε hε => ?_⟩
  obtain ⟨R₁, h1p, hR₁⟩ := Psi_infty h.one.gen 1 (show 0 < ε / 3 by positivity)
  obtain ⟨R₂, h2p, hR₂⟩ := Psi_infty h.two.gen a (show 0 < ε / 3 by positivity)
  obtain ⟨R₃, h3p, hR₃⟩ := zet_far (t := t) h (ε / 3) (by positivity)
  obtain ⟨R₄, h4p, hR₄⟩ := GG_up h ho R₂
  refine ⟨max R₄ (max R₃ (R₁ + ε)), lt_max_of_lt_left h4p, fun x hx => ?_⟩
  have a1 := (le_max_left _ _).trans hx
  have a2 := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have a3 := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxH : x ∈ H := lt_of_lt_of_le h4p a1
  have b1 := hR₃ x a2
  have b2 := hR₂ _ (hR₄ x a1)
  have b3 := (Complex.abs_im_le_norm _).trans b1
  have e1 : (zet p v k r t x - x - ((off p v k : ℂ) + I * ((t : ℝ) : ℂ))).im = (zet p v k r t x).im - x.im - t := by simp
  rw [e1] at b3
  have b4 := hR₁ (zet p v k r t x) (by linarith [(abs_le.1 b3).1, t.coe_nonneg])
  rw [(GG_spec h ho hxH).2] at b2
  set G := GG p v k r t n a x
  set ζ := zet p v k r t x
  set P := Psi (one p k) 1 ζ
  have eP : PP p v k r t n x = P + deck (-n) 0 := by unfold PP deck; ring
  rw [eP] at b2
  have e : G - x - ((off p v k : ℂ) + I * ((t : ℝ) : ℂ) + I * (((1 : ℝ) : ℂ) - (a : ℂ) + deck (-n) 0)) =
      (ζ - x - ((off p v k : ℂ) + I * ((t : ℝ) : ℂ))) - I * (P + deck (-n) 0 - ((a : ℂ) - I * G)) + I * (P - (((1 : ℝ) : ℂ) - I * ζ)) := by
    linear_combination (G - ζ) * Complex.I_mul_I
  rw [e]
  have n1 : ‖I * (P + deck (-n) 0 - ((a : ℂ) - I * G))‖ ≤ ε / 3 := by rw [norm_mul, Complex.norm_I, one_mul]; exact b2
  have n2 : ‖I * (P - (((1 : ℝ) : ℂ) - I * ζ))‖ ≤ ε / 3 := by rw [norm_mul, Complex.norm_I, one_mul]; exact b4
  have := norm_add_le ((ζ - x - ((off p v k : ℂ) + I * ((t : ℝ) : ℂ))) - I * (P + deck (-n) 0 - ((a : ℂ) - I * G))) (I * (P - (((1 : ℝ) : ℂ) - I * ζ)))
  have := norm_sub_le (ζ - x - ((off p v k : ℂ) + I * ((t : ℝ) : ℂ))) (I * (P + deck (-n) 0 - ((a : ℂ) - I * G)))
  linarith

end IGBlueprint.Lib.N79_1Fcv
