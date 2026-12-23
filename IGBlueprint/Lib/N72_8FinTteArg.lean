import IGBlueprint.Geometry
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Node 72.8, `TubeExists`: arguments

`star_arg`: a continuous function without zeros on a starlike set has a continuous argument. `lifts_const`: two arguments differ by a multiple of `2π`. Continuity of the principal
argument on the closed half-plane, and `argOf_div`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real unitInterval

namespace IGBlueprint.Lib.N72_8Fin.Tsn.Tte

open IGBlueprint

/-- **A continuous argument on a starlike set.** -/
theorem star_arg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {c : E} (hc : c ∈ S) (hS : StarConvex ℝ c S) {f : E → ℂ} (hf : ContinuousOn f S)
    (h0 : ∀ z ∈ S, f z ≠ 0) : ∃ a : E → ℝ, ContinuousOn a S ∧ ∀ z ∈ S, ArgOf (a z) (f z) := by
  classical
  let h : I × S → E := fun p => (1 - (p.1 : ℝ)) • c + (p.1 : ℝ) • (p.2 : E)
  have hh : ∀ p, h p ∈ S := fun p => hS p.2.2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
  have hhc : Continuous h := by unfold h; fun_prop
  let T : C(I × S, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨f (h p), h0 _ (hh p)⟩, (hf.comp_continuous hhc hh).subtype_mk _⟩
  let A : C(S, ℂ) := ContinuousMap.const _ (Complex.log (f c))
  have H0 : ∀ a, T (0, a) = (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (A a) := fun a => by
    apply Subtype.ext
    show f ((1 - (0 : ℝ)) • c + (0 : ℝ) • (a : E)) = Complex.exp (Complex.log (f c))
    rw [Complex.exp_log (h0 c hc), sub_zero, one_smul, zero_smul, add_zero]
  let G := Complex.isCoveringMap_exp.liftHomotopy T A H0
  have hG := Complex.isCoveringMap_exp.liftHomotopy_lifts T A H0
  refine ⟨fun x => if hx : x ∈ S then (G (1, ⟨x, hx⟩)).im else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : S.domRestrict (fun x => if hx : x ∈ S then (G (1, ⟨x, hx⟩)).im else 0) = fun u => (G (1, u)).im := by funext u; simp
    rw [this]
    exact Complex.continuous_im.comp (G.continuous.comp (continuous_const.prodMk continuous_id))
  · have h1 : Complex.exp (G (1, ⟨x, hx⟩)) = f x := by
      have := congrArg Subtype.val (congr_fun hG (1, ⟨x, hx⟩))
      refine Eq.trans this ?_
      show f ((1 - (1 : ℝ)) • c + (1 : ℝ) • x) = f x
      rw [sub_self, zero_smul, zero_add, one_smul]
    simp only [hx, dite_true]
    refine ⟨h0 x hx, ?_⟩
    rw [← h1, Complex.norm_exp, cis]
    conv_lhs => rw [← Complex.re_add_im (G (1, ⟨x, hx⟩)), Complex.exp_add]
    rw [Complex.ofReal_exp]

theorem cis_eq_iff {a b : ℝ} : cis a = cis b ↔ ∃ n : ℤ, a = b + 2 * π * n := by
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, ?_⟩
    have h1 : ((a : ℝ) : ℂ) = ((b + 2 * π * n : ℝ) : ℂ) := by
      refine mul_right_cancel₀ Complex.I_ne_zero (h.trans ?_)
      push_cast; ring
    exact Complex.ofReal_injective h1
  · rintro ⟨n, h⟩
    refine ⟨n, ?_⟩
    rw [h]; push_cast; ring

theorem argOf_eq {a b : ℝ} {z : ℂ} (ha : ArgOf a z) (hb : ArgOf b z) : ∃ n : ℤ, a = b + 2 * π * n := by
  refine cis_eq_iff.1 (mul_left_cancel₀ ?_ (ha.2.symm.trans hb.2))
  exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha.1)

/-- **Two arguments differ by a constant.** -/
theorem lifts_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {f : X → ℂ} {a b : X → ℝ} (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (ha' : ∀ z ∈ S, ArgOf (a z) (f z)) (hb' : ∀ z ∈ S, ArgOf (b z) (f z)) : ∃ n : ℤ, ∀ z ∈ S, a z = b z + 2 * π * n := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun z hz => absurd hz (notMem_empty z)⟩
  have h1 : ∀ z ∈ S, ∃ n : ℤ, a z = b z + 2 * π * n := fun z hz => argOf_eq (ha' z hz) (hb' z hz)
  choose! n hn using h1
  have hp : (0 : ℝ) < 2 * π := by positivity
  have h2 : ContinuousOn (fun z => ((n z : ℤ) : ℝ)) S := by
    refine ((ha.sub hb).div_const (2 * π)).congr fun z hz => ?_
    show (n z : ℝ) = (a z - b z) / (2 * π)
    rw [hn z hz]; field_simp; ring
  have h3 : ContinuousOn n S := by
    rw [continuousOn_iff_continuous_domRestrict] at h2 ⊢
    exact Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 h2
  exact ⟨n x₀, fun z hz => by rw [hn z hz, hS.constant h3 hz hx₀]⟩

theorem argOf_arg {z : ℂ} (h : z ≠ 0) : ArgOf z.arg z := ⟨h, by rw [cis]; exact (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem argOf_add {a b : ℝ} {z w : ℂ} (h : ArgOf a z) (h' : ArgOf b w) : ArgOf (a + b) (z * w) := by
  refine ⟨mul_ne_zero h.1 h'.1, ?_⟩
  have e : cis (a + b) = cis a * cis b := by unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e, norm_mul]
  conv_lhs => rw [h.2, h'.2]
  push_cast; ring

theorem argOf_sub {a b : ℝ} {z w : ℂ} (h : ArgOf a z) (h' : ArgOf b w) : ArgOf (a - b) (z / w) := by
  refine ⟨div_ne_zero h.1 h'.1, ?_⟩
  have e : cis a = cis (a - b) * cis b := by unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h1 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h'.1)
  have h2 : cis b ≠ 0 := Complex.exp_ne_zero _
  rw [norm_div]
  conv_lhs => rw [h.2, h'.2, e]
  push_cast; field_simp

/-- The principal argument is continuous on the closed half-plane without zero. -/
theorem arg_cont_up : ContinuousOn Complex.arg ({z : ℂ | 0 ≤ z.im} \ {0}) := by
  rintro z ⟨hz, h0⟩
  have hz : 0 ≤ z.im := hz
  have h0 : z ≠ 0 := h0
  by_cases h : z ∈ Complex.slitPlane
  · exact (Complex.continuousAt_arg h).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    refine (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (lt_of_le_of_ne h.1 fun h1 => h0 (Complex.ext h1 h.2)) h.2).mono fun w hw => hw.1

theorem arg_up_mem {z : ℂ} (h : 0 < z.im) : z.arg ∈ Ioo 0 π := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le) fun h1 => ?_, Complex.arg_lt_pi_iff.2 (Or.inr h.ne')⟩
  have := (Complex.arg_eq_zero_iff.1 h1.symm).2
  exact h.ne' this

theorem arg_neg_up {z : ℂ} (h : 0 < z.im) : (-z).arg = z.arg - π := Complex.arg_neg_eq_arg_sub_pi_of_im_pos h

end IGBlueprint.Lib.N72_8Fin.Tsn.Tte
