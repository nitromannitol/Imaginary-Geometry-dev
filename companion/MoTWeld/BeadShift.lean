import MoTWeld.Defs
import MoT.S04C1B
import MoT.S04C1F
import MoT.S03F3M
import MoT.S03J1A
import MoT.S10BrA
import MoT.S24N12A

/-!
# The bead measure is quasi-invariant under one even test function

The function is `prof z = b(|z|) (Re z² - |z| Re z)` with a bump `b` at `1`, in polar coordinates `b(r) r² (cos 2θ - cos θ)`. It is smooth with compact
support, has mean zero on all circles about `0`, is even in `Im z`, vanishes on the positive ray and is `2 b(r) r²` on the negative ray. The lateral field
of the plane is quasi-invariant under multiples of `prof`; so are its even part, the lateral field of the half-plane, and the bead measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.Weld.JumpLaw

open MoT.Anc MoT.S03F1

/-! ## The function -/

/-- The bump at `1`, equal to `1` at distance `1/4`, zero from the distance `1/2` on. -/
def bmp : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

def prof (z : ℂ) : ℝ := bmp ‖z‖ * ((z ^ 2).re - ‖z‖ * z.re)

theorem bmp_zero {r : ℝ} (h : r ≤ 1 / 2 ∨ 3 / 2 ≤ r) : bmp r = 0 := by
  refine bmp.zero_of_le_dist ?_
  show (1 / 2 : ℝ) ≤ |r - 1|
  rcases h with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

theorem smooth_prof : ContDiff ℝ ∞ prof := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · have : prof =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1 / 2 by norm_num)] with w hw
      rw [hz, mem_ball_zero_iff] at hw
      unfold prof; rw [bmp_zero (.inl hw.le), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) z := contDiffAt_norm ℝ hz
    have h2 : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
    have h3 : ContDiff ℝ ∞ (fun z : ℂ => (z ^ 2).re) := Complex.reCLM.contDiff.comp (contDiff_id.pow 2)
    exact (bmp.contDiffAt.comp z h1).mul (h3.contDiffAt.sub (h1.mul h2.contDiffAt))

theorem prof_off {z : ℂ} (h : 2 ≤ ‖z‖) : prof z = 0 := by
  unfold prof; rw [bmp_zero (.inr (by linarith)), zero_mul]

theorem compact_prof : HasCompactSupport prof :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 2) fun z hz => by
    by_contra h
    rw [mem_closedBall_zero_iff, not_le] at h
    exact hz (prof_off h.le)

theorem prof_star (z : ℂ) : prof (star z) = prof z := by
  unfold prof
  rw [norm_star, ← star_pow]; rfl

theorem prof_right {x : ℝ} (h : 0 < x) : prof x = 0 := by
  unfold prof
  rw [Complex.norm_real, Real.norm_of_nonneg h.le, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]; ring

theorem prof_left {x : ℝ} (h : x < 0) : prof x = bmp (-x) * (2 * x ^ 2) := by
  unfold prof
  rw [Complex.norm_real, Real.norm_of_nonpos h.le, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]; ring

theorem prof_circle (r : ℝ) (hr : 0 < r) : ∫ θ in (0 : ℝ)..2 * π, prof (circleMap 0 r θ) = 0 := by
  have e : ∀ θ : ℝ, prof (circleMap 0 r θ) = bmp r * r ^ 2 * (Real.cos (2 * θ) - Real.cos θ) := fun θ => by
    have h1 : circleMap 0 r θ ^ 2 = circleMap 0 (r ^ 2) (2 * θ) := by
      simp only [circleMap, zero_add, mul_pow, ← Complex.exp_nat_mul]
      push_cast; ring_nf
    unfold prof
    rw [h1, norm_circleMap_zero, abs_of_pos hr]
    simp only [circleMap, zero_add, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos,
    intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) two_ne_zero, integral_cos]
  have : Real.sin (2 * (2 * π)) = 0 := by
    rw [show 2 * (2 * π) = ((4 : ℕ) : ℝ) * π by push_cast; ring]; exact Real.sin_nat_mul_pi 4
  simp [this]

/-- The function as a plane test. -/
def tprof : PlaneTest := asTest ⊤ prof

theorem tprof_apply (z : ℂ) : tprof z = prof z := S10.asTest_coe (U := ⊤) smooth_prof compact_prof (fun w _ => mem_univ w) z

theorem cont_prof (M : ℝ) : Continuous fun z => M * prof z := smooth_prof.continuous.const_mul M

theorem reg_app (U : Window) {u : ℂ → ℝ} (hu : Continuous u) (φ : Test U) : regular U u φ = ∫ z, u z * φ z :=
  Lib.N25_2.regular_apply (hu.locallyIntegrable.locallyIntegrableOn _) φ

/-! ## The shift of the lateral field -/

/-- Adding a function. -/
def addF (U : Window) (u : ℂ → ℝ) (h : Fld U) : Fld U := h + regular U u

theorem measurable_addF (U : Window) (u : ℂ → ℝ) : Measurable (addF U u) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  exact (measurable_eval φ).add_const (regular U u φ)

theorem plane_ac (M : ℝ) : (gaussField ⊤ latC).map (addF ⊤ fun z => M * prof z) ≪ gaussField ⊤ latC := by
  have h := MoT.Sk03.text_shift.2.2.1 (M • tprof) fun r hr => by
    have e : ∀ θ, (M • tprof) (circleMap 0 r θ) = M * prof (circleMap 0 r θ) := fun θ => by
      show M * tprof _ = _; rw [tprof_apply]
    simp only [e]
    rw [intervalIntegral.integral_const_mul, prof_circle r hr, mul_zero]
  have e : ((M • tprof : PlaneTest) : ℂ → ℝ) = fun z => M * prof z := funext fun z => by
    show M * tprof z = _; rw [tprof_apply]
  rw [e] at h
  exact h.symm ▸ withDensity_absolutelyContinuous _ _

theorem even_add {u : ℂ → ℝ} (hu : Continuous u) (hs : ∀ z, u (star z) = u z) (h : PlaneField) :
    evenFld hWin (addF ⊤ u h) = addF hWin (fun z => √2 * u z) (evenFld hWin h) := by
  have hT : MapsTo star (points (⊤ : Window)) (points (⊤ : Window)) := fun z _ => mem_univ (star z)
  refine S03S2.fext fun φ => ?_
  rw [evenFld_eval hT le_top, addF, S03S2.add_app, addF, S03S2.add_app, evenFld_eval hT le_top, reg_app _ hu,
    reg_app _ (hu.const_mul _)]
  congr 1
  have i1 : Integrable fun z => u z * asTest ⊤ φ z := S03S2.int_test (hu.locallyIntegrable.locallyIntegrableOn _) _
  have i2 : Integrable fun z => u z * asTest ⊤ (fun z => φ (star z)) z :=
    S03S2.int_test (hu.locallyIntegrable.locallyIntegrableOn _) _
  have e1 : ∀ z, u z * evenTest ⊤ φ z = (√2)⁻¹ * (u z * asTest ⊤ φ z + u z * asTest ⊤ (fun z => φ (star z)) z) := fun z => by
    show u z * ((√2)⁻¹ * (asTest ⊤ φ z + asTest ⊤ (fun z => φ (star z)) z)) = _
    ring
  simp only [e1]
  rw [integral_const_mul, integral_add i1 i2]
  simp only [asTest_apply le_top, exists_flip hT le_top]
  have e2 : ∫ z, u z * φ (star z) = ∫ z, u z * φ z := by
    rw [← integral_star]; simp only [star_star, hs]
  rw [e2, ← two_mul, ← mul_assoc]
  simp only [mul_assoc]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  have : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  field_simp
  linarith

theorem even_law : (gaussField ⊤ latC).map (evenFld hWin) = gaussField hWin latH := by
  have hT : MapsTo star (points (⊤ : Window)) (points (⊤ : Window)) := fun z _ => mem_univ (star z)
  have h := (S03F3.gauss_self S03F3.latC_exists).even (V := hWin) hT le_top (S03J1.ker_latC ⊤) S03F3.latC_star
  have e : (fun z w => latC z w + latC z (star w)) = latH := by funext z w; exact (S03F3.latH_split z w).symm
  rw [e] at h
  exact h.map_eq

theorem half_ac (M : ℝ) : (gaussField hWin latH).map (addF hWin fun z => M * prof z) ≪ gaussField hWin latH := by
  have hT : MapsTo star (points (⊤ : Window)) (points (⊤ : Window)) := fun z _ => mem_univ (star z)
  have m1 : Measurable (evenFld hWin : PlaneField → HField) := measurable_evenFld hT le_top
  have e : (fun z => M * prof z) = fun z => √2 * (M / √2 * prof z) := by
    funext z
    have : √2 ≠ 0 := by positivity
    field_simp
  have e2 : (addF hWin fun z => M * prof z) ∘ evenFld hWin = evenFld hWin ∘ addF ⊤ fun z => M / √2 * prof z := by
    funext h
    rw [Function.comp_apply, Function.comp_apply, even_add (cont_prof _) fun z => by rw [prof_star], ← e]
  rw [← even_law, Measure.map_map (measurable_addF _ _) m1, e2, ← Measure.map_map m1 (measurable_addF _ _)]
  exact (plane_ac _).map m1

/-! ## The bead -/

theorem bead_add (γ c : ℝ) (u : ℂ → ℝ) (b : TwoSided) (Y : HField) (m : ℝ) :
    addF hWin u (beadOf γ c 2 ((b, Y), m)) = beadOf γ c 2 ((b, addF hWin u Y), m) := by
  unfold addF beadOf radField; exact add_right_comm _ _ _

/-- **The bead measure is quasi-invariant** under the multiples of `prof`. -/
theorem bead_ac (γ c M : ℝ) : (beadMeasure γ c).map (addF hWin fun z => M * prof z) ≪ beadMeasure γ c := by
  have h := S04C1.law_bead (γ := γ) (c := c) zero_le_two (μ := gaussField hWin latH) (measurable_addF hWin fun z => M * prof z)
    (measurable_addF hWin fun z => M * prof z) (MeasurePreserving.id _) fun b _ Y m => bead_add γ c _ b Y m
  rw [S04C1.beadMeasure_eq, h]
  have a := ((Measure.AbsolutelyContinuous.refl twoSided).prod (half_ac M)).prod (Measure.AbsolutelyContinuous.refl (maxInt 2 c))
  have m := S04C1.aem_bead (γ := γ) zero_le_two c (gaussField hWin latH)
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  unfold S04C1.beadLaw at h0 ⊢
  rw [Measure.map_apply_of_aemeasurable m hS] at h0
  rw [Measure.map_apply_of_aemeasurable (m.mono_ac a) hS]
  exact a h0

/-- An almost sure fact holds for all rational multiples at once. -/
theorem bead_ae_shift {γ c : ℝ} {p : HField → Prop} (h : ∀ᵐ k ∂beadMeasure γ c, p k) :
    ∀ᵐ k ∂beadMeasure γ c, ∀ q : ℚ, p (k + regular hWin fun z => (q : ℝ) * prof z) :=
  ae_all_iff.2 fun q => ae_of_ae_map (measurable_addF hWin _).aemeasurable ((bead_ac γ c q).ae_le h)

end MoT.Weld.JumpLaw
