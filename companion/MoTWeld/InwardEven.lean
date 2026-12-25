import MoTWeld.Defs
import MoTWeld.StripRemainder
import IGBlueprint.Lib.N76_1InwardRead
import IGBlueprint.Lib.N76_1ReflectionRead

/-!
# Near the free edge the inward averages of an even field are its circle averages

Let `φ` be the test of a small circle about a real point and `χ_j` the inner cut. Then `φ = φχ_j + (φχ_j)∘conj + ψ_j`, so for an even field `E` the
value `E φ` is the inward term plus `E ψ_j`, and `E ψ_j → 0` because the support of `ψ_j` is in a thin strip about the real line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped Real Classical

namespace MoT.Weld.EvenField

open MoT.Anc MoT.S03A3 Lib.N76_1CircleRead Lib.N76_1CircleKernel

local notation "σ" => Real.smoothTransition

theorem half_strip {x r : ℝ} (hr : r ≤ 1) : halfBallW x r ≤ quantumStrip := by
  refine interior_maximal (fun w hw => ⟨hw.2, ?_⟩) (halfBallW x r).isOpen
  have h1 := mem_ball_iff_norm.1 (show w ∈ Metric.ball (x : ℂ) r from hw.1)
  have h2 := Complex.abs_im_le_norm (w - (x : ℂ))
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
  linarith [le_abs_self w.im, Real.pi_gt_three]

theorem cut_both {j : ℝ} (hj : 0 ≤ j) (t : ℝ) : |1 - σ (j * t - 1) - σ (j * -t - 1)| ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg (j * t - 1)
  have h2 := Real.smoothTransition.le_one (j * t - 1)
  have h3 := Real.smoothTransition.nonneg (j * -t - 1)
  have h4 := Real.smoothTransition.le_one (j * -t - 1)
  rcases le_total 0 t with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := j * -t - 1) (by nlinarith)]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [Real.smoothTransition.zero_of_nonpos (x := j * t - 1) (by nlinarith)]
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem cut_zero {j t : ℝ} (h : 2 < j * |t|) : 1 - σ (j * t - 1) - σ (j * -t - 1) = 0 := by
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at h
    rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.zero_of_nonpos (by nlinarith)]; ring
  · rw [abs_of_nonpos h0] at h
    rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), Real.smoothTransition.one_of_one_le (by linarith)]; ring

/-- A test composed with the conjugation. -/
def flip {x r : ℝ} (φ : Test (ballW x r)) : Test (ballW x r) :=
  ⟨φ ∘ star, φ.contDiff.comp Complex.conjLIE.toContinuousLinearEquiv.contDiff,
    φ.hasCompactSupport.comp_homeomorph Complex.conjLIE.toHomeomorph,
    (tsupport_comp_subset_preimage φ continuous_star).trans fun z hz => by
      have h := S03A3.ball_star (x := x) (r := r) (φ.tsupport_subset hz)
      rwa [star_star] at h⟩

theorem plane_test (y ε : ℝ) (n : ℕ) (w : ℂ) :
    circleTest (U := ⊤) (y : ℂ) ε n w = circleKernel ((n : ℝ) + 1)⁻¹ ((y : ℂ), ε) w :=
  have hδ : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  Classical.epsilon_spec (p := fun ψ : Test ⊤ => ∀ z, ψ z = circleKernel ((n : ℝ) + 1)⁻¹ ((y : ℂ), ε) z)
    ⟨⟨_, circleKernel_smooth hδ _, circleKernel_compact hδ _, subset_univ _⟩, fun _ => rfl⟩ w

theorem term_eq {x r : ℝ} {E : Fld (ballW x r)} {g : Fld quantumStrip} (hr1 : r ≤ 1)
    (hres : restrictField (halfBallW x r) g = restrictField (halfBallW x r) E) {y ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {n j : ℕ}
    {S : Test (halfBallW x r)} (hS : ∀ w, S w = σ ((j : ℝ) * w.im - 1) * circleKernel ((n : ℝ) + 1)⁻¹ ((y : ℂ), ε) w) :
    inwardTerm g y ε n j = 2 * E (asTest (ballW x r) S) := by
  have h1 : (fun w : ℂ => σ ((j : ℝ) * w.im - 1) * circleTest (U := ⊤) (y : ℂ) ε n w) = S := by
    funext w
    rw [hS, plane_test]
  have h2 := congrArg (fun k : Fld (halfBallW x r) => k S) hres
  have hle : halfBallW x r ≤ ballW x r := inf_le_left
  have h3 := Lib.N2_3R.restrictField_apply (half_strip hr1) g S
  have h4 := Lib.N2_3R.restrictField_apply hle E S
  unfold inwardTerm
  rw [ite_eq_left hε, h1, ← h3, ← h4]
  exact congrArg (2 * ·) h2

theorem rest_lip {f : ℂ → ℝ} {B L T : ℝ} (hBn : 0 ≤ B) (hL0 : 0 ≤ L) (hT0 : 0 ≤ T) (hB : ∀ w, |f w| ≤ B)
    (hL : ∀ w w', |f w - f w'| ≤ L * ‖w - w'‖) (hT : ∀ s t : ℝ, |σ s - σ t| ≤ T * |s - t|) {j : ℝ} (hj1 : 1 ≤ j) (w w' : ℂ) :
    |f w * (1 - σ (j * w.im - 1) - σ (j * -w.im - 1)) - f w' * (1 - σ (j * w'.im - 1) - σ (j * -w'.im - 1))| ≤
      (L + 2 * B * T) * j * ‖w - w'‖ := by
  have hj0 : 0 ≤ j := by linarith
  have him : |w.im - w'.im| ≤ ‖w - w'‖ := by simpa using Complex.abs_im_le_norm (w - w')
  have a1 := hT (j * w'.im - 1) (j * w.im - 1)
  have a2 := hT (j * -w'.im - 1) (j * -w.im - 1)
  rw [show j * w'.im - 1 - (j * w.im - 1) = -(j * (w.im - w'.im)) by ring, abs_neg, abs_mul, abs_of_nonneg hj0] at a1
  rw [show j * -w'.im - 1 - (j * -w.im - 1) = j * (w.im - w'.im) by ring, abs_mul, abs_of_nonneg hj0] at a2
  have a3 : T * (j * |w.im - w'.im|) ≤ T * (j * ‖w - w'‖) := by gcongr
  set c := 1 - σ (j * w.im - 1) - σ (j * -w.im - 1) with hc
  set c' := 1 - σ (j * w'.im - 1) - σ (j * -w'.im - 1) with hc'
  have h2 : |c - c'| ≤ 2 * T * (j * ‖w - w'‖) := by
    rw [show c - c' = (σ (j * w'.im - 1) - σ (j * w.im - 1)) + (σ (j * -w'.im - 1) - σ (j * -w.im - 1)) by rw [hc, hc']; ring]
    refine (abs_add_le _ _).trans ?_
    linarith
  have b1 : |(f w - f w') * c| ≤ L * ‖w - w'‖ * 1 := by
    rw [abs_mul]; exact mul_le_mul (hL w w') (cut_both hj0 _) (abs_nonneg _) (by positivity)
  have b2 : |f w' * (c - c')| ≤ B * (2 * T * (j * ‖w - w'‖)) := by
    rw [abs_mul]; exact mul_le_mul (hB w') h2 (abs_nonneg _) hBn
  have b3 : L * ‖w - w'‖ * 1 ≤ L * ‖w - w'‖ * j := by gcongr
  rw [show f w * c - f w' * c' = (f w - f w') * c + f w' * (c - c') by ring]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- **The inward averages of an even field.** On a half-disk of radius at most one let the strip field agree with an even field `E` which
satisfies the uniform test estimate. Then its inward terms at a small circle about a real point converge to the circle term of `E`. -/
theorem inwardEven :
    ∀ (x r : ℝ) (E : Fld (ballW x r)) (g : Fld quantumStrip), 0 < r → r ≤ 1 →
    (∀ φ : Test (ballW x r), E (asTest (ballW x r) fun z => φ (star z)) = E φ) →
    S03A3.UnifTest (ballW x r) E →
    restrictField (halfBallW x r) g = restrictField (halfBallW x r) E →
    ∀ (y ε : ℝ) (n : ℕ), 0 < ε → Metric.closedBall (y : ℂ) (ε + ((n : ℝ) + 1)⁻¹) ⊆ Metric.ball (x : ℂ) r →
      Tendsto (inwardTerm g y ε n) atTop (𝓝 (E (circleTest (U := ballW x r) (y : ℂ) ε n))) := by
  intro x r E g hr hr1 hev hU hres y ε n hε hball
  set δ : ℝ := ((n : ℝ) + 1)⁻¹ with hδdef
  have hδ : 0 < δ := by positivity
  set f : ℂ → ℝ := circleKernel δ ((y : ℂ), ε) with hf
  have hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := circleKernel_smooth hδ _
  have hfc : HasCompactSupport f := circleKernel_compact hδ _
  have hft : tsupport f ⊆ Metric.closedBall (y : ℂ) (ε + δ) := by
    have := circleKernel_support hδ ((y : ℂ), ε)
    rwa [abs_of_pos hε] at this
  have hfB : tsupport f ⊆ points (ballW x r) := hft.trans hball
  have hfstar : ∀ z, f (star z) = f z := fun z => Lib.N76_1ReflectionRead.real_kernel_conj δ y ε z
  have hε1 : ε ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hε, ?_⟩
    have a1 : (y : ℂ) + ((ε + δ : ℝ) : ℂ) ∈ Metric.ball (x : ℂ) r := hball (by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)])
    have a2 : (y : ℂ) - ((ε + δ : ℝ) : ℂ) ∈ Metric.ball (x : ℂ) r := hball (by
      rw [mem_closedBall_iff_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)])
    rw [mem_ball_iff_norm, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at a1
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at a2
    linarith [a1.2, a2.1]
  -- the circle test
  let φ : Test (ballW x r) := ⟨f, hfs, hfc, hfB⟩
  have hφ : circleTest (U := ballW x r) (y : ℂ) ε n = φ := by
    ext z
    exact Classical.epsilon_spec (p := fun ψ : Test (ballW x r) => ∀ z, ψ z = f z) ⟨φ, fun _ => rfl⟩ z
  -- the inner test
  have hgood := fun j : ℕ => Lib.N76_1InwardRead.inward_test_good n j (p := (y, ε)) hε1
  let S : ℕ → Test (halfBallW x r) := fun j => ⟨fun w => σ ((j : ℝ) * w.im - 1) * f w, (hgood j).1, (hgood j).2.1,
    fun w hw => ⟨hfB (tsupport_mul_subset_right hw), ((hgood j).2.2 hw).1⟩⟩
  have hS : ∀ j w, S j w = σ ((j : ℝ) * w.im - 1) * f w := fun _ _ => rfl
  have hle : halfBallW x r ≤ ballW x r := inf_le_left
  let a : ℕ → Test (ballW x r) := fun j => asTest (ballW x r) (S j)
  have ha : ∀ j w, a j w = σ ((j : ℝ) * w.im - 1) * f w := fun j w => (S03F1.asTest_apply hle (S j) w).trans (hS j w)
  let b : ℕ → Test (ballW x r) := fun j => flip (a j)
  have hb : ∀ j w, b j w = σ ((j : ℝ) * -w.im - 1) * f w := fun j w => by
    have h1 : b j w = a j (star w) := rfl
    rw [h1, ha, hfstar]; rfl
  have hb' : ∀ j, b j = asTest (ballW x r) fun z => a j (star z) := fun j => by
    ext z
    exact (Classical.epsilon_spec (p := fun ψ : Test (ballW x r) => ∀ z, ψ z = a j (star z)) ⟨b j, fun _ => rfl⟩ z).symm
  have hterm : ∀ j, inwardTerm g y ε n j = 2 * E (a j) := fun j => term_eq hr1 hres hε1 (hS j)
  -- the rest
  let ψ : ℕ → Test (ballW x r) := fun j => φ - a j - b j
  have hψ : ∀ (j : ℕ) w, ψ j w = f w * (1 - σ ((j : ℝ) * w.im - 1) - σ ((j : ℝ) * -w.im - 1)) := fun j w => by
    have h1 : ψ j w = f w - a j w - b j w := rfl
    rw [h1, ha, hb]; ring
  have hsum : ∀ j, inwardTerm g y ε n j = E φ - E (ψ j) := fun j => by
    have h1 : E (b j) = E (a j) := by rw [hb' j]; exact hev (a j)
    have h2 : E (ψ j) = E φ - E (a j) - E (b j) := by simp only [ψ, map_sub]
    rw [hterm, h2, h1]; ring
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hfs.continuous
  obtain ⟨L, hL⟩ := hfs.lipschitzWith_of_hasCompactSupport hfc (by simp)
  obtain ⟨T, hT0, hT⟩ := step_lip
  have hBn : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hsmall : Tendsto (fun j => E (ψ j)) atTop (𝓝 0) := by
    refine strip_small (B := B) (L := L + 2 * B * T) hU hball (by positivity) (fun j w => ?_) (fun j hj w w' => ?_) (fun j w hw => ?_)
      fun j w hw => ?_
    · rw [hψ, abs_mul]
      simpa using mul_le_mul (hB w) (cut_both (Nat.cast_nonneg j) w.im) (abs_nonneg _) hBn
    · rw [hψ, hψ]
      exact rest_lip hBn (NNReal.coe_nonneg L) hT0 (fun w => hB w)
        (fun w w' => by simpa [Real.dist_eq, dist_eq_norm] using hL.dist_le_mul w w') hT (by exact_mod_cast hj) w w'
    · rw [hψ, cut_zero hw, mul_zero]
    · rw [hψ, image_eq_zero_of_notMem_tsupport fun h => hw (hft h), zero_mul]
  rw [hφ]
  have hfin := (tendsto_const_nhds (x := E φ)).sub hsmall
  rw [sub_zero] at hfin
  exact hfin.congr fun j => (hsum j).symm

end MoT.Weld.EvenField
