import MoT.S03A3D
import MoT.S03F2D

/-!
# A3, part E: the mixed field by reflection; the literal forms of the estimate
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace IGBlueprint
open Metric (closedBall mem_closedBall ball infDist)
open scoped ENNReal NNReal ComplexConjugate

namespace MoT.S03A3

open MoT.S03F1 MoT.S03F2

theorem IsBump.conj {z : ℂ} {r A : ℝ} {g : ℂ → ℝ} (h : IsBump z r A g) :
    IsBump (star z) r A fun w => g (star w) := by
  have e : ∀ w v : ℂ, ‖star w - v‖ = ‖w - star v‖ := fun w v => by
    rw [← norm_star (w - star v), star_sub, star_star]
  refine ⟨fun w hw => h.supp _ (by rwa [e]), fun w => h.bdd _, fun w w' => ?_⟩
  have := h.lip (star w) (star w')
  rwa [← star_sub, norm_star] at this

/-- The even part of a field with the uniform test estimate has it. -/
theorem unif_even {U V : Window} (hU : MapsTo star (points U) (points U)) (hVU : V ≤ U) {T : Fld U}
    (h : UnifTest U T) : UnifTest U (evenFld V T) := by
  obtain ⟨C, hC, hT⟩ := h
  refine ⟨(√2)⁻¹ * (2 * C), by positivity, fun ψ z r A hr hb hψ => ?_⟩
  have h1 : ∀ w, asTest U ψ w = ψ w := asTest_apply hVU ψ
  have h2 : ∀ w, asTest U (fun z => ψ (star z)) w = ψ (star w) := exists_flip hU hVU ψ
  have b1 : IsBump z r A (asTest U ψ) := by rw [show ⇑(asTest U ψ) = ψ from funext h1]; exact hψ
  have b2 : IsBump (star z) r A (asTest U fun z => ψ (star z)) := by
    rw [show ⇑(asTest U fun z => ψ (star z)) = fun w => ψ (star w) from funext h2]; exact hψ.conj
  have hb' : ball (star z) (2 * r) ⊆ points U := fun w hw => by
    have : star w ∈ ball z (2 * r) := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      rwa [← norm_star, star_sub, star_star]
    simpa using hU (hb this)
  have i1 := hT _ _ r A hr hb b1
  have i2 := hT _ _ r A hr hb' b2
  rw [evenFld_eval hU hVU, evenTest, map_smul, map_add, smul_eq_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√2)⁻¹)]
  have := abs_add_le (T (asTest U ψ)) (T (asTest U fun z => ψ (star z)))
  calc (√2)⁻¹ * |T (asTest U ψ) + T (asTest U fun z => ψ (star z))|
      ≤ (√2)⁻¹ * (2 * (C * A * r ^ (3 / 2 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity); linarith
    _ = _ := by ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem ball_star {x r : ℝ} : MapsTo star (points (S03F2.ballWin (x : ℂ) r)) (points (S03F2.ballWin (x : ℂ) r)) :=
  fun z hz => by
    change star z ∈ ball (x : ℂ) r
    change z ∈ ball (x : ℂ) r at hz
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    rw [← norm_star, star_sub, star_star]
    simpa using hz

theorem ball_bdd (z : ℂ) (r : ℝ) : Bornology.IsBounded (points (S03F2.ballWin z r)) := Metric.isBounded_ball

theorem uniform_mixed {x r : ℝ} {Y : Ω → Fld (Cell.half x r).dom} (hY : IsMixed x r P Y) :
    ∀ᵐ ω ∂P, UnifTest (Cell.half x r).full (Y ω) := by
  obtain ⟨hm, Ω', _, P', Z, hZ, hl⟩ := hY
  have hP' := hZ.process.gaussian.isProbabilityMeasure
  have hle : (Cell.half x r).dom ≤ S03F2.ballWin (x : ℂ) r := inf_le_left
  have he : Measurable (evenFld (Cell.half x r).dom : Fld (S03F2.ballWin (x : ℂ) r) → _) :=
    measurable_evenFld ball_star hle
  have h1 : ∀ᵐ T ∂(P'.map Z), NF (ball_bdd x r) T ≠ ∞ :=
    (ae_map_iff hZ.measurable.aemeasurable ((NF_meas _) (measurableSet_singleton ∞).compl)).2
      (NF_ae (ball_bdd x r) hZ)
  have h2 : ∀ᵐ T ∂(P'.map Z), UnifTest (S03F2.ballWin (x : ℂ) r) (evenFld (Cell.half x r).dom T) :=
    h1.mono fun T hT => unif_even ball_star hle (unif_of_NF _ hT)
  have h3 := ae_law he (p := UnifTest (S03F2.ballWin (x : ℂ) r)) h2
  rw [Measure.map_map he hZ.measurable] at h3
  change ∀ᵐ T ∂(P'.map fun ω => evenFld (Cell.half x r).dom (Z ω)), _ at h3
  rw [← hl] at h3
  exact ae_of_ae_map hm.aemeasurable h3

theorem uniform_test_cell_aux (C : Cell) {Z : Ω → Fld C.dom} (hZ : C.IsLocal P Z) :
    ∀ᵐ ω ∂P, UnifTest C.full (Z ω) := by
  cases C with
  | disk z r => exact uniform_test_aux (ball_bdd z r) hZ
  | half x r => exact uniform_mixed hZ

/-! ## Literal forms -/

/-- a function with `‖g‖_{C¹} ≤ 1` on the unit disk, at scale `r` and height `A`, is a bump -/
theorem isBump_of_c4 {g : ℂ → ℝ} (hg : ContDiff ℝ 4 g) (hs : tsupport g ⊆ ball 0 1)
    (h : ∀ n ≤ 4, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ 1) (z : ℂ) {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) :
    IsBump z r A fun w => A * g ((w - z) / r) := by
  have h0 : ∀ x, |g x| ≤ 1 := fun x => by simpa using h 0 (by norm_num) x
  have h1 : ∀ x, ‖fderiv ℝ g x‖ ≤ 1 := fun x => by
    have := h 1 (by norm_num) x
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
  have hlip : ∀ x y, |g x - g y| ≤ ‖x - y‖ := fun x y => by
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (C := 1)
      (fun x _ => (hg.differentiable (by norm_num)).differentiableAt) (fun x _ => h1 x)
      (mem_univ y) (mem_univ x)
    simpa using this
  have hn : ∀ w : ℂ, ‖w / (r : ℂ)‖ = ‖w‖ / r := fun w => by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  refine ⟨fun w hw => ?_, fun w => ?_, fun w w' => ?_⟩
  · rw [image_eq_zero_of_notMem_tsupport (f := g), mul_zero]
    intro h2
    have h3 := hs h2
    rw [mem_ball_zero_iff, hn, div_lt_one hr] at h3
    linarith
  · rw [abs_mul, abs_of_nonneg hA]
    exact mul_le_of_le_one_right hA (h0 _)
  · rw [← mul_sub, abs_mul, abs_of_nonneg hA, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((hlip _ _).trans (le_of_eq ?_)) hA
    rw [← sub_div, sub_sub_sub_cancel_right, hn]

theorem scaled_aux {V U : Window} {h : Fld V} (H : UnifTest U h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℂ) (r A : ℝ) (g : ℂ → ℝ), 0 < r → 0 ≤ A → ball z (2 * r) ⊆ points U →
      ContDiff ℝ 4 g → tsupport g ⊆ ball 0 1 → (∀ n ≤ 4, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ 1) →
      ∀ ψ : Test V, (∀ w, ψ w = A * g ((w - z) / r)) → |h ψ| ≤ C * A * r ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC, hT⟩ := H
  refine ⟨C, hC, fun z r A g hr hA hb hg hs hn ψ hψ => hT ψ z r A hr hb ?_⟩
  rw [show ⇑ψ = fun w => A * g ((w - z) / r) from funext hψ]
  exact isBump_of_c4 hg hs hn z hr hA

end MoT.S03A3
