import IGBlueprint.Lib.MathlibAll

/-!
# Node 1.1, step 5: Itô bounds for compactly supported functions

"Itô and the inverse clock give the interior generator" (IG.tex 315-318). The Itô formula of
`Semimart.ItoData.martingale_itoProc` asks for `|F|, ‖DF‖, ‖D²F‖ ≤ C` and a `C`-Lipschitz `D²F`.
A compactly supported `C³` function has all of these (`ito_bounds_of_compactSupport`); the
functions `x eʸ` and its square are used through such cutoffs, before the localizing times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N1_1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A compactly supported `C³` function satisfies the bounds of the Itô formula.** -/
theorem ito_bounds_of_compactSupport {F : E → ℝ} (hF : ContDiff ℝ 3 F)
    (hs : HasCompactSupport F) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x, |F x| ≤ C) ∧ (∀ x, ‖fderiv ℝ F x‖ ≤ C) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C) ∧
      (∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖) := by
  obtain ⟨C0, h0⟩ := hF.continuous.bounded_above_of_compact_support hs
  have hF1 : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  obtain ⟨C1, h1⟩ := (hF.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hs.fderiv (𝕜 := ℝ))
  obtain ⟨C2, h2⟩ := (hF1.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    ((hs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  obtain ⟨C3, h3⟩ := (hF.continuous_iteratedFDeriv (m := 3) le_rfl).bounded_above_of_compact_support
    (hs.iteratedFDeriv 3)
  refine ⟨max (max C0 C1) (max C2 C3) ⊔ 0, le_sup_right, fun x => ?_, fun x => ?_, fun x => ?_,
    fun x y => ?_⟩
  · refine le_trans ?_ (le_sup_left)
    exact (h0 x).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  · refine le_trans ?_ (le_sup_left)
    exact (h1 x).trans (le_trans (le_max_right _ _) (le_max_left _ _))
  · refine le_trans ?_ (le_sup_left)
    exact (h2 x).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · have hd : Differentiable ℝ (iteratedFDeriv ℝ 2 F) :=
      hF.differentiable_iteratedFDeriv (m := 2) (by norm_num)
    have hb : ∀ z ∈ (univ : Set E), ‖fderiv ℝ (iteratedFDeriv ℝ 2 F) z‖ ≤
        max (max C0 C1) (max C2 C3) ⊔ 0 := by
      intro z _
      rw [norm_fderiv_iteratedFDeriv]
      refine le_trans ?_ le_sup_left
      exact (h3 z).trans (le_trans (le_max_right _ _) (le_max_right _ _))
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z) hb
      (mem_univ y) (mem_univ x)

/-- **A smooth cutoff**: compactly supported, equal to `1` on the closed ball of radius `K`. -/
theorem exists_cutoff [FiniteDimensional ℝ E] (K : ℝ) :
    ∃ ψ : E → ℝ, ContDiff ℝ 3 ψ ∧ HasCompactSupport ψ ∧
      ∀ x ∈ Metric.closedBall (0 : E) K, ψ x = 1 := by
  let f : ContDiffBump (0 : E) := ⟨|K| + 1, |K| + 2, by positivity, by linarith⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, fun x hx => f.one_of_mem_closedBall ?_⟩
  exact Metric.closedBall_subset_closedBall (by linarith [le_abs_self K]) hx

/-- Functions equal near a point have the same first and second derivatives there. -/
theorem fderiv2_congr {F G : E → ℝ} {x : E} (h : F =ᶠ[𝓝 x] G) :
    fderiv ℝ F x = fderiv ℝ G x ∧ fderiv ℝ (fderiv ℝ F) x = fderiv ℝ (fderiv ℝ G) x :=
  ⟨h.fderiv_eq, (h.fderiv (𝕜 := ℝ)).fderiv_eq⟩

end IGBlueprint.Lib.N1_1
