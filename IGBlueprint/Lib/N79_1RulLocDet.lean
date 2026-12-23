import IGBlueprint.Lib.N79_1CloMov

/-!
# `LocStep`: a whole graph moved to another field

`graph_move`: a graph which stays off the compact set `K` is a graph of every field which agrees with the first one off `K`.
Both lines are allowed. The windows come from `FollowsNear` of `N79_1CloLoc`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Loc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1PosSta (E)
open IGBlueprint.Lib.N79_1Clo (Free free_near localRay_eq edgeLine_eq FollowsNear)

variable {p : PairParameters} {I : AnnularCut} {K : Set ℂ} {h h' : Fld I.window}

theorem graph_move (hI : I.marked) (hK : IsCompact K) (e : restrictField (N79_1Clo.off I K) h = restrictField (N79_1Clo.off I K) h')
    {s : Bool} {A : Curve} (hG : I.graphAt p h s A) (hF : FollowsNear p I h s A)
    (hoff : ∀ t ∈ Ico (0:ℝ) 1, I.logPoint (value (A.run t)) ∉ pt '' K) : I.graphAt p h' s A := by
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := hG
  refine ⟨g1, g2, g3, g4, g5, ?_, ?_⟩
  · intro t ht hst
    have hre : (value (A.run t)).re ∈ Ico 0 I.modulus := by
      obtain ⟨w, hw, e'⟩ := hst
      rw [← e']; exact ⟨hw.1.le, hw.2⟩
    obtain ⟨N, hN, hNF⟩ := free_near hI hK hre (hoff t ⟨ht.1.le, ht.2⟩)
    obtain ⟨c, z, δ, η, ε, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hF.1 t ht hst N hN
    have hη : (η : ℝ) < ε := by exact_mod_cast h4
    have hO : ball c (η : ℝ) ⊆ Free I K := fun w hw => by
      have hw' : w ∈ ball c (ε : ℝ) := ball_subset_ball hη.le hw
      refine hNF ⟨h8 hw', ?_⟩
      have h14 : pt w ∈ I.strip := h7 (mem_image_of_mem pt (by
        rw [show points (win (ball c (ε:ℝ))) = ball c ε from isOpen_ball.interior_eq]; exact hw'))
      obtain ⟨w', hw1, hw2⟩ := h14
      rw [← OnePoint.coe_injective hw2]; exact hw1
    refine ⟨c, z, δ, η, ε, a, b, h1, h2, h3, h4, h5, h6, h7, h9, h10, h11, h12, ?_⟩
    rw [← localRay_eq hI hK.isClosed e s _ _ z (by linarith) hO]
    exact h13
  · intro t ht hst
    have hre : (value (A.run t)).re ∈ Ico 0 I.modulus := by
      obtain ⟨w, hw, e'⟩ := hst
      rw [← e']; show w.re ∈ _; rw [show w.re = 0 from hw]; exact ⟨le_rfl, hI.2.2.2.1⟩
    obtain ⟨N, hN, hNF⟩ := free_near hI hK hre (hoff t ht)
    obtain ⟨c, ε, y, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hF.2 t ht hst N hN
    refine ⟨c, ε, y, a, b, h1, h2, h3, h5, h6, h7, h8, ?_⟩
    rw [← edgeLine_eq hI hK.isClosed e s y (h2.trans_le (min_le_left _ _)) fun ζ hζ hζ' => hNF ⟨h4 ζ hζ hζ', ?_⟩]
    · exact h9
    · have h10 : (-Complex.I * ζ).re = ζ.im := by simp
      have h11 : ζ.im ≤ ‖ζ + ((c:ℝ):ℂ)‖ := by
        have := Complex.abs_im_le_norm (ζ + ((c:ℝ):ℂ))
        rw [Complex.add_im, Complex.ofReal_im, add_zero] at this
        exact (le_abs_self _).trans this
      show (-Complex.I * ζ).re ∈ Ioo 0 I.modulus
      rw [h10]
      have h12 := h2.trans_le (min_le_right _ _)
      have h13 : (0:ℝ) < ε := by exact_mod_cast h1
      exact ⟨hζ, by linarith⟩

end IGBlueprint.Lib.N79_1Rul.Loc
