import IGBlueprint.Lib.N59_2ParametricBounds
import IGBlueprint.Lib.N28_3MobiusRescaled
import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped ContDiff
namespace IGBlueprint.Lib.N59_2
open N28_3

/-- The rescaled Möbius chart and its physical Jacobian weight are
smooth on the full parameter neighborhood away from the real pole. -/
theorem mobius_weight_smooth (a b c d : ℝ) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × ℂ => (Complex.normSq (((a:ℂ)*d-b*c)/((c:ℂ)*restoreHeight p+d)^2):ℂ))
      {p | (c:ℂ)*restoreHeight p+d≠0} := by
  let O : Set (ℝ × ℂ) := {p | (c:ℂ)*restoreHeight p+d≠0}
  have hden : ContDiff ℝ ∞ (fun p : (ℝ × ℂ) => (c:ℂ)*restoreHeight p+d) :=
    (contDiff_const.mul contDiff_restoreHeight).add contDiff_const
  have hq : ContDiffOn ℝ ∞ (fun p : (ℝ × ℂ) => ((a:ℂ)*d-b*c)/((c:ℂ)*restoreHeight p+d)^2) O := by
    have h := (contDiffOn_const (c:=((a:ℂ)*d-b*c)) (s:=O)).mul
      ((contDiffOn_inv ℝ).comp (hden.contDiffOn.pow 2) (fun p hp => pow_ne_zero _ hp))
    convert h using 1 <;> try rfl <;> simp only [div_eq_mul_inv,Function.comp_apply]
  have hn : ContDiff ℝ ∞ Complex.normSq := by
    rw [show Complex.normSq=(fun z : ℂ => z.re^2+z.im^2) from funext fun z => by rw [Complex.normSq_apply]; ring]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  exact (Complex.ofRealCLM.contDiff.comp hn).contDiffOn.comp hq (mapsTo_univ _ _)

/-- Every fixed compact family avoiding the real pole has uniform
spatial derivative bounds up to order three, including scale zero. -/
theorem mobius_uniform_derivatives {a b c d : ℝ} {L : Set ℂ}
    (hL : IsCompact L) (hden : ∀ z∈L,c*z.re+d≠0) :
    ∃ D≥1, ∀ t∈Icc (0:ℝ) 1, ∀ z∈L, ∀ j : ℕ,j≤3 →
      ‖iteratedFDeriv ℝ j (fun v => rescaledMobius a b c d (t,v)) z‖≤D ∧
      ‖iteratedFDeriv ℝ j (fun v => (Complex.normSq (((a:ℂ)*d-b*c)/((c:ℂ)*restoreHeight (t,v)+d)^2):ℂ)) z‖≤D := by
  let O : Set (ℝ × ℂ) := {p | (c:ℂ)*restoreHeight p+d≠0}
  let S : Set (ℝ × ℂ) := Icc (0:ℝ) 1×ˢL
  have hO : IsOpen O := isOpen_ne_fun ((continuous_const.mul contDiff_restoreHeight.continuous).add continuous_const) continuous_const
  have hS : IsCompact S := isCompact_Icc.prod hL
  have hSO : S⊆O := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩ h
    have he := congrArg Complex.re h
    exact hden z hz (by simpa using he)
  have hR := contDiffOn_rescaledMobius a b c d
  have hW := mobius_weight_smooth a b c d
  choose D₁ hD₁ hb₁ using fun j : Fin 4 => compact_parameter_derivatives hO hS hSO hR j.val
  choose D₂ hD₂ hb₂ using fun j : Fin 4 => compact_parameter_derivatives hO hS hSO hW j.val
  let D := 1+∑ j : Fin 4,(D₁ j+D₂ j)
  have hSum : 0≤∑ j : Fin 4,(D₁ j+D₂ j) := Finset.sum_nonneg fun j _ => add_nonneg (hD₁ j) (hD₂ j)
  refine ⟨D,by dsimp [D]; linarith,fun t ht z hz j hj => ?_⟩
  let i : Fin 4 := ⟨j,by omega⟩
  have hbound : D₁ i+D₂ i≤∑ j : Fin 4,(D₁ j+D₂ j) :=
    Finset.single_le_sum (fun j _ => add_nonneg (hD₁ j) (hD₂ j)) (Finset.mem_univ i)
  exact ⟨(hb₁ i t z ⟨ht,hz⟩).trans (by dsimp [D]; linarith [hD₂ i]),
    (hb₂ i t z ⟨ht,hz⟩).trans (by dsimp [D]; linarith [hD₁ i])⟩

end IGBlueprint.Lib.N59_2
