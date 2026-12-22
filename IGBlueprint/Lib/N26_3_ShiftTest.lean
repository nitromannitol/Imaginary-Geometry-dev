import IGBlueprint.Lib.PlaneFieldChartCore
import IGBlueprint.Lib.N30_2AroundBase
import IGBlueprint.RayFamilies

/-! 26.3: translating a test function into the translated window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem shift_test {U V : Window} {z : ℂ}
    (hv : points V = (fun w : ℂ => w + z) ⁻¹' points U) (φ : Test U) :
    ∃ ψ : Test V, (∀ w, ψ w = φ (w+z)) ∧ mass ψ = mass φ ∧
      ∀ (h : Fld U) (c : ℝ), moveField V z c h ψ = h φ + c * mass φ := by
  have h1 : tsupport (fun w => φ (w + z)) ⊆ points V := by
    rw [N30_2Around.tsupport_translate, hv]
    exact preimage_mono φ.tsupport_subset
  have h2 : HasCompactSupport (fun w => φ (w + z)) :=
    φ.hasCompactSupport.comp_isClosedEmbedding (Homeomorph.addRight z).isClosedEmbedding
  have h3 := φ.contDiff.comp (contDiff_id.add (contDiff_const (c := z)))
  let ψ : Test V := ⟨fun w => φ (w + z), h3, h2, h1⟩
  have hm : MapsTo (fun w => w + z) (points V) (points U) := fun w hw => by
    rw [hv] at hw
    exact hw
  have hd : DifferentiableOn ℂ (fun w => w + z) (points V) := by fun_prop
  have hi : InjOn (fun w => w + z) (points V) := (add_left_injective z).injOn
  obtain ⟨Pt, hval, hmass, hfield⟩ := PlaneTurn.pullAdd_formula_with_testValues hd hi hm
  have hP : Pt ψ = φ := by
    refine DFunLike.ext _ _ fun y => ?_
    rw [hval]
    by_cases hy : y ∈ (fun w => w + z) '' points V
    · obtain ⟨w, hw, rfl⟩ := hy
      rw [indicator_of_mem (mem_image_of_mem _ hw)]
      have hinv : Function.invFunOn (fun w => w + z) (points V) (w + z) = w :=
        hi.leftInvOn_invFunOn hw
      have hder : deriv (Function.invFunOn (fun w => w + z) (points V)) (w + z) = 1 := by
        have he : Function.invFunOn (fun w => w + z) (points V)
            =ᶠ[𝓝 (w + z)] fun y => y - z := by
          have hopen : IsOpen ((fun y : ℂ => y - z) ⁻¹' points V) :=
            V.isOpen.preimage (by fun_prop)
          filter_upwards [hopen.mem_nhds (show w + z - z ∈ points V by
            rw [add_sub_cancel_right]; exact hw)] with y hy
          have h := hi.leftInvOn_invFunOn (show y - z ∈ points V from hy)
          simpa only [sub_add_cancel] using h
        rw [he.deriv_eq, deriv_sub_const, deriv_id'']
      dsimp only
      rw [hder, hinv, norm_one, one_pow, one_mul]
      rfl
    · rw [indicator_of_notMem hy]
      refine (image_eq_zero_of_notMem_tsupport fun h => hy ?_).symm
      have hyU := φ.tsupport_subset h
      refine ⟨y - z, ?_, sub_add_cancel _ _⟩
      rw [hv]
      show y - z + z ∈ points U
      rw [sub_add_cancel]
      exact hyU
  have hmψ : mass ψ = mass φ := by rw [← hmass ψ, hP]
  refine ⟨ψ, fun w => rfl, hmψ, fun h c => ?_⟩
  show pullAdd V (fun w => w + z) (fun _ => c) h ψ = h φ + c * mass φ
  rw [hfield (fun _ => c) continuousOn_const h ψ, hP, integral_const_mul]
  rw [show (∫ w, ψ w) = mass ψ from rfl, hmψ]

end IGBlueprint.Lib.N26_3
