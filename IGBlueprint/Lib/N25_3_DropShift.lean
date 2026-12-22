import IGBlueprint.Lib.N25_2Pin

/-! 25.3: harmonicity of a distribution survives a constant shift. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem DropShift {f : Fld ⊤} {W : Window} (hf : HarmonicDist f (points W)) (c : ℝ) :
    HarmonicDist (shift f c) (points W) := by
  obtain ⟨g, hg, hr⟩ := hf
  refine ⟨fun z => g z + c, fun z hz => (hg z hz).add (InnerProductSpace.harmonicAt_const c),
    fun φ hφ => ?_⟩
  have hint : ∀ u : ℂ → ℝ, ContinuousOn u (points W) → Integrable (fun z => u z * φ z) := by
    intro u hu
    have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport
    have h1 : IntegrableOn (fun z => u z * φ z) (tsupport (φ : ℂ → ℝ)) :=
      ((hu.mono hφ).mul φ.continuous.continuousOn).integrableOn_compact hK
    exact (integrableOn_iff_integrable_of_support_subset fun z hz =>
      subset_tsupport _ (right_ne_zero_of_mul (Function.mem_support.mp hz))).1 h1
  have hgc : ContinuousOn g (points W) := fun z hz => (hg z hz).1.continuousAt.continuousWithinAt
  rw [N25_2Pin.shift_apply, hr φ hφ]
  unfold IGBlueprint.mass
  rw [← integral_const_mul,
    ← integral_add (hint g hgc) (hint (fun _ => c) continuousOn_const)]
  exact integral_congr_ae (Eventually.of_forall fun z => (add_mul _ _ _).symm)

end IGBlueprint.Lib.N25_3
