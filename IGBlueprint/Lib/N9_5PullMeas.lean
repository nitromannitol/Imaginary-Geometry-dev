import IGBlueprint.Lib.N25_2FieldMeas

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace IGBlueprint.Lib.N9_5
open IGBlueprint
variable {U V : Window}

/-- The pushed test of `PullAdd` is unique. -/
theorem push_unique {f : ℂ → ℂ} (hf : ∀ z ∈ points V, deriv f z ≠ 0) (φ : Test V)
    {ψ ψ' : Test U} (hs : tsupport ψ ⊆ f '' points V) (hs' : tsupport ψ' ⊆ f '' points V)
    (h : ∀ z ∈ points V, ψ (f z) * ‖deriv f z‖ ^ 2 = φ z)
    (h' : ∀ z ∈ points V, ψ' (f z) * ‖deriv f z‖ ^ 2 = φ z) : ψ = ψ' := by
  refine TestFunction.ext fun y => ?_
  by_cases hy : y ∈ f '' points V
  · obtain ⟨z, hz, rfl⟩ := hy
    have hn : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hf z hz))
    exact mul_right_cancel₀ hn ((h z hz).trans (h' z hz).symm)
  · rw [image_eq_zero_of_notMem_tsupport (fun hm => hy (hs hm)),
      image_eq_zero_of_notMem_tsupport (fun hm => hy (hs' hm))]

/-- **`pullAdd` is measurable** once every field has a witness. -/
theorem measurable_pullAdd {f : ℂ → ℂ} {g : ℂ → ℝ} (hf : ∀ z ∈ points V, deriv f z ≠ 0)
    (hex : ∀ h : Fld U, ∃ k : Fld V, PullAdd f g h k) :
    Measurable (pullAdd V f g : Fld U → Fld V) := by
  rw [N25_2.measurable_fld_iff]
  intro φ
  obtain ⟨k0, hk0⟩ := hex 0
  obtain ⟨ψ, hψs, hψ, -⟩ := hk0 φ
  have key : ∀ h : Fld U, pullAdd V f g h φ = h ψ + ∫ z, g z * φ z := by
    intro h
    have hspec : PullAdd f g h (pullAdd V f g h) := Classical.epsilon_spec (hex h)
    obtain ⟨ψ', hψ's, hψ', hk⟩ := hspec φ
    rw [hk, push_unique hf φ hψ's hψs hψ' hψ]
  have e : (fun h : Fld U => pullAdd V f g h φ) = fun h => h ψ + ∫ z, g z * φ z := funext key
  rw [e]
  exact (N25_2.measurable_eval ψ).add_const _


end IGBlueprint.Lib.N9_5
