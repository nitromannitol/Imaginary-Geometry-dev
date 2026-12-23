import IGBlueprint.Lib.N77_2FinBnk
import IGBlueprint.Lib.N77_2FinGlu
import IGBlueprint.Lib.N77_2FinFut

/-! A proper line below its next translate is, on the cylinder, a generated
ray with banks at each fresh tip. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib

/-- The force plays no role in `Rep`. -/
theorem Cuts.exists_banked {f : ℝ → ℂ} (h : Cuts f) : ∃ (e : PlaneRay) (c : ℝ ≃o ℝ), Rep e ∧
    (∀ t, e.η t = Complex.exp (f (c t))) ∧ ∀ t, (∀ u < t, e.η u ≠ e.η t) → e.banksAt t := by
  classical
  obtain ⟨U,c,hU,hg⟩ := h.fut.exists_ray
  let e₀ : PlaneRay := ⟨U,fun _ => 0,fun t => (Complex.exp ∘ f) (c t)⟩
  have hturn : (0 : ℝ) ≤ fullTurn := by unfold fullTurn; positivity
  have hlift : ∃ l : ℝ → ℂ, Continuous l ∧ Function.Injective l ∧ ∀ t, Complex.exp (l t) = Complex.exp (f (c t)) :=
    ⟨fun t => f (c t),h.line.cont.comp c.toHomeomorph.continuous,h.line.inj.comp c.injective,fun _ => rfl⟩
  have h0 : Rep e₀ := ⟨hg _ fun _ => ⟨le_rfl,hturn⟩,fun t => Complex.exp_ne_zero _,hlift⟩
  have hx (t : ℝ) : ∃ x ∈ Icc 0 fullTurn, (∀ u < t, e₀.η u ≠ e₀.η t) →
      ∀ e' : PlaneRay, e'.U = e₀.U → e'.η = e₀.η → e'.X t = x → e'.banksAt t := by
    by_cases hf : ∀ u < t, e₀.η u ≠ e₀.η t
    · obtain ⟨x,hx,hb⟩ := exists_force h0 hf
      exact ⟨x,⟨hx.1.le,hx.2.le⟩,fun _ => hb⟩
    · exact ⟨0,⟨le_rfl,hturn⟩,fun h1 => (hf h1).elim⟩
  choose X hX hb using hx
  exact ⟨⟨U,X,fun t => (Complex.exp ∘ f) (c t)⟩,c,⟨hg X hX,fun t => Complex.exp_ne_zero _,hlift⟩,fun _ => rfl,
    fun t hf => hb t hf _ rfl rfl rfl⟩

end IGBlueprint.Lib.N77_2Fin
