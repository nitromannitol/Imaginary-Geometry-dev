import IGBlueprint.Lib.N59_2LiteralMass
import IGBlueprint.Lib.N59_2ThinTest
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N25_2Pin

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
namespace IGBlueprint.Lib.N59_2

private def sobolevSq (s : ℝ) (φ : ℂ → ℝ) : ℝ :=
  ∫ ξ : ℂ, (1 + ‖ξ‖^2)^s *
    ‖∫ z : ℂ, (φ z : ℂ) * cis (-(ξ.re*z.re + ξ.im*z.im))‖^2

private def thinTest (Φ : PlaneTest) (n : ℕ) (z : ℂ) :=
  let a := (2 : ℝ)^n
  a * Φ (z.re + ↑(a*z.im)*Complex.I)

private def boundaryValue {U : Window} (h : Fld U) (I : Set ℝ) (b : ℝ) :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ H → Complex.re '' K ⊆ I →
    ∀ Φ : ℕ → PlaneTest, (∀ n, tsupport (Φ n) ⊆ K) →
      (∃ c, ∀ n, sobolevSq 3 (Φ n) ≤ c) →
      (∀ᶠ n in atTop, tsupport (thinTest (Φ n) n) ⊆ points U) ∧
      Tendsto (fun n =>
        h (asTest U (thinTest (Φ n) n)) - b * ∫ z : ℂ, (Φ n) z) atTop (𝓝 0)

/-- Readings on nested charts are unique on any nonempty common open interval. -/
theorem boundary_value_nested_unique {U V : Window} {h : Fld U} {g : Fld V}
    (hVU : V≤U) (hg : g=restrictField V h) {J I₁ I₂ : Set ℝ}
    (hJ : IsOpen J) (hN : J.Nonempty) (hJ₁ : J⊆I₁) (hJ₂ : J⊆I₂)
    {a b : ℝ} (ha : boundaryValue h I₁ a) (hb : boundaryValue g I₂ b) : a=b := by
  obtain ⟨K,hK,hKH,hKJ,φ,hφ,hφm⟩ := literal_mass_one hJ hN
  obtain ⟨hsU,h1⟩ := ha K hK hKH (hKJ.trans hJ₁) (fun _ => φ) (fun _ => hφ) ⟨sobolevSq 3 φ,fun _ => le_rfl⟩
  obtain ⟨hsV,h2⟩ := hb K hK hKH (hKJ.trans hJ₂) (fun _ => φ) (fun _ => hφ) ⟨sobolevSq 3 φ,fun _ => le_rfl⟩
  simp only [hφm,mul_one] at h1 h2
  have hEq : ∀ᶠ n : ℕ in atTop, g (asTest V (thinTest φ n))=
      h (asTest U (thinTest φ n)) := by
    filter_upwards [hsU,hsV] with n hnU hnV
    rw [hg,N2_3R.restrictField_apply hVU]
    congr 1
    ext z
    rw [N2_3R.asTest_eq hVU]
    simp only [N2_3R.incl,TestFunction.monoCLM_apply]
    exact (thin_asTest_apply φ (d:=(2:ℝ)^n) (by positivity) hnV z).trans
      (thin_asTest_apply φ (d:=(2:ℝ)^n) (by positivity) hnU z).symm
  have h2' := h2.congr' (hEq.mono fun n hn => congrArg (fun v : ℝ => v-b) hn)
  exact literal_constant_unique h1 h2'

end IGBlueprint.Lib.N59_2
