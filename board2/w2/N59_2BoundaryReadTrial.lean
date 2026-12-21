import IGBlueprint.Lib.N59_2LiteralMass
import IGBlueprint.Lib.N59_2ThinTest
import IGBlueprint.Lib.N25_2Pin

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
namespace IGBlueprint.Lib.N59_2

private def sobolevSq (s : ℝ) (φ : ℂ → ℝ) : ℝ :=
  ∫ ξ : ℂ, (1 + ‖ξ‖^2)^s *
    ‖∫ z : ℂ, (φ z : ℂ) * cis (-(ξ.re*z.re + ξ.im*z.im))‖^2

-- Exact frozen definitions, copied only into this direct board trial while the actual
-- RealReadings dependency closure is rebuilding after the approved lexical repair.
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

/-- Two literal boundary readings on a nonempty open interval coincide. -/
theorem boundary_value_unique {U : Window} {h : Fld U} {J : Set ℝ} (hJ : IsOpen J) (hN : J.Nonempty)
    {a b : ℝ} (ha : boundaryValue h J a) (hb : boundaryValue h J b) : a=b := by
  obtain ⟨K,hK,hKH,hKJ,φ,hφ,hφm⟩ := literal_mass_one hJ hN
  have h1 := (ha K hK hKH hKJ (fun _ => φ) (fun _ => hφ) ⟨sobolevSq 3 φ,fun _ => le_rfl⟩).2
  have h2 := (hb K hK hKH hKJ (fun _ => φ) (fun _ => hφ) ⟨sobolevSq 3 φ,fun _ => le_rfl⟩).2
  simp only [hφm,mul_one] at h1 h2
  exact literal_constant_unique h1 h2

/-- Adding a constant to a field adds precisely that constant to its literal bank reading. -/
theorem boundary_value_shift {U : Window} {h : Fld U} {J : Set ℝ} {a : ℝ}
    (ha : boundaryValue h J a) (c : ℝ) : boundaryValue (shift h c) J (a+c) := by
  intro K hK hKH hKJ Φ hΦ hnorm
  obtain ⟨hs,hlim⟩ := ha K hK hKH hKJ Φ hΦ hnorm
  refine ⟨hs,hlim.congr' ?_⟩
  filter_upwards [hs] with n hn
  rw [N25_2Pin.shift_apply]
  have hmass := thin_asTest_mass (U:=U) (Φ n) (d:=(2:ℝ)^n) (by positivity) hn
  change (∫ z, asTest U (thinTest (Φ n) n) z)=∫ z,Φ n z at hmass
  unfold mass
  rw [hmass]
  ring

end IGBlueprint.Lib.N59_2
