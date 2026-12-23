import IGBlueprint.QScratch.HeldMean

/-! Root of `chartTurn_unique` (w3). The words are in HeldMean. Proved here: two arguments of one derivative differ by
a constant multiple of `2π`, and the assembly. Open, all geometry of the chamber and of the side domain:
* `side_lower`: only the lower lift can carry an arc of the positive side (orientation of the chamber chart).
* `side_same`: the direction `α ∘ Φ⁻¹` is one function on the chamber (the side domain has one end at infinity, so
  two charts differ by `z ↦ a z + b`).
* `side_transfer`: the limit `0` passes along the positive arc of the lift (reflection across the lift). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

theorem lift_sub_const {g : ℂ → ℂ} {τ τ' : ℂ → ℝ} (h : Lift QuantumZipper.H g τ)
    (h' : Lift QuantumZipper.H g τ') : ∃ k : ℤ, ∀ ζ ∈ QuantumZipper.H, τ' ζ = τ ζ + k * (2 * π) := by
  have hH : IsPreconnected QuantumZipper.H :=
    (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected
  set f : ℂ → ℝ := fun ζ => (τ' ζ - τ ζ) / (2 * π) with hf
  have hfc : ContinuousOn f QuantumZipper.H := (h'.1.sub h.1).div_const _
  have hint : ∀ ζ ∈ QuantumZipper.H, ∃ n : ℤ, f ζ = n := by
    intro ζ hζ
    obtain ⟨hne, e⟩ := h.2 ζ hζ
    obtain ⟨-, e'⟩ := h'.2 ζ hζ
    have hc : cis (τ' ζ) = cis (τ ζ) := by
      have hn : (‖deriv g ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
      exact mul_left_cancel₀ hn (e'.symm.trans e)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hc
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    rw [hf]
    field_simp
    linarith
  have h0 : Complex.I ∈ QuantumZipper.H := by
    show (0 : ℝ) < Complex.I.im
    simp
  obtain ⟨k, hk⟩ := hint _ h0
  refine ⟨k, fun ζ hζ => ?_⟩
  obtain ⟨n, hn⟩ := hint ζ hζ
  have : n = k := by
    by_contra hne
    have hmid : ∀ a b : ℤ, a < b → ∀ z ∈ QuantumZipper.H, ∀ w ∈ QuantumZipper.H,
        f z = a → f w = b → False := by
      intro a b hab z hz w hw ha hb
      have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      have hm : (a : ℝ) + 1 / 2 ∈ Icc (f z) (f w) := by
        rw [ha, hb]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨u, hu, hfu⟩ := hH.intermediate_value hz hw hfc hm
      obtain ⟨c, hc⟩ := hint u hu
      have h2 : (2 * c : ℝ) = 2 * a + 1 := by rw [← hc, hfu]; ring
      have h3 : 2 * c = 2 * a + 1 := by exact_mod_cast h2
      omega
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact hmid n k hl ζ hζ _ h0 hn hk
    · exact hmid k n hl _ h0 ζ hζ hk hn
  have h2 : (τ' ζ - τ ζ) / (2 * π) = k := by
    rw [← this]
    exact hn
  have h3 := (div_eq_iff (by positivity : (2 * π : ℝ) ≠ 0)).1 h2
  linarith

section
variable (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second)
  (D : Chamber) (hD : D ∈ I.disks A second)
include hI hA hD

theorem side_lower (E : Curve) (hE : E = (I.pieces A second).1 ∨ E = (I.pieces A second).2) (x : ℝ)
    (hx : 0 < x) (harc : ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace) : E = (I.pieces A second).1 := by
  sorry

theorem side_same (Φ Φ' : ℂ → ℂ) (α α' : ℂ → ℝ)
    (h : SideChart I (I.pieces A second).1 (localCoord D.chart Complex.I) Φ α)
    (h' : SideChart I (I.pieces A second).1 (localCoord D.chart Complex.I) Φ' α') :
    ∀ ζ ∈ QuantumZipper.H, α (invFunOn Φ QuantumZipper.H (localCoord D.chart ζ)) =
      α' (invFunOn Φ' QuantumZipper.H (localCoord D.chart ζ)) := by
  sorry

theorem side_transfer (Φ : ℂ → ℂ) (α τ : ℂ → ℝ)
    (h : SideChart I (I.pieces A second).1 (localCoord D.chart Complex.I) Φ α)
    (hτ : Lift QuantumZipper.H (localCoord D.chart) τ) (x x' : ℝ) (hx : 0 < x) (hx' : 0 < x')
    (harc : ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ (I.pieces A second).1.trace)
    (harc' : ∀ᶠ ξ in 𝓝 x', D.chart (realPt ξ) ∈ (I.pieces A second).1.trace)
    (hlim : Tendsto (fun ζ => τ ζ - α (invFunOn Φ QuantumZipper.H (localCoord D.chart ζ)))
      (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0)) :
    Tendsto (fun ζ => τ ζ - α (invFunOn Φ QuantumZipper.H (localCoord D.chart ζ)))
      (𝓝[QuantumZipper.H] (x' : ℂ)) (𝓝 0) := by
  sorry

theorem turn_unique (τ τ' : ℂ → ℝ)
    (h : ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ)
    (h' : ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ') : EqOn τ τ' QuantumZipper.H := by
  obtain ⟨hτ, x, hx, E, hE, harc, Φ, α, hS, hlim⟩ := h
  obtain ⟨hτ', x', hx', E', hE', harc', Φ', α', hS', hlim'⟩ := h'
  obtain rfl := side_lower I hI A second hA D hD E hE x hx harc
  obtain rfl := side_lower I hI A second hA D hD E' hE' x' hx' harc'
  obtain ⟨k, hk⟩ := lift_sub_const hτ hτ'
  have h1 := side_transfer I hI A second hA D hD Φ α τ hS hτ x x' hx hx' harc harc' hlim
  have h2 : ∀ᶠ ζ in 𝓝[QuantumZipper.H] (x' : ℂ),
      τ' ζ - α' (invFunOn Φ' QuantumZipper.H (localCoord D.chart ζ)) -
        (τ ζ - α (invFunOn Φ QuantumZipper.H (localCoord D.chart ζ))) = k * (2 * π) := by
    refine eventually_nhdsWithin_of_forall fun ζ hζ => ?_
    rw [hk ζ hζ, side_same I hI A second hA D hD Φ Φ' α α' hS hS' ζ hζ]
    ring
  have : (𝓝[QuantumZipper.H] (x' : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have : closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
    rw [this]
    simp
  have h3 := (hlim'.sub h1).congr' h2
  have h4 : (k : ℝ) * (2 * π) = 0 - 0 := tendsto_nhds_unique tendsto_const_nhds h3
  intro ζ hζ
  rw [hk ζ hζ, h4]
  ring

end
end IGBlueprint.E3
