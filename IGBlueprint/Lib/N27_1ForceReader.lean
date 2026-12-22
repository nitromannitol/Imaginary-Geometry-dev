import IGBlueprint.Lib.N27_1ForceUniqueAE
import IGBlueprint.Lib.N27_1TipReader

/-! Node 27.1 (board draft, igc-c2): **a Borel force transport Ξ between two stops.**

On the good set, the separator at the later stop `S₂` is determined by the two prefix curves
(at `S₁` and at `S₂`) and the separator at the earlier stop `S₁`. The good set asks for:
* the ray is generated, prefix regular and normalized;
* `S₁ ≤ S₂` and `0 ≤ S₂`;
* `X` and `V` are continuous;
* `V` is in integral form on `[S₁, S₂]` with `noCollisionTime`.

The proof uses `PrefixPath.eq_of_prefixTo` and `ForceUniqueAE.X_eq_of_prefix_integral`. Lib
`N22_1.recovers_of_decoded_conull_fiber_unique` then gives a Borel reader Ξ with
`X S₂ = Ξ ((prefix S₁, prefix S₂), X S₁)` almost surely (`recovers_force`). In the cap chain this
is the X-component of the decoded state transition. The only input left is the a.s. good set under
the chain's law, i.e. the integral form (Lib 22.1 lane, `N22_1.absolute_force`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace ForceReader

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {d : Ξ → Ω}

/-- The good set for the force transport between two stops `S₁ ≤ S₂`. -/
def Good (S₁ S₂ : Ω → ℝ) (R : Ω → PlaneRay) : Set Ω :=
  {ω | (R ω).generated ∧ R ω ∈ N22_1.PrefixRegular ∧ (R ω).normalized ∧ S₁ ω ≤ S₂ ω ∧
    0 ≤ S₂ ω ∧ Continuous (R ω).X ∧ Continuous (R ω).V ∧
    noCollisionTime (fun t => (R ω).X (S₁ ω + t)) (S₂ ω - S₁ ω).toNNReal ∧
    ∀ t : ℝ≥0, t ≤ (S₂ ω - S₁ ω).toNNReal →
      (R ω).V (S₁ ω + t) - (R ω).V (S₁ ω) = cotInt (fun u => (R ω).X (S₁ ω + u)) t}

/-- **Pathwise uniqueness of the transported separator.** -/
theorem X_eq_of_good {S₁ S₂ : Ω → ℝ} {R : Ω → PlaneRay} {x y : Ω} (hx : x ∈ Good S₁ S₂ R)
    (hy : y ∈ Good S₁ S₂ R) (h1 : (R x).prefixTo (S₁ x) = (R y).prefixTo (S₁ y))
    (h2 : (R x).prefixTo (S₂ x) = (R y).prefixTo (S₂ y)) (h3 : (R x).X (S₁ x) = (R y).X (S₁ y)) :
    (R x).X (S₂ x) = (R y).X (S₂ y) := by
  obtain ⟨hgx, hrx, hnx, h12x, h0x, hXcx, hVcx, hncx, hFx⟩ := hx
  obtain ⟨hgy, hry, hny, -, -, hXcy, hVcy, hncy, hFy⟩ := hy
  obtain ⟨hs1, -⟩ := PrefixPath.eq_of_prefixTo hgx hgy hrx hry h1
  obtain ⟨hs2, hη⟩ := PrefixPath.eq_of_prefixTo hgx hgy hrx hry h2
  rw [← hs1, ← hs2] at hncy hFy
  rw [← hs1] at h3
  rw [← hs2]
  have hT : ((S₂ x - S₁ x).toNNReal : ℝ) = S₂ x - S₁ x := Real.coe_toNNReal _ (sub_nonneg.2 h12x)
  have hsum : S₁ x + ((S₂ x - S₁ x).toNNReal : ℝ) = S₂ x := by
    rw [hT]
    ring
  have hηT : EqOn (R x).η (R y).η (Iic (S₁ x + ((S₂ x - S₁ x).toNNReal : ℝ))) := by
    rw [hsum]
    exact hη
  have hT0 : 0 ≤ S₁ x + ((S₂ x - S₁ x).toNNReal : ℝ) := by
    rw [hsum]
    exact h0x
  have hX := ForceUniqueAE.X_eq_of_prefix_integral hgx hgy hnx hny hT0 hηT hXcx hXcy hVcx hVcy
    hncx hncy hFx hFy h3 (S₂ x - S₁ x) (sub_nonneg.2 h12x) (Real.le_coe_toNNReal _)
  have hs : S₁ x + (S₂ x - S₁ x) = S₂ x := by ring
  rw [hs] at hX
  exact hX

/-- **The Borel force transport.** -/
theorem recovers_force {S₁ S₂ : Ω → ℝ} {R : Ω → PlaneRay} (hd : Measurable d)
    (hLaw : Q.map d = P)
    (hm₁ : Measurable fun ω => (S₁ ω, R ω)) (hm₂ : Measurable fun ω => (S₂ ω, R ω))
    (hX₁ : Measurable fun ω => (R ω).X (S₁ ω)) (hX₂ : Measurable fun ω => (R ω).X (S₂ ω))
    (hE : ∀ᵐ ω ∂P, ω ∈ Good S₁ S₂ R) :
    Recovers P
      (fun ω => ((N22_1.prefixRead (S₁ ω, R ω), N22_1.prefixRead (S₂ ω, R ω)), (R ω).X (S₁ ω)))
      (fun ω => (R ω).X (S₂ ω)) := by
  refine N22_1.recovers_of_decoded_conull_fiber_unique hd hLaw
    (((TipReader.measurable_read hm₁).prodMk (TipReader.measurable_read hm₂)).prodMk hX₁) hX₂ hE ?_
  intro x hx y hy h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hrx : R x ∈ N22_1.PrefixRegular := by
    obtain ⟨-, hr, -⟩ := hx
    exact hr
  have hry : R y ∈ N22_1.PrefixRegular := by
    obtain ⟨-, hr, -⟩ := hy
    exact hr
  rw [N22_1.prefixRead_eq hrx (S₁ x), N22_1.prefixRead_eq hry (S₁ y)] at h1
  rw [N22_1.prefixRead_eq hrx (S₂ x), N22_1.prefixRead_eq hry (S₂ y)] at h2
  exact X_eq_of_good hx hy h1 h2 h3

end ForceReader

end IGBlueprint.Lib.N27_1
