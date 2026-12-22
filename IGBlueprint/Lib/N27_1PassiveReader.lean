import IGBlueprint.Lib.N22_1PassiveUnique
import IGBlueprint.Lib.N27_1TipReader

/-! Node 27.1 (board draft, igc-c2): **the separator of a passive ray is read from the prefix
curve** (the ρ = 0 case of the force transport).

For `ρ = 0` the marks are canonical, i.e. passive. Lib `N22_1.passive_separator_unique_to` shows
that two passive rays with the same driver on `Iic T` have the same separator on `Iic T`. With
`TipRead.U_eq_of_prefix` (`0 ≤ T`), the prefix curve at `T` therefore determines `X` on `Iic T`.
No initial separator is needed: the ray starts at `−∞` and passivity fixes `X` from the driver alone.

`recovers_passive_X` is the Borel reader: `X S = Ξ (prefix S)` a.s. on the good set. The good set
asks for: generated, prefix regular, normalized, `0 ≤ S`, passive to `S`, `X` continuous and in
`[0, 2π]` before `S`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace PassiveReader

/-- **Pathwise: the passive separator is a function of the prefix path.** -/
theorem X_eq_of_prefix_passive {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (hn : e.normalized) (hn' : e'.normalized) {T : ℝ} (hT : 0 ≤ T) (h : EqOn e.η e'.η (Iic T))
    (he : e.passiveTo T) (he' : e'.passiveTo T) (hXc : Continuous e.X) (hXc' : Continuous e'.X)
    (hX : ∀ u ≤ T, e.X u ∈ Icc 0 fullTurn) (hX' : ∀ u ≤ T, e'.X u ∈ Icc 0 fullTurn) :
    EqOn e.X e'.X (Iic T) :=
  N22_1.passive_separator_unique_to he he' (TipRead.U_eq_of_prefix hg hg' hn hn' hT h)
    (N24_5.continuous_U_of_generated hg) (N24_5.continuous_U_of_generated hg') hXc hXc' hX hX'

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {d : Ξ → Ω}

/-- The good set for the passive reader at the stop `S`. -/
def Good (S : Ω → ℝ) (R : Ω → PlaneRay) : Set Ω :=
  {ω | (R ω).generated ∧ R ω ∈ N22_1.PrefixRegular ∧ (R ω).normalized ∧ 0 ≤ S ω ∧
    (R ω).passiveTo (S ω) ∧ Continuous (R ω).X ∧ ∀ u ≤ S ω, (R ω).X u ∈ Icc 0 fullTurn}

theorem X_eq_of_good {S : Ω → ℝ} {R : Ω → PlaneRay} {x y : Ω} (hx : x ∈ Good S R)
    (hy : y ∈ Good S R) (h : (R x).prefixTo (S x) = (R y).prefixTo (S y)) :
    (R x).X (S x) = (R y).X (S y) := by
  obtain ⟨hgx, hrx, hnx, h0x, hpx, hXcx, hXx⟩ := hx
  obtain ⟨hgy, hry, hny, -, hpy, hXcy, hXy⟩ := hy
  obtain ⟨hs, hη⟩ := PrefixPath.eq_of_prefixTo hgx hgy hrx hry h
  rw [← hs] at hpy hXy
  rw [← hs]
  exact X_eq_of_prefix_passive hgx hgy hnx hny h0x hη hpx hpy hXcx hXcy hXx hXy
    (mem_Iic.2 le_rfl)

/-- **The passive separator at a stop is a Borel function of the prefix curve.** -/
theorem recovers_passive_X {S : Ω → ℝ} {R : Ω → PlaneRay} (hd : Measurable d)
    (hLaw : Q.map d = P) (hSR : Measurable fun ω => (S ω, R ω))
    (hX : Measurable fun ω => (R ω).X (S ω)) (hE : ∀ᵐ ω ∂P, ω ∈ Good S R) :
    Recovers P (fun ω => N22_1.prefixRead (S ω, R ω)) (fun ω => (R ω).X (S ω)) :=
  N22_1.recovers_of_decoded_conull_fiber_unique hd hLaw (TipReader.measurable_read hSR) hX hE
    (fun x hx y hy h => by
      have hrx : R x ∈ N22_1.PrefixRegular := by
        obtain ⟨-, hr, -⟩ := hx
        exact hr
      have hry : R y ∈ N22_1.PrefixRegular := by
        obtain ⟨-, hr, -⟩ := hy
        exact hr
      rw [N22_1.prefixRead_eq hrx (S x), N22_1.prefixRead_eq hry (S y)] at h
      exact X_eq_of_good hx hy h)

end PassiveReader

end IGBlueprint.Lib.N27_1
