import IGBlueprint.Lib.N27_1PrefixPath
import IGBlueprint.Lib.N22_1DecodedFiberRead

/-! Node 27.1 (board draft, igc-c2): **Borel readers of the stop data from the prefix curve.**

Lib `N22_1.recovers_of_decoded_conull_fiber_unique` turns pointwise uniqueness on a conull set
into a Borel reader, given a standard Borel realization of the law. With `PrefixPath` as the
uniqueness input, the prefix read `N22_1.prefixRead (S, R)` (the prefix curve at the stop)
recovers almost surely:
* the stop time `S` (`recovers_time`);
* `cis` of the lifted tip angle, at every stop (`recovers_cis_lifted_w`);
* the lifted tip angle itself, for normalized rays at stops `S ≥ 0` (`recovers_lifted_w`).

This is the tip half of the (G2-class) stop-data interface. The force-angle half stays open
(DESIGN-27.1, (G2-class) refinement). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace TipReader

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {d : Ξ → Ω} {S : Ω → ℝ} {R : Ω → PlaneRay}

/-- The good set: generated, prefix regular rays. -/
def Good (S : Ω → ℝ) (R : Ω → PlaneRay) : Set Ω :=
  {ω | (R ω).generated ∧ R ω ∈ N22_1.PrefixRegular ∧ (R ω).normalized ∧ 0 ≤ S ω}

/-- The weaker good set, for readers that need no normalization. -/
def Good' (R : Ω → PlaneRay) : Set Ω :=
  {ω | (R ω).generated ∧ R ω ∈ N22_1.PrefixRegular}

theorem prefixRead_eq_of {ω : Ω} (h : R ω ∈ N22_1.PrefixRegular) :
    N22_1.prefixRead (S ω, R ω) = (R ω).prefixTo (S ω) :=
  N22_1.prefixRead_eq h (S ω)

theorem measurable_read (hSR : Measurable fun ω => (S ω, R ω)) :
    Measurable fun ω => N22_1.prefixRead (S ω, R ω) :=
  N22_1.measurable_prefixRead.comp hSR

/-- **The stop time is read from the prefix curve.** -/
theorem recovers_time (hd : Measurable d) (hLaw : Q.map d = P)
    (hSR : Measurable fun ω => (S ω, R ω)) (hS : Measurable S) (hE : ∀ᵐ ω ∂P, ω ∈ Good' R) :
    Recovers P (fun ω => N22_1.prefixRead (S ω, R ω)) S :=
  N22_1.recovers_of_decoded_conull_fiber_unique hd hLaw (measurable_read hSR) hS hE
    (fun x hx y hy h => by
      obtain ⟨hgx, hrx⟩ := hx
      obtain ⟨hgy, hry⟩ := hy
      rw [N22_1.prefixRead_eq hrx (S x), N22_1.prefixRead_eq hry (S y)] at h
      exact (PrefixPath.eq_of_prefixTo hgx hgy hrx hry h).1)

/-- **`cis` of the lifted tip angle is read from the prefix curve**, at every stop. -/
theorem recovers_cis_lifted_w (hd : Measurable d) (hLaw : Q.map d = P)
    (hSR : Measurable fun ω => (S ω, R ω)) (ρ : ℝ)
    (hX : Measurable fun ω => cis ((R ω).lifted ρ (S ω)).w) (hE : ∀ᵐ ω ∂P, ω ∈ Good' R) :
    Recovers P (fun ω => N22_1.prefixRead (S ω, R ω)) (fun ω => cis ((R ω).lifted ρ (S ω)).w) :=
  N22_1.recovers_of_decoded_conull_fiber_unique hd hLaw (measurable_read hSR) hX hE
    (fun x hx y hy h => by
      obtain ⟨hgx, hrx⟩ := hx
      obtain ⟨hgy, hry⟩ := hy
      rw [N22_1.prefixRead_eq hrx (S x), N22_1.prefixRead_eq hry (S y)] at h
      obtain ⟨-, hw⟩ := PrefixPath.cis_lifted_w_eq_of_prefixTo hgx hgy hrx hry h ρ
      exact hw)

/-- **The lifted tip angle is read from the prefix curve**, for normalized rays at stops `≥ 0`. -/
theorem recovers_lifted_w (hd : Measurable d) (hLaw : Q.map d = P)
    (hSR : Measurable fun ω => (S ω, R ω)) (ρ : ℝ)
    (hX : Measurable fun ω => ((R ω).lifted ρ (S ω)).w) (hE : ∀ᵐ ω ∂P, ω ∈ Good S R) :
    Recovers P (fun ω => N22_1.prefixRead (S ω, R ω)) (fun ω => ((R ω).lifted ρ (S ω)).w) :=
  N22_1.recovers_of_decoded_conull_fiber_unique hd hLaw (measurable_read hSR) hX hE
    (fun x hx y hy h => by
      obtain ⟨hgx, hrx, hnx, hsx⟩ := hx
      obtain ⟨hgy, hry, hny, -⟩ := hy
      rw [N22_1.prefixRead_eq hrx (S x), N22_1.prefixRead_eq hry (S y)] at h
      exact (PrefixPath.lifted_w_eq_of_prefixTo hgx hgy hrx hry hnx hny hsx h ρ).2)

end TipReader

end IGBlueprint.Lib.N27_1
