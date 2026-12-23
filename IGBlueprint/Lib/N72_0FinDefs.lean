import IGBlueprint.Lib.N72_0FinText
import IGBlueprint.Lib.N72_0FinLte

/-!
# Node 72.0: the steps

The text `Stm72_0` is in `Lib/N72_0FinText.lean`. `Base p r` (`Lib/N72_0FinBas.lean`): the path `r` goes to the target, starts at `1`, does not fuse, its gaps are
open from a late time on, and its lift has banks. `Is Z X` (`Lib/N57_2FinIs.lean`): `Z` are the banks of `X` in the half-plane. `NearEnd r Z`
(`Lib/N72_0FinCry.lean`): for `K < 8` there are contacts of the banks near the target, for `8 ≤ K` there is no late cut time.

* `BaseStep`: `Base` almost surely.
* `GermStep`: the banks begin as the two source rays of minus the field, and for `K < 8` they have contacts near the target.
* `CutStep`: for `8 ≤ K` the path has no late cut time.
* `ShapeStep`: the banks of the lift are the banks of the profile (deterministic).
* `LateStep`: the late comparisons of 72.2 carry these banks (deterministic).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin

open IGBlueprint.Lib.N57_2Fin (liftC Is)
open IGBlueprint.Lib.N72_2Fin (Before)
open IGBlueprint.Lib.N72_0Fin.Bas (Base)
open IGBlueprint.Lib.N72_0Fin.Lat (NearEnd)

/-- **The marked path from the critical weight on.** -/
def BaseStep : Prop := ∀ p : ConeProfile, p.good → avoid p.K ≤ p.c → ∀ᵐ x ∂markedLaw p, Base p x.1

/-- There are contacts of the two banks near the target. -/
def Near (Z : BankPair) : Prop := ∀ t ∈ Ioo (0 : ℝ) 1, ((Z .left).run '' Ioo 0 t ∩ Z.contacts).Nonempty

/-- **The banks begin as the source rays.** -/
def GermStep : Prop := ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → avoid p.K ≤ p.c → ∀ᵐ x ∂markedLaw p, Base p x.1 →
  ∀ Z, Is Z (liftC x.1) → Germs p x Z ∧ (p.K < 8 → Near Z)

/-- **No late cut time for `8 ≤ K`.** -/
def CutStep : Prop := ∀ p : ConeProfile, p.good → avoid p.K ≤ p.c → 8 ≤ p.K → ∀ᵐ x ∂markedLaw p, Base p x.1 →
  ∃ T : ℝ≥0, ∀ s v, T < s → s < v → ∃ u < s, ∃ w ∈ Ioc s v, x.1.tip u = x.1.tip w

/-- **The banks of the lift are the banks of the profile.** -/
def ShapeStep : Prop := ∀ (p : ConeProfile) (T : ChordTests) (z : ℕ → ℂ) (x : DiskPair) (Z : BankPair), Before p T z x → Base p x.1 → Is Z (liftC x.1) →
  (p.K < 8 → Near Z) → shape p x Z

/-- **The late comparisons carry the banks.** -/
def LateStep : Prop := ∀ (p : ConeProfile) (T : ChordTests) (z : ℕ → ℂ) (x : DiskPair) (Z : BankPair), Before p T z x → Base p x.1 → Is Z (liftC x.1) →
  NearEnd x.1 Z → Late p T z x Z

end IGBlueprint.Lib.N72_0Fin
