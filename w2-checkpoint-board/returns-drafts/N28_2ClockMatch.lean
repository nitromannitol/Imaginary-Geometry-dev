import IGBlueprint.Lib.N1_1Lift

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N4_3Rep

/-- Equality of a directed piece with a simple piece identifies its
actual time correspondence using the normalized curve clocks. The
first piece may pause, but the matching clock is strictly increasing
on every interval where the first piece is injective. -/
theorem match_simple_raw {p q : RawCurve} (hp : 0 < Curve.clock p 1)
    (hq : 0 < Curve.clock q 1) (hqi : Function.Injective q)
    (he : Curve.ofRaw p = Curve.ofRaw q) :
    ∃ R : unitInterval → unitInterval, Continuous R ∧ Monotone R ∧
      Function.Surjective R ∧ R 0 = 0 ∧ R 1 = 1 ∧
      (∀ u, q (R u) = p u) ∧
      ∀ J : Set unitInterval, InjOn p J → StrictMonoOn R J := by
  have hi : Function.Injective (Phi q) := fun x y hxy =>
    hqi (eq_of_Phi_eq q hq hxy)
  have hm : StrictMono (Phi q) := (Phi_mono q).strictMono_of_injective hi
  let e : unitInterval ≃o unitInterval := hm.orderIsoOfSurjective (Phi q) (Phi_surj q hq)
  let R := e.symm ∘ Phi p
  have heR (u : unitInterval) : Phi q (R u) = Phi p u := e.apply_symm_apply _
  have hR (u : unitInterval) : q (R u) = p u := by
    rw [← N1_1.rep_ofRaw_Phi hq,heR,← he,N1_1.rep_ofRaw_Phi hp]
  have hRm : Monotone R := e.symm.monotone.comp (Phi_mono p)
  refine ⟨R,e.symm.continuous.comp (Phi_continuous p),hRm,
    e.symm.surjective.comp (Phi_surj p hp),?_,?_,hR,?_⟩
  · apply hi
    rw [heR,Phi_zero p hp,Phi_zero q hq]
  · apply hi
    rw [heR,Phi_one p hp,Phi_one q hq]
  · intro J hJ x hx y hy hxy
    refine lt_of_le_of_ne (hRm hxy.le) fun h => hxy.ne (hJ hx hy ?_)
    rw [← hR x,← hR y,h]

end IGBlueprint.Lib.N28_2
