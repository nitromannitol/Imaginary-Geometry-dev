import IGBlueprint.HighCodes

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def ArmInput.exchangesCode (a : ArmInput) (s : Side) :=
  let b := a.reversed
  let r := b.arm s.opp
  let c := a.arm s
  (a.initial s).map exchange = b.initial s.opp ∧
    c.path.map exchange = r.path ∧ c.restart.isSome = r.restart.isSome ∧
    c.gap+r.gap = -crit a.K*lam a.K ∧ c.finalGap+r.finalGap = -crit a.K*lam a.K

/-- 43.3. Use an arbitrary bounded closed Jordan chart for physical
labels. A positive matching gap stops. At a wrong record with large
cumulative the exchanged angle and ends specify the outgoing access. -/
theorem n43_3 (K : ℝ) (w : Word) (U : Window) (a b : Sph) (f : SphereMap) (z : ℂ)
    (extra : Finset ℝ) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H)
    (hb : Bornology.IsBounded (points U)) (hf : StripChart f (onSphere U) a b) :
    let P := w.field K
    let j := w.complement K
    j.twoEnded K ∧ HasLawOn P (exchangeSigned K) (j.field K) ∧
    Recovers P id (matchingPair K w z) ∧
    (∀ s : Side, HalfVersion (dual K) s.θ (w.unsigned K) z
      (halfRay (dual K) s.θ (w.unsigned K) z)) ∧
    ∀ᵐ g ∂P, ∀ s : Side,
      let d := atLabel K w z g
      let c := (d.arm s).path.map f
      d.matchesShore s extra ∧ d.exchangesCode s ∧
        c.Simple ∧ c.start = f (pt z) ∧ c.finish ∈ bank f s := by
  sorry

def Curve.meetsLikeTree (a b : Curve) (s : Side) :=
  ∀ t ∈ unitInterval, ∀ u ∈ unitInterval, a.run t = b.run u →
    (a.run t ∈ half → a.part t 1 = b.part u 1) ∧
    (a.run t ∈ s.opp.physicalRay →
      ∃ r ∈ Ico 0 t, ∃ v ∈ Ico 0 u, a.run r ∈ half ∧ a.part r 1 = b.part v 1)

/-- 43.4. Use complete arms, including every wrong-shore record. -/
theorem n43_4 (K : ℝ) (w : Word) (z u : ℂ) (hK : 8 ≤ K)
    (hw : w.twoEnded K) (hz : z ∈ H) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, ∀ s : Side,
      let a := ((atLabel K w z g).arm s).path
      let b := ((atLabel K w u g).arm s).path
      let c := ((atLabel K w u g).arm s.opp).path
      a.trace ∩ c.trace = (if z = u then {pt z} else ∅) ∧
        a.meetsLikeTree b s := by
  sorry

end IGBlueprint
