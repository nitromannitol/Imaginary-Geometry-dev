import IGBlueprint.S09Data
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Updates
import IGBlueprint.S03
import IGBlueprint.Lib.N9_1_Four
import IGBlueprint.Lib.N9_3_BothTails
import IGBlueprint.Lib.N9_3_Radius
import IGBlueprint.Lib.N9_3_StationaryCap
import IGBlueprint.Lib.N9_4AllCuts
import IGBlueprint.Lib.N9_4Base
import IGBlueprint.Lib.N9_4Cancel
import IGBlueprint.Lib.N9_4Clipped
import IGBlueprint.Lib.N9_4Conjugate
import IGBlueprint.Lib.N9_4Cuts
import IGBlueprint.Lib.N9_4Dense
import IGBlueprint.Lib.N9_4Turn
import IGBlueprint.Lib.N9_4TwoEnds
import IGBlueprint.Lib.N9_6Fin
import IGBlueprint.Lib.N9_7Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 9.1. The stubs are simultaneous. First-exit bases in closed Jordan
charts give the same intersection as the spherical basis. -/
theorem n9_1 (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) :
    EndTrivial (p.reference k) := by
  exact Lib.N9_1.n9_1_of_n6_3 n6_3 k p hk hp

/-- 9.2. Only the prefactor may depend on the opposite bound. -/
theorem n9_2 (k : ℝ) (hk : ordinary k) :
    ∃ a : ℝ, 0 < a ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧
      CapPower k B (avoid k) (avoid k) a C := by
  exact Lib.N10_1.uniform_cap_estimate k (avoid k) (avoid k) hk
    (by unfold avoid; linarith [hk.1])

/-- 9.3. Uniformity extends over the *entire* class of invariant inputs. -/
theorem n9_3 (k : ℝ) (hk : ordinary k) (n : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
    ∀ p : Profile, p.valid → p.one = none → p.bounded n B →
      ∀ μ, p.stationary k μ → ∀ x : ℝ, x ≠ 0 →
        (∀ h ∈ Ioo 0 δ, μ.real (approaches x h) < ε) ∧
        μ.real {c | M < sideD c x} < ε := by
  obtain ⟨C, a, hC, ha, hcap⟩ := Lib.N9_3.StationaryCap k hk n B hB
  obtain ⟨q, hq, hsmall⟩ := Lib.N9_3.Radius hC ha hε
  exact Lib.N9_3.BothTails k hk n B hB ε hε hq hsmall (hcap q hq)

/-- 9.4. IG II, Theorem 1.5. The four rates are arbitrary. Bijection
of the stationary classes makes no use of later uniqueness. -/
theorem n9_4 (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) (hb : p.one = none) :
    p.finiteTilt k ∧ p.stationary k (p.Q k) ∧
    p.ordinaryCriterion k ∧ p.transports k ∧
    BijOn reverseLaw {μ | p.stationary k μ} {ν | p.turned.stationary k ν} ∧
    p.limitOrdinary k := by
  have b := Lib.N9_4.base_of_twoEnds hk Lib.N9_4.twoEnds
  have l := Lib.N9_4.clipped hk
  have g := Lib.N9_4.removeOne hk b l
  have t := Lib.N9_4.turn hk g
  have a := Lib.N9_4.densePositions hk g (Lib.N9_4.cancelCritical hk g t)
  have v := g p hp hb
  exact ⟨v.1, v.2.1, (b p hp hb).1, t p hp hb,
    Lib.N9_4.conjugate hk a p hp hb, Lib.N9_4.allCuts b l g p hp hb⟩

/-- 9.6. One required physical wall and the same weight on the other. -/
theorem n9_6 (k : ℝ) (u : Wall) (r : ℝ) (hk : ordinary k) (hu : u.valid) (hr : -2 < r) :
    let p := oneWall .left u r
    p.finiteTilt k ∧ p.ordinaryCriterion k ∧ p.limitOrdinary k ∧ p.transports k := by
  exact Lib.N9_6Fin.n9_6 k u r hk hu hr

/-- 9.7. Two failed conventions. The second proposed profile reverses the
interval order and exchanges shores but retains every physical cumulative. -/
theorem n9_7 :
    (∀ x : ℝ, 0 ≤ x → reverseLaw (adjLaw 2 0 1) ≠ chordal 2 (.one .right x 1)) ∧
    (∀ k a : ℝ, flowing k → 0 < a → a < k/2 →
      let u : Wall := ⟨a,[(1,-2*a)]⟩
      let p := twoWalls (.constant 0) u
      let v := twoWalls u.reverse (.constant 0)
      reverseLaw (p.Q k) ≠ v.Q k) := by
  exact Lib.N9_7Fin.n9_7

end IGBlueprint
