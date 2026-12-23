import IGBlueprint.Lib.N34_4_MarkedLines
import IGBlueprint.Lib.N34_4_MarkedSelect
import IGBlueprint.Lib.N34_4_MarkedWalls

/-!
# Node 34.4: the chart code of the marked lens is read from the two walls

For `2 < k < 4`, almost surely on the event that `w` lies to the right of `z`, the chart code of
the marked lens is a measurable function of the pair of walls.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint

variable {Ω : Type} [MeasurableSpace Ω]

theorem markedCode (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (w : ℂ) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let B := fun x => (l x).chartCode
    Recovers J d B := by
  intro c d J l B
  have hdP : AEMeasurable d P := markedWalls k P z h L R hk hu hp hl hr
  have hJP : J ≤ P := Measure.restrict_le_self
  have hdJ : AEMeasurable d J := hdP.mono_measure hJP
  have hgood : ∀ᵐ x ∂J, WallLines k (d x) .right ∧
      InjOn Complex.exp ((incidentPair k (d x) .right).1.gapRegion
        (incidentPair k (d x) .right).2) := by
    refine ae_mono hJP ?_
    filter_upwards [markedLines k P z h L R hk hu hp hl hr, hg] with x h1 h2
    refine ⟨h1 .right, fun a ha b hb hab => (h2 .right).1.injOn ha hb ?_⟩
    change Complex.exp a + z = Complex.exp b + z
    rw [hab]
  have hsample : ∀ᵐ x ∂J, SampleRay (d x).1 ∧ SampleRay (d x).2 :=
    ae_mono hJP (walls_sample k P z h L R (lt_trans two_pos hk) hu hp hl hr)
  obtain ⟨β, hβ, hβa⟩ :=
    markedSelect k (lt_trans two_pos hk) hu .right (w - z) J d hdJ hsample hgood
  exact ⟨hdJ, β, hβ, hβa.mono fun x hx => hx.symm⟩

end IGBlueprint.Lib.N34_4
