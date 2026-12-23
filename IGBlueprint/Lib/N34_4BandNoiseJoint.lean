import IGBlueprint.Lib.N34_4BandNoise
import IGBlueprint.Lib.N34_4MarkPocket

/-!
# The noise of the right disk of node 34.4, from the joint law in the disk

`bandNoise` with the hypothesis on the pocket of the second ray proved (`mark_pocket`).
Besides the statements of the nodes 28.3, 29.7, 29.8 and 32.2 the only hypothesis left is
`hjoint`, the joint characteristic function of the walls, the field off the disk and a test
in the disk (`DiskJointAt`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N34_3 (fp rayA rayB fieldS leftPocketSteps rightEvent rightLens)

variable {Ω : Type} [MeasurableSpace Ω]

/-- `bandNoise` of node 34.4 with `hjoint` as the only hypothesis besides the nodes. -/
theorem bandNoise_joint (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : ∀ (k α β : ℝ), flowing k → -chi k < α →
      let p := Seed.flow k α β
      p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
      ∀ U m, properData U m → ProperGraph p U m ∧
        ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U)
    (h29_7 : type_of% @IGBlueprint.n29_7)
    (h29_8 : type_of% @IGBlueprint.n29_8)
    (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (w : ℂ)
    (hb : let c := ordinaryContour k ∘ h
          let d := wallData L R
          let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
          let l := fun x => diskAt k (d x) .right (w-z)
          let B := fun x => (l x).chartCode
          Recovers J d B)
    (hjoint : AEMeasurable (fun x => (rightLens k z w L R x).unsigned k z (wallSection k L h x))
        (rightEvent k P z h w) →
      (∀ᵐ x ∂P, Disjoint (points ((ordinaryContour k (h x)).openSide z .left))
        (points ((ordinaryContour k (h x)).openSide z .right))) →
      DiskJointAt k P z h L R w) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let F := fun x => (l x).unsigned k z (wallSection k L h x)
    Given J (fun x => (d x,(c x).side z .left,offDisk (l x) z (wallSection k L h x))) F
      (fun _ => (plainHeights (dual k)).law) :=
  bandNoise k P z h L R h28_3 h29_7 h29_8 h32_2 hk hu hp hl hr hg hs w hb
    (fun H γ S hw hm Φ hΦ => mark_pocket k P z h L R H γ S h29_7 h29_8 w hw hm Φ hΦ)
    hjoint

end IGBlueprint.Lib.N34_4
