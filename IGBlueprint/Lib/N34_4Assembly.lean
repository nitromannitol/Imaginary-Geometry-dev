import IGBlueprint.Lib.N34_4BandNoiseFull
import IGBlueprint.Lib.N34_4BandRooms
import IGBlueprint.Lib.N34_4CofinalBanks
import IGBlueprint.Lib.N34_4_MarkedCode

/-! Node 34.4: the assembly. The open pieces `bandOrder` and `bandReading`
enter as the named hypotheses `BandOrderStep` and `BandReadingStep`; the
nodes below enter as hypotheses written out. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_3 (rightEvent rightLens)

def BandOrder (k : ℝ) (z : ℂ) (d : Walls) (c : Contour) (e : Side) :=
  ∀ l : Lens, l.atWalls k d e → l.orderedBlock z (c.outward z e)

/-- The statement of `bandOrder`. -/
def BandOrderStep : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField)
    (L R : Ω → Ray), 2 < k → k < 4 → IsProbabilityMeasure P →
    ordinarySample P (.plane (period k)) k z (π/2) h L →
    ordinarySample P (.plane (period k)) k z (-π/2) h R →
    (∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e) →
    ∀ᵐ x ∂P, ∀ e, BandOrder k z (wallData L R x) (ordinaryContour k (h x)) e

/-- The statement of `bandReading`. -/
def BandReadingStep : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField)
    (L R : Ω → Ray), 2 < k → k < 4 → IsProbabilityMeasure P →
    ordinarySample P (.plane (period k)) k z (π/2) h L →
    ordinarySample P (.plane (period k)) k z (-π/2) h R →
    (∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e) →
    ∀ (w : ℂ),
    (let c := ordinaryContour k ∘ h
     let d := wallData L R
     let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
     let l := fun x => diskAt k (d x) .right (w-z)
     let B := fun x => (l x).chartCode
     Recovers J d B) →
    (let c := ordinaryContour k ∘ h
     let d := wallData L R
     let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
     let l := fun x => diskAt k (d x) .right (w-z)
     let F := fun x => (l x).unsigned k z (wallSection k L h x)
     Given J (fun x => (d x,(c x).side z .left,offDisk (l x) z (wallSection k L h x))) F
       (fun _ => (plainHeights (dual k)).law)) →
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let B := fun x => (l x).chartCode
    let F := fun x => (l x).unsigned k z (wallSection k L h x)
    let T := fun x => (l x).traversalOf z ((c x).side z .right)
    Recovers J (fun x => (B x,F x)) T

/-- Node 34.4 from its open pieces and the nodes below. -/
theorem n34_4 (hbo : BandOrderStep) (hbr : BandReadingStep)
    (h28_3 : type_of% @IGBlueprint.n28_3) (h29_5 : type_of% @IGBlueprint.n29_5)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (h32_1 : type_of% @IGBlueprint.n32_1) (h31_6 : type_of% @IGBlueprint.n31_6)
    (h32_2 : type_of% @IGBlueprint.n32_2) (h32_3 : type_of% @IGBlueprint.n32_3)
    (h28_4 : type_of% @IGBlueprint.n28_4)
    {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    (∀ᵐ x ∂P, (c x).atMark z ∧ ∀ e, (c x).onDisks k (d x) z e) ∧
    cellLaw P k z d (wallSection k L h) c := by
  have hf : flowing k := ⟨lt_trans (by norm_num) hk,hu⟩
  have hw := h32_3 k P z h L R hf hp hl hr
  have hc := cofinalBanks (@h28_3) (@h29_5) (@h29_7) (@h29_8) k P z h L R hk hu hp hl hr
  have hg := bandRooms k P z h L R (@h28_3) (@h29_5) (@h29_7) (@h29_8) (@h32_1) (@h31_6)
    (@h32_2) (@h32_3) (@h28_4) hk hu hp hl hr hc
  have ht := hbo k P z h L R hk hu hp hl hr hg
  have ho : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e := by
    filter_upwards [hg,ht] with x H G
    intro e
    obtain ⟨hm,hs,hall⟩ := H e
    refine ⟨hm,hs,?_⟩
    intro l hl'
    obtain ⟨hcompact,hchart,hcomp⟩ := hall l hl'
    exact ⟨hcompact,hchart,hcomp,G e l hl'⟩
  refine ⟨?_,?_⟩
  · filter_upwards [hw.1,ho] with x hx hx'
    exact ⟨hx.1,hx'⟩
  · intro w
    have hb := markedCode k P z h L R hk hu hp hl hr ho w
    have hn := bandNoise_full k P z h L R (@h28_3) (@h29_7) (@h29_8) (@h32_2) hk hu hp hl hr
      ho hw.2.2.2.2 w hb
    exact ⟨hb,hbr k P z h L R hk hu hp hl hr ho w hb hn,hn⟩

end IGBlueprint.Lib.N34_4
