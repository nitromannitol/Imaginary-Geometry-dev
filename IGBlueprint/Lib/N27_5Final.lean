import IGBlueprint.Lib.N27_3Final
import IGBlueprint.Lib.N27_3JointNear
import IGBlueprint.Lib.N27_3IndexedJoint
import IGBlueprint.Lib.N27_3StrictBounds
import IGBlueprint.Lib.N27_3_GatesLink
import IGBlueprint.Lib.N27_5Link

/-! Node 27.5 from the transfer of the field reader of node 27.3. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib

/-- The statement of node 27.5, given the transfer of the field reader of node 27.3. -/
theorem n27_5_of_transfer {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ)
    (O : Window) (b c : Background) (p q : Seed) (l j : Sheet)
    (θ φ : ℝ) (h : Ω → Fld b.U) (g : Ω → Fld c.U) (γ δ : Ω → Ray)
    (hk : flowing k) (hp : IsProbabilityMeasure P)
    (ha : OnSheet P k b p θ h γ O l) (hb : OnSheet P k c q φ g δ O j)
    (T : GatePair → Set HField) (ht : Typical k T) (htr : Lib.N27_3.SlitTransfer k) :
    ∀ᵐ x ∂P, l.field O p (h x) = j.field O q (g x) →
      ∀ (m n : ℤ) (s t : ℝ),
        let A := Passage.fromRay b.U l.z (γ x) p θ m
        let B := Passage.fromRay c.U j.z (δ x) q φ n
        A.freshAt B s t → A.pos s ∈ points O →
        l.marked b.U (γ x) s m → j.marked c.U (δ x) t n →
          LocalRule k T (l.field O p (h x)) A B s t :=
  link P k O b c p q l j θ φ h g γ δ hk hp ha hb T ht (Lib.N27_3.joint hk)
    (Lib.N27_3.gates hk (Lib.N27_3.strictBounds hk))
    (Lib.N27_3.slit_of hk (Lib.N27_3.slitTransition hk) htr) (Lib.N27_3.jointNear hk)

end IGBlueprint.Lib.N27_5
