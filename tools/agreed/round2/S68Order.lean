import IGBlueprint.S68OrderData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 68.1. The cut in the child's intrinsic coordinates is
carried back before following the original boundary chord. -/
theorem n68_1 (K : ℝ) (w : Word) (u : ℂ) (e : Sph)
    (hK : narrow K) (hw : w.stoppedProfile K) (hu : u ∈ H)
    (he : e ∈ frontier half) :
    ∀ᵐ g ∂w.field K, ∀ C D₀,
      let d : TargetFrame := ⟨K,w,e,g⟩
      (fusedAt K w g u).witness e → d.surrounds C u → d.reduces u C D₀ →
        WitnessStops d u C D₀ := by
  sorry

/-- 68.2. The jump is to the earlier side in the signed
lower-followed-by-reversed-upper index. -/
theorem n68_2 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.stoppedProfile K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, regularFlanks K w u g := by
  sorry

/-- 68.3. The normalized half-plane statement includes the
transport to all bounded Jordan charts in jordanFilling. -/
theorem n68_3 (K : ℝ) (w : Word) (hK : narrow K) (hw : w.stoppedProfile K) :
    stoppedFilling K w (treeFill K w) ∧
    (∀ G, stoppedFilling K w G → G =ᵐ[w.field K] treeFill K w) ∧
    HasLawOn (w.field K) (exchangeSigned K) ((w.complement K).field K) ∧
    ∀ᵐ g ∂w.field K,
      ((treeFill K w g).rev.map exchange) =
        treeFill K (w.complement K) (exchangeSigned K g) := by
  sorry

/-- 68.4. Test the winding on the boundary of the product
of disjoint parameter intervals in a physical Jordan chart. The filling
is taken with its order: `stoppedFilling` (68.3) below eight, `highOrder` (44.1) from eight on. -/
theorem n68_4 (K : ℝ) (w : Word) (G : HGraph) (hK : 4 < K) (hw : w.stoppedProfile K)
    (hl : K < 8 → stoppedFilling K w G) (hh : 8 ≤ K → highOrder K w G) :
    ∀ U a b f, Bornology.IsBounded (points U) → StripChart f (onSphere U) a b →
      ∀ᵐ g ∂w.field K, noRectangleCrossing ((G g).map f) ∧ noCrossingIntervals (G g) f := by
  sorry

end IGBlueprint
