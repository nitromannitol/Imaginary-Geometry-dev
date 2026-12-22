import IGBlueprint.Lib.N44_1FinStem
import IGBlueprint.Lib.N43_6Fin

/-!
# Node 44.1: the complete arms are `Legs`

`ae_legs`: from 43.3, 43.4, 43.6 and the small pockets of the rays, the complete arms from a dense list of seeds have almost surely
all properties of the structure `Legs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint
open IGBlueprint.Lib.N43_3Fin (arm flip inp)

variable {K : ℝ} {w : Word} {z : SeedList}

/-- **The complete arms from a dense list.** -/
theorem ae_legs (hP : PocketStep) (h43 : N43_3Fin.Statement flip) (h44 : N43_4Fin.Statement) (hK : 8 ≤ K)
    (hw : w.twoEnded K) (hz : inHalf z) : ∀ᵐ g ∂w.field K, Legs z (legs K w z g) := by
  obtain ⟨hk, hk2⟩ := N43_3Fin.dual_flowing hK
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 ⟨i, rfl⟩
  have h1 := ae_all_iff.2 fun i => ae_shape h43 hK hw (hzH i) ∅
  have h2 := ae_all_iff.2 fun i => ae_all_iff.2 fun q : ℚ => ae_shape h43 hK hw (hzH i) {(q : ℝ)}
  have h3 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => h44 K w (z i) (z j) hK hw (hzH i) (hzH j)
  have h4 := N43_6Fin.n43_6_flip K w z hK hw hz.1
  have h5 := ae_signed (K := K) (w := w) (hP (dual K) (w.unsigned K) z hk.1 hk2 (N43_3Fin.steps_valid K w) hz)
  have h6 := ae_all_iff.2 fun i => ae_stem h43 hK hw (hzH i)
  filter_upwards [h1, h2, h3, h4, h5, h6] with g g1 g2 g3 g4 g5 g6
  refine ⟨hz, fun s i => (g1 i s).1, fun s i => (g1 i s).2.1, fun s i => (g1 i s).2.2.1, fun s i => (g1 i s).2.2.2.1,
    fun s i q h => ?_, fun s i j => ?_, fun s i j => (g3 i j s).2, g4, fun x hx O hO => ?_⟩
  · exact disjoint_left.1 (g2 i q s).2.2.2.2 h ⟨q, by simp, rfl⟩
  · have := (g3 i j s).1
    simp only [hz.2.eq_iff] at this
    exact this
  · obtain ⟨M, S, a1, a2⟩ := g5 x hx O hO
    refine ⟨M, S, a1, fun B hB => ⟨(a2 B hB).1, (a2 B hB).2.trans ?_⟩⟩
    exact iUnion₂_mono fun i _ => iUnion_mono fun s => (g6 i s).sub

end IGBlueprint.Lib.N44_1Fin
