import IGBlueprint.Lib.N68_4FinHig
import IGBlueprint.Lib.N68_4FinRev
import IGBlueprint.Lib.N68_3FinAsm
import IGBlueprint.Lib.N49_2FinNst

/-!
# Node 68.4: the corrected statement, the steps, the assembly

`Statement` is the corrected text: the word has a stopped profile, and `jordanFilling` is replaced by the filling with its order,
`stoppedFilling` (68.3) below eight and `highOrder` (44.1) from eight on.

The steps below eight; each `def … : Prop` stands alone. `Mz A b c` is the winding of the past of `b` around the future of `c`.
* `PlainStep`: the plain filling (36.2) has no two intervals which wind around each other.
* `RootStep`: the same inside the rooted fillings (49.2, with `nestedPlain`).
* `FarStep`: the winding is zero for two seeds which are neither in one fused cell nor in one fused cell of the reversed filling.
* `NearStep`: the winding is zero for two seeds in one fused cell.
`HighStep`, for `8 ≤ K`, is proved (`high_ae`). `statement_of`: the statement from `FarStep`, `NearStep`, 68.3, 43.3, 43.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_2Fin (rootFillN)
open IGBlueprint.Lib.N67_2Fin (Rooting)

/-! ### The statement -/

/-- The text of the shared main, over the definitions of the shared main. -/
def Typed : Prop := ∀ (K : ℝ) (w : Word) (G : HGraph) (_hK : 4 < K) (_hG : N51_3Fin.jordanFilling K w G) (U : Window) (a b : Sph) (f : SphereMap)
    (_hb : Bornology.IsBounded (points U)) (_hf : StripChart f (onSphere U) a b),
    ∀ᵐ g ∂w.field K, noRectangleCrossing ((G g).map f) ∧ noCrossingIntervals (G g) f

/-- **68.4, corrected.** -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (G : HGraph) (_hK : 4 < K) (_hw : w.stoppedProfile K) (_hl : K < 8 → N68_3Fin.stoppedFilling K w G)
    (_hh : 8 ≤ K → N44_1Fin.highOrder N43_3Fin.flip K w G) (U : Window) (a b : Sph) (f : SphereMap)
    (_hb : Bornology.IsBounded (points U)) (_hf : StripChart f (onSphere U) a b),
    ∀ᵐ g ∂w.field K, noRectangleCrossing ((G g).map f) ∧ noCrossingIntervals (G g) f

/-! ### The steps -/

/-- **From eight on.** Proved below from 43.3 and 43.4. -/
def HighStep : Prop := ∀ (K : ℝ) (w : Word) (G : HGraph), 8 ≤ K → w.twoEnded K → N44_1Fin.highOrder N43_3Fin.flip K w G →
  ∀ᵐ g ∂w.field K, (G g).trace ⊆ closure half ∧ Nox (crv (G g))

/-- **The plain filling.** -/
def PlainStep : Prop := ∀ K : ℝ, narrow K → ∀ᵐ g ∂Word.bare.field K, Nox (crv (N36_2Fin.plainFill K g))

/-- **The rooted fillings.** The root is the point `1` of the circle; only intervals without the two ends are compared. -/
def RootStep : Prop := ∀ (K : ℝ) (s : Side), narrow K → ∀ᵐ h ∂s.rootLaw K, Nin (crv (rootFillN K s h))

/-- **Two seeds in different cells**, for the filling and for the reversed filling. -/
def FarStep (R : Rooting) : Prop := ∀ (K : ℝ) (w : Word) (z : SeedList), narrow K → w.stoppedProfile K → inHalf z → ∀ᵐ g ∂w.field K,
  let A := N68_3Fin.treeFill R K w g
  ∀ i j, tm A z i < tm A z j → pt (z i) ∉ Fusion.cell (fusedAt K w g (z j)) →
    pt (localCoord exchange (z j)) ∉ Fusion.cell (fusedAt K (w.complement K) (exchangeSigned K g) (localCoord exchange (z i))) →
      Mz A (tm A z i) (tm A z j) = 0

/-- **Two seeds in one cell.** -/
def NearStep (R : Rooting) : Prop := ∀ (K : ℝ) (w : Word) (z : SeedList), narrow K → w.stoppedProfile K → inHalf z → ∀ᵐ g ∂w.field K,
  let A := N68_3Fin.treeFill R K w g
  ∀ i j, tm A z i < tm A z j → pt (z i) ∈ Fusion.cell (fusedAt K w g (z j)) → Mz A (tm A z i) (tm A z j) = 0

/-! ### The assembly -/

theorem highStep (h43 : N43_3Fin.Statement N43_3Fin.flip) (h44 : N43_4Fin.Statement) : HighStep := fun _ _ _ hK hw hG => high_ae h43 h44 hK hw hG

/-- **Below eight**: no winding for the filling of 68.3. -/
theorem tree_ae {R : Rooting} (h68 : N68_3Fin.Statement R) (sF : FarStep R) (sN : NearStep R) {K : ℝ} {w : Word} (hK : narrow K) (hw : w.stoppedProfile K) :
    ∀ᵐ g ∂w.field K, (N68_3Fin.treeFill R K w g).trace ⊆ closure half ∧ Nox (crv (N68_3Fin.treeFill R K w g)) := by
  obtain ⟨z, hz⟩ := N49_2Fin.exists_inHalf
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 (mem_range_self i)
  have ez : (fun i => localCoord exchange (z i)) = fun i => -(z i)⁻¹ := funext fun i => N68_3Fin.exch_point (hzH i)
  have hz' : inHalf fun i => localCoord exchange (z i) := by rw [ez]; exact N48_2Fin.inHalf_inv hz
  have hx : ∀ i, exchange (pt (z i)) = pt (localCoord exchange (z i)) := fun i => by
    rw [N68_3Fin.exch_point (hzH i)]; exact N48_2Fin.exch_pt (N43_5Fin.ne_zero_of_H (hzH i))
  have hw' : (w.complement K).stoppedProfile K := N67_1Fin.compl_stopped (N56_9Fin.twoEnded_of hw)
  obtain ⟨⟨⟨h1, -⟩, -⟩, -, ⟨hm, hl⟩, hrev⟩ := h68 K w hK hw
  obtain ⟨⟨⟨h2, -⟩, -⟩, -⟩ := h68 K _ hK hw'
  have hN := sN K _ _ hK hw' hz'
  have hS := h2.2.2.1
  have hD := h2.2.2.2.2 _ hz'
  rw [← hl] at hN hS hD
  filter_upwards [h1.2.2.1, h1.2.2.2.2 z hz, hrev, sF K w z hK hw hz, sN K w z hK hw hz, ae_of_ae_map hm hN, ae_of_ae_map hm hS, ae_of_ae_map hm hD]
    with g a1 a2 a3 a4 a5 a6 a7 a8
  refine ⟨a1.2.2.2.1.le, nox_seeds a1 a2 fun i j hij => ?_⟩
  by_cases c1 : pt (z i) ∈ Fusion.cell (fusedAt K w g (z j))
  · exact a5 i j hij c1
  by_cases c2 : pt (localCoord exchange (z j)) ∈ Fusion.cell (fusedAt K (w.complement K) (exchangeSigned K g) (localCoord exchange (z i)))
  · obtain ⟨b1, b2⟩ := seeds_rev (B := N68_3Fin.treeFill R K (w.complement K) (exchangeSigned K g)) a1 a7 a2 a8 hx a3 hij
    have b3 := a6 j i b1 c2
    rw [b2] at b3
    exact neg_eq_zero.1 b3
  · exact a4 i j hij c1 c2

/-- **The corrected statement from the steps**, for a choice `R` of the rooted fillings. -/
theorem statement_of {R : Rooting} (h68 : N68_3Fin.Statement R) (sH : HighStep) (sF : FarStep R) (sN : NearStep R) : Statement := by
  intro K w G hK hw hl hh U a b f hb hf
  rcases lt_or_ge K 8 with h8 | h8
  · filter_upwards [tree_ae h68 sF sN ⟨hK, h8⟩ hw, (h68 K w ⟨hK, h8⟩ hw).2.1 G (hl h8)] with g a1 a2
    rw [a2]
    exact both_of a1.1 a1.2 hb hf
  · filter_upwards [sH K w G h8 (N56_9Fin.twoEnded_of hw) (hh h8)] with g a1
    exact both_of a1.1 a1.2 hb hf

/-- **From eight on without open steps.** -/
theorem statement_high (h43 : N43_3Fin.Statement N43_3Fin.flip) (h44 : N43_4Fin.Statement) (K : ℝ) (w : Word) (G : HGraph) (hK : 8 ≤ K) (hw : w.twoEnded K)
    (hG : N44_1Fin.highOrder N43_3Fin.flip K w G) (U : Window) (a b : Sph) (f : SphereMap) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) a b) : ∀ᵐ g ∂w.field K, noRectangleCrossing ((G g).map f) ∧ noCrossingIntervals (G g) f :=
  (high_ae h43 h44 hK hw hG).mono fun _ h => both_of h.1 h.2 hb hf

end IGBlueprint.Lib.N68_4Fin
