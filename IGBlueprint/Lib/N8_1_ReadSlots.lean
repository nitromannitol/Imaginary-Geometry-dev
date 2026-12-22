import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_SlotPick
import IGBlueprint.Lib.N7_3GeomBase
import IGBlueprint.Lib.N7_3Geometry

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem ReadSlots {P : Pass} (hp : P.good) {m : ℕ} {b : Fin m → ℝ} {L : Fin (m+1) → ℝ}
    (hm : StrictMono b) (hb : ∀ j, 0 < b j)
    (he : ∀ r : ℝ, 0 < r → ∀ i, Slot8 b i r → P.exposed r = L i) :
    P.remaining = coWall8 b L := by
  obtain ⟨hvalid, hdiff, -, -⟩ := coalesceSteps_spec b L hm hb
  have hdesc : P.describes P.remaining := hp.2.2.2.2.2.2.1
  have hpos : ∀ n, P.remaining.val (posRat n) = (coWall8 b L).val (posRat n) := by
    intro n
    set r0 := posRat n with hr0
    have hr0pos : 0 < r0 := posRat_pos n
    obtain ⟨δ, hδ, hright⟩ := exposed_eventually_right_eq_remaining hp hr0pos
    symm
    refine wall_val_eq_of_right_const (coWall8 b L) ?_
    have h1 : ∀ᶠ r in 𝓝[>] r0, r ∈ Ioo r0 (r0 + δ) :=
      Ioo_mem_nhdsGT (lt_add_of_pos_right r0 hδ)
    have h2 : ∀ᶠ r in 𝓝[>] r0, ∀ j, r ≠ b j := by
      rw [eventually_all]
      intro j
      by_cases h : r0 < b j
      · filter_upwards [Ioo_mem_nhdsGT h] with r hr using hr.2.ne
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact ((not_lt.1 h).trans_lt hr).ne'
    filter_upwards [h1, h2] with r hr hne _
    have hrpos : 0 < r := hr0pos.trans hr.1
    obtain ⟨i, hslot, hval⟩ := SlotPick hm hne hrpos hb L
    rw [hval, ← he r hrpos i hslot]
    exact hright r hr
  obtain ⟨-, hg⟩ := exists_decodeWall.choose_spec
  have h1 := hg P.remaining hdesc.1 hdesc.2.1
  have h2 := hg (coWall8 b L) hvalid hdiff
  rw [← h1, ← h2]
  exact congrArg _ (funext hpos)

end IGBlueprint.Lib.N8_1StageAlign
