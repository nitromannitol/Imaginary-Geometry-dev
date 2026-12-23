import IGBlueprint.Lib.N80_3FinFolRed
import IGBlueprint.Lib.N80_3FinCfd
import IGBlueprint.Lib.N80_3FinColAsm
import IGBlueprint.Lib.N79_1PosFrmBox

/-!
# Node 80.3, `FollowStep`: the ring inside the collar of the other group

`exists_level`: the points of the strip over the ring stay below a level `x₀` smaller than the modulus. `collar_maps`: the ring is read inside
their collar `{0 < re < x'}` when `x'` is above `x₀`. `field_read`: if the field of the cut has there the reading of the disk field `φ`, then
our reading in the ring is the restriction of `φ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Fol

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_2 (strip)
open Clk Edg Cfd
open Col (Wide hole)

variable {I : AnnularCut} {e : PlaneRay} {p : PairParameters} {x : ℝ}

theorem mem_ring {z : ℂ} (hz : z ∈ points Col.collar) : hole < ‖z‖ ∧ ‖z‖ < 1 := by
  have h : points Col.collar = ring hole := points_ringW hole
  rw [h] at hz; exact hz

/-- Every point of the ring comes from the strip. -/
theorem ring_strip (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (hw : Wide I e) {z : ℂ} (h : hole ≤ ‖z‖) (h1 : ‖z‖ < 1) :
    ∃ w ∈ strip I.modulus, armDisk I e w = z :=
  gq_inv hI he hst h1 (hw z (by linarith [hole_pos]) h1)

theorem exists_level (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (hw : Wide I e) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < I.modulus ∧ ∀ w ∈ strip I.modulus, hole ≤ ‖armDisk I e w‖ → w.re ≤ x₀ := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨-, -, -, -, -, -, hr, -⟩ := QLines.ref_strip hI (tipRead hI)
  obtain ⟨r, hr1, hr⟩ := hr (I.modulus / 2) (by linarith)
  have hK : IsCompact {z : ℂ | hole ≤ ‖z‖ ∧ ‖z‖ ≤ r} :=
    (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun z hz => mem_closedBall_zero_iff.2 hz.2
  obtain ⟨ε, hε, h⟩ := N79_1Pos.Frm.compact_edge (arm_cover hI he hst) hK fun z hz => by
    obtain ⟨w, h1, h2⟩ := ring_strip hI he hst hw hz.1 (hz.2.trans_lt hr1)
    exact ⟨w, h1, h2⟩
  refine ⟨max (I.modulus / 2) (I.modulus - ε), lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith), fun w hw' hh => ?_⟩
  rcases le_total w.re (I.modulus / 2) with h1 | h1
  · exact h1.trans (le_max_left _ _)
  · have h2 := hr w hw' h1
    rw [stub_arm hI he hst hw'] at h2
    exact (h w hw' ⟨hh, h2⟩).2.le.trans (le_max_right _ _)

section
variable (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (hw : Wide I e)
include hI he hst hw

/-- What the section takes over a point of the ring. -/
theorem ring_point {z : ℂ} (hz : z ∈ points Col.collar) : Col.stripPoint I e z ∈ strip I.modulus ∧ armDisk I e (Col.stripPoint I e z) = z ∧
    localCoord (e.inv I.time) z = Pl I (Col.stripPoint I e z) := by
  obtain ⟨h1, h2⟩ := mem_ring hz
  obtain ⟨w, hw', rfl⟩ := ring_strip hI he hst hw h1.le h2
  obtain ⟨h3, h4, h5⟩ := strip_spec hI he hst hw'
  refine ⟨h3, ?_, h5.trans h4.symm⟩
  show gq e I.time (Pl I _) = gq e I.time (Pl I w)
  rw [h4]

theorem inv_dif : DifferentiableOn ℂ (localCoord (e.inv I.time)) (points Col.collar) := fun z hz => by
  obtain ⟨h1, h2, -⟩ := ring_point hI he hst hw hz
  have h3 := gq_spec he _ (Pl_ext hI he hst h1)
  refine ((rec_disk he I.time).1.1.2.2.2.2 _ (N77_4Cht.mem_disc.2 (mem_ball_zero_iff.2 (mem_ring hz).2)) ?_).differentiableWithinAt
  rw [← h2]
  show e.inv I.time (pt (gq e I.time (Pl I (Col.stripPoint I e z)))) ≠ pole
  rw [h3.2.1]; exact OnePoint.coe_ne_infty _

theorem inv_inj : InjOn (localCoord (e.inv I.time)) (points Col.collar) := fun z hz z' hz' h => by
  obtain ⟨-, h2, h3⟩ := ring_point hI he hst hw hz
  obtain ⟨-, h2', h3'⟩ := ring_point hI he hst hw hz'
  rw [← h2, ← h2']
  show gq e I.time (Pl I _) = gq e I.time (Pl I _)
  rw [← h3, ← h3', h]

theorem collar_maps {x₀ x' : ℝ} (hx : x₀ < x') (h : ∀ w ∈ strip I.modulus, hole ≤ ‖armDisk I e w‖ → w.re ≤ x₀) :
    MapsTo (localCoord (e.inv I.time)) (points Col.collar) (points (QLines.collar I x')) := by
  have ho : IsOpen (localCoord (e.inv I.time) '' points Col.collar) :=
    QuantumZipper.CA.isOpen_image_of_injOn' Col.collar.isOpen (inv_dif hI he hst hw) (inv_inj hI he hst hw)
  have hs : localCoord (e.inv I.time) '' points Col.collar ⊆ pt ⁻¹' (I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'}) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, h3⟩ := ring_point hI he hst hw hz
    refine ⟨Col.stripPoint I e z, ⟨h1.1, (h _ h1 ?_).trans_lt hx⟩, ?_⟩
    · rw [h2]; exact (mem_ring hz).1.le
    · rw [h3, (pt_Pl hI h1).1]
  exact fun z hz => interior_maximal hs ho (mem_image_of_mem _ hz)

/-- **Our reading of the field in the ring** is the restriction of the disk field. -/
theorem field_read (hp : p.good) (hs : I.separated) {x₀ x' : ℝ} (hx : x₀ < x') (hx' : x' ∈ Ioo 0 I.modulus)
    (h : ∀ w ∈ strip I.modulus, hole ≤ ‖armDisk I e w‖ → w.re ≤ x₀) (hle : QLines.collar I x' ≤ I.window) {k : Fld I.window} {φ : DiskField}
    (hk : restrictField (QLines.collar I x') k = QLines.toCollar p I x' φ) : Col.collarRead p I e k = restrictField Col.collar φ := by
  have hf := inv_dif hI he hst hw
  have hfi := inv_inj hI he hst hw
  have hfm := collar_maps hI he hst hw hx h
  obtain ⟨hd, hdi, hdm, hsc⟩ := QLines.ref_chart p I hp hI hs (tipRead hI) x' hx'
  have key : ∀ z ∈ points Col.collar, QLines.diskShift p I (localCoord (e.inv I.time) z) + Col.corr p I e (Col.stripPoint I e z) = 0 ∧
      QLines.diskPoint I (localCoord (e.inv I.time) z) = z := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := ring_point hI he hst hw hz
    have h4 := shift_eq hp hI he hst h1
    rw [h3]
    exact ⟨h4.1, h4.2.trans h2⟩
  have hb : ContinuousOn (fun z => Col.corr p I e (Col.stripPoint I e z)) (points Col.collar) :=
    (hsc.comp hf.continuousOn hfm).neg.congr fun z hz => by
      show _ = -QLines.diskShift p I (localCoord (e.inv I.time) z)
      linarith [(key z hz).1]
  have h1 : pullAdd Col.collar (localCoord (e.inv I.time)) (fun z => Col.corr p I e (Col.stripPoint I e z)) (restrictField (QLines.collar I x') k) =
      Col.collarRead p I e k := by
    rw [← N27_3Fin.pullAdd_self hle k, N4_6FieldCompose.pullAdd_comp (f := fun z : ℂ => z) (a := fun _ => 0) differentiableOn_id
      (fun _ _ _ _ h => h) (fun z hz => hle hz) continuousOn_const hf hfi hfm hb k]
    exact N14_1.pullAdd_congrOn (fun z _ => rfl) (fun z _ => zero_add _) k
  rw [← h1, hk]
  unfold QLines.toCollar
  rw [N4_6FieldCompose.pullAdd_comp hd hdi hdm hsc hf hfi hfm hb φ]
  exact (N14_1.pullAdd_congrOn (fun z hz => (key z hz).2) (fun z hz => (key z hz).1) φ).trans (N27_3Fin.pullAdd_self Col.collar_le φ)

end

end IGBlueprint.Lib.N80_3Fin.Fol
