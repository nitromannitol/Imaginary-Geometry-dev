import IGBlueprint.Lib.N1_3Boundary
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.S01

/-! The ray visible to the right of the cut starts at the larger of
the old mark and the extreme real visit. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N61_1 StrongMarkov

theorem visit_real {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) {z : ℝ}
    (hz : z ∈ (a.segment t).realTrace) : ∃ u ≤ t, a.η u = (z : ℂ) := by
  change realPt z ∈ (a.segment t).trace at hz
  rw [trace_segment ha ht] at hz
  obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := hz
  exact ⟨u,hu.2,OnePoint.coe_injective he⟩

theorem alive_ray {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t)
    {x : ℝ} (hx : 0 ≤ x) :
    x ≤ rayExtreme (a.segment t) x ∧
    Ioi (rayExtreme (a.segment t) x) = Ioi x ∩ alive a.toDrive.realDriver t := by
  let S := insert x ((a.segment t).realTrace ∩ Ici 0)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ≥0) t) (N2_5.continuous_eta_of_generated ha.1).continuousOn
  have hb : BddAbove S := by
    refine ⟨max x M,?_⟩
    rintro z (rfl | ⟨hz,_⟩)
    · exact le_max_left _ _
    obtain ⟨u,hu,he⟩ := visit_real ha ht hz
    have h := hM u ⟨bot_le,hu⟩
    rw [he,Complex.norm_real,Real.norm_eq_abs] at h
    exact ((le_abs_self _).trans h).trans (le_max_right _ _)
  have hxS : x ∈ S := mem_insert _ _
  have hm := le_csSup hb hxS
  have hw := continuous_realDriver ha
  refine ⟨hm,?_⟩
  ext y
  change sSup S < y ↔ y ∈ Ioi x ∩ alive a.toDrive.realDriver t
  constructor
  · intro hy
    refine ⟨hm.trans_lt hy,?_⟩
    by_contra hd
    have hg : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := ha.2.1 ▸ ha.1.1
    obtain ⟨u,hu,z,hz,he⟩ := InteractingSLE.CfNoReturn.exists_visit_of_isSwallowedBy
      hg ha.2.2.1.1 ha.2.2.2 (hx.trans_lt (hm.trans_lt hy)) (T := t) hd
    apply (hy.trans_le hz).not_ge
    refine le_csSup hb (mem_insert_of_mem _ ⟨?_,(hx.trans hm).trans (hy.le.trans hz)⟩)
    change realPt z ∈ (a.segment t).trace
    rw [trace_segment ha ht]
    exact ⟨z,⟨u,⟨bot_le,hu⟩,he⟩,rfl⟩
  · intro hy
    obtain ⟨l,r,hyr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((isOpen_Ioi.inter (isOpen_alive hw t.coe_nonneg)).mem_nhds hy)
    obtain ⟨w,hlw,hwy⟩ := exists_between hyr.1
    obtain ⟨hxw,hwa⟩ := hsub (show w ∈ Ioo l r from ⟨hlw,hwy.trans hyr.2⟩)
    refine lt_of_le_of_lt (csSup_le ⟨x,hxS⟩ ?_) hwy
    rintro z (rfl | ⟨hz,_⟩)
    · exact le_of_lt hxw
    by_contra! hwz
    have hwp := hx.trans_lt (show x < w from hxw)
    obtain ⟨u,hu,he⟩ := visit_real ha ht hz
    obtain ⟨v,hv,_,_,hdead⟩ := N15_3.first_visit_swallows ha.2.2.1.1 ha.2.2.2
      ha.1 ha.2.1 (hwp.trans hwz) he
    obtain ⟨g,hg⟩ := N2_6.exposed_mono a.toDrive (x := w) (v := t) hwa (hv.trans hu)
    exact hdead.2.2.1 (QuantumZipper.RS.exists_isForwardSol_of_lt hw v.coe_nonneg
      (by rw [realDriver_zero ha]; exact hwp) hwz hg)

end IGBlueprint.Lib.N14_2
