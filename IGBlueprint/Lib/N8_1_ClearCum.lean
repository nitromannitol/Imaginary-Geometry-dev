import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_WalkShape

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem site_sign8 {s : Side} {w : Word} (hw : w.ordered) {x : ℝ} (hx : x ∈ w.sites s) :
    0 ≤ s.sign * x := by
  obtain ⟨b, hb⟩ := hx
  cases s
  · have hb' : (x, b) ∈ w.left := by simpa [Word.atSide, Side.select] using hb
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb'
    have h1 : (w.left.get i).1 ≤ 0 := hw.2.1 i
    rw [hi] at h1
    simp only [Side.sign]; linarith
  · have hb' : (x, b) ∈ w.right := by simpa [Word.atSide, Side.select] using hb
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb'
    have h1 : 0 ≤ (w.right.get i).1 := hw.2.2.2 i
    rw [hi] at h1
    simpa [Side.sign] using h1

theorem ClearCum {s : Side} {w : Word} (hw : w.ordered) {r : ℝ} (hr : Clear8 s w r) :
    ∃ R : ℝ, r < R ∧ ∀ t ∈ Ioo r R, w.cum s t = w.cum s 0 := by
  have key : ∀ R : ℝ, r < R → (∀ x ∈ w.sites s ∩ s.ray, R ≤ |x|) →
      ∀ t ∈ Ioo r R, w.cum s t = w.cum s 0 := by
    intro R _ hR t ht
    unfold Word.cum
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmem : ((w.atSide s).get i).1 ∈ w.sites s := ⟨((w.atSide s).get i).2, List.get_mem _ i⟩
    have htpos : 0 < t := hr.1.trans ht.1
    by_cases h0 : ((w.atSide s).get i).1 = 0
    · rw [h0, abs_zero, if_pos htpos.le, if_pos le_rfl]
    · have hray : ((w.atSide s).get i).1 ∈ s.ray := by
        refine lt_of_le_of_ne (site_sign8 hw hmem) fun h => h0 ?_
        have hsne : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
        exact (mul_eq_zero.1 h.symm).resolve_left hsne
      have h1 := hR _ ⟨hmem, hray⟩
      rw [if_neg (not_le.2 (ht.2.trans_le h1)), if_neg (not_le.2 (abs_pos.2 h0))]
  by_cases hE : w.sites s ∩ s.ray = ∅
  · exact ⟨r + 1, lt_add_one r, key _ (lt_add_one r) (by rw [hE]; simp)⟩
  · have hne : (abs '' (w.sites s ∩ s.ray)).Nonempty := (nonempty_iff_ne_empty.2 hE).image abs
    have hfin : (abs '' (w.sites s ∩ s.ray)).Finite :=
      ((finite_sites s w).subset inter_subset_left).image abs
    have hlt : r < sInf (abs '' (w.sites s ∩ s.ray)) := by
      obtain ⟨y, hy, he⟩ := hne.csInf_mem hfin
      rw [← he]; exact hr.2 y hy
    exact ⟨_, hlt, key _ hlt fun x hx => csInf_le hfin.bddBelow ⟨x, hx, rfl⟩⟩

end IGBlueprint.Lib.N8_1StageAlign
