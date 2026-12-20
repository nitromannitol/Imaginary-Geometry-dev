import IGBlueprint.Lib.N5_2PocketTotals
import IGBlueprint.Lib.N5_2EntryAvoid
import IGBlueprint.Lib.N15_3Mirror

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2
open IGBlueprint

/-- A ready word with right total minus two and legal left total has
finite lifetime and therefore its path misses the pole everywhere. -/
theorem ae_noPole_of_right_total {q : ℝ} (hq : 0<q) {w : Word} (hw : w.ready)
    (hR : w.total .right= -2) (hL : -2<w.total .left) : ∀ᵐ c ∂chordal q w,pole∉c.trace := by
  have hne : w.right.length≠0 := by
    intro he
    haveI : IsEmpty (Fin w.right.length) := ⟨fun i=>Nat.not_lt_zero i.val (he ▸ i.isLt)⟩
    change (∑ i : Fin w.right.length,w.ρR i)= -2 at hR
    simp at hR
  let i : Fin w.right.length := ⟨w.right.length-1,by omega⟩
  have hm (j : Fin w.right.length) : j ≤ i := by change j.val ≤ w.right.length-1; omega
  have hi : 0<w.xR i := by
    refine lt_of_le_of_ne (hw.1.2.2.2 i) ?_
    intro he
    have hall (j : Fin w.right.length) : w.xR j=0 := le_antisymm ((hw.1.2.2.1 (hm j)).trans_eq he.symm) (hw.1.2.2.2 j)
    apply hw.2
    right
    change (∑ j ∈ Finset.univ.filter (fun j=>w.xR j=0),w.ρR j)≤ -2
    simp only [hall,Finset.filter_true]
    exact hR.le
  have hlife := ae_finite_life_of_right_total hq hw hi hm hR.le hL
  obtain ⟨e,X,hRun,hLaw⟩ := N2_6.isStageLaw_stageLaw hq hw.1
  have hXm := hRun.1
  have hX : AEMeasurable (Stage.path ∘ X) e.law := by
    have hm := PathMeasurable.aemeasurable_path hq hw.1
    rw [←hLaw.2] at hm
    exact hm.comp_measurable hXm
  have he : chordal q w=e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [←hLaw.2]
    exact AEMeasurable.map_map_of_aemeasurable (by rw [hLaw.2]; exact PathMeasurable.aemeasurable_path hq hw.1) hXm.aemeasurable
  rw [he]
  apply (ae_map_iff hX (N15_3.measurableSet_mem_trace' pole).compl).2
  rw [←hLaw.2] at hlife
  filter_upwards [ae_of_ae_map hXm.aemeasurable hlife,hRun.2.2] with ω hω hg
  exact fun h=>hω.ne (N4_5ZE.life_top_of_pole hg.2 h)

/-- Reflected version of the finite local law. -/
theorem ae_noPole_of_left_total {q : ℝ} (hq : 0<q) {w : Word} (hw : w.ready)
    (hL : w.total .left= -2) (hR : -2<w.total .right) : ∀ᵐ c ∂chordal q w,pole∉c.trace := by
  have hTot (s : Side) : w.swap.total s=w.total s.opp := by
    obtain ⟨r,hr,he⟩ := ((eventually_cum_total w.swap s).and (eventually_cum_total w s.opp)).exists
    rw [←hr,←he,N5_4.cum_swap]
  have hw' : w.swap.ready := N61_1.ready_of (N15_3.ordered_swap hw.1) (fun s=>by
    have he := hw.2
    rw [N5_4.cum_swap]
    cases s with
    | left => change -2<w.cum .right 0; by_contra h; apply he; right; rw [N61_1.sum_filter_right]; exact le_of_not_gt h
    | right => change -2<w.cum .left 0; by_contra h; apply he; left; rw [N61_1.sum_filter_left]; exact le_of_not_gt h)
  have h := ae_noPole_of_right_total hq hw' (by rw [hTot]; exact hL) (by rw [hTot]; exact hR)
  rw [N15_3.chordal_swap hq hw.1] at h
  have he := ae_of_ae_map (N1_1.measurable_cmap N1_1.iso_mirror).aemeasurable h
  filter_upwards [he] with c hc
  intro h
  apply hc
  obtain ⟨r,hr,he⟩ := h
  refine ⟨r,hr,?_⟩
  rw [N1_3.run_cmap,he]
  rfl

end IGBlueprint.Lib.N5_2
