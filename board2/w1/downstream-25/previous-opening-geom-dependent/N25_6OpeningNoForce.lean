import IGBlueprint.Lib.N25_6TerminalCorridorGeometry
import IGBlueprint.Lib.N24_1OpeningGeom
import IGBlueprint.Lib.N5_4ReferenceHeights
import IGBlueprint.Lib.N29_2Opening

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper N24_1

/-- A separated disk mark has a legal unforced opening whose base
word has ordinary launch heights on a genuine real interval. -/
theorem separated_opening_unforced {o : Opening} (hv : o.valid)
    (hgap : ∀ i,o.a.gap i∈Ioo 0 fullTurn) :
    o.word.ready∧(∀ s,o.word.cum s 0=0)∧
      ∀ k:ℝ,∃ ε>0,∀ t∈Ioo (-ε) ε,t≠0→
        t∉o.word.marks∧o.word.heights k t=if t<0 then -lam k else lam k := by
  have hz : 0<o.z.im:=by linarith [hv.2.1,hv.2.2.1]
  have hpiv := (N24_1.opening_pivot_spec o hz).1
  obtain ⟨hMonoR,hMonoL⟩:=strictMonoOn_cot_neg o hz
  have hzero:=location_zero_val o hz
  have hzero' : o.z.re+o.z.im*Real.cot ((o.pivot-fullTurn)/2)=0 := by
    rw [show (o.pivot-fullTurn)/2=o.pivot/2-π by unfold fullTurn;ring,cot_sub_pi_local]
    exact hzero
  have hloc (i:o.a.Idx) : o.location i≠0 := by
    have hg:=hgap i
    rw [location_eq_cot o hz i (Ioo_subset_Icc_self hg) (gap_ne_pivot_of_valid hv i)]
    rcases lt_or_gt_of_ne (gap_ne_pivot_of_valid hv i) with h|h
    · have hh:=hMonoR ⟨le_rfl,hpiv.1⟩ ⟨hg.1.le,h⟩ hg.1
      rw [sub_zero,hzero] at hh
      exact hh.ne'
    · have hh:=hMonoL ⟨h,hg.2.le⟩ ⟨hpiv.2,le_rfl⟩ hg.2
      rw [hzero'] at hh
      exact hh.ne
  have hw := (opening_word_legal hv).1
  obtain ⟨hready,hcum⟩:=N4_6.ready_of_away hw (fun s p hp=>by
    cases s
    · change p∈o.word.left at hp
      unfold Opening.word at hp
      obtain ⟨i,hi,rfl⟩:=List.mem_map.1 hp
      exact hloc i
    · change p∈o.word.right at hp
      unfold Opening.word at hp
      obtain ⟨i,hi,rfl⟩:=List.mem_map.1 hp
      exact hloc i)
  exact ⟨hready,hcum,fun k=>N5_4.unforced_heights_near_zero hw hcum k⟩

end IGBlueprint.Lib.N25_6
