import IGBlueprint.Lib.N78_MyxImg
import IGBlueprint.Lib.N78_MxyTxt
import IGBlueprint.Lib.N78_MxhAes
import IGBlueprint.Lib.N78_MxiGat
import IGBlueprint.Lib.N79_1GwgInv
import IGBlueprint.Lib.N47_4FinTls

/-!
# Node 78.1, `ChamberStep` of `cx_mass`: the arrival of the moving path

`wal_of`: the observed lines and the stub are a wall of the strip. `first_exit`: a path of a trial leaves the region of the observation where its auxiliary ends.
`arr_phys`: the auxiliary of the moving path ends in the gap lens of its seed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myx
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf
open IGBlueprint.Lib.N78_Mxy (lensM)

attribute [-instance] IGBlueprint.curveTopology

theorem closed_tr (c : Curve) : IsClosed c.trace := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed

/-- The two lines of the observation and the stub. -/
def wall (J : AnnularCut) : Set Sph := J.outer.paths.1.trace ∪ J.outer.paths.2.trace ∪ J.stub.trace

theorem zero_mem {J : AnnularCut} (hJ : J.marked) : pt 0 ∈ J.outer.region ∧ pt 0 ∈ (J.outer.paths.1.trace ∪ J.outer.paths.2.trace)ᶜ := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  have h1 := N79_1Gwg.left_outer hJ (w := 0) ⟨le_rfl, hm⟩
  have h2 := connectedComponentIn_nonempty_iff.1 ⟨_, h1⟩
  exact ⟨mem_connectedComponentIn h2, h2⟩

/-- The outer edge is read on the observed lines. -/
theorem outer_tr {J : AnnularCut} (hJ : J.marked) {w : ℂ} (hw : w.re = J.modulus) : J.logPoint w ∈ J.outer.paths.1.trace ∪ J.outer.paths.2.trace := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  have hreg : ∀ w : ℂ, w.re ∈ Ico 0 J.modulus → J.logPoint w ∈ J.outer.region := fun w hw => N79_1Gwg.left_outer hJ hw
  refine by_contra fun hn => N79_1Gwg.outer_off hJ hw ?_
  refine N78_Mym.comp_closed' ⟨pt 0, (zero_mem hJ).2, rfl⟩ ?_ hn
  have h1 : w ∈ closure J.openStrip := by
    show w ∈ closure (Complex.re ⁻¹' Ioo 0 J.modulus)
    rw [Complex.closure_preimage_re, closure_Ioo hm.ne]
    exact ⟨hw ▸ hm.le, hw.le⟩
  have h2 : ContinuousWithinAt J.logPoint J.openStrip w :=
    (N78_LshFin.logPoint_cont J hJ w (show w.re ∈ Icc 0 J.modulus from ⟨hw ▸ hm.le, hw.le⟩)).mono fun z hz => Ioo_subset_Icc_self hz
  exact closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact hreg z ⟨hz.1.le, hz.2⟩) (h2.mem_closure_image h1)

theorem wal_of {J : AnnularCut} (hJ : J.marked) : Wal J (wall J) := by
  refine ⟨((closed_tr _).union (closed_tr _)).union (closed_tr _), subset_union_right, fun w hw => Or.inl (outer_tr hJ hw), fun w hw h => ?_⟩
  · have h1 := N78_LshFin.logPoint_region hJ hw.1 hw.2
    rcases h with h | h
    · exact connectedComponentIn_subset _ _ h1.1 h
    · exact h1.2 (N78_OlfFin.trace_fill J h)

section Base
variable {e : Exp} {δ : Decor} {x : DirectedPair} {γ : Ray × Ray}

theorem region_open (o : OuterObservation) : IsOpen o.region :=
  ((closed_tr _).union (closed_tr _)).isOpen_compl.connectedComponentIn

/-- **The path leaves the region at the end of its auxiliary.** -/
theorem first_exit (hB : Base e x γ) (h0 : pt 0 ∈ (obs e δ x γ).region) (i : Bool) : (pr x i).firstTime (frontier (obs e δ x γ).region) = arrive e x γ i := by
  obtain ⟨h1, h2, -⟩ := N78_Mxi.arr hB i
  have hin := N78_Mxi.inside (δ := δ) hB i
  have hoff := N78_Mxi.after_off (δ := δ) hB i _ ⟨le_rfl, h1.2⟩
  have hc := N17_2Window.continuous_run (pr x i)
  have hst : (pr x i).run 0 = pt 0 := by
    cases i
    · exact hB.1.1
    · exact hB.2.1.1
  have hpos : 0 < arrive e x γ i := h1.1.lt_of_ne fun h => hoff (by rw [← h, hst]; exact h0)
  refine N47_4Fin.firstTime_eq h1 ?_ fun s hs h => ?_
  · rw [(region_open _).frontier_eq]
    refine ⟨closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact hin t ht) (hc.continuousAt.continuousWithinAt.mem_closure_image (s := Ico 0 (arrive e x γ i)) ?_), hoff⟩
    rw [closure_Ico hpos.ne]; exact ⟨hpos.le, le_rfl⟩
  · rw [(region_open _).frontier_eq] at h
    exact h.2 (hin s hs)

/-- The end of an auxiliary is not on the other path. -/
theorem end_off (δ : Decor) (hB : Base e x γ) (i : Bool) : (E3.aux e x γ i).finish ∉ (pr x (!i)).trace := by
  rintro ⟨t, ht, et⟩
  have hin := N78_Mxi.inside (δ := δ) hB (!i)
  have hf := N78_Mxi.finish_off (δ := δ) hB i
  have ha := N78_Mxi.arr hB (!i)
  rcases lt_or_ge t (arrive e x γ (!i)) with h | h
  · exact hf (by rw [← et]; exact hin t ⟨ht.1, h⟩)
  · obtain ⟨-, -, -, -, -, -, h7, -⟩ := hB
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, b13, -, -, b16, -⟩ := h7 i
    exact disjoint_left.1 b16 b13 (by rw [ha.2.2, ← et]; exact Or.inr ⟨t, ⟨h, ht.2⟩, rfl⟩)

end Base

/-! ### The lens of a seed -/

theorem lens_spec {q : Curve} {z : ℂ} (h : Holds q z) : gapLensProp (heldLift q) (liftSeed (heldLift q) z) (lensAtSeed q z) ∧
    Complex.exp (liftSeed (heldLift q) z) = z := by
  obtain ⟨s, h1, h2⟩ := h
  have h3 := Classical.epsilon_spec (p := fun s => Complex.exp s = z ∧ ∃ l, gapLensProp (heldLift q) s l) ⟨s, h1, h2⟩
  exact ⟨Classical.epsilon_spec h3.2, h3.1⟩

theorem seed_phys {q : Curve} {z : ℂ} (h : Holds q z) : pt z ∈ pt '' (lensAtSeed q z).physical := by
  obtain ⟨⟨-, -, h1, -⟩, h2⟩ := lens_spec h
  refine ⟨z, ?_, rfl⟩
  show z ∈ Complex.exp '' _
  exact ⟨_, h1, h2⟩

/-- **The auxiliary of the moving path ends in the lens of its seed.** -/
theorem arr_phys {e : Exp} (δ : Decor) {j : Bool} {x x' : DirectedPair} {γ : Ray × Ray} {M : Curve} {b : Passage} (hB : Base e x' γ) (hq : pr x' j = pr x j)
    (hs : Holds (pr x j) (e.seed (!j))) (hO : orderedLifts (heldLift (pr x j)) b (pr x j, M)) :
    (E3.aux e x' γ (!j)).finish ∈ pt '' (lensM e j x).physical := by
  have hl := (lens_spec hs).1.1
  have hoff := end_off δ hB (!j)
  rw [Bool.not_not, hq] at hoff
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := hB
  obtain ⟨-, -, -, -, b5, -, -, -, b9, -⟩ := h7 (!j)
  have hc : IsPreconnected (E3.aux e x' γ (!j)).trace := isPreconnected_Icc.image _ (N17_2Window.continuous_run _).continuousOn
  refine N78_Mxi.sub_phys hO hl hc (disjoint_left.2 fun p hp hp' => ?_) ⟨pt (e.seed (!j)), ?_, seed_phys hs⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  · by_cases he : p = (E3.aux e x' γ (!j)).finish
    · exact hoff (he ▸ hp')
    · refine disjoint_left.1 b9 ⟨hp, he⟩ ?_
      rw [← hq] at hp'
      cases j
      · exact Or.inl hp'
      · exact Or.inr hp'
  · rw [← b5]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

end IGBlueprint.Lib.N78_Myx
