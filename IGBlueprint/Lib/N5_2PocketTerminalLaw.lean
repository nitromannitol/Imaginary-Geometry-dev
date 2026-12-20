import IGBlueprint.Lib.N5_2PocketTerminal
import IGBlueprint.Lib.N2_5NoDefect
import IGBlueprint.Lib.N2_5Every
import IGBlueprint.Lib.N4_5FrozenObserve

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Finset
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N5_2
open IGBlueprint
open IGBlueprint.Lib.N2_6 IGBlueprint.Lib.N2_7Life

/-- The outermost illegal mark is swallowed at the actual finite terminal
clock, almost surely under the stage law. -/
theorem ae_terminal_swallows_right {q : ℝ} (hq : 0<q) {w : Word} (hw : w.ready)
    {i : Fin w.right.length} (hi : 0<w.xR i) (hm : ∀ j : Fin w.right.length,j ≤ i)
    (hR : w.total .right ≤ -2) (hprev : w.nearerLegal .right (w.xR i))
    (hL : ∀ r,0 ≤ r → -2<w.cum .left r) (hLt : -2<w.total .left) :
    ∀ᵐ a ∂stageLaw q w,a.life<⊤ ∧ a.toDrive.swallows (w.xR i) a.life.toNNReal := by
  have hf := ae_finite_life_of_right_total hq hw hi hm hR hLt
  obtain ⟨e,X,hRun,hLaw⟩ := isStageLaw_stageLaw hq hw.1
  have hM : MeasurableSet {a : Stage | sigR (w.xR i) a.W=a.life} :=
    measurableSet_eq_fun ((measurable_sigR _).comp N2_7Life.measurable_W) N2_7Life.measurable_life
  have he : ∀ᵐ a ∂stageLaw q w,sigR (w.xR i) a.W=a.life := by
    rw [←hLaw.2] at hf ⊢
    apply (ae_map_iff hRun.1.aemeasurable hM).2
    obtain ⟨hXm,⟨F,B,hP,hE⟩,hgen⟩ := hRun
    filter_upwards [ae_of_ae_map hXm.aemeasurable hf,hgen,hE.2.2.2.2] with ω hfin hg hp
    have hs := terminal_swallows_right hw hi hm hR hprev hL hp hg.1 hfin
    have hsig := (swallows_iff_sigR (X ω).toDrive hg.1.1 hp.isForcePath.w_zero hi _).1 hs
    exact hsig.2.2.trans (ENNReal.coe_toNNReal hfin.ne)
  have hreg : ∀ᵐ a ∂stageLaw q w,a.toDrive.frozen w ∧ a.W 0=0 ∧ a.life≠0 := by
    rw [←hLaw.2]
    apply (ae_map_iff hRun.1.aemeasurable ?_).2
    · obtain ⟨hXm,⟨F,B,hP,hE⟩,hgen⟩ := hRun
      filter_upwards [hgen,hE.2.2.2.2] with ω hg hp
      exact ⟨hg.1,hp.isForcePath.w_zero,fun h=>hw.2 (hp.isForcePath.threshold_of_eq_zero h)⟩
    · exact (IGBlueprint.Lib.N2_3.measurable_toDrive (IGBlueprint.Lib.N4_5FrozenObserve.measurableSet_frozen w)).inter
        ((measurableSet_eq_fun ((measurable_pi_apply 0).comp N2_7Life.measurable_W) measurable_const).inter
        (measurableSet_eq_fun N2_7Life.measurable_life measurable_const).compl)
  filter_upwards [hf,he,hreg] with a hfin hs hr
  refine ⟨hfin,(swallows_iff_sigR a.toDrive hr.1.1 hr.2.1 hi _).2 ⟨?_,?_,?_⟩⟩
  · exact (ENNReal.toNNReal_pos hr.2.2 hfin.ne).ne'
  · exact (ENNReal.coe_toNNReal hfin.ne).le
  · exact hs.trans (ENNReal.coe_toNNReal hfin.ne).symm

/-- At exactly minus two the endpoint cannot be the last marked site;
for a flowing parameter it is a real point strictly beyond that site. -/
theorem ae_terminal_beyond_right {q : ℝ} (hq : flowing q) {w : Word} (hw : w.ready)
    {i : Fin w.right.length} (hi : 0<w.xR i) (hm : ∀ j : Fin w.right.length,j ≤ i)
    (hR : w.total .right= -2) (hprev : w.nearerLegal .right (w.xR i))
    (hL : ∀ r,0 ≤ r → -2<w.cum .left r) (hLt : -2<w.total .left) :
    ∀ᵐ a ∂stageLaw q w,a.life<⊤ ∧ (a.η a.life.toNNReal).im=0 ∧
      w.xR i<(a.η a.life.toNNReal).re := by
  have hcum : w.cum .right |w.xR i|=w.total .right := by
    unfold Word.cum Word.total
    apply Finset.sum_congr rfl
    intro j _
    change (if |w.xR j| ≤ |w.xR i| then w.ρR j else 0)=w.ρR j
    rw [abs_of_nonneg (hw.1.2.2.2 j),abs_of_pos hi,if_pos (hw.1.2.2.1 (hm j))]
  have hs := N2_5.n2_5_of_noDefect N2_5.seedNoDefect q w .right (w.xR i) hq.1 hw.1
    (mem_sites_right.2 ⟨i,rfl⟩) (by simpa [Side.ray,Side.sign] using hi) hprev
    (by rw [hcum,hR]; unfold crit; linarith [hq.2])
  have hq' : ordinary q := ⟨hq.1,hq.2.le⟩
  have ht := N2_8Four.n2_8_of_transfer q w hq' hw (N2_8Transfer.simpleTransfer hq' hw)
  filter_upwards [ae_terminal_swallows_right hq.1 hw hi hm hR.le hprev hL hLt,hs,ht] with a ha hn hr
  obtain ⟨hrec,hbound⟩ := hr.2.2 .right (w.xR i) (by simpa [Side.ray,Side.sign] using hi) _ ha.2
  have hpos : 0<(a.η a.life.toNNReal).re := by simpa [N2_8.NewRecord,Side.ray,Side.sign] using hrec.2.1
  rw [abs_of_pos hi,abs_of_pos hpos] at hbound
  refine ⟨ha.1,hrec.1,lt_of_le_of_ne hbound ?_⟩
  intro he
  apply hn _ ha.2
  apply Complex.ext
  · simpa using he.symm
  · simpa using hrec.1

end IGBlueprint.Lib.N5_2
