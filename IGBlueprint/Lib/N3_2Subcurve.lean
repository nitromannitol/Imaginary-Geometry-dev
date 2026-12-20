import IGBlueprint.Lib.N3_2Arc
import IGBlueprint.Lib.N3_2PasteRaw
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N15_1Simple

/-! Recover a component arc by its two endpoints in the finished path. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2
open N7_1C

theorem between_simple {l z : Curve} (hl : l.Simple) (hz : z.Simple)
    (hs : z.trace ⊆ l.trace) (ho : l.precedes z.start z.finish) :
    l.between z.start z.finish = z := by
  let a := l.firstTime {z.start}
  let b := l.firstTime {z.finish}
  obtain ⟨ha,ea⟩ := N17_2Step.firstTime_spec ho.1
  obtain ⟨hb,eb⟩ := N17_2Step.firstTime_spec ho.2.1
  have hab : a < b := ho.2.2.lt_of_ne fun e =>
    zero_ne_one (hz (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (ea.symm.trans ((congrArg l.run e).trans eb)))
  let w := l.part a b
  have hw : w.Simple := N4_5B.simple_part hl ha.1 hab hb.2
  have hsub : w.trace ⊆ l.trace := by
    rw [show w = l.part a b from rfl,N15_1.trace_part l ha.1 hab.le hb.2]
    exact image_mono (Icc_subset_Icc ha.1 hb.2)
  have h0 : w.rep 0 = z.rep 0 := by
    unfold w
    rw [rep_zero,rep_zero]
    change (l.part a b).start = z.start
    rw [N1_1J.part_start]
    exact ea
  have h1 : w.rep 1 = z.rep 1 := by
    unfold w
    rw [rep_one,rep_one]
    change (l.part a b).finish = z.finish
    rw [N1_1J.part_finish]
    exact eb
  have h := subarc_unique (injective_rep hw) (injective_rep hz) (injective_rep hl)
    (by rw [← trace_eq_range,← trace_eq_range];exact hsub)
    (by rw [← trace_eq_range,← trace_eq_range];exact hs) h0 h1
  have e := ofRaw_eq_of_range (injective_rep hw) (injective_rep hz) h h0 h1
  rwa [N17_2Chart.ofRaw_rep,N17_2Chart.ofRaw_rep] at e

variable {c : Curve} (hc : Free c) {Y : Disks c → Curve} (hY : ∀ i, Piece c i (Y i))
  {p : Pocket}

include hY in
theorem in_pasted (hp : p.ofChord c) (hs : p.side = .left) :
    (Y (diskOf hp hs)).trace = pasteRun hc Y '' Icc p.first p.last := by
  rw [image_congr (paste_closed hc hY hp hs),image_comp,(time_bij hp).image_eq]
  rfl

theorem ends_pasted (hp : p.ofChord c) (hs : p.side = .left) :
    p.entry = pasteRun hc Y p.first ∧ p.exit = pasteRun hc Y p.last := by
  obtain ⟨ha,hb⟩ := left_contacts hp hs
  rw [paste_contact hc ha,paste_contact hc hb]
  exact hp.2.2.2.2.1.1.2

theorem between_pasted (hp : p.ofChord c) (hs : p.side = .left) :
    (pastedPath hc hY).between p.entry p.exit = Y (diskOf hp hs) := by
  let i := diskOf hp hs
  obtain ⟨ha,hb⟩ := left_contacts hp hs
  obtain ⟨hf,hl⟩ := times_of_dom hc (rep_info i).1 hp (rep_info i).2.2
  have h := hY i
  obtain ⟨he,hx⟩ := ends_pasted (Y := Y) hc hp hs
  have he' : p.entry = (Y i).start := by
    rw [he,paste_contact hc ha,h.2.1,hf]
  have hx' : p.exit = (Y i).finish := by
    rw [hx,paste_contact hc hb,h.2.2.1,hl]
  rw [he',hx']
  apply between_simple (pasted_simple hc hY) h.1
  · rw [in_pasted hc hY hp hs,pasted_trace]
    exact image_mono (Icc_subset_Icc hp.1 hp.2.2.1)
  · rw [← he',← hx',he,hx]
    exact pasted_precedes hc hY ha.1 hb.1 hp.2.1.le

end IGBlueprint.Lib.N3_2
