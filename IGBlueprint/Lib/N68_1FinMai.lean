import IGBlueprint.Lib.N68_1FinPri
import IGBlueprint.Lib.N67_1Fin
import IGBlueprint.Lib.N65_4Fin

/-!
# Node 68.1: the outer banks (`gd_ae`)

`Inps`: the inputs. `old_place`: a designated visit of a bank is a point of the path before the fusion. The new part of the bank visits the real line of
the parent only on the later sheets (65.2). `gd_ae`: the record `Gd` holds almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (wp lc)
open IGBlueprint.Fusion (joined old rootedArm beforeFoot newPart retained genuineSheets)
open IGBlueprint.Lib.N65_2Fin (upp)
open IGBlueprint.Lib.N65_3Fin (new_trk fits rest root_arm orient_orient)
open IGBlueprint.Lib.N67_2Fin (lap_wp)

/-- The open inputs of 68.1. -/
structure Inps : Prop where
  h35 : Open35_3
  h47 : N47_2Fin.Statement
  h50 : N57_2Fin.Used50_2
  h63 : N63_7Fin.Goal
  h25 : N43_2Fin.R25.Repaired25_6
  h651 : N65_1Fin.Strong
  h653 : N65_3Fin.Statement

namespace Inps

variable (I : Inps)
include I

theorem inp : N66_3Fin.Inp := ⟨I.h35, I.h47, I.h50, I.h63⟩
theorem ride : N65_4Fin.RideStep := N65_4Fin.rideStep I.inp I.h651 I.h653
theorem stem : N65_4Fin.StemStep := N65_4Fin.stemStep_of I.inp I.ride
theorem lapRule : N67_1Fin.LapRule' := N65_4Fin.lapRule'_of I.inp I.h651
theorem h67 : N56_9Fin.Open67_1 := N67_1Fin.n67_1_of I.h35 I.h47 I.h50 I.h63 I.h25 I.ride I.lapRule
theorem h66 : N56_9Fin.Used66_3 := N66_3Fin.used66_3_of I.h35 I.h47 I.h50 I.h63 I.stem (N65_4Fin.measStep_of I.inp)
theorem h652 : N65_2Fin.Statement := N65_2Fin.n65_2_of I.h35 I.h47 N59_1Fin.n59_1 I.inp.h64 (N65_1Fin.open65_1_of_strong I.h651)

end Inps

variable {d : Fusion} {α : ℝ} {s : Side}

/-- A point of the old path is at some time not after the fusion. -/
theorem old_time {x : ℂ} (hg : N65_2Fin.Good d) (hF : N60_4Fin.Fused d) (hx : wp x ∈ (old d).trace) : ∃ t ≤ Fusion.time d, lc (Fusion.r d) t = x := by
  obtain ⟨τ, h1, h2⟩ := N65_2Fin.arc_spots hg hF le_rfl hx
  rw [N65_2Fin.spot_wp] at h2
  refine ⟨τ, h1, ?_⟩
  unfold lc
  rw [← hg.start']; exact (N57_2Fin.wp_inj h2).symm

theorem rest_old (h : N64_6Fin.Base d) (e : Side) : (rest d e).trace ⊆ (old d).trace := by
  obtain ⟨m, r, hp⟩ := N64_6Fin.exists_pts h
  cases e with
  | left => exact h.old_sub _
  | right => exact (N64_6Fin.Pts.ret_old h hp).trans (h.old_sub _)

/-- **A designated visit is a point of the old path.** -/
theorem old_place (hu : d.u ∈ H) (h : N64_6Fin.Base d) (hg : N65_2Fin.Good d) (hF' : N60_4Fin.Fused d) (hR : N65_3Fin.Rooted d) (hf : N65_2Fin.footRecord d) (hS : genuineSheets d)
    (hx : wp α ∈ (joined d s).trace) (hα : Des s α) {y : ℝ} (hy : coverIn d.u (wp α) = realPt y) (hy0 : y ≠ 0) :
    ∃ t ≤ Fusion.time d, lc (Fusion.r d) t = α := by
  refine old_time hg hF' ?_
  set e := (Fusion.side d).orient s with he
  have hgl : N65_3Fin.glue d := h.glue
  have hF := fits hu hgl hR e
  obtain ⟨χ, hχ, -⟩ := new_trk hgl hR e
  obtain ⟨r1, r2, r3, r4⟩ := root_arm hR e
  rw [N65_4Fin.joined_eq, N7_3Fin.trace_join (hF.fin.trans hF.start.symm)] at hx
  rcases hx with hx | hx
  swap
  · exact rest_old h e hx
  obtain ⟨t, ht, e1⟩ := hx
  obtain ⟨r, hr, rfl⟩ := hχ.surj ht
  rcases hr.2.eq_or_lt with e2 | hlt
  · refine rest_old h e ?_
    rw [← e1, e2, hχ.right, show (newPart d e).run 1 = (rest d e).start from hF.fin.trans hF.start.symm]
    exact ⟨0, N47_2Fin.mem0, rfl⟩
  exfalso
  rw [hχ.run r hr] at e1
  have hwp0 : wp α ≠ pt 0 := N57_2Fin.wp_ne _
  have hout : coverOut d.u (upp d ((rootedArm d e).run r)) = realPt (-y⁻¹) := by
    rw [e1]
    show exchange (coverIn d.u (wp α)) = _
    rw [hy]; exact N47_2Fin.exch_real hy0
  have hrI : r ∈ unitInterval := hχ.inI hr
  have h0 : 0 < r := hr.1.lt_of_ne fun e0 => hwp0 (by
    rw [← e1, ← e0, show (rootedArm d e).run 0 = pt 0 from r2]; exact N65_3Fin.upp_zero hgl)
  have hlap : r ∈ (rootedArm d e).lapContacts := by
    refine ⟨⟨h0, hlt.trans_le (hχ.hv.2)⟩, ?_⟩
    rw [N17_2Far.isOpen_half.frontier_eq]
    refine ⟨r4 ⟨r, hrI, rfl⟩, fun hh => ?_⟩
    have h1 : wp α ∈ half := by
      rw [← e1]
      exact (N65_3Fin.emb hgl).2.2.2.2.2.1 ((N63_6Fin.toRight_half _ _).2 hh)
    have h2 : coverIn d.u (wp α) ∈ half := by
      obtain ⟨p, hp, e⟩ := N57_2Fin.cov_disc d.u h1
      show diskToHalf d.u (coverDisk d.u (wp α)) ∈ half
      rw [← e]; exact N49_3Fin.toH_mem_half hu hp
    rw [hy] at h2
    exact lt_irrefl _ (N57_2Fin.pt_half.1 h2)
  obtain ⟨-, h2⟩ := hS.2 e
  obtain ⟨-, -, h3, h4, -⟩ := h2 r ⟨⟨hlap, hlt⟩, ⟨_, hout.symm⟩⟩
  have h5 := ((hf.2.2.2.2.2.2.2.1 e).2 r ⟨hlap, hlt⟩).1
  rw [show d.up ((rootedArm d e).run r) = _ from e1, lap_wp] at h4
  have h6 : (0 : ℝ) ≤ ⌊(rootedArm d e).number r⌋ := by exact_mod_cast Int.floor_nonneg.2 h5.le
  have h7 : |α / (2 * π)| < 1 := by
    have h8 : |α| < 2 * π := by
      unfold Des at hα
      cases s <;> simp only [Side.opp, Side.sign, mem_Ioo] at hα <;> rw [abs_lt] <;> constructor <;> linarith [hα.1, hα.2, Real.pi_pos]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    exact (div_lt_one (by positivity)).2 h8
  rw [h4] at h7
  rw [abs_lt] at h7
  revert h3 h7
  cases Fusion.side d <;> simp only [Side.sign, mem_Ioo] <;> intro h3 h7 <;> linarith [h3.1, h3.2, h7.1, h7.2]

/-- **The outer banks.** -/
theorem gd_ae (I : Inps) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.stoppedProfile K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, Gd K w u g := by
  have hw2 : w.twoEnded K := N56_9Fin.twoEnded_of hw
  have hb := N51_3Fin.two_branching hK.1 hw2
  obtain ⟨C, hC, -⟩ := N59_1Fin.exists_loaded (N47_2Fin.dual_flowing hK.1).1
  obtain ⟨z, hz⟩ := N60_1Fin.exists_dense
  filter_upwards [I.inp.banks_ae hK hb hu, (I.h67 K w u hK hw hu).2.2, I.inp.fact_ae hK hb hu, N67_1Fin.lift_miss I.h35 hK hw2 hu,
    N67_1Fin.sheet_ae I.inp I.stem I.ride I.lapRule I.h25 hC hK hw2 hu hz, N65_4Fin.rooted_ae I.inp K w u hK hb hu, I.inp.h64 K w u hK hb hu,
    I.h652 K w u hK hb hu] with g g1 g2 g3 g4 g5 g6 g7 g8
  have ex : ∀ {x : Sph} {y : ℝ}, y ≠ 0 → coverIn u x = realPt y → coverOut u x = realPt (-y⁻¹) := fun hy e => by
    show exchange (coverIn u _) = _
    rw [e]; exact N47_2Fin.exch_real hy
  refine ⟨g1.1, ?_, fun s t ht α e hα => ?_, fun s t ht ⟨a, ha, hh⟩ y hy e hm => ?_, g3.2.1.inner, fun x hx e => g4 x hx ?_⟩
  · exact g2.1
  · rintro ⟨y, hy, hy'⟩
    refine old_place hu g3.1 g3.2.1 g3.2.2.fused g6 g7 g8 (s := s) ?_ hα hy' ?_
    · rw [← e, g1.2]; exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    · rintro rfl
      unfold Side.ray at hy
      cases s <;> simp only [Side.opp, Side.sign, mem_ofPred_eq] at hy <;> linarith
  · refine (g5 s).2.unmarked ht ha hh (ex hy e) (neg_ne_zero.2 (inv_ne_zero hy)) ((N67_1Fin.outer_changes (neg_ne_zero.2 (inv_ne_zero hy))).2 ?_)
    rwa [inv_neg, neg_neg, inv_inv]
  · show exchange (coverIn u x) = _
    rw [e]; exact N17_2Ends.exchange_pole

end IGBlueprint.Lib.N68_1Fin
