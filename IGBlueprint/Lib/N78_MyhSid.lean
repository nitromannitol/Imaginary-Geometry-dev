import IGBlueprint.Lib.N78_MyhPth
import IGBlueprint.Lib.N78_MyhRun
import IGBlueprint.Lib.N78_MyhLev
import IGBlueprint.Lib.N78_MyfSet
import IGBlueprint.Lib.N78_MyiCel

/-!
# Node 78.1, `MoveSideStep`: the side of the moving path in one chamber

`side_lim`: let `f` be a chart of the side `e` of the moving path `B` with its half disk in the chamber `D`, and let a run trace the piece of `B` in `D`. Then the mean of the
run in the chart, with the turn of the chart, has at the path the height of the side `e` of a flow line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Myh

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mvp
open IGBlueprint.Lib.N79_1RulHld (Arm pt_emb)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1PosSta (inv inv_spec inv_diff)
open IGBlueprint.Lib.N79_1Rul (Fits)
open IGBlueprint.Lib.N79_1Rul.Rai (Bank Fit half_mono)
open IGBlueprint.Lib.N27_6Fin (mem_clHalf clHalf_sub)
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N78_Myf (plc plc_facts real_cl)

variable {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber} {r : ℝ} {f : ℂ → ℂ} {e : Side}

/-- The times of the moving path along the segment of a side chart. -/
def tme (B : Curve) (f : ℂ → ℂ) (x : ℝ) : ℝ := Function.invFun (ext B) (f x)

/-- **The times of the segment** are strictly between the entrance and the exit. -/
theorem tme_facts (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hb : N78_Mue.NoBank B) (Bk : Bank I B e 0 1 r f)
    (hD : D ∈ I.disks A second) (hU : ∀ z ∈ halfDisk r, pt (f z) ∈ D.U) {α β : ℝ} (St : Stay I B D α β) :
    ContinuousOn (tme B f) (Icc (-r) r) ∧ (∀ x ∈ Icc (-r) r, tme B f x ∈ Ioo (0 : ℝ) 1 ∧ f x = value (B.run (tme B f x)) ∧ pt (f x) = B.run (tme B f x)) ∧
      (∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, x < y → e.select (tme B f x < tme B f y) (tme B f y < tme B f x)) ∧
      ∀ x ∈ Ioo (-r) r, tme B f x ∈ Ioo α β := by
  obtain ⟨hr, fc, fi, fd, -, ft, fo⟩ := Bk
  obtain ⟨-, -, -, _, _, _, _, _, _, _, _, _, _, _, S⟩ := N78_Mhd.exists_seat hI o
  obtain ⟨y', Q⟩ := S.arm
  have rc : Continuous fun x : ℝ => (x : ℂ) := Complex.continuous_ofReal
  have cl : MapsTo (fun x : ℝ => (x : ℂ)) (Icc (-r) r) (closure (halfDisk r)) := fun x hx => real_cl hr hx
  have fx : ∀ x ∈ Icc (-r) r, tme B f x ∈ Ioo (0 : ℝ) 1 ∧ f x = value (B.run (tme B f x)) ∧ pt (f x) = B.run (tme B f x) := fun x hx => by
    obtain ⟨s, hs, h⟩ := ft x hx
    have hs' := Ioo_subset_Icc_self hs
    have h1 : tme B f x = s := by
      unfold tme; rw [h, ← Arm.ext_mid hs']; exact Function.leftInverse_invFun Q.proper.inj s
    rw [h1]; exact ⟨hs, h, by rw [h, ← Q.run_pt hs']⟩
  have mono : ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, x < y → e.select (tme B f x < tme B f y) (tme B f y < tme B f x) := fun x hx y hy h =>
    fo x hx y hy h _ (fx x hx).1 _ (fx y hy).1 (fx x hx).2.1 (fx y hy).2.1
  have cont : ContinuousOn (tme B f) (Icc (-r) r) := by
    refine (N29_1.continuousOn_time Q.proper).comp (fc.comp rc.continuousOn cl) fun x hx => ?_
    obtain ⟨h1, h2, -⟩ := fx x hx
    exact ⟨tme B f x, by rw [Arm.ext_mid (Ioo_subset_Icc_self h1)]; exact h2.symm⟩
  have clU : ∀ x ∈ Icc (-r) r, pt (f x) ∈ closure D.U := fun x hx => by
    have h1 : ContinuousOn (fun z => pt (f z)) (closure (halfDisk r)) := OnePoint.continuous_coe.comp_continuousOn fc
    exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hU w hw) (h1.image_closure ⟨_, cl hx, rfl⟩)
  -- in every part of the segment there is a point of the chamber
  have near : ∀ a b, -r ≤ a → a < b → b ≤ r → ∃ y ∈ Icc a b, tme B f y ∈ Icc α β := fun a b h1 h2 h3 => by
    have hs : Icc a b ⊆ Icc (-r) r := Icc_subset_Icc h1 h3
    obtain ⟨y, hy, h4, h5⟩ := dense_off hI o hb (γ := fun x : ℝ => f x) h2 (fc.comp rc.continuousOn (cl.mono_left hs))
      (fun x hx y hy h => Complex.ofReal_injective (fi (cl (hs hx)) (cl (hs hy)) h)) fun x hx => by
        rw [(fx x (hs hx)).2.2]; exact ⟨_, Ioo_subset_Icc_self (fx x (hs hx)).1, rfl⟩
    obtain ⟨g1, g2, g3⟩ := fx y (hs hy)
    have g1' := Ioo_subset_Icc_self g1
    have e1 : f y = ext B (tme B f y) := by rw [Arm.ext_mid g1']; exact g2
    have re1 : (f y).re < I.modulus := by rw [e1]; exact Q.re_lt g1.2
    have re0 : 0 < (f y).re := lt_of_le_of_ne (by rw [g2]; exact (Q.re _ g1').1) (Ne.symm h4)
    refine ⟨y, hy, St.only _ g1' (g3 ▸ in_chamber hD ⟨re0, re1⟩ (clU y (hs hy)) fun h => ?_)⟩
    obtain ⟨e', he'⟩ := wall_rail hI o re0 h
    exact h5 e' he'
  refine ⟨cont, fx, mono, fun x hx => ?_⟩
  obtain ⟨y, hy, h1⟩ := near (-r) ((x - r) / 2) le_rfl (by linarith [hx.1]) (by linarith [hx.2])
  obtain ⟨y', hy', h2⟩ := near ((x + r) / 2) r (by linarith [hx.1]) (by linarith [hx.2]) le_rfl
  have m1 := mono y ⟨hy.1, by linarith [hy.2, hx.2]⟩ x (Ioo_subset_Icc_self hx) (by linarith [hy.2, hx.1])
  have m2 := mono x (Ioo_subset_Icc_self hx) y' ⟨by linarith [hy'.1, hx.1], hy'.2⟩ (by linarith [hy'.1, hx.2])
  cases e
  · exact ⟨h1.1.trans_lt m1, lt_of_lt_of_le m2 h2.2⟩
  · exact ⟨h2.1.trans_lt m2, lt_of_lt_of_le m1 h1.2⟩

/-- The place in the chart is finite near 0. -/
theorem place_fin (hD : D ∈ I.disks A second) (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hb : N78_Mue.NoBank B) (Bk : Bank I B e 0 1 r f)
    (hU : ∀ z ∈ halfDisk r, pt (f z) ∈ D.U) {α β : ℝ} (St : Stay I B D α β) : ∃ r₁, 0 < r₁ ∧ r₁ < r ∧ ∀ z ∈ closure (halfDisk r₁), plc D f z ≠ pole := by
  obtain ⟨-, fx, -, ins⟩ := tme_facts hI o hb Bk hD hU St
  obtain ⟨hr, fc, fi, -⟩ := Bk
  obtain ⟨p1, p2, -⟩ := plc_facts hD.2.1 fc fi hU
  have hB := move_simple o
  have h00 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have h0c : (0 : ℂ) ∈ closure (halfDisk r) := mem_clHalf (by simp) (by simpa using hr)
  have q0 : plc D f 0 ≠ pole := fun h => by
    have h1 := (p1 0 h0c).2
    rw [h, (N79_1Rul.chart_strip hD.2.1).1.2.2] at h1
    obtain ⟨g1, g2, g3⟩ := fx 0 (Ioo_subset_Icc_self h00)
    rw [Complex.ofReal_zero] at g2 g3
    have hin := ins 0 h00
    rcases St.last with h2 | h2
    · obtain ⟨-, -, -, _, _, _, _, _, _, _, _, _, _, _, S⟩ := N78_Mhd.exists_seat hI o
      obtain ⟨y', Q⟩ := S.arm
      rw [h1] at h2
      obtain ⟨w, hw, e1⟩ := h2
      have hw : w.re = I.modulus := hw
      have h3 := Q.re_lt g1.2
      rw [Arm.ext_mid (Ioo_subset_Icc_self g1), ← g2, ← pt_emb.injective e1, hw] at h3
      exact lt_irrefl _ h3
    · rw [h1, g3] at h2
      exact hin.2.ne' (hB ⟨St.pos.trans St.lt.le, St.le⟩ (Ioo_subset_Icc_self g1) h2)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((p2 0 h0c) (isOpen_compl_singleton.mem_nhds q0))
  have m1 : min (δ / 2) (r / 2) ≤ δ / 2 := min_le_left _ _
  have m2 : min (δ / 2) (r / 2) ≤ r / 2 := min_le_right _ _
  refine ⟨min (δ / 2) (r / 2), lt_min (by linarith) (by linarith), by linarith, fun z hz => hball ⟨?_, closure_mono (half_mono (by linarith)) hz⟩⟩
  rw [mem_ball_zero_iff]; linarith [(clHalf_sub hz).2]

end IGBlueprint.Lib.N78_Myh
