import IGBlueprint.Lib.N72_0FinText
import IGBlueprint.Lib.N72_0FinLau
import IGBlueprint.Lib.N72_0FinLft
import IGBlueprint.Lib.N72_0FinShp

/-!
# Node 72.0: the late comparisons carry the banks

`NearEnd r Z`: what is used of the path near the target: for `K < 8` its banks have contacts there, for `8 ≤ K` it has no late cut time. `carries`: then each late comparison
carries the banks from a given parameter on.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Lat

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen Whole run_mem mem0 mem1 pre_of_ordered disk_closed walk_closed trace_closed)
open IGBlueprint.Lib.N57_2Fin (liftC lc wp wp_ne Kap exists_kap lift_end lc_exp Is)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin (LiftAt band_half chart_homeo)
open IGBlueprint.Lib.N72_0Fin.Ban (part_of_lift)

variable {r : Radial} {κ : ℝ≥0 → ℝ} {Z : BankPair}

/-- The behaviour near the target. -/
def NearEnd (r : Radial) (Z : BankPair) : Prop := (∀ t ∈ Ioo (0 : ℝ) 1, ((Z .left).run '' Ioo 0 t ∩ Z.contacts).Nonempty) ∨
  ∃ T : ℝ≥0, ∀ s v, T < s → s < v → ∃ u < s, ∃ w ∈ Ioc s v, r.tip u = r.tip w

/-- With contacts near the target no disk ends there. -/
theorem no_last (hw : Whole r) (hA : AllGen r.W) (hZ : Is Z (liftC r)) (h : ∀ t ∈ Ioo (0 : ℝ) 1, ((Z .left).run '' Ioo 0 t ∩ Z.contacts).Nonempty)
    {C : Chamber} (hC : C ∈ Z.disks) : C.leave ≠ pt 0 := by
  intro hl
  have hP := pre_of_ordered hZ.ord
  have hs := fun s => (hP.walk s).1
  have h0 : (Z .left).run 0 = pt 0 := (hP.walk .left).2.1.trans (lift_end hA hw)
  obtain ⟨l, hl', e, he, hle, e1, e2, e3⟩ := N47_2Fin.edge_times (hs .left) hC
  have hl0 : l = 0 := hs .left hl' mem0 (by rw [h0, ← hl, e1])
  subst hl0
  have he1 : min e (1 / 2) ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hle (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, hc⟩ := h _ he1
  refine N47_2Fin.edge_free (s := .left) hs hZ.ord.2.1 hC (w := (Z .left).run u) ?_ hc
  rw [e3]; exact ⟨u, ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩, rfl⟩

theorem cone_run (hA : AllGen r.W) (h0 : r.W 0 = 0) (k : Kap r κ) (t : ℝ≥0) : coneProjection ((liftC r).run (κ t)) = pt (r.tip t) := by
  rw [k.run, N72_3Fin.cone_eq, N57_2Fin.cover_wp, lc_exp hA 1 (by rw [h0, N72_3Fin.arg_1])]

/-- **Late comparisons carry the banks.** -/
theorem carries {p : ConeProfile} {x : DiskPair} (hw : Whole x.1) (hA : AllGen x.1.W) (h0 : x.1.W 0 = 0) (ht0 : x.1.tip 0 = 1) (hU : Ban.Up x.1)
    (hZ : Is Z (liftC x.1)) (hN : NearEnd x.1 Z) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) : ∃ t : ℝ≥0, ∀ v ≥ t, ∀ (B : ConeComparison p x v) (T : ChordTests)
      (z : ℕ → ℂ) (S : Set Chamber), Compared B T z S → Carries B Z b := by
  obtain ⟨κ, k⟩ := exists_kap hw hA
  obtain ⟨T₀, hT₀⟩ : ∃ T : ℝ≥0, (∀ t ∈ Ioo (0 : ℝ) 1, ((Z .left).run '' Ioo 0 t ∩ Z.contacts).Nonempty) ∨
      ∀ s v, T < s → s < v → ∃ u < s, ∃ w ∈ Ioc s v, x.1.tip u = x.1.tip w := by
    rcases hN with h | ⟨T, h⟩
    exacts [⟨0, Or.inl h⟩, ⟨T, Or.inr h⟩]
  obtain ⟨t, -, ht⟩ := late_lift hw hA h0 hU k hZ hb T₀
  refine ⟨t, fun v hv B T z S hB => ?_⟩
  obtain ⟨⟨⟨O, hO, hAO, h0O, hov, -⟩, hch, -, -, -, hmap, hord, -⟩, ⟨e, he, hcc, -⟩, -, hfill, hband, -⟩ := hB
  have hs : (x.1.arc v).start = pt 1 := N72_3Fin.arc_one hw.tip_cont ht0 v
  have hf0 : pt 0 ∉ planarFill (x.1.arc v).trace := fun h3 => by
    have h4 := hfill ⟨h3, 0, by show (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1; simp, rfl⟩
    rw [hov] at h4; exact h0O h4.1
  obtain ⟨Y, W, a1, a2, a3, a4, a5, a6, a7, a8⟩ := lift_full hcc he hord hch hband hmap hs hf0
  obtain ⟨hc, hd, -⟩ := band_half hord hch hband
  have hY : LiftAt x.1 v Y := ⟨a1, a2, a3, a4⟩
  obtain ⟨c1, c2, c3⟩ := ht v hv Y W hY a5
  have hdm := disks_match hcc he hord hc hd a5 a6 a7 a8
  have hcone : ContinuousOn coneProjection W.closed := fun y hy => by
    rw [N72_3Fin.cone_eq]
    exact (N60_4Fin.cover_cont _ fun h => a6 (h ▸ hy)).continuousWithinAt
  have hYW := trace_closed (pre_of_ordered a5.1)
  obtain ⟨g, hg⟩ := chart_homeo hcc he
  have hci : ∀ y ∈ closure half, ∀ y' ∈ closure half, B.chart y = B.chart y' → y = y' := fun y hy y' hy' h => g.injective (by rw [← hg hy, ← hg hy', h])
  have hfin : B.chart B.chord.finish = coneProjection Y.finish := by
    have h1 : (B.chord.map B.chart).finish = B.chart B.chord.finish := (N7_4Fin.map_facts' (hcc.1.2.mono hch)).2.1
    have h2 : (Y.map coneProjection).finish = coneProjection Y.finish := (N7_4Fin.map_facts' (hcone.mono hYW)).2.1
    rw [← h1, ← h2, hmap, a4]
  have hfm : B.chord.finish ∈ closure half := hch (run_mem _ mem1)
  have hYf : Y.finish ∈ W.closed := hYW (run_mem _ mem1)
  have hcont : ∀ E ∈ B.banks.disks, E.enter ∈ closure half ∧ E.leave ∈ closure half := fun E hE =>
    ⟨hc (walk_closed .left hE.1.1), hc (walk_closed .left hE.2.1.1)⟩
  refine ⟨fun s => ?_, fun C hC => ⟨fun hl => ?_, fun hl _ => ?_⟩⟩
  · obtain ⟨q, hq, e1⟩ := c1 s
    obtain ⟨τ, hτ⟩ := exists_seen (hcone.mono (walk_closed s)) (a7.mono (walk_closed s))
    refine ⟨τ q, hτ.mem hq, τ 1, ⟨hτ.mono.monotoneOn hq mem1 hq.2, (hτ.mem mem1).2⟩, ?_⟩
    rw [← a8 s, hτ.part hq mem1 hq.2, e1]
  · obtain ⟨hCW, hCf⟩ := c2 C hC hl
    obtain ⟨E, hE, e1⟩ : C.image coneProjection ∈ (fun C : Chamber => C.image B.chart) '' B.banks.disks := hdm ▸ mem_image_of_mem _ hCW
    refine ⟨E, hE, fun h1 => hCf ?_, e1⟩
    have h2 : closure E.U ⊆ closure half := closure_mono (hd E hE)
    have h3 : B.chart B.chord.finish ∈ closure (B.chart '' E.U) := (hcc.1.2.mono h2).image_closure ⟨_, h1, rfl⟩
    have h4 : B.chart '' E.U = coneProjection '' C.U := congrArg Chamber.U e1
    rw [h4, hfin] at h3
    have h5 : closure (coneProjection '' C.U) ⊆ coneProjection '' closure C.U :=
      closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (hcone.mono (disk_closed hCW))).isClosed
    obtain ⟨y, hy, e2⟩ := h5 h3
    rwa [← a7 (disk_closed hCW hy) hYf e2]
  · rcases hT₀ with h1 | h1
    · exact absurd hl (no_last hw hA hZ h1 hC)
    obtain ⟨D, hD, e1, e2⟩ := c3 C hC hl
    have e3 : D.leave = Y.finish := by
      refine e2.resolve_right ?_
      rintro ⟨q, hq, h2⟩
      obtain ⟨u, hu, w, hw', e3⟩ := h1 q v hq.1 hq.2
      have hin : ∀ a ≤ v, (liftC x.1).run (κ a) ∈ W.closed := fun a ha => by
        refine hYW ?_
        have hkI : κ v ∈ Icc (0 : ℝ) 1 := ⟨by rw [← k.zero]; exact k.mono.monotone bot_le, (k.lt v).le⟩
        rw [part_of_lift hw hA h0 k hY, N60_4Fin.cut_trace _ hkI]
        exact ⟨_, ⟨by rw [← k.zero]; exact k.mono.monotone bot_le, k.mono.monotone ha⟩, rfl⟩
      exact h2 u hu w hw' (a7 (hin u (hu.le.trans hq.2.le)) (hin w hw'.2) (by rw [cone_run hA h0 k, cone_run hA h0 k, e3]))
    obtain ⟨E, hE, e4⟩ : D.image coneProjection ∈ (fun C : Chamber => C.image B.chart) '' B.banks.disks := hdm ▸ mem_image_of_mem _ hD
    refine ⟨E, hE, hci _ (hcont E hE).2 _ hfm ?_, ?_⟩
    · have : B.chart E.leave = coneProjection D.leave := congrArg Chamber.leave e4
      rw [this, e3, hfin]
    · have : B.chart E.enter = coneProjection D.enter := congrArg Chamber.enter e4
      rw [this, e1]

end IGBlueprint.Lib.N72_0Fin.Lat
