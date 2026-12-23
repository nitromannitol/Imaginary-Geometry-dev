import IGBlueprint.Lib.N72_8FinWcaStp

/-!
# Node 72.8: `CarryStep`

`pick_ball`: around each point of the turns whose image is in the window of the frame there is a ball with rational data for which the record is good, on some sheet. `runs_of_con`: the bank is
the image of the wall, so the ray of the frame which runs along the wall in the chart runs along the bank. **`carryStep : CarryStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Wca

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Good Root hK0 T Rec used72 markedLaw markedWord)
open IGBlueprint.Lib.N72_4Fin (one dfl rcd fut crc)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_5Fin (WalkTests)
open IGBlueprint.Lib.N72_7Fin (Cur seam)
open IGBlueprint.Lib.N72_7Fin.Fnr (Fm emb_val)
open Lst (bar fm_H)

variable {p : ConeProfile} {e : N72_2Fin.Frame} {z : Rec} {ω : ℂ → ℝ} {x : DiskPair} {d : IGBlueprint.ConeCollision} {S : WalkTests} {s : Side}

/-- The centers of the balls. -/
abbrev ctr (k : ℕ) : ℂ := TopologicalSpace.denseSeq ℂ k

/-- **A ball for a good record.** -/
theorem pick_ball (hA : ∀ z ∈ points e.overlap, ArgOf (ω z) z) {w : ℂ} (hw : w ∈ H) (hO : prj z w ∈ points e.overlap) :
    ∃ (k : ℕ) (r : ℚ) (n : ℕ) (j : ℤ), 0 < (r : ℝ) ∧ (r : ℝ) < 1/2 ∧ closedBall (ctr k) r ⊆ H ∧ w ∈ ball (ctr k) r ∧ z ∈ Gd e ω (ctr k) r n j := by
  have hG : IsOpen (H ∩ prj z ⁻¹' points e.overlap) := (prj_diff z).continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H e.overlap.isOpen
  obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 hG w ⟨hw, hO⟩
  set δ' := min δ 1 with hδ'
  have hp : 0 < δ' := lt_min hδ one_pos
  obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show δ' / 4 < δ' / 3 by linarith)
  obtain ⟨_, hk, ⟨k, rfl⟩⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).inter_open_nonempty _ (isOpen_ball (x := w) (ε := δ' / 4)) ⟨w, mem_ball_self (by linarith)⟩
  have hr0 : 0 < (r : ℝ) := by linarith
  have hsub : closedBall (ctr k) r ⊆ H ∩ prj z ⁻¹' points e.overlap := fun y hy => h1 (by
    have a1 := mem_closedBall.1 hy
    have a2 := mem_ball.1 hk
    have a3 := dist_triangle y (ctr k) w
    exact mem_ball.2 (by linarith [min_le_left δ 1]))
  have hc : ctr k ∈ closedBall (ctr k) r := mem_closedBall_self hr0.le
  -- the closed part of the window
  have hK : IsCompact (prj z '' closedBall (ctr k) r) := (isCompact_closedBall _ _).image_of_continuousOn ((prj_diff z).continuousOn.mono fun y hy => (hsub hy).1)
  obtain ⟨η, hη, h2⟩ := hK.exists_thickening_subset_open e.overlap.isOpen (by rintro _ ⟨y, hy, rfl⟩; exact (hsub hy).2)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  -- the sheet
  obtain ⟨j, hj⟩ := N72_4Fin.arg_int (prj_arg (z := z) (hsub hc).1) (hA _ (hsub hc).2)
  refine ⟨k, r, n, j, hr0, by linarith [min_le_right δ 1], fun y hy => (hsub hy).1, mem_ball.2 (by rw [dist_comm]; exact (mem_ball.1 hk).trans r1), fun i hi => fun u hu => ?_, ?_⟩
  · by_contra h3
    refine hu (h2 (mem_thickening_iff.2 ⟨_, ⟨_, ball_subset_closedBall hi, rfl⟩, ?_⟩))
    rw [dist_comm]; exact (not_le.1 h3).trans hn
  · have h4 : (points e.overlap).piecewise ω 0 (prj z (ctr k)) = ω (prj z (ctr k)) := piecewise_eq_of_mem _ _ _ (hsub hc).2
    rw [h4]; exact hj

/-- The chart of the frame over the chart `Fm`. -/
theorem tof_fm (he : e.Good p) (g : AllGen x.1.W) {y : ℂ} (hy : y ∈ H) (hO : prj (rcd p x) y ∈ points e.overlap) :
    value (tof e (pt (Fm x.1.W (T p x.1) y))) = Fc e (rcd p x) y := by
  have hP := fm_H (T := T p x.1) g hy
  obtain ⟨b1, -, b3⟩ := rcd_maps (p := p) (x := x) g.cont
  have e1 : Complex.exp (coverTurn (Fm x.1.W (T p x.1) y)) = prj (rcd p x) y := by
    rw [← Goi.proj_plane hP, Slr.proj_fm g hy]; unfold prj cc; rw [b1, b3]
  unfold tof
  rw [N72_6Fin.cone_pt (Goi.ne0 hP), e1]
  obtain ⟨h1, h2⟩ := gc_mem he hO
  rw [h2, N72_6Fin.Fib.exch_pt h1]; rfl

/-- **From the wall to the bank** (not random). -/
theorem runs_of_con (hp : Fit p) (he : e.Good p) (hA : ∀ z ∈ points e.overlap, ArgOf (ω z) z) (hω : ContinuousOn ω (points e.overlap)) {zz : ℕ → ℂ} (hg : Good p x.1)
    (hs : shape p x (banks p x)) (hd : Cur p S x d)
    (hC : ∀ (k : ℕ) (r : ℚ) (n : ℕ) (j : ℤ), 0 < (r : ℝ) → (r : ℝ) < 1/2 → closedBall (ctr k) r ⊆ H → rcd p x ∈ Gd e ω (ctr k) r n j → Con p e zz s (ctr k) r j x)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hcs : (banks p x s).run c = seam d s) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) c) (hi : (banks p x s).run t ∈ d.embed '' half)
    (hO : coneProjection ((banks p x s).run t) ∈ e.O) : ∃ m n : ℤ, ∃ i, Runs p e x (ang p s m n) (zz i) (banks p x s) t := by
  have g := hg.sound.gen
  obtain ⟨φ, f1, f2, f3, f4⟩ := Lst.bank_clock hg hp hs hd hc hcs
  have hemb : ∀ y ∈ H, d.embed (pt y) = pt (Fm x.1.W (T p x.1) y) := fun y hy => Rra.eq_pt_of_value (fm_H g hy) (emb_val hg hd.rcd (le_of_lt hy))
  obtain ⟨-, ⟨w, hw, rfl⟩, hw1⟩ := hi
  have ht' : t ∈ Icc 0 c := Ioo_subset_Icc_self ht
  have hcl : ∀ u ∈ Icc (0 : ℝ) 1, (d.walls s).run u ∈ closure half := fun u hu => (hd.root.walls s).2.2.1.trans hd.root.sub ⟨u, hu, rfl⟩
  have hw0 : (d.walls s).run (φ t) = pt w := N72_6Fin.emb_inj hg hd.rcd (hcl _ (Ioo_subset_Icc_self (f3 ht))) (subset_closure ⟨w, hw, rfl⟩) ((f4 t ht').trans hw1.symm)
  -- the point is in the window
  have hP := fm_H (T := T p x.1) g hw
  obtain ⟨b1, -, b3⟩ := rcd_maps (p := p) (x := x) g.cont
  have e1 : Complex.exp (coverTurn (Fm x.1.W (T p x.1) w)) = prj (rcd p x) w := by
    rw [← Goi.proj_plane hP, Slr.proj_fm g hw]; unfold prj cc; rw [b1, b3]
  have hwO : prj (rcd p x) w ∈ points e.overlap := by
    have h1 : pt (prj (rcd p x) w) ∈ e.O ∩ disc := by
      rw [← e1]
      refine ⟨?_, _, ?_, rfl⟩
      · rw [← N72_6Fin.cone_pt (Goi.ne0 hP), ← hemb w hw, hw1]; exact hO
      · show _ ∈ ball (0 : ℂ) 1
        rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact N72_6Fin.Car.turn_neg hP
    rw [← he.inter] at h1
    obtain ⟨y, hy, e2⟩ := h1
    exact OnePoint.coe_injective e2 ▸ hy
  obtain ⟨k, r, n, j, r0, r1, r2, r3, r4⟩ := pick_ball hA hw hwO
  have hB : ball (ctr k) r ⊆ H := ball_subset_closedBall.trans r2
  have hSh := sht_of_gd hω hA r0 hB r4
  -- the driver from `0`
  have hw' := N61_2Fin.whole_rest ⟨hg.sound.life, hg.sound.valid, hg.sound.zero, hg.sound.cont⟩ g (T p x.1)
  have hF := N72_4Fin.fut_of_record hd.rcd hd.root (u := fut p x) rfl rfl rfl
  have hR := N72_4Fin.root_u (u := (bar (fut p x).1.W, (fut p x).2)) ⟨hF.recs, hF.W, hF.field, hF.start, hF.finish, hF.sub, hF.path, hF.root⟩
  have g' : AllGen (fut p x).1.W := N28_1Fin.allGen_shift g (T p x.1)
  have e3 : (fun u => -(fut p x).1.W 0 + (fut p x).1.W u) = drv p x := funext fun u => add_comm _ _
  have g1 : AllGen (drv p x) := by have := N68_3Fin.allGen_turn g' (-(fut p x).1.W 0); rwa [e3] at this
  have hlim : Tendsto (bar (fut p x).1.W).tip atTop (𝓝 0) := hw'.lim
  have g2 : Tendsto (bar (drv p x)).tip atTop (𝓝 0) := by
    have h1 := (N68_3Fin.rot_whole (N72_3Fin.Roo.whole_of (r := bar (fut p x).1.W) g' hlim rfl) g' (-(fut p x).1.W 0)).lim
    unfold Radial.tip at h1 ⊢
    rwa [show (N68_3Fin.rot (-(fut p x).1.W 0) (bar (fut p x).1.W)).W = (bar (drv p x)).W from e3] at h1
  have hR' := N72_3Fin.Roo.root_turn (r := bar (drv p x)) (s := bar (fut p x).1.W) (b := (fut p x).1.W 0) g1 g2 (funext fun u => by
    show (fut p x).1.W u = (fut p x).1.W 0 + ((fut p x).1.W u + -(fut p x).1.W 0); ring) hR
  obtain ⟨i, σ, hσ, hG⟩ := hC k r n j r0 r1 r2 r4 g1 g2 d.future d.walls d.foot d.lastDisk hR' (φ t) (f3 ht) w r3 hw0
  -- the bank and the wall
  refine ⟨j, j, i, σ, hσ, Germ.trans (y := fun v => Fp e (rcd p x) (value ((d.walls s).run v))) ?_ hG⟩
  have hnear : ∀ᶠ v in 𝓝 t, v ∈ Icc 0 c ∧ (d.walls s).run (φ v) ∈ pt '' ball (ctr k) r := by
    have h1 : Icc 0 c ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have h2 : ContinuousAt (fun v => (d.walls s).run (φ v)) t := (N17_2Window.continuous_run _).continuousAt.comp (f1.continuousAt h1)
    exact (eventually_mem_set.2 h1).and (h2.eventually ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (show (d.walls s).run (φ t) ∈ _ by rw [hw0]; exact ⟨w, r3, rfl⟩)))
  obtain ⟨ε, hε, h3⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hnear
  rw [Real.closedBall_eq_Icc] at h3
  have hI : Icc (t - ε) (t + ε) ⊆ Icc 0 c := fun v hv => (h3 hv).1
  refine ⟨ε, hε, φ, rfl, f1.mono hI, f2.mono hI, fun v hv => ?_⟩
  obtain ⟨h4, y, hy, h5⟩ := h3 hv
  show Fp e (rcd p x) (value ((d.walls s).run (φ v))) = value (tof e ((banks p x s).run v))
  rw [← f4 v h4, ← h5, hemb y (hB hy), tof_fm he g (hB hy) (hSh.1 hy)]
  exact fp_eq hSh hy

end IGBlueprint.Lib.N72_8Fin.Wca

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib

/-- **`CarryStep`: from the disk after the collision to the frame.** -/
theorem carryStep : CarryStep := by
  intro h1 h2 p hp e he z hz S hS
  obtain ⟨ω, hω, hA, -, hread⟩ := he.read
  have key : ∀ᵐ x ∂N72_3Fin.markedLaw p, ∀ (s : Side) (k : ℕ) (r : ℚ) (n : ℕ) (j : ℤ), 0 < (r : ℝ) → (r : ℝ) < 1/2 → closedBall (Wca.ctr k) r ⊆ H →
      x.1.fullFusion (N72_3Fin.markedWord p) (N72_3Fin.T p x.1) → N72_4Fin.rcd p x ∈ Wca.Gd e ω (Wca.ctr k) r n j → Wca.Con p e z s (Wca.ctr k) r j x := by
    have _ := N62_8Fin.countable_side
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun k => ae_all_iff.2 fun r => ae_all_iff.2 fun n => ae_all_iff.2 fun j => ?_
    by_cases hr : 0 < (r : ℝ) ∧ (r : ℝ) < 1/2 ∧ closedBall (Wca.ctr k) r ⊆ H
    · filter_upwards [Wca.ball_ae h1 h2 hp he hω hA hread hz s hr.1 hr.2.1 hr.2.2 n j] with x hx _ _ _ using hx
    · exact ae_of_all _ fun x a b c => (hr ⟨a, b, c⟩).elim
  filter_upwards [key, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)] with x a1 a2 hf hs d hd s c hc hcs r hr hi hO
  exact Wca.runs_of_con hp he hA hω (a2 hf) hs hd (fun k r n j r0 r1 r2 h => a1 s k r n j r0 r1 r2 hf h) hc hcs hr hi hO

end IGBlueprint.Lib.N72_8Fin
