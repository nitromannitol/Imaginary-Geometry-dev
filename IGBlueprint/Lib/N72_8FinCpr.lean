import IGBlueprint.Lib.N72_8FinCprGeo
import IGBlueprint.Lib.N72_8FinCprRun
import IGBlueprint.Lib.N72_8FinFtrGap
import IGBlueprint.Lib.N72_8FinFtrWid
import IGBlueprint.Lib.N72_8FinLan

/-!
# Node 72.8, B3 (a), (b): the left bank rides along the copy of the lap

At the critical weight `p.r = π * chi k`. The copy of the lap lies one sheet higher (`turn_up`), so there the right angle for the left bank is the right angle for the old right side on
the lap, plus one turn (`ang_copy`, `cal_per`): the same rays.
* **`copyLap_of`**: `CopyLap` from `OldRay` alone.
* **`copyFoot_of`**: `CopyFoot` from `OldRay`, `WallRay` and `CopyStage`; for `6 ≤ K` the stage is not used.
* **`copyRid_of`**: `CopyRid`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_2Fin (markedLaw)
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N72_7Fin (seam Cur)
open IGBlueprint.Lib.N28_4Fin (Germ)
open Lan

namespace Cpr

variable {p : ConeProfile} {e : N72_2Fin.Frame} {x : DiskPair} {s : Side}

/-- **A right angle stays right after a whole turn.** -/
theorem cal_per {θ : ℝ} {P : ℂ} (h : Cal p e x s θ P) : Cal p e x s (θ + 2 * π) P := by
  obtain ⟨D, F, α, W, c, hP⟩ := h
  have hp : points (win D) = D := c.opn.interior_eq
  refine ⟨D, F, fun z => α z - 2 * π, W, { c with lift := ⟨c.lift.1.sub continuousOn_const, fun z hz => ?_⟩, fld := ?_ }, hP⟩
  · have := N59_2Fin.argOf_add_int (c.lift.2 z hz) (-1)
    convert this using 1; push_cast; ring
  · rw [c.fld]
    unfold coordField
    have h1 := N21_2Fin.pullAdd_shift (V := win D) (by rw [hp]; exact c.diff) (by rw [hp]; exact c.inj) (by rw [hp]; exact c.maps)
      (g := fun z => -chi (dual p.K) * α z) (by rw [hp]; exact continuousOn_const.mul c.lift.1) ((s.θ - (θ + 2 * π)) * chi (dual p.K)) (-(2 * π * chi (dual p.K)))
      (g' := fun z => -chi (dual p.K) * (α z - 2 * π)) (fun z _ => by ring) (Goi.plane p x W)
    rw [h1, N21_2.pullAdd_shift_window (by rw [hp]; exact c.diff) (by rw [hp]; exact c.inj) (by rw [hp]; exact c.maps) (by rw [hp]; exact continuousOn_const.mul c.lift.1)]
    congr 1; ring

theorem chi_ne (hp : p.good) : chi (dual p.K) ≠ 0 := (N69_4Use.consts hp.1).2.2.2.2.ne'

/-- **At the critical weight one sheet up and the other side is one turn of the angle.** -/
theorem ang_copy (hp : Fit p) (hc : p.c = crit p.K) (j : ℤ) : ang p .left (j + 1) (j + 1) = ang p .right j j + 2 * π := by
  have hr : p.r = p.a₀ := by rw [← N72_3Fin.crit_iff hp]; exact hc
  have h0 := chi_ne hp.1
  have h1 : p.a₀ = π * chi (dual p.K) := by unfold ConeProfile.a₀ period; ring
  unfold ang
  rw [hr, h1]
  unfold period Side.θ
  simp only [Side.sign]
  push_cast
  field_simp
  ring

/-- **One angle for the left bank on the copy and for the old right side on the lap.** -/
theorem cal_copy (hp : Fit p) (hc : p.c = crit p.K) (he : e.Good p) {P P' : ℂ} (hP : P ∈ H) (hP' : P' ∈ H) (ht : (coverTurn P).im = (coverTurn P').im + 2 * π)
    (hpr : coneProjection (pt P') = coneProjection (pt P)) (hO : coneProjection (pt P') ∈ e.O) :
    ∃ m n m' n' : ℤ, ang p .left m n = ang p .right m' n' ∧ Cal p e x .left (ang p .left m n) P ∧ Cal p e x .right (ang p .right m' n') P' := by
  obtain ⟨ω, -, hA, h⟩ := cal_turn hp he
  have hl : localCoord coneProjection P' = localCoord coneProjection P := congrArg value hpr
  have hPo : localCoord coneProjection P' ∈ points e.overlap := by
    have h1 : pt (localCoord coneProjection P') ∈ e.O ∩ disc := by
      have h2 : pt (localCoord coneProjection P') = coneProjection (pt P') := by
        rw [Goi.proj_plane hP']; exact (N72_6Fin.cone_pt (Goi.ne0 hP')).symm
      rw [h2]; exact ⟨hO, proj_disc hP'⟩
    rw [← he.inter] at h1
    obtain ⟨y, hy, e1⟩ := h1
    exact OnePoint.coe_injective e1 ▸ hy
  obtain ⟨j, hj⟩ := N72_4Fin.arg_int (z := localCoord coneProjection P') (by rw [Goi.proj_plane hP']; exact N4_5X.argOf_exp _) (hA _ hPo)
  have h1 := h x .right P' hP' hPo j hj
  have h2 := h x .left P hP (hl ▸ hPo) (j + 1) (by rw [ht, hj, hl]; push_cast; ring)
  have e2 : ang p .right j j + 2 * π = ang p .right j (j + 1) := by
    have h0 := chi_ne hp.1
    unfold ang period; push_cast; field_simp; ring
  have h3 := cal_per h1
  rw [e2] at h3
  exact ⟨j + 1, j + 1, j, j + 1, (ang_copy hp hc j).trans e2, h2, h3⟩

end Cpr

open Cpr

/-- **B3 (b): the left bank rides along the copy of the lap**, behind the copy of the foot. -/
theorem copyLap_of (h1 : OldRay) : CopyLap := by
  intro p hp hcr C hC S hF
  obtain ⟨E, hE, hG, hold⟩ := h1 p hp
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℂ, denseList hWin z := N43_1Fin.exists_dense hWin ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩
  have _ := hE.to_subtype
  have k2 := ae_all_iff.2 fun e : E => rayOk_ae hp.1 hC (hG e.1 e.2) hz
  filter_upwards [k2, hold z hz S hF, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)] with x a2 a4 hx q1 q2 d q3 c hcI ec t ht y hy hty
  have hg : Good p x.1 := hx q1
  have hX : (banks p x .left).Simple := (bank_half q2 .left).1
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hcI.2⟩
  intro P hP hPt
  obtain ⟨v, hv, ev, hsur, κ, κ1, κ2, κ3, -, κ4⟩ := copy_clock hg hp q2 q3 hcr hcI ec
  have hEi := (N72_7Fin.emb_em hg q3.rcd).1
  have hvt : v < t := by
    obtain ⟨r, hr, e1⟩ := hsur y ⟨hy.1, hy.2.le⟩
    obtain rfl : r = t := hX ⟨hv.1.le.trans hr.1, hr.2.trans hcI.2.le⟩ (Ioo_subset_Icc_self ht1) (e1.trans hty.symm)
    refine hr.1.lt_of_ne fun h => hy.2.ne ?_
    rw [← h, ev] at hty
    exact (N72_3Fin.real_inj (hEi (real_cl _) (real_cl _) hty)).symm
  have mt : t ∈ Icc v c := ⟨hvt.le, ht.2.le⟩
  have hproj : ∀ r ∈ Icc v c, coneProjection ((d.old .right).run (κ r)) = coneProjection ((banks p x .left).run r) := fun r hr => by
    obtain ⟨y', -, e1, e2⟩ := κ4 r hr
    rw [e1, e2, proj_down q3.rcd]
  obtain ⟨y', hy', e1, e2⟩ := κ4 t mt
  have hpr : coneProjection ((d.old .right).run (κ t)) = coneProjection (pt P) := by rw [hproj t mt, hPt]
  obtain ⟨P', hP', e3⟩ := half_of_proj hP hpr
  obtain ⟨e, heE, heO, hray⟩ := a4 q1 q2 d q3 (κ t) (κ3 ⟨hvt.le, ht.2⟩) (by rw [hpr]; exact proj_disc hP)
  rw [e3] at heO hpr
  obtain ⟨m, n, m', n', ea, c1, c2⟩ := cal_copy (x := x) hp hcr (hG e heE) hP hP' (turn_up hg q3.rcd (e1.symm.trans hPt) (e2.symm.trans e3)) hpr heO
  obtain ⟨i, τ, hτ, hi⟩ := hray m' n' (by rw [e3]; exact c2)
  rw [← ea] at hτ hi
  have g1 : Germ (fun r => value (tof e ((banks p x .left).run r))) (fun r => value (tof e ((d.old .right).run r))) t (κ t) := by
    have h3 : 0 < min (t - v) (c - t) := lt_min (by linarith) (by linarith [ht.2])
    have h4 : Icc (t - min (t - v) (c - t)) (t + min (t - v) (c - t)) ⊆ Icc v c :=
      Icc_subset_Icc (by linarith [min_le_left (t - v) (c - t)]) (by linarith [min_le_right (t - v) (c - t)])
    refine ⟨_, h3, κ, rfl, κ1.mono h4, κ2.mono h4, fun r hr => ?_⟩
    show value (tof e _) = value (tof e _)
    unfold tof; rw [hproj r (h4 hr)]
  refine rid_of_runs hX ht1 ((a2 ⟨e, heE⟩).fine .left m n i) ((a2 ⟨e, heE⟩).rds .left m n i) ⟨τ, hτ, g1.trans hi⟩ (fun P₁ _ hP₁ => ?_) P hP hPt
  rw [← OnePoint.coe_injective (hPt.symm.trans hP₁)]; exact c1

/-- **B3 (a): the left bank rides through the copy of the foot**, from the rays; for `K < 6` also from the stage there. -/
theorem copyFoot_of (h1 : OldRay) (h2 : WallRay) (h3 : CopyStage) : CopyFoot := by
  intro p hp hcr C hC S hF
  have hk : flowing (dual p.K) := N47_2Fin.dual_flowing hp.1.1
  have hK : 4 < p.K := hp.1.1
  obtain ⟨E, hE, hG, hold⟩ := h1 p hp
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℂ, denseList hWin z := N43_1Fin.exists_dense hWin ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩
  have _ := N62_8Fin.countable_side
  have _ := hE.to_subtype
  obtain ⟨G, G1, G2, G3⟩ := Ftr.back_dense hk
  have k1 := ae_all_iff.2 fun e : E => out_ae (hG e.1 e.2) (G3 (N47_2Fin.outerSteps_valid p.K e.1.word) hz (lst p))
  have k1' := ae_all_iff.2 fun e : E => ae_all_iff.2 fun h6 : 6 ≤ p.K => out_ae (hG e.1 e.2)
    (Ftr.free_dense hk (by show 16 / p.K ≤ 8 / 3; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith) (N47_2Fin.outerSteps_valid p.K e.1.word) hz (lst p))
  have k2 := ae_all_iff.2 fun e : E => rayOk_ae hp.1 hC (hG e.1 e.2) hz
  have k3 := ae_all_iff.2 fun e : E => h2 p hp e.1 (hG e.1 e.2) z hz S hF
  have k4 := ae_all_iff.2 fun h6 : p.K < 6 => h3 p hp hcr h6 G G1 G2 S hF
  filter_upwards [k1, k1', k2, k3, hold z hz S hF, k4, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)]
    with x a1 a1' a2 a3 a4 a5 hx q1 q2 d q3 c hcI ec t ht hft
  have hg : Good p x.1 := hx q1
  have hX : (banks p x .left).Simple := (bank_half q2 .left).1
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hcI.2⟩
  intro P hP hPt
  obtain ⟨v, hv, ev, -, κ, κ1, κ2, κ3, κ0, κ4⟩ := copy_clock hg hp q2 q3 hcr hcI ec
  obtain rfl : v = t := hX ⟨hv.1.le, (hv.2.trans hcI.2).le⟩ (Ioo_subset_Icc_self ht1) (ev.trans hft.symm)
  have hκ : κ v ∈ Ioo (0 : ℝ) 1 := κ3 ⟨le_rfl, hv.2⟩
  have eq : d.embed (realPt d.foot) = d.embed (realPt (1 + d.foot - 1)) := by congr 2; ring
  have eo : (d.old .right).run (κ v) = d.embed (realPt d.foot) := by
    obtain ⟨y', -, e1, e2⟩ := κ4 v ⟨le_rfl, hv.2.le⟩
    rw [e2, N72_3Fin.real_inj ((N72_7Fin.emb_em hg q3.rcd).1 (real_cl _) (real_cl _) (e1.symm.trans ev)), ← eq]
  have e4 : coneProjection ((d.old .right).run (κ v)) = coneProjection ((banks p x .left).run v) := by rw [eo, eq, proj_down q3.rcd, ← hft]
  have hpr : coneProjection ((d.old .right).run (κ v)) = coneProjection (pt P) := by rw [e4, hPt]
  obtain ⟨P', hP', e3⟩ := half_of_proj hP hpr
  obtain ⟨e, heE, heO, hray⟩ := a4 q1 q2 d q3 (κ v) hκ (by rw [hpr]; exact proj_disc hP)
  rw [e3] at heO hpr
  have hPO : coneProjection (pt P) ∈ e.O := hpr ▸ heO
  obtain ⟨m, n, m', n', ea, c1, c2⟩ := cal_copy (x := x) hp hcr (hG e heE) hP hP' (turn_up hg q3.rcd (hft.symm.trans hPt) (eq.symm.trans (eo.symm.trans e3))) hpr heO
  obtain ⟨i₀, hi₀⟩ := hray m' n' (by rw [e3]; exact c2)
  rw [← ea] at hi₀
  obtain ⟨r₀, hr₀, hr0, hbef⟩ := before_copy hg hp q2 q3 hcr hcI ec ht hft
  have aft : ∃ u > v, ∃ κ' : ℝ → ℝ, κ' v = κ v ∧ ContinuousOn κ' (Icc v u) ∧ StrictMonoOn κ' (Icc v u) ∧
      ∀ r ∈ Icc v u, coneProjection ((d.old .right).run (κ' r)) = coneProjection ((banks p x .left).run r) :=
    ⟨c, ht.2, κ, rfl, κ1, κ2, fun r hr => by obtain ⟨y', -, e1, e2⟩ := κ4 r hr; rw [e1, e2, proj_down q3.rcd]⟩
  have wall : ∃ r₀ < v, ∀ u ∈ Ioo r₀ v, coneProjection ((banks p x .left).run u) ∈ e.O → Cal p e x .left (ang p .left m n) (value ((banks p x .left).run u)) →
      ∃ i, Runs p e x (ang p .left m n) (z i) (banks p x .left) u :=
    ⟨r₀, hr₀, fun u hu h4 h5 => a3 ⟨e, heE⟩ q1 q2 d q3 .left c hcI ec u ⟨hr0.trans hu.1, hu.2.trans ht.2⟩ (hbef u hu) h4 m n h5⟩
  obtain ⟨i, hi⟩ : ∃ i, Runs p e x (ang p .left m n) (z i) (banks p x .left) v := by
    rcases lt_or_ge p.K 6 with h6 | h6
    · obtain ⟨w, Z, g, R, W, l, σ, ν, hmem, hS, eo'⟩ := a5 h6 q1 q2 d q3 c hcI ec v ht hft
      have m0 : R.center ∈ R.base := ⟨by linarith [hS.rad], by linarith [hS.rad]⟩
      have e5 : ν R.center = κ v := q3.lap.2.1 (Ioo_subset_Icc_self (hS.oldi m0)) (Ioo_subset_Icc_self hκ) (eo'.trans eo.symm)
      exact runs_of_back (hG e heE).isOpen hS hX ht1 (a2 ⟨e, heE⟩) (fun i j R' τ β hB => a1 ⟨e, heE⟩ i j (.left, m, n) (.left, m, n) w Z g hmem R' τ β hB)
        (e5 ▸ hi₀) hP hPt c1 hPO (e5 ▸ aft) wall
    · have dis : ∃ r₀ < v, ∀ u ∈ Ioo r₀ v, ∀ r ∈ Icc 0 (κ v), coneProjection ((d.old .right).run r) ≠ coneProjection ((banks p x .left).run u) :=
        ⟨r₀, hr₀, fun u hu r hr => by obtain ⟨y, hy, h7⟩ := κ0 r hr; rw [h7]; exact proj_ne q3 hy (hbef u hu)⟩
      have c1' := c1
      obtain ⟨D, F, α, W', c', z₀, hz₀, hF'⟩ := c1'
      exact runs_of_meet (hG e heE).isOpen hX ht1 (a2 ⟨e, heE⟩) hi₀ (fun τ₁ b1 b2 i τ b3 b4 => wide_co c' hκ.1 ⟨P, ⟨z₀, hz₀, hF'⟩, hPt⟩ e4 dis ((a2 ⟨e, heE⟩).fine .left m n i₀)
        ((a2 ⟨e, heE⟩).fine .left m n i) (a1' ⟨e, heE⟩ h6 i₀ i (.left, m, n)) b1 b2 b3 b4) hP hPt c1 hPO aft wall
  refine rid_of_runs hX ht1 ((a2 ⟨e, heE⟩).fine .left m n i) ((a2 ⟨e, heE⟩).rds .left m n i) hi (fun P₁ _ hP₁ => ?_) P hP hPt
  rw [← OnePoint.coe_injective (hPt.symm.trans hP₁)]; exact c1

/-- **B3 (a), (b).** -/
theorem copyRid_of (h1 : OldRay) (h2 : WallRay) (h3 : CopyStage) : CopyRid := copyRid_of_parts (copyLap_of h1) (copyFoot_of h1 h2 h3)

end IGBlueprint.Lib.N72_8Fin
