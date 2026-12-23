import IGBlueprint.Lib.N72_8FinLanCor
import IGBlueprint.Lib.N72_8FinLanAng
import IGBlueprint.Lib.N72_8FinRra
import IGBlueprint.Lib.N72_8FinFrh
import IGBlueprint.Lib.N59_1FinInr
import IGBlueprint.Lib.N43_1Fin
import IGBlueprint.Lib.N72_8FinWid
import IGBlueprint.Lib.N72_7FinGeo
import IGBlueprint.Lib.N31_2FinG

/-!
# Node 72.8, B1: the banks ride at the landings and at the start of the lap

`rayOk_ae`: the listed rays of a frame are as `RayOk` asks, almost surely. `rid_ae`: a bank rides at each time where a stage of a family runs through (`Staged`).
**`landRid_of`**, **`startRid_of`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_2Fin (markedLaw)
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N72_7Fin (seam)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N69_3Fin (heldS)
open Lan

variable {p : ConeProfile} {C : Set Sample}

/-- The outward field of a frame has a law which is absolutely continuous with respect to that of its data. -/
theorem out_ae {e : N72_2Fin.Frame} (he : e.Good p) {Q : HField → Prop} (hQ : ∀ᵐ h ∂(dat p e).law, Q h) : ∀ᵐ x ∂markedLaw p, Q (out p e x) := by
  have m2 : Measurable (centeredOut (dual p.K)) := N56_9Fin.meas_out _
  have h1 : ∀ᵐ g ∂e.word.field p.K, Q (centeredOut (dual p.K) g) := by
    refine ae_of_ae_map (f := centeredOut (dual p.K)) m2.aemeasurable ?_
    rw [N56_9Fin.out_law]; exact hQ
  exact ae_of_ae_map he.meas (he.law.ae_le h1)

/-- **The listed rays of a frame.** -/
theorem rayOk_ae (hp : p.good) (hC : Rig (dual p.K) C) {e : N72_2Fin.Frame} (he : e.Good p) {z : ℕ → ℂ} (hz : denseList hWin z) : ∀ᵐ x ∂markedLaw p, RayOk C p e z (out p e x) := by
  refine out_ae he ?_
  have hk : flowing (dual p.K) := N47_2Fin.dual_flowing hp.1
  have hb : (dat p e).valid := N47_2Fin.outerSteps_valid p.K e.word
  have hH : ∀ i, z i ∈ H := fun i => hz.1 ⟨i, rfl⟩
  have _ := N62_8Fin.countable_side
  have h1 := ae_all_iff.2 fun s : Side => ae_all_iff.2 fun m : ℤ => ae_all_iff.2 fun n : ℤ => ae_all_iff.2 fun i : ℕ => N43_2Fin.ae_fine_half (θ := ang p s m n) hk hb (hH i)
  have h2 := ae_all_iff.2 fun s : Side => ae_all_iff.2 fun m : ℤ => ae_all_iff.2 fun n : ℤ => ae_all_iff.2 fun i : ℕ =>
    N43_2Fin.ae_escape (θ := ang p s m n) N31_2Fin.n31_2 hk hb (hH i)
  have h3 := ae_all_iff.2 fun s : Side => ae_all_iff.2 fun m : ℤ => ae_all_iff.2 fun n : ℤ => ae_all_iff.2 fun i : ℕ => ae_all_iff.2 fun j : ℕ =>
    N59_1Fin.half_keep hk hb (ang p s m n) (hH j) (hH i)
  have h4 := ae_all_iff.2 fun s : Side => ae_all_iff.2 fun m : ℤ => ae_all_iff.2 fun n : ℤ => ae_all_iff.2 fun i : ℕ => rayRid p.K hp.1 C hC (ang p s m n) (dat p e) hb (z i) (hH i)
  filter_upwards [h1, h2, h3, h4] with h a1 a2 a3 a4
  exact ⟨a1, a2, a3, a4⟩

/-- The projection of the half-plane is in the disc. -/
theorem proj_disc {P : ℂ} (hP : P ∈ H) : coneProjection (pt P) ∈ disc := by
  rw [N72_6Fin.cone_pt (Goi.ne0 hP)]
  refine ⟨_, ?_, rfl⟩
  show _ ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact N72_6Fin.Car.turn_neg hP

/-- A point of the cover over the disc, whose projection is that of a point of the half-plane, is in the half-plane. -/
theorem half_of_proj {q : Sph} {P : ℂ} (hP : P ∈ H) (h : coneProjection q = coneProjection (pt P)) : ∃ P₁ ∈ H, q = pt P₁ := by
  have hd := proj_disc hP
  induction q using OnePoint.rec with
  | infty => 
    have h1 : coneProjection pole = coneProjection (pt P) := h
    rw [← h1, N72_7Fin.cone_pole] at hd
    exact absurd hd N72_7Fin.one_disc
  | coe z =>
    have h0 : z ≠ 0 := fun e => by
      subst e
      have h1 : coneProjection (pt 0) = coneProjection (pt P) := h
      rw [N72_5Fin.cone_zero, N72_6Fin.cone_pt (Goi.ne0 hP)] at h1
      exact Complex.exp_ne_zero _ (OnePoint.coe_injective h1).symm
    refine ⟨z, ?_, rfl⟩
    have h1 : coneProjection (pt z) ∈ disc := by rw [show coneProjection (pt z) = coneProjection (pt P) from h]; exact hd
    rw [N72_6Fin.cone_pt h0] at h1
    obtain ⟨w, hw, e1⟩ := h1
    have h2 : w = Complex.exp (coverTurn z) := OnePoint.coe_injective e1
    have h3 : ‖w‖ < 1 := by
      have h4 : w ∈ ball (0 : ℂ) 1 := hw
      rwa [mem_ball_zero_iff] at h4
    rw [h2, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp, show (coverTurn z).re = -(z.im / Complex.normSq z) by simp [coverTurn, Complex.div_re, neg_div]] at h3
    show 0 < z.im
    by_contra hn
    linarith [div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (Complex.normSq_nonneg z)]

/-- **A bank rides where a held stage runs through**, almost surely: at the times `t` not after the seam, for which the family has a stage. -/
theorem rid_ae (h1 : OldRay) (h2 : WallRay) (hp : Fit p) (hC : Rig (dual p.K) C) {Φ : DiskPair → IGBlueprint.ConeCollision → ((HeldStage → Prop) → Prop) → Prop}
    (hS : Staged p Φ) {Ψ : DiskPair → IGBlueprint.ConeCollision → Prop} (S : WalkTests) (hF : Full (dual p.K) S)
    (hK : ∀ x d Q, (∀ s, (banks p x s).Simple) → (∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s → ∀ t ∈ Ioc (0 : ℝ) c, (banks p x s).run t ∈ half →
      Q (StageAt p x d s (banks p x s) t) → Rid C p x s (banks p x s) t) → Φ x d Q → Ψ x d) : AtCur p S Ψ := by
  obtain ⟨w, P, ⟨f1, f2, f3⟩, hS⟩ := hS
  obtain ⟨E, hE, hG, hold⟩ := h1 p hp
  have hgood : p.good := hp.1
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℂ, denseList hWin z := N43_1Fin.exists_dense hWin ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩
  have _ := N62_8Fin.countable_side
  have _ := hE.to_subtype
  have k1 := hS (fun n => {y | ∀ e : E, Frh.Cont (dual p.K) (dat p e.1) z (lst p) (out p e.1 y.1) (heldS (dual p.K) (w n, 0) y.2)}) (fun n => by
    have := f1 n
    exact ae_all_iff.2 fun e : E => Frh.frame_cont hgood (hG e.1 e.2) hz (lst p) measurable_fst.aemeasurable (f2 n) (f3 n)) S hF
  have k2 := ae_all_iff.2 fun e : E => rayOk_ae hgood hC (hG e.1 e.2) hz
  have k3 := ae_all_iff.2 fun e : E => h2 p hp e.1 (hG e.1 e.2) z hz S hF
  filter_upwards [k1, k2, k3, hold z hz S hF] with x a1 a2 a3 a4 q1 q2 d q3
  refine hK x d _ (fun s => (bank_half q2 s).1) (fun s c hc hcs t ht hh hQ => ?_) (a1 q1 q2 d q3)
  obtain ⟨n, g, hg, R, q, W, l, r, σ, ν, hSt⟩ := hQ
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hc.2⟩
  obtain ⟨P₀, hP, hPt⟩ := hh
  have hPt : (banks p x s).run t = pt P₀ := hPt.symm
  have m0 : R.center ∈ R.base := ⟨by linarith [hSt.rad], by linarith [hSt.rad]⟩
  have e1 : coneProjection ((d.old .right).run (ν R.center)) = coneProjection (pt P₀) := by
    rw [← hSt.old _ m0, ← hSt.at_, (hSt.run t ⟨hSt.time.2.1.le, hSt.time.2.2.1.le⟩).2, hPt]
  have hd := proj_disc hP
  obtain ⟨e, heE, heO, hray⟩ := a4 q1 q2 d q3 (ν R.center) (hSt.oldi m0) (e1 ▸ hd)
  -- the angle on the old side
  obtain ⟨P₁, hP₁, hPo⟩ := half_of_proj hP e1
  obtain ⟨m₀, n₀, hcal₀⟩ := angStep p hp e (hG e heE) x .right P₁ hP₁ (by rw [← hPo]; exact heO)
  obtain ⟨i₀, hi₀⟩ := hray m₀ n₀ (by rw [hPo]; exact hcal₀)
  have hPO : coneProjection (pt P₀) ∈ e.O := e1 ▸ heO
  obtain ⟨m, n', hcal⟩ := angStep p hp e (hG e heE) x s P₀ hP hPO
  have hX : (banks p x s).Simple := (bank_half q2 s).1
  obtain ⟨i, hi⟩ := runs_of_stage (hG e heE).isOpen hSt hX (a2 ⟨e, heE⟩) (hg ⟨e, heE⟩) hi₀ hP hPt hcal hPO fun v hv h3 h4 h5 =>
    a3 ⟨e, heE⟩ q1 q2 d q3 s c hc hcs v ⟨hv.1, hv.2.trans_le ht.2⟩ h3 h4 m n' h5
  refine rid_of_runs hX ht1 ((a2 ⟨e, heE⟩).fine s m n' i) ((a2 ⟨e, heE⟩).rds s m n' i) hi fun P' _ hP' => ?_
  rw [← OnePoint.coe_injective (hPt.symm.trans hP')]; exact hcal

/-- **B1: the banks ride at their landings.** -/
theorem landRid_of (h1 : OldRay) (h2 : WallRay) (h3 : LandStage) : LandRid := by
  intro p hp C hC S hF
  refine rid_ae h1 h2 hp hC (h3 p hp) S hF fun x d Q _ h4 h5 s c hc hcs t ht y hy hn => ?_
  intro P hP hPt
  have hh : (banks p x s).run t ∈ half := ⟨P, hP, hPt.symm⟩
  exact h4 s c hc hcs t (Ioo_subset_Ioc_self ht) hh (h5 s c hc hcs t ht y hy hh hn) P hP hPt

/-- **B1: the left bank rides at the start of the lap** above the critical weight. -/
theorem startRid_of (h1 : OldRay) (h2 : WallRay) (h3 : StartStage) : StartRid := by
  intro p hp hc C hC S hF
  refine rid_ae h1 h2 hp hC (h3 p hp hc) S hF fun x d Q _ h4 h5 t ht hy => ?_
  intro P hP hPt
  exact h4 .left t ht hy t ⟨ht.1, le_rfl⟩ ⟨P, hP, hPt.symm⟩ (h5 t ht hy) P hP hPt

end IGBlueprint.Lib.N72_8Fin
