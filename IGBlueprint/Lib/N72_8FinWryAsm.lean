import IGBlueprint.Lib.N72_8FinWryDefs
import IGBlueprint.Lib.N72_8FinWryAng
import IGBlueprint.Lib.N72_8FinLan
import IGBlueprint.Lib.N72_8FinRidStp
import IGBlueprint.Lib.N72_8FinHelCur
import IGBlueprint.Lib.N72_8FinOryTrn

/-!
# Node 72.8, `WallRay`: the assembly

**`wallRay_of`**: `WallRay` from `WallMeet` and `InnerOpen`. By `InnerOpen` the bank is seen, so it rides at the angle of its side. By `WallMeet` a listed ray of some angle of the sheets
runs along it, so it rides at the angle of this ray too. By `Wry.ride_turn` the two angles differ by turns, and turns do not change a ray (`Ory.ray_turns`).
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
open IGBlueprint.Lib.N72_7Fin (Cur seam)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N62_8Fin (Sample)
open Lan

variable {p : ConeProfile} {C : Set Sample} {e : N72_2Fin.Frame} {x : DiskPair} {s : Side}

/-- **A curve along which a ray of the angle `φ` runs** rides at the angle `φ - θ + s.θ`, where `θ` is the right angle. (The proof is that of `Lan.rid_of_runs`.) -/
theorem rides_of_runs {X : Curve} (hX : X.Simple) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {θ φ : ℝ} {z P : ℂ} (_hP : P ∈ H) (hPt : X.run t = pt P)
    (hf : N28_2Fin.Fine (around hWin z) (halfRay (dual p.K) φ (dat p e) z (out p e x)))
    (hR : ∀ A : Curve, A.Simple → ∀ t ∈ Ioo (0 : ℝ) 1, Along (dual p.K) φ (dat p e) z (out p e x) A t → Goi.Rides C (dual p.K) φ (out p e x) A t)
    (hr : Runs p e x φ z X t) (hc : Cal p e x s θ P) :
    ∃ W : Window, points W ⊆ H ∧ P ∈ points W ∧ InjOn (localCoord coneProjection) (points W) ∧ Goi.Rides C (dual p.K) (φ - θ + s.θ) (Goi.plane p x W) X t := by
  obtain ⟨D, F, α, W, c, z₀, hz₀, hF⟩ := hc
  obtain ⟨o, g, -, g2, g3⟩ := cht_inv c
  have mP : P ∈ F '' D := ⟨z₀, hz₀, hF⟩
  refine ⟨W, c.half, by rw [← hF]; exact c.maps hz₀, c.proj, rides_shift (θ := φ) ?_⟩
  rw [show φ - θ + s.θ - φ = s.θ - θ by ring]
  obtain ⟨τ, hτ, hG⟩ := hr
  have key : ∀ {w : ℂ}, w ∈ F '' D → F (value (tof e (pt w))) = w ∧ value (tof e (pt w)) ∈ D := fun {w} hw => by rw [g3 w hw]; exact ⟨(g2 w hw).2, (g2 w hw).1⟩
  refine rides_of_along hR hX ht (by rw [hPt]; exact OnePoint.coe_ne_infty _) hτ (N43_2Fin.locArc_of_fine hf τ hτ) c.opn c.up c.diff c.inj c.maps c.lift c.fld ?_ ?_
  · have h1 := hG.pos
    rw [h1]
    show value (tof e (X.run t)) ∈ D
    rw [hPt]; exact (key mP).2
  · have h1 : ∀ᶠ r in 𝓝 t, X.run r ∈ pt '' (F '' D) := (N17_2Window.continuous_run X).continuousAt.eventually
      ((OnePoint.isOpenEmbedding_coe.isOpenMap _ o).mem_nhds (by rw [hPt]; exact ⟨P, mP, rfl⟩))
    refine Germ.trans (y := fun r => F (value (tof e (X.run r)))) (N43_2Fin.germ_of_eq (h1.mono fun r hr => ?_)) (N65_4Fin.germ_map hG F)
    obtain ⟨w, hw, e1⟩ := hr
    show value (X.run r) = F (value (tof e (X.run r)))
    rw [← e1]; exact (key hw).1.symm

/-- **A listed ray of some angle of the sheets is one of the right angle**, along a curve which rides at the angle of the side (deterministic). -/
theorem runs_right (hp : p.good) (hC : Rig (dual p.K) C) {z : ℕ → ℂ} (ok : RayOk C p e z (out p e x))
    (ht : ∀ (m n : ℤ) (i : ℕ), ∀ j : ℤ, N43_2Fin.Xr (dual p.K) (ang p s m n + 2 * π * j) (dat p e) (z i) (out p e x) = N43_2Fin.Xr (dual p.K) (ang p s m n) (dat p e) (z i) (out p e x) ∧
      N43_2Fin.Lv (dual p.K) (ang p s m n + 2 * π * j) (dat p e) (z i) (out p e x) = N43_2Fin.Lv (dual p.K) (ang p s m n) (dat p e) (z i) (out p e x))
    {X : Curve} (hX : X.Simple) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {P : ℂ} (hP : P ∈ H) (hPt : X.run r = pt P) (hrid : Rid C p x s X r) {m n : ℤ}
    (hc : Cal p e x s (ang p s m n) P) (h : ∃ m' n' : ℤ, ∃ i, Runs p e x (ang p s m' n') (z i) X r) : ∃ i, Runs p e x (ang p s m n) (z i) X r := by
  obtain ⟨m', n', i, hi⟩ := h
  obtain ⟨W, w1, w2, w3, w4⟩ := rides_of_runs hX hr hP hPt (ok.fine s m' n' i) (ok.rds s m' n' i) hi hc
  obtain ⟨δ, hδ, d1, d2, d3⟩ := hrid P hP hPt
  let W' : Window := W ⊓ win (ball P δ)
  have e1 : points W' = points W ∩ ball P δ := by
    show points W ∩ points (win (ball P δ)) = _
    rw [show points (win (ball P δ)) = ball P δ from isOpen_ball.interior_eq]
  have hP' : P ∈ points W' := by rw [e1]; exact ⟨w2, mem_ball_self hδ⟩
  have hle : W' ≤ W := inf_le_left
  have q1 := d3 W' (by rw [e1]; exact inter_subset_right) hP'
  have q2 := Goi.rides_mono w4 hle (fun w hw => by rw [← OnePoint.coe_injective (hPt.symm.trans hw)]; exact hP') hr
  rw [plane_restrict w1 w3 hle] at q2
  obtain ⟨j, hj⟩ := Wry.ride_turn (N47_2Fin.dual_flowing hp.1) hC hX hr q1 q2
  have e2 : ang p s m' n' = ang p s m n + 2 * π * j := by linarith
  obtain ⟨τ, hτ, hG⟩ := hi
  rw [e2, (ht m n i j).2] at hτ
  rw [e2, (ht m n i j).1] at hG
  exact ⟨i, τ, hτ, hG⟩

/-- **`WallRay`** from `WallMeet` and `InnerOpen`. -/
theorem wallRay_of (h42 : N72_2Fin.Open42_2L) (h1 : WallMeet) (h2 : InnerOpen) : WallRay := by
  intro p hp e he z hz S hS
  have hk : flowing (dual p.K) := N47_2Fin.dual_flowing hp.1.1
  obtain ⟨C, hC⟩ := exists_rig hk
  obtain ⟨S₁, hS₁, hrid⟩ := ridOfSeen p hp.1 C hC
  have hH : ∀ i, z i ∈ H := fun i => hz.1 ⟨i, rfl⟩
  have _ := N62_8Fin.countable_side
  have k1 := out_ae he (ae_all_iff.2 fun s : Side => ae_all_iff.2 fun m : ℤ => ae_all_iff.2 fun n : ℤ => ae_all_iff.2 fun i : ℕ =>
    Ory.ray_turns hk (N47_2Fin.outerSteps_valid p.K e.word) (hH i) (ang p s m n))
  filter_upwards [h1 p hp e he z hz S hS, h2 p hp S₁ hS₁, facts_all h42 hp hS₁, rayOk_ae hp.1 hC he hz, k1] with x a1 a2 a3 a4 a5 q1 q2 d q3 s c hc hcs r hr h3 h4 m n h5
  have hX : (banks p x s).Simple := (bank_half q2 s).1
  have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hc.2⟩
  have hP : value ((banks p x s).run r) ∈ H := by
    obtain ⟨D, F, α, W, c', z₀, hz₀, hF⟩ := h5
    rw [← hF]; exact c'.half (c'.maps hz₀)
  have hPt : (banks p x s).run r = pt (value ((banks p x s).run r)) := by
    generalize (banks p x s).run r = q at hP
    induction q using OnePoint.rec with
    | infty => exact absurd hP (by show ¬ (0 : ℝ) < (0 : ℂ).im; simp)
    | coe w => rfl
  exact runs_right hp.1 hC a4 (a5 s) hX hr1 hP hPt
    (hrid x s _ hX r hr1 (SeenP.of_seen (a2 q1 q2 d (Cur.of_facts (a3 q1) q3) s c hc hcs r hr h3))) h5 (a1 q1 q2 d q3 s c hc hcs r hr h3 h4)

end IGBlueprint.Lib.N72_8Fin
