import IGBlueprint.Lib.N72_8FinLjrCap
import IGBlueprint.Lib.N72_8FinLstWal

/-!
# Node 72.8, `LandJoinR`: probes which join the wall in a small disc

`probe_small`: as `Lst.probe_at`, but the part of the probe up to the time at which it leaves the wall is in a disc of any given small radius.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljs

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_4Fin (gap fut rad hb dfl TestFamily Fut Prb.Jn)
open IGBlueprint.Lib.N62_8Fin (Sample)
open Lst (pfl Prs Tok)

/-- **The probes close to a contact, in a small disc.** -/
theorem probe_small {p : ConeProfile} {S : Set Sample} {c : ℝ} (hc : 1 < c) {𝒯 : Side → ℕ → TestFamily} {B : (s : Side) → (j : ℕ) → (q : ℚ) → Set (Fld (hCap (rad q)))}
    (hT : Tok S p c 𝒯 B) {u : DiskPair} {d : IGBlueprint.ConeCollision} (hd : Fut p u d) {s : Side} {j : ℕ} (hj : 1 ≤ j) (hg : 0 < gap p s j) {w : ℝ} {g : DiskField}
    (hP : Prs p 𝒯 w g d) {t : ℝ} (ht : t ∈ d.trueVisits s j) : ∃ ρ > 0, ∀ ε > 0, ε * c ≤ ρ → ∀ δ > 0, ∃ q : ℚ, (q : ℝ) ∈ Ioo (d.reading s t) (d.reading s t + δ) ∧ ρ ≤ rad q ∧
      ∃ C G Z v b c₁ c₂ θ, N72_4Fin.Prb.Jn (dual p.K) (gap p s j / lam (dual p.K) - 2) univ c (d.walls s) t q (ε * c)
          (shift (dfl p w g s (hb q (ε * c))) (period (dual p.K))) C G Z v b c₁ c₂ θ ∧
        restrictField (hCap (rad q)) G = coordField (hCap (rad q)) (fun y => y + ((q : ℝ) : ℂ)) (fun _ => 0) (chi (dual p.K)) (pfl p w g s q) ∧
        (Word.adjacent (gap p s j / lam (dual p.K) - 2) (-2-(gap p s j / lam (dual p.K) - 2))).ready ∧
        (Word.adjacent (gap p s j / lam (dual p.K) - 2) (-2-(gap p s j / lam (dual p.K) - 2)), (C, G)) ∈ 𝒯 s j := by
  have hc0 : 0 < c := one_pos.trans hc
  obtain ⟨hn, ρ, hρ, -⟩ := Lst.probe_at hc hT hd hj hg (hP s j · hj hg) ht
  set x := d.reading s t with hx
  have hcx : x ∈ Ioo ((j:ℝ) - 1) (j + d.foot) := N72_4Fin.Prb.cell ht
  set m := (j + d.foot - x)/2 with hmd
  have hm0 : 0 < m := by rw [hmd]; linarith [hcx.2]
  set ρ := min (x - (j - 1)) m / 2 with hρ
  have hρ0 : 0 < ρ := half_pos (lt_min (by linarith [hcx.1]) hm0)
  refine ⟨ρ, hρ0, fun ε hε hερ δ' hδ' => ?_⟩
  obtain ⟨δ, hδ, h1⟩ := hP s j t hj hg ht (ε / 2) (half_pos hε)
  obtain ⟨q, hq, hoff⟩ := N72_4Fin.Prb.off_right hd hj hg ht hn (δ := min δ' (min δ (min m (ε / 2)))) (lt_min hδ' (lt_min hδ (lt_min hm0 (half_pos hε))))
  have k1 : (q : ℝ) < x + δ' := hq.2.trans_le (by linarith [min_le_left δ' (min δ (min m (ε / 2)))])
  have k2 : (q : ℝ) < x + min δ (min m (ε / 2)) := hq.2.trans_le (by linarith [min_le_right δ' (min δ (min m (ε / 2)))])
  have k3 : (q : ℝ) < x + δ := k2.trans_le (by linarith [min_le_left δ (min m (ε / 2))])
  have k4 : (q : ℝ) < x + min m (ε / 2) := k2.trans_le (by linarith [min_le_right δ (min m (ε / 2))])
  have hrad : ρ ≤ rad q := N72_4Fin.Prb.rad_low hd.root.foot.2 hcx ⟨hq.1, k4.trans_le (by linarith [min_le_left m (ε / 2)])⟩
  obtain ⟨C, G, hQ, hJ⟩ := h1 q ⟨hq.1, k3⟩ hoff
  have hεc : 0 < ε * c := mul_pos hε hc0
  have hG : restrictField (hCap (rad q)) G = coordField (hCap (rad q)) (fun y => y + ((q : ℝ) : ℂ)) (fun _ => 0) (chi (dual p.K)) (pfl p w g s q) := hQ.field
  -- the field of the probe in the smaller half disc
  have hG' : restrictField (hCap (ε * c)) G = coordField (hCap (ε * c)) (fun y => y + ((q : ℝ) : ℂ)) (fun _ => 0) (chi (dual p.K)) (shift (dfl p w g s (hb q (ε * c))) (period (dual p.K))) := by
    have hle : ε * c ≤ rad q := hερ.trans hrad
    have h2 := congrArg (restrictField (hCap (ε * c))) hG
    rw [N21_2Fin.restrict_restrict (Ljr.cap_le hle) (N24_1Fin.hCap_le_hWin _)] at h2
    rw [h2, N72_4Fin.Pex.fld_eq (p := p) (w := w) (z := q) (s := s) hεc (hle.trans (Ljr.rad_4 q)) g (period (dual p.K)), ← Ljr.fld_one p w g s (hρ0.trans_le hrad) hle]
    unfold coordField
    refine N21_2.restrictField_pullAdd (Ljr.cap_le hle) (by fun_prop) (add_left_injective _).injOn (fun y hy => ?_) (by fun_prop) _
    rw [N27_1Q3.points_hCap] at hy
    have h3 : 0 < y.im := hy.1
    exact N72_4Fin.mem_hb.2 ⟨by simpa using h3, by rw [add_sub_cancel_right]; exact mem_ball_zero_iff.1 hy.2⟩
  obtain ⟨Z, v, b, c₁, c₂, θ, hJn⟩ := N72_4Fin.Prb.joined (R := ε * c) (fun v hv => (hT s j v hQ.ready hv).1) (hd.root.walls s).2.1 (by
    rw [abs_lt]; exact ⟨by linarith [hq.1], by linarith [k4, min_le_right m (ε / 2)]⟩) (by rw [mul_div_cancel_right₀ _ hc0.ne']; linarith) ⟨hQ.ready, hQ.mem, hQ.graph, hG'⟩ hJ
  exact ⟨q, ⟨hq.1, k1⟩, hrad, C, G, Z, v, b, c₁, c₂, θ, hJn, hG, hQ.ready, hQ.mem⟩

end IGBlueprint.Lib.N72_8Fin.Ljs
