import IGBlueprint.Lib.N35_3FinStpLead
import IGBlueprint.Lib.N35_3FinStpDet

/-!
# Node 35.3: the short step

`step35_of`: `Step35` from the stopping times of the second branch (`Stop35`) and the change of target at a common cut
(`RebaseLift35`). The comparison near the start is `zeroLift35`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

/-- Rational angles are dense on the circle. -/
theorem exists_rat_cis35 (x : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ q : ℚ, ‖cis x - cis q‖ < ε := by
  have ho : IsOpen {y : ℝ | ‖cis x - cis y‖ < ε} :=
    isOpen_lt (continuous_const.sub continuous_cis35).norm continuous_const
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨x, by simpa using hε⟩
  exact ⟨q, hq⟩

/-- **The short step**, from the stopping times and the change of target. -/
theorem step35_of (hS : Stop35) (hR : RebaseLift35) : Step35 := by
  intro K w hK hw v u hv hu hne hiv hiu p
  have hK0 : 0 < K := by linarith
  have hC : w.diskConstant K u = w.diskConstant K v := diskConst35 K w hK hw.1 v hv u hu
  obtain ⟨σ, hσ, hstop⟩ := hS K w hK hw v u hv hu hne hiv hiu p
  have hreb := hR K w hK hw v u hv hu hne hiv hiu
  obtain ⟨hla, hta, -, -, hlaw, -⟩ := hiv
  obtain ⟨hlb, htb, -, -, hlawu, -⟩ := hiu
  have hta' : -2 < (w.circular K v).total := by rw [hta]; linarith
  have htb' : -2 < (w.circular K u).total := by rw [htb]; linarith
  -- the first branch
  have hv1 := ae_good35 hK0 hla hta' (w.diskConstant K v)
  have hv2 : ∀ᵐ x ∂diskK K 0 (w.diskConstant K v) (w.circular K v), ∀ (k : ℤ) (q ρ : ℚ), (ρ:ℝ) < 1 →
      ExitRel35 K (w.diskConstant K v) ((u-v)/(u-star v)) k (cis q) ρ (x.1.record (w.circular K v) p,
        (x.1.rest p, x.1.rechart ((w.circular K v).strength K) (chi K) 0 p x.2)) := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun q => ae_all_iff.2 fun ρ => ?_
    by_cases hρ : (ρ:ℝ) < 1
    · filter_upwards [exit_event35 hK hla hta (w.diskConstant K v) p ((u-v)/(u-star v)) k
        (Lib.norm_cis (q:ℝ)) hρ] with x hx _
      exact hx
    · exact ae_of_all _ fun x h => (hρ h).elim
  rw [← hlaw.2] at hv1 hv2
  -- the second branch
  have hu1 := ae_good35 hK0 hlb htb' (w.diskConstant K u)
  have hu2 := ae_all_iff.2 fun n => restart_read35 (C := w.diskConstant K u) hK0 hlb htb' (hσ n)
  rw [← hlawu.2] at hu1 hu2
  filter_upwards [hstop, hreb, ae_of_ae_map hlaw.1 hv1, ae_of_ae_map hlaw.1 hv2, ae_of_ae_map hlawu.1 hu1,
    ae_of_ae_map hlawu.1 hu2] with h h1 h2 hg hx hg2 hx2
  intro r hz s hs he q' hpq hcap
  obtain ⟨n, hn⟩ := h1 hz ⟨s, hs, he⟩
  obtain ⟨θ, c, hc, hpull, hT0, hfield, hinv⟩ := h2 p (σ n (radialTarget K w u h)) hz hn
  obtain ⟨k, hk⟩ := recAut_eq35 hg hg2 hv hu (w.circular K v) hz hc hinv hT0
  have hnc : ‖r.g p ((u-v)/(u-star v))‖ = ‖c‖ := by
    rw [← hT0]
    unfold mob35
    rw [mul_zero, add_zero, zero_add, div_one, norm_mul, Lib.norm_cis, one_mul]
  have hc' : ‖c‖ < 1 := mem_ball_zero_iff.1 hc
  have hc0 := norm_nonneg c
  obtain ⟨q, hq⟩ := exists_rat_cis35 (r.W p) (ε := (1-‖c‖)/1000) (by linarith)
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show (1-‖c‖)/80 < (1-‖c‖)/60 by linarith)
  have hthr' := hx k q ρ (by linarith) (hq.trans (by linarith)) (by
    show ‖cis (r.W p) - cis q‖ + ρ <
      (1-‖((recAut35 ((u-v)/(u-star v)) k (r.record (w.circular K v) p)).2:ℂ)‖)/50
    rw [hk]
    show ‖cis (r.W p) - cis q‖ + ρ < (1-‖c‖)/50
    linarith)
  have e1 : reading35 K (w.diskConstant K v) ((recAut35 ((u-v)/(u-star v)) k (r.record (w.circular K v) p),
      r.atCut (w.circular K v) p),
      r.rechart ((w.circular K v).strength K) (chi K) 0 p (diskTargetField K v h)) =
      ((radialTarget K w u h).rest (σ n (radialTarget K w u h))).path.map (sphT35 (mob35 θ c)) := by
    have h3 := hx2 n
    rw [hk]
    rw [hpull, hfield, hC] at h3
    refine (congrArg (fun P => mapY35 (((θ, ⟨c, hc⟩) : Aut35), P)) h3.symm).trans ?_
    rw [pathM_eq35 (fine_rest35 hg2 _)]
    exact mapY_eq35 (fine_rest35 hg2 _) (θ, ⟨c, hc⟩)
  have e2 := pathM_eq35 (fine_rest35 hg p)
  have hthr2 := (congrArg (fun P : Curve => P.through (out35 (cis q) ρ)) e1).symm.trans
    (hthr'.trans (congrArg (fun P : Curve => P.through (out35 (cis q) ρ)) e2))
  exact step_det35 hg hg2 hv hu hc hn hinv hT0 (Lib.norm_cis (q:ℝ)) (by linarith)
    (by rw [hnc]; show ‖cis (r.W p) - cis q‖ + _ < _; linarith) hthr2 hs he hpq hcap

end IGBlueprint.Lib.N35_3
