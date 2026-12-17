import IGBlueprint.Lib.N15_1Gt4Germ
import IGBlueprint.Lib.N1_3M3
import QuantumZipper.Proofs.Thm18.LWFarCondFlow

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_2

open IGBlueprint

/-- **The flow screen** of a driver up to a lifetime: at every positive time before the lifetime,
a half-disc around `0` is swallowed. -/
def FlowScreen (W : ℝ≥0 → ℝ) (life : ℝ≥0∞) : Prop :=
  ∀ v : ℝ≥0, 0 < v → (v : ℝ≥0∞) < life → ∃ ε : ℝ, 0 < ε ∧
    ∀ ζ : ℂ, 0 < ζ.im → ‖ζ‖ < ε →
      ¬ ∃ U, QuantumZipper.IsForwardSol (fun s : ℝ => W s.toNNReal) ζ v U

theorem ready_one_right_zero {ρ : ℝ} (hρ : -2 < ρ) : (Word.one .right 0 ρ).ready := by
  classical
  refine ⟨N1_3.ordered_right le_rfl ρ, ?_⟩
  rintro (h | h)
  · rw [Finset.sum_eq_zero (fun i _ => absurd i.2 (Nat.not_lt_zero _))] at h
    norm_num at h
  · have hlen : (Word.one .right 0 ρ).right.length = 1 := rfl
    rw [Finset.sum_filter] at h
    rw [Finset.sum_eq_single (⟨0, by rw [hlen]; exact Nat.one_pos⟩ : Fin _)
      (fun b _ hb => absurd (Fin.ext (by
        have h1 : (b : ℕ) < 1 := lt_of_lt_of_eq b.2 hlen
        show (b : ℕ) = 0
        omega)) hb)
      (fun h0 => absurd (Finset.mem_univ _) h0)] at h
    have e2 : (Word.one .right 0 ρ).ρR ⟨0, by rw [hlen]; exact Nat.one_pos⟩ = ρ := rfl
    split_ifs at h with hc
    · linarith
    · exact hc rfl

theorem cum_one_right_zero {q ρ : ℝ} (hq : 4 < q) (hρ : -2 < ρ) (hρa : ρ < avoid q) :
    ∀ s : Side, (Word.one .right 0 ρ).cum s 0 ∈ Ioo (-2) (avoid q) := by
  have hav : 0 < avoid q := by unfold avoid; linarith
  intro s
  cases s
  · have e : (Word.one .right 0 ρ).cum .left 0 = 0 := by
      change (∑ i : Fin 0, _) = (0 : ℝ)
      simp
    rw [e]; exact ⟨by norm_num, hav⟩
  · have e : (Word.one .right 0 ρ).cum .right 0 = ρ := by
      change (∑ i : Fin 1, if |(((0 : ℝ), ρ) : ℝ × ℝ).1| ≤ 0 then
        (((0 : ℝ), ρ) : ℝ × ℝ).2 else 0) = ρ
      simp
    rw [e]; exact ⟨hρ, hρa⟩

/-- Two early visits to opposite rays cut off a half-disc around the launch. -/
theorem flowScreen_of_early_visits {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hnz : ∀ v : ℝ≥0, 0 < v → a.η v ≠ 0)
    (hearly : ∀ (side : Side) (δ : ℝ), 0 < δ →
      ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ) < δ ∧ pt (a.η v) ∈ side.physicalRay) :
    FlowScreen a.W a.life := by
  intro v hv hvLife
  have hvReal : (0 : ℝ) < v := hv
  obtain ⟨tL, htL0, htL, hL⟩ := hearly .left v hvReal
  obtain ⟨tR, htR0, htR, hR⟩ := hearly .right v hvReal
  have hL' := (N6_2Core.mem_physicalRay_iff .left _).1 hL
  have hR' := (N6_2Core.mem_physicalRay_iff .right _).1 hR
  have hl : (a.η tL).re < 0 := by simpa [Side.sign] using hL'.2
  have hr : 0 < (a.η tR).re := by simpa [Side.sign] using hR'.2
  have hmax : max tL tR ≤ v := max_le (by exact_mod_cast htL.le) (by exact_mod_cast htR.le)
  have hmaxLife := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hmax) hvLife
  obtain ⟨d, hd, hfar⟩ := N15_1.live_domain_far_after hg hl hr
    (Complex.ext rfl (by simpa using hL'.1)) (Complex.ext rfl (by simpa using hR'.1)) hmaxLife
    (fun t ht _ => hnz t ((lt_min htL0 htR0).trans_le ht))
  refine ⟨d, hd, fun z hz hzd ⟨f, hf⟩ => ?_⟩
  have hflow := hW.comp continuous_real_toNNReal
  have hnot := QuantumZipper.Thm18Asm.LWFar.lwc_notMem_fwdHull_of_sol hflow hz v.2 hf
  exact (not_lt_of_ge (hfar v hmax hvLife z ⟨hz, hnot⟩)) hzd

/-- Adding zero-weight marks exposes both seed germs. The resulting estimate concerns
only the driver and lifetime and can be used after dropping those marks. -/
theorem ae_seeded_flowScreen {q ρ : ℝ} (hq : 4 < q) (hρ : -2 < ρ) (hρa : ρ < avoid q)
    {e : Experiment} {X : e.space → Stage}
    (hR : Runs q (N6_3.seeded (Word.one .right 0 ρ)) e.law X) :
    ∀ᵐ ω ∂e.law, FlowScreen (X ω).W (X ω).life := by
  let w := Word.one .right 0 ρ
  have hw := N15_1.seeded_ready (ready_one_right_zero hρ)
  have hcum := cum_one_right_zero hq hρ hρa
  have hseed (s : Side) : (N6_3.seeded w).cum s 0 < q / 2 - 2 := by
    rw [N6_3.cum_more]
    exact (hcum s).2
  have hvisit := N15_1.run_facts hq hw (N15_1.seeded_xL w (Nat.succ_pos _))
    (N15_1.seeded_xR w (Nat.succ_pos _)) (hseed .left) (hseed .right) hR
  filter_upwards [hvisit, hR.2.2] with ω ⟨hg, _, hnz, hearly⟩ hgen
  exact flowScreen_of_early_visits hg hgen.1.1 hnz hearly

end IGBlueprint.Lib.N20_2
