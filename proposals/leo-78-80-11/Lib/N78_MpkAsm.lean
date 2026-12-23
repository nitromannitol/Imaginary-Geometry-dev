import IGBlueprint.Lib.N78_MpkFib
import IGBlueprint.Lib.N78_MpkDis
import IGBlueprint.Lib.N5_2Ready
import IGBlueprint.Lib.N7_1

/-!
# Node 78.1, the Markov step: `PocketRayStep` and `PocketRaysStep`

`pocketRaysStep`, `pocketRayStep`: the two steps, in their exact words. The law of the field given the chord (`given_chord`, node 4.5) is
integrated (`disint`), and under almost each of these laws the stopped seed lines are known by `fibre` and `fibre_two`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N78_Mpk

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N64_3Fin (Good ae_good)

attribute [-instance] curveTopology

theorem moving_legal {p : PairParameters} (hp : p.good) (j : Bool) : (movingWord p j).legal := by
  have hl : 0 < lam p.q := by
    have h0 : 0 < p.q := hp.1.1
    unfold lam InteractingSLE.sleLambda
    positivity
  have h1 : 0 < (p.r - p.d) / lam p.q := div_pos (sub_pos.2 hp.2.2) hl
  have h2 : 0 < p.d / lam p.q := div_pos hp.2.1 hl
  cases j
  · refine N7_1.legal_adj ?_ ?_
    · unfold PairParameters.left; linarith
    · unfold PairParameters.right; linarith
  · refine N7_1.legal_adj ?_ ?_
    · show -2 < (p.r - (p.r - p.d)) / lam p.q - 2
      rw [sub_sub_cancel]; linarith
    · show -2 < (p.r - p.d) / lam p.q - 2
      linarith

/-- The seed line of the moving word is good, and measurable. -/
theorem seed_good {q : ℝ} (hq : flowing q) (w : Word) {z : ℂ} (hz : z ∈ H) (θ : ℝ) :
    (∀ᵐ h ∂w.field q, Good q θ (N7_1H.stepsOf q w) z h) ∧ AEMeasurable (seedCurve q w z θ) (w.field q) := by
  have hv := N7_1H.stepsOf_valid q w
  have h1 := ae_good (θ := θ) hq hv hz
  have h2 := N56_9Fin.aem_path (θ := θ) hq hv hz
  rw [N43_2Fin.law_stepsOf] at h1 h2
  rw [seedCurve_eq hz]
  exact ⟨h1, h2⟩

/-- **Two pockets are independent.** -/
theorem pocketRaysStep : PocketRaysStep := by
  intro p hp j z₁ z₂ θ₁ θ₂ hz₁ hz₂ w E hE hc B hB
  have hw : w.legal := moving_legal hp j
  have hq : flowing p.q := hp.1
  have := N7_1F.isProb_word p.q w
  obtain ⟨hGm, hch, K, hK, hP⟩ := given_chord (q := p.q) ⟨hq.1, hq.2.le⟩ (N5_2.ready_of_legal hw)
  obtain ⟨g1, m1⟩ := seed_good hq w hz₁ θ₁
  obtain ⟨g2, m2⟩ := seed_good hq w hz₂ θ₂
  rw [disint hGm hK m1 m2 hE hB, ← hch]
  refine setLIntegral_congr_fun_ae hE ?_
  filter_upwards [hP, hK.2.2.2.1, N43_1Fin.given_all hK g1, N43_1Fin.given_all hK g2] with c a1 a2 a3 a4 hcE
  obtain ⟨c1, c2, c3⟩ := hc c hcE
  obtain ⟨Z, z1, z2, z3⟩ := fibre_two hq hw hz₁ hz₂ a1 a3 a4 c1 c2 c3
  have hS : MeasurableSet {y : Curve × Curve | (c, y.1, y.2) ∈ B} := measurable_prodMk_left hB
  rw [← z3, Measure.map_apply z1 hS]
  refine measure_congr ?_
  filter_upwards [z2] with h e
  exact congrArg (fun y : Curve × Curve => (c, y.1, y.2) ∈ B) e

/-- **A seed line stopped at the chord is the ray of the pocket field.** -/
theorem pocketRayStep : PocketRayStep := by
  intro p hp j z θ hz w E hE hc B hB
  have hw : w.legal := moving_legal hp j
  have hq : flowing p.q := hp.1
  have := N7_1F.isProb_word p.q w
  obtain ⟨hGm, hch, K, hK, hP⟩ := given_chord (q := p.q) ⟨hq.1, hq.2.le⟩ (N5_2.ready_of_legal hw)
  obtain ⟨g1, m1⟩ := seed_good hq w hz θ
  have hB' : MeasurableSet {x : Curve × Curve × Curve | (x.1, x.2.1) ∈ B} := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hB
  have h1 := disint hGm hK m1 m1 hE hB'
  refine h1.trans ?_
  rw [← hch]
  refine setLIntegral_congr_fun_ae hE ?_
  filter_upwards [hP, hK.2.2.2.1, N43_1Fin.given_all hK g1] with c a1 a2 a3 hcE
  obtain ⟨m, Y, z1, z2, z3⟩ := fibre hq hw hz a1 a3 (hc c hcE)
  have hS : MeasurableSet {y : Curve | (c, y) ∈ B} := measurable_prodMk_left hB
  have z4 : Measurable fun h => Y ((pocketOf c z).inPocket p.q h) := z1.comp m
  rw [← z3, Measure.map_apply z4 hS]
  refine measure_congr ?_
  filter_upwards [z2] with h e
  exact congrArg (fun y : Curve => (c, y) ∈ B) e

end IGBlueprint.Lib.N78_Mpk
