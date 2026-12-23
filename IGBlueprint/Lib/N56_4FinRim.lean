import IGBlueprint.Lib.N56_4FinDsk
import IGBlueprint.Lib.N55_1FinAsm
import IGBlueprint.Lib.N55_1FinVw
import IGBlueprint.Lib.N55_1FinCnt
import IGBlueprint.Lib.N55_1FinCts
import IGBlueprint.Lib.N55_1FinMov
import IGBlueprint.Lib.N55_1FinMss
import IGBlueprint.Lib.N53_4FinEnd
import IGBlueprint.Lib.N56_2FinDat

/-!
# Node 56.4: step 4

`low_law`: the law of the inverted projection of the low strip, from the open input. `src`: the numbers of the source. `rimStep`: step 4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N55_1Fin (Pj wa wc par_sector par_r par_low)

theorem conical_low {K : ℝ} (hK : narrow K) (p : Seed) : conicalPath K p = lowStrip K p := by
  funext h
  exact ite_eq_left hK.2

/-- The ray of the inward graph has the law of the exterior seed. -/
theorem ray_law {K : ℝ} {p : Seed} {G : PlaneField → Curve} (hI : inwardGraph K p G) :
    AEMeasurable (fun h => planeVersion (p.exteriorSeed K) (exteriorCoordinate p K h)) (wpField p.r) ∧
      (wpField p.r).map (fun h => planeVersion (p.exteriorSeed K) (exteriorCoordinate p K h)) = (p.exteriorSeed K).rayLaw := by
  obtain ⟨hq, -, -, -, -, -, -, hlaw, -, -⟩ := hI
  refine ⟨measurable_fst.comp_aemeasurable hlaw.1, ?_⟩
  rw [← N24_5.Closed.map_fst_entrance hq, ← hlaw.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hlaw.1]
  rfl

/-- **The law of the inverted projection.** -/
theorem low_law {K : ℝ} {p : Seed} (hE : ∀ᵐ h ∂wpField p.r, N46_3Fin.Ends (lowStrip K p h.rep)) (hI : inwardGraph K p (lowStrip K p)) :
    conicalTraceLaw K p (lowStrip K p) := by
  obtain ⟨hX, hXl⟩ := ray_law hI
  obtain ⟨hq, -, -, -, -, -, -, -, hae, -⟩ := hI
  have hreg : ∀ᵐ e ∂(p.exteriorSeed K).rayLaw, e.path = N24_5.pathM e := by
    filter_upwards [(N24_5.planeLaw_rayLaw hq).2.1, (N20_1.n20_1_from_planeLaw _ _ _ hq.1 hq.2 (N20_0.exists_planeLaw hq.1 hq.2)).2] with e he ht
    exact N24_5.path_eq_pathM (N24_5.mem_regSet he.1 (N24_5.tendsto_cobounded_of_pt ht))
  have hreg' := ae_of_ae_map hX (hXl.symm ▸ hreg)
  have hZ : (fun x : WPField p.r => (lowStrip K p x.rep).map (invert ∘ expPacked)) =ᵐ[wpField p.r]
      fun x => N24_5.pathM (planeVersion (p.exteriorSeed K) (exteriorCoordinate p K x)) := by
    filter_upwards [hE, hae, hreg'] with x a1 a2 a3
    rw [N53_4Fin.map_two a1, a2.2, N53_5Fin.map_inv_inv, a3]
  have hm := N24_5.measurable_pathM.comp_aemeasurable hX
  refine ⟨hm.congr hZ.symm, ?_⟩
  rw [Measure.map_congr hZ]
  refine (AEMeasurable.map_map_of_aemeasurable N24_5.measurable_pathM.aemeasurable hX).symm.trans ?_
  rw [hXl]
  exact (Measure.map_congr hreg).symm

/-- The numbers of the source. -/
theorem src {K ρ : ℝ} (μ : ℝ) (hK : narrow K) (hr : crit K < ρ) :
    (counterSource K ρ μ).sector K ∧ period (counterSource K ρ μ).q / 2 < (counterSource K ρ μ).r ∧
      (counterSource K ρ μ).r / lam K - 2 = ρ ∧ -(counterSource K ρ μ).b / Real.sqrt K = μ := by
  have hK4 : 4 < K := hK.1
  have hl := N55_1Fin.lam_pos hK4
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  refine ⟨par_sector hK4 hr, ?_, ?_, ?_⟩
  · rw [par_r hK4]; exact par_low hK4 hr
  · rw [par_r hK4, mul_div_cancel_right₀ _ hl.ne']; ring
  · show -(-μ * Real.sqrt K) / Real.sqrt K = μ
    rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hs.ne']

/-- **Step 4.** -/
theorem rimStep : RimStep := by
  intro hInw K ρ μ hK hr h0
  have hK4 : 4 < K := hK.1
  obtain ⟨hp, hlow, eρ, eμ⟩ := src μ hK hr
  set p := counterSource K ρ μ with hpd
  have hpr : p.r = (ρ + 2) * lam K := par_r hK4
  have hE : ∀ᵐ h ∂wpField p.r, N46_3Fin.Ends (lowStrip K p h.rep) := (N56_2Fin.dataStep K p hK hp hlow).mono fun h H => H.ends
  have hT : conicalTraceLaw K p (conicalPath K p) := by
    rw [conical_low hK]; exact low_law hE (hInw K p hK hp)
  have hall : ∀ᵐ x ∂wpField p.r, (Pj K p x.rep).maxVisits (({pt 0, pole} : Region)ᶜ) (counterMax K ρ) := by
    filter_upwards [N55_1Fin.viewStep K p hp, N55_1Fin.contactStep K p hp hlow, N55_1Fin.missStep K p hp hlow hT] with x a1 a2 a3
    exact (N55_1Fin.countStep K ρ p _ _ _ hK4 hr rfl hpr a1.1 a2 a3).2
  have hm : counterMax K ρ = bankJ K ρ := by
    unfold counterMax intrinsicMax
    rw [ite_eq_left hK.2]
    exact max_eq_left (two_le_J hr hK4 h0)
  have := N55_1Fin.moveStep K p (counterMax K ρ) hp hT hall
  rwa [eρ, eμ, hm] at this

end IGBlueprint.Lib.N56_4Fin
