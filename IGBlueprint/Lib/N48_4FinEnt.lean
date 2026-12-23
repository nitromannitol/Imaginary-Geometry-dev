import IGBlueprint.Lib.N48_4FinInv
import IGBlueprint.Lib.N48_4FinOcc
import IGBlueprint.Lib.N30_4FinCutRd
import IGBlueprint.S48ConcatData

/-!
# Node 48.4: the entrance law

`seed_eq`: the exterior seed is the inverted ordinary seed. `ent_law`: the canonical version at the inverted field has the entrance law, and it
is the ray of the realization.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N34_5Fin (Open34_4)
open IGBlueprint.Lib.N36_2Fin (Open34_5)

variable {K : ℝ} {G : HGraph}

theorem sd_r (hK : narrow K) : (sd (dual K)).r = (ordinaryInversion (dual K)).r :=
  (N34_5Fin.Ok.period_eq (N36_2Fin.flw hK.1)).2.2.trans (N34_5Fin.Ok.period_eq (N36_2Fin.flw hK.1)).1.symm

theorem inv_seed (hK : 0 < K) : ordinaryInversion (dual K) = ⟨K, K - 6, 0⟩ := by
  unfold ordinaryInversion; rw [N18_1Fin.dual_dual hK]

theorem seed_eq (hK : narrow K) : (sd (dual K)).exteriorSeed K = ordinaryInversion (dual K) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hl : lam K ≠ 0 := by
    unfold lam InteractingSLE.sleLambda
    exact (div_pos Real.pi_pos (Real.sqrt_pos.2 hK0)).ne'
  have h1 : (sd (dual K)).r = (K - 6 + 2) * lam K := by rw [sd_r hK, inv_seed hK0]; rfl
  rw [inv_seed hK0]
  show (⟨K, (sd (dual K)).r / lam K - 2, 0⟩ : Seed) = _
  rw [h1, mul_div_cancel_right₀ _ hl]
  congr 1; ring

theorem reduce_law {r r' : ℝ} (hr : 0 < r) (h : r = r') : HasLawOn (wpField r) (fun x => reduceField r' x.rep) (wpField r') := by
  subst h
  have e : (fun x : WPField r => reduceField r x.rep) = id := funext fun x => N21_2.reduce_rep hr x
  rw [e]
  exact ⟨aemeasurable_id, Measure.map_id⟩

/-- The canonical version at the inverted field is the ray of the realization. -/
theorem ent_law (hK : narrow K) {X : PlaneField → PlaneRay}
    (hX : HasLawOn (plaw (sd (dual K))) (fun g => (X g, invertedField (ordinaryInversion (dual K))
      (reduceField (ordinaryInversion (dual K)).r (moveField ⊤ 0 0 g)))) (entrance (ordinaryInversion (dual K))))
    (hR : Recovers (plaw (sd (dual K))) (fun g => reduceField (ordinaryInversion (dual K)).r (moveField ⊤ 0 0 g)) X)
    {q : Seed} (hq : q = ordinaryInversion (dual K)) :
    HasLawOn (wpField (sd (dual K)).r) (fun h => (planeVersion q (invertedField q (reduceField q.r h.rep)), invertedField q (reduceField q.r h.rep)))
      (entrance q) ∧
    ∀ᵐ h ∂wpField (sd (dual K)).r, planeVersion q (invertedField q (reduceField q.r h.rep)) = X h.rep := by
  subst hq
  have hk := N36_2Fin.flw hK.1
  have hp := good hk
  have hr := N21_2.seed_r_pos hp
  have hpr : IsProbabilityMeasure (wpField (sd (dual K)).r) := (N22_1Fin.isWPField_wpField hr).1
  have hpl : (wpField (sd (dual K)).r).map ModField.rep = plaw (sd (dual K)) := (N28_3.plane_background_law hp).symm
  have hm := (N21_2.measurable_rep hr).aemeasurable (μ := wpField (sd (dual K)).r)
  simp only [N30_4FinCut.moveField_zero] at hX hR
  have h1 : HasLawOn (wpField (sd (dual K)).r) (fun h => (X h.rep, invertedField (ordinaryInversion (dual K))
      (reduceField (ordinaryInversion (dual K)).r h.rep))) (entrance (ordinaryInversion (dual K))) := by
    rw [← hpl] at hX
    exact ⟨hX.1.comp_aemeasurable hm, by rw [← hX.2, AEMeasurable.map_map_of_aemeasurable hX.1 hm]; rfl⟩
  have h2 : Recovers (wpField (sd (dual K)).r) (fun h => reduceField (ordinaryInversion (dual K)).r h.rep) fun h => X h.rep := by
    rw [← hpl] at hR
    obtain ⟨a1, f, hf, a2⟩ := hR
    exact ⟨a1.comp_aemeasurable hm, f, hf, ae_of_ae_map hm a2⟩
  have hV := version_of (N34_5Fin.oi_good hk) h1 (reduce_law hr (sd_r hK)) h2
  have h3 : ∀ᵐ h ∂wpField (sd (dual K)).r, planeVersion (ordinaryInversion (dual K)) (invertedField (ordinaryInversion (dual K))
      (reduceField (ordinaryInversion (dual K)).r h.rep)) = X h.rep := by
    have h4 := hV.2
    rw [← h1.2] at h4
    exact ae_of_ae_map h1.1 h4
  refine ⟨⟨h1.1.congr (h3.mono fun h e => ?_), ?_⟩, h3⟩
  · exact Prod.ext e.symm rfl
  · rw [← h1.2]
    exact Measure.map_congr (h3.mono fun h e => Prod.ext e rfl)

end IGBlueprint.Lib.N48_4Fin
