import IGBlueprint.Lib.PrintedIV1_1UniqueDefs
import IGBlueprint.Lib.N27_5BankProper
import IGBlueprint.Lib.N23_1FinStop
import IGBlueprint.Lib.N22_1FinMeas

/-!
# Green conditional laws pulled back along stopping

A number of turns of the lift at the exit from a window, found in the coupling stopped at that
exit, serves at the same stop in the coupling before stopping.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.Limit

open IGBlueprint.Lib.N22_1 (liftRay)

/-- `greenGiven_pull_law` for maps which are only a.e. measurable. -/
theorem greenGiven_pull_ae {Ω Z B : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableSpace B] {P : Measure Ω} [IsFiniteMeasure P] {U : Window} {ψ : Ω → Z}
    (hψ : AEMeasurable ψ P) {R : Z → B} (hR : AEMeasurable R (P.map ψ)) {h M : Z → Fld U}
    (hh : Measurable h) {A : Z → Set ℂ}
    (hG : GreenGiven (P.map ψ) (readSigma (P.map ψ) R) h M A) :
    GreenGiven P (readSigma P (fun x => R (ψ x))) (fun x => h (ψ x)) (fun x => M (ψ x))
      (fun x => A (ψ x)) := by
  set ψ' := hψ.mk ψ with hψ'
  set R' := hR.mk R with hR'
  have e1 : ψ =ᵐ[P] ψ' := hψ.ae_eq_mk
  have emap : P.map ψ = P.map ψ' := Measure.map_congr e1
  have e2 : ∀ᵐ x ∂P, R (ψ x) = R' (ψ x) := ae_of_ae_map hψ hR.ae_eq_mk
  have e3 : ∀ᵐ x ∂P, R' (ψ' x) = R (ψ x) := by
    filter_upwards [e1, e2] with x h1 h2
    rw [← h1, h2]
  have hG' : GreenGiven (P.map ψ') (readSigma (P.map ψ') R') h M A := by
    have hs : readSigma (P.map ψ) R = readSigma (P.map ψ) R' :=
      IGBlueprint.Lib.N22_1Fin.readSigma_congr hR.ae_eq_mk
    rw [hs, emap] at hG
    exact hG
  have hP := IGBlueprint.Lib.N27_5.greenGiven_pull_law (P := P) (ψ := ψ') hψ.measurable_mk
    (R := R') hR.measurable_mk hh hG'
  rw [show readSigma P (fun x => R' (ψ' x)) = readSigma P (fun x => R (ψ x)) from
    IGBlueprint.Lib.N22_1Fin.readSigma_congr e3] at hP
  obtain ⟨hM, hK, hc⟩ := hP
  have eM : ∀ᵐ x ∂P, M (ψ' x) = M (ψ x) := e1.mono fun x hx => by rw [hx]
  refine ⟨hM.congr eM, fun D hD => ?_, fun φ => ?_⟩
  · obtain ⟨C, hC, hCe⟩ := hK D hD
    refine ⟨C, hC, ?_⟩
    filter_upwards [hCe, eM] with x h1 h2
    refine Iff.trans ?_ h1
    show M (ψ x) ∈ D ↔ M (ψ' x) ∈ D
    rw [h2]
  · have ef : (fun x => cis (h (ψ x) φ)) =ᵐ[P] fun x => cis (h (ψ' x) φ) :=
      e1.mono fun x hx => by simp only [hx]
    refine (condExp_congr_ae ef).trans ((hc φ).trans ?_)
    filter_upwards [e1] with x hx
    simp only [← hx]

private theorem noLift_absolute_self (e : PlaneRay) (t : ℝ) :
    (e.absolute t).noLift t = e.noLift t := by
  have h1 : ∀ u, min t (min u t) = min u t := fun u => min_eq_right (min_le_right _ _)
  have h2 : ∀ u, min t (min t u) = min t u := fun u => min_eq_right (min_le_left _ _)
  simp only [PlaneRay.noLift, PlaneRay.absolute, PlaneRay.mk.injEq]
  refine ⟨funext fun u => ?_, funext fun u => ?_, funext fun u => ?_⟩ <;> simp [h1, h2]

private theorem trace_absolute_self (e : PlaneRay) (t : ℝ) :
    (e.absolute t).trace t = e.trace t := by
  show insert 0 ((e.absolute t).η '' Iic t) = insert 0 (e.η '' Iic t)
  refine congrArg (insert (0 : ℂ)) (image_congr fun s hs => ?_)
  show e.η (min t s) = e.η s
  rw [min_eq_right (mem_Iic.1 hs)]

/-- A number of turns at the exit from `V`, found in the coupling stopped at that exit, serves at
that stop in the coupling before stopping. -/
theorem liftAt_pull {U : Window} (p : Seed) (m : ℂ → ℝ) (V : Window) (h0 : (0 : ℂ) ∈ points V)
    (J : Measure (ExitPair U)) [IsFiniteMeasure J] (hR : AEMeasurable (exitRestrict V) J)
    (hJ : ∀ᵐ x ∂J, Continuous x.1.η ∧ Tendsto x.1.η atBot (𝓝 0)) (N : ExitPair U → ℤ)
    (h : LiftAt p m (J.map (exitRestrict V)) (fun e => e.exitTime V) N) :
    LiftAt p m J (fun e => e.exitTime V) (fun x => N (exitRestrict V x)) := by
  obtain ⟨hF, M, hgr, hG⟩ := h
  have hT : ∀ᵐ x ∂J, (exitRestrict V x).1.exitTime V = x.1.exitTime V :=
    hJ.mono fun x hx => IGBlueprint.Lib.N23_1Fin.exitTime_exitRay hx.1 hx.2 h0
  have he : ∀ᵐ x ∂J,
      liftRay ((exitRestrict V x).1.noLift ((exitRestrict V x).1.exitTime V))
          (N (exitRestrict V x)) =
        liftRay (x.1.noLift (x.1.exitTime V)) (N (exitRestrict V x)) := by
    filter_upwards [hT] with x hx
    rw [hx]
    exact congrArg (fun a => liftRay a (N (exitRestrict V x)))
      (noLift_absolute_self x.1 (x.1.exitTime V))
  have hFF := hF.comp_aemeasurable hR
  have hFe : ∀ᵐ x ∂J,
      ((exitRestrict V x).1.exitTime V,
          liftRay ((exitRestrict V x).1.noLift ((exitRestrict V x).1.exitTime V))
            (N (exitRestrict V x))) =
        (x.1.exitTime V, liftRay (x.1.noLift (x.1.exitTime V)) (N (exitRestrict V x))) := by
    filter_upwards [hT, he] with x h1 h2
    rw [h2, h1]
  refine ⟨hFF.congr hFe, fun x => M (exitRestrict V x), ?_, ?_⟩
  · filter_upwards [ae_of_ae_map hR hgr, hT, he] with x h1 h2 h3
    rw [h3, h2] at h1
    exact h1
  · have hP := greenGiven_pull_ae (P := J) (ψ := exitRestrict V) hR hF measurable_snd hG
    have hs : readSigma J (fun x => (fun y : ExitPair U => (y.1.exitTime V,
          liftRay (y.1.noLift (y.1.exitTime V)) (N y))) (exitRestrict V x)) =
        readSigma J (fun x : ExitPair U => (x.1.exitTime V,
          liftRay (x.1.noLift (x.1.exitTime V)) (N (exitRestrict V x)))) :=
      IGBlueprint.Lib.N22_1Fin.readSigma_congr hFe
    rw [hs] at hP
    obtain ⟨hM, hK, hc⟩ := hP
    refine ⟨hM, hK, fun φ => (hc φ).trans ?_⟩
    filter_upwards [hT] with x hx
    have ht : (exitRestrict V x).1.trace ((exitRestrict V x).1.exitTime V) =
        x.1.trace (x.1.exitTime V) := by
      rw [hx]
      exact trace_absolute_self x.1 (x.1.exitTime V)
    simp only [ht]

end IGBlueprint.PrintedIV.Limit
