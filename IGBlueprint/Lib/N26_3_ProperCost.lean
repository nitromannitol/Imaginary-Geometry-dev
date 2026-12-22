import IGBlueprint.Lib.N26_3_ShiftTest
import IGBlueprint.Lib.N26_3_SendCost
import IGBlueprint.Lib.N26_3_ReadAbsolute
import IGBlueprint.Lib.N22_1AbsoluteRead

/-! 26.3: on a proper domain the phase of one test is nearly a reading of the translated geometry. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem proper_cost {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {k θ : ℝ} {z : ℂ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hk : flowing k) (hf : b.fits (.flow k 0 0)) (hu : b.U ≠ ⊤)
    (hs : RaySample b (.flow k 0 0) P z θ h γ)
    (hd : ∀ᵐ x ∂P, divergent b.U (Ray.geometry b.U z (γ x)))
    (φ : Test b.U) (n : ℕ) {d : ℝ} (hd0 : 0 ≤ d)
    (hv : ∀ ψ : Test (around b.U z), (∀ w, ψ w = φ (w+z)) →
      ∀ e : PlaneRay, let W := exhauster (around b.U z) n
      e.stoppedAt W → e.geometricTo (e.exitTime W) →
        greenCov (points (around b.U z) \ e.trace (e.exitTime W)) ψ ψ ≤ d^2) :
    Cost P (fun x => Ray.geometry b.U z (γ x)) (fun x => cis (h x φ)) d := by
  obtain ⟨ψ, hψ, hmass, hfield⟩ := shift_test (N30_2Around.points_around hu z) φ
  obtain ⟨hV, hE, hJ, -⟩ := proper_sample hk hf hu hs
  have hp : (Seed.flow k 0 0).good := N26_1.flow_seed_good hk
  have hUniq : N26_1.ExitUniquePremise (Seed.flow k 0 0) (around b.U z)
      (fun w => b.m (w + z) + θ * (Seed.flow k 0 0).σ) :=
    fun W hW => ((n22_1 _ _ _ hp hV).1 W hW).1
  have hlaw := hs.2.2
  rw [if_neg hu] at hlaw
  have hX := N26_1.exitJoint_spec_of_premise hUniq (hE.1 n).1
  set J := exitJoint (Seed.flow k 0 0) (fun w => b.m (w + z) + θ * (Seed.flow k 0 0).σ)
    (exhauster (around b.U z) n) (around b.U z) with hJdef
  haveI : IsProbabilityMeasure J := hX.1.1
  have hproj := hJ.2.2 n
  have hG : Measurable (fun y : MaxPair (around b.U z) => (y.1 n, y.2)) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd
  have hmap := AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hlaw.1
  rw [hlaw.2, hproj.2] at hmap
  have hl : HasLawOn P (fun x => (γ x n, moveField (around b.U z) z
      (θ * (Seed.flow k 0 0).σ) (h x))) J :=
    ⟨hG.comp_aemeasurable hlaw.1, hmap.symm⟩
  have hτ := N26_1.geometricExit_to_exitStop (N26_1.exitTime_geometricExit hX)
  let τ : PlaneRay → ℝ := fun e => e.exitTime (exhauster (around b.U z) n)
  let A : ExitPair (around b.U z) → ℝ × PlaneRay := fun x => (τ x.1, x.1.absolute (τ x.1))
  have hτm : AEMeasurable (fun x : ExitPair (around b.U z) => τ x.1) J :=
    hτ.1.1.comp_measurable measurable_fst
  have habs : AEMeasurable (fun x : ExitPair (around b.U z) => x.1.absolute (τ x.1)) J :=
    N22_1.aemeasurable_absolute measurable_fst (N22_1.exit_continuous hX) hτm
  have hA : AEMeasurable A J := hτm.prodMk habs
  obtain ⟨M, -, hGG⟩ := hX.2.2 τ hτ
  have hcis : Measurable cis := by unfold cis; fun_prop
  have hnorm : ∀ y : ℝ, ‖cis y‖ = 1 := fun y => by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I y
  have hY : AEMeasurable (fun x : ExitPair (around b.U z) => cis (x.2 ψ)) J :=
    (hcis.comp ((LQGMetric.measurable_distOn_apply ψ).comp measurable_snd)).aemeasurable
  have hc0 : Cost J A (fun x => cis (x.2 ψ)) d := by
    refine mean_cost (m := fun x => M x ψ)
      (v := fun x => greenCov (points (around b.U z) \ x.1.trace (τ x.1)) ψ ψ)
      hA hY (ae_of_all _ fun x => hnorm _) hd0 ?_ (fun q => ?_) (hGG.2.2 ψ)
    · filter_upwards [hX.2.1] with x hx
      exact hv ψ hψ x.1 hx.1 hx.2.1.1
    · exact hGG.2.1 {T | T ψ < (q : ℝ)}
        (measurableSet_lt (LQGMetric.measurable_distOn_apply ψ) measurable_const)
  refine send_cost (c := cis (-(θ * (Seed.flow k 0 0).σ * mass φ))) hl
    (read_absolute hk hf hu hs hd n) hA hY hc0 (hnorm _) (ae_of_all _ fun x => ?_)
  dsimp only
  rw [hfield]
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N26_3
