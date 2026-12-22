import IGBlueprint.Lib.N25_6FinGau
import IGBlueprint.Lib.N24_1FinMem

/-!
# Node 25.6, general openings: the locality members of the centred chart field

`members_F0`: the projection tests of the disk pair at the record stops give the rational-time
locality members of the centred chart field.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N25_6Fin.Tube

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open QuantumZipper (H dirichletEnergyOn zeroSpace fwdHull)
open QuantumZipper.K3 (gradFeat isDNSpace_zeroSpace)
open QuantumZipper.Thm11Asm (covVec)
open LQGMetric.MarkovZB (zsSub)
open InteractingSLE.LocalSets (lapTest covVec_lapTest zeroGFFTestCov_eq_inner_covVec)
open InteractingSLE.Coupling
open InteractingSLE.Restart.DomainMarkov

variable {o : Tub}

/-- **The locality members of the chart field.** -/
theorem members_F0 {q b C μ : ℝ} {J : Measure DiskPair} (A : GSet q μ o J) (g : Ge o)
    (hS : Surv g.toGeo q b C J) :
    HasRatMembers J (killedDrivingFiltration (killed_Wd A g)) (Wd A) (ed A)
      (fun x => F0 g.toGeo q C x.2) := by
  letI := hS.prob
  intro r s hrs F hF
  have hrs' : (r : ℝ≥0) < (s : ℝ≥0) := by exact_mod_cast hrs
  have hSm : MeasurableSet[GG A g s] (safeEv (Wd A) (ed A) F (s : ℝ≥0)) :=
    Sec5.CfResume.measurableSet_safeEv_of_adaptedBefore (before_Wd A g)
      (fun x => (Wd_cont A g x).continuousOn) (Wd_zero A g) (s : ℝ≥0) hF
  refine ⟨_, (GG A g).le _ _ hSm, ae_eq_refl _, fun D₀ hD₀ => ?_⟩
  have hD' : MeasurableSet[MM A g s] D₀ := aug_le A g hrs' _ hD₀
  have hE : MeasurableSet[MM A g s] (D₀ ∩ safeEv (Wd A) (ed A) F (s : ℝ≥0)) :=
    hD'.inter (GG_le A g s _ hSm)
  refine hS.proj (tt A s) (recordStop_tt A g s) _ ((ballsU_subset_ballsK F).trans hF) _ hE ?_
  filter_upwards [A.ae] with x hx hxE
  obtain ⟨hlt, hd⟩ := hxE.2
  have h := (A.good _ hx).reg
  have hve : ((s : ℝ≥0) : ℝ) < eo o x.1 := (lt_ec' A _ hx).1 hlt
  have htt : tt A s x.1 = τo o x.1 s := ite_eq_left hx
  have ht : tt A s x.1 ≤ o.time x.1 := by rw [htt]; exact h.τo_le g _
  have hu : Uo o x.1.W (tt A s x.1) = (s : ℝ≥0) := by rw [htt, h.u_τo g, min_eq_left hve.le]
  have hrp : (fun v : ℝ => Wd A v.toNNReal x) = Do o x.1 := by
    funext v
    rw [Wd_of A x hx, h.Do_toNNReal g]
  rw [hrp] at hd
  show o.f '' _ ⊆ x.1.dom (tt A s x.1)
  rw [dom_eq h g ht, hu]
  exact image_mono fun z hz => ⟨hF (ballsU_subset_ballsK F hz),
    disjoint_left.1 hd (ballsU_subset_ballsK F hz)⟩

end IGBlueprint.Lib.N25_6Fin.Tube
