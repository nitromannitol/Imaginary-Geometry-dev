import IGBlueprint.Lib.N27_1_ExitRegProper
import IGBlueprint.Lib.N27_1RayMarginal
import IGBlueprint.Lib.N22_1ReverseAbsoluteExit
import IGBlueprint.Lib.N22_1AbsoluteExitUnique
import IGBlueprint.Lib.N22_1ExitSeamSetup

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace IGBlueprint.Lib.N27_1.Q025

namespace Items

/-- 7.02: on the whole plane branch the stopped path is regular. -/
theorem exitRegPlane {k : ℝ} (hk : flowing k) {V : Window}
    {S : Measure (PlaneRay × PlaneField)} {τ : PlaneRay → ℝ}
    (hv : exitWindow V ⊤) (hs : AbsoluteExitLaw (Seed.flow k 0 0) V S)
    (hp : unpinned S) (ht : exitStop V S τ) :
    ∀ᵐ x ∂S, ExitReg ⊤ x.1 (τ x.1) := by
  obtain ⟨Ω, mΩ, P, hP, h, hh, hmap⟩ := hp
  letI := mΩ
  letI := hP
  have hg : (Seed.flow k 0 0).good := N25_6.ordinary_seed_good hk
  obtain ⟨R, hR, hKR⟩ := hv.2.2.1.isBounded.subset_ball_lt 0 (0 : ℂ)
  let O : Window := ⟨ball 0 R, isOpen_ball⟩
  let U : Window := ⟨ball 0 (R + 1), isOpen_ball⟩
  have hOU : O ≤ U := fun z hz => ball_subset_ball (by linarith) hz
  have h0U : (0 : ℂ) ∈ points U := mem_ball_self (by linarith : (0 : ℝ) < R + 1)
  have hu : properData U (fun _ => 0) := by
    refine ⟨⟨⟨0, h0U⟩, LQGMetric.zbAdmissible_of_isBounded (U := U) isBounded_ball⟩,
      (convex_ball (0 : ℂ) (R + 1)).isConnected ⟨0, h0U⟩, h0U, ?_,
      fun _ _ => InnerProductSpace.harmonicAt_const _⟩
    intro htop
    have h1 : ((R + 1 : ℝ) : ℂ) ∈ U := by rw [htop]; trivial
    have h2 : ‖((R + 1 : ℝ) : ℂ)‖ < R + 1 := by
      simpa [U] using h1
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h2
    exact lt_irrefl _ h2
  have hvU : exitWindow V U :=
    ⟨hv.1, hv.2.1, hv.2.2.1, hKR.trans (ball_subset_ball (by linarith))⟩
  obtain ⟨G⟩ := N22_1.exists_exit_seam_setup (U := U) (O := O) hv.2.2.1
    ⟨0, subset_closure hv.1⟩ hKR hOU
  obtain ⟨J, hj, -⟩ := N22_1.local_exit_unique _ hg hu hvU
  obtain ⟨S', hS', hfield, hequiv⟩ := N22_1.reverse_absolute_exit hh hu hvU G hj
  have hSS : S = S' :=
    N22_1.absolute_exit_unique hh.1 hg hvU hs hS' hmap hfield
  have hall := exitRegAll hk hu hvU hj
  obtain ⟨Ω', mΩ', bΩ', nΩ', ν, sν, nν, Φ, g, hΦ, hgm, hProb, hLaw, hAC, hRead⟩ :=
    N22_1.exitFullWitness _ hg U V _ hu hvU
  letI := mΩ'
  letI := bΩ'
  letI := nΩ'
  letI := hProb
  have hJ : J = exitJoint (Seed.flow k 0 0) (fun _ => 0) V U :=
    (N22_1.local_exit_unique _ hg hu hvU).unique hj
      (Classical.epsilon_spec (N22_1.local_exit_unique _ hg hu hvU).exists)
  rw [hJ, ← hLaw] at hall
  have hray := N27_1.RayMarginal.ae_map_ray_pred (P := ν) (R := fun ω => (Φ ω).1)
    (measurable_fst.comp hΦ).aemeasurable (hRead.mono fun _ h => h.1)
    (B := fun a => ∀ T ≤ a.exitTime V, ExitReg U a T)
    (ae_of_ae_map (p := fun x : ExitPair U => ∀ T ≤ x.1.exitTime V, ExitReg U x.1 T)
      hΦ.aemeasurable hall)
  have hmapJ : J.map Prod.fst = ν.map (fun ω => (Φ ω).1) := by
    rw [hJ, ← hLaw, Measure.map_map measurable_fst hΦ]
    rfl
  rw [← hmapJ] at hray
  have hS'reg : ∀ᵐ x ∂S', ∀ T ≤ x.1.exitTime V, ExitReg U x.1 T :=
    ae_of_ae_map (p := fun a : PlaneRay => ∀ T ≤ a.exitTime V, ExitReg U a T)
      measurable_fst.aemeasurable (hequiv.1.ae_le hray)
  rw [← hSS] at hS'reg
  filter_upwards [hS'reg, ht.2] with x hx hτ
  have h1 := hx _ hτ
  exact ⟨h1.1, h1.2.1, fun _ _ => by simp [points], h1.2.2.2⟩

end Items

end IGBlueprint.Lib.N27_1.Q025
