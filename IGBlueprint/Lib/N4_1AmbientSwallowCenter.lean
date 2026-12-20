import IGBlueprint.Lib.N4_1AmbientSwallowHeight
import QuantumZipper.Proofs.Loewner.CaraRZ
import QuantumZipper.Proofs.Loewner.ForwardFlow

/-! At a finite swallowing time the entire centered Loewner image
converges to the driving point. Apply the hull radius bound to the
shifted remaining capacity, whose driver oscillation tends to zero. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric QuantumZipper InteractingSLE
open scoped ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green

theorem ambient_centered_tendsto_swallow {W : ℝ → ℝ} (hW : Continuous W)
    {z : ℂ} (hz : z∈H) {σ : ℝ} (hσ : swallowTime W z=ENNReal.ofReal σ) :
    Tendsto (fun t => fwdMap W t z) (𝓝[<] σ) (𝓝 0) := by
  have hσpos : 0<σ := by
    have h := swallowTime_pos hW hz
    rw [hσ] at h
    exact ENNReal.ofReal_pos.1 h
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  obtain ⟨δ,hδ,hWδ⟩ := Metric.continuousAt_iff.1 hW.continuousAt (ε/8) (by positivity)
  have hs : Tendsto (fun t : ℝ => Real.sqrt (σ-t)) (𝓝 σ) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => Real.sqrt (σ-t)) σ := by fun_prop
    simpa using h.tendsto
  have hsmall : ∀ᶠ t in 𝓝[<] σ, Real.sqrt (σ-t)<ε/6 :=
    (hs.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds (by positivity : (0:ℝ)<ε/6))
  filter_upwards [hsmall,nhdsWithin_le_nhds (eventually_gt_nhds hσpos),self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_gt_nhds (show σ-δ<σ by linarith))] with t htSmall ht0 htσ htδ
  have hbefore : z∈H\fwdHull W t := mem_compl_hull hz (by rw [hσ,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le]; exact htσ)
  have hafter : z∈fwdHull W (t+(σ-t)) := by
    change z∈H ∧ swallowTime W z≤ENNReal.ofReal (t+(σ-t))
    exact ⟨hz,by rw [hσ,show t+(σ-t)=σ by ring]⟩
  have hshift := (Set.ext_iff.mp (fwdHull_add_diff hW ht0.le (sub_nonneg.2 htσ.le)) z).1 ⟨hafter,hbefore.2⟩
  have hosc : ∀ u∈Icc 0 (σ-t), |W (t+u)-W t|≤ε/4 := by
    intro u hu
    have h₁ : dist (t+u) σ<δ := by rw [Real.dist_eq,abs_of_nonpos (by linarith [hu.2])]; linarith [hu.1]
    have h₂ : dist t σ<δ := by rw [Real.dist_eq,abs_of_neg (sub_neg.2 htσ)]; linarith
    have ha := hWδ h₁
    have hb := hWδ h₂
    rw [Real.dist_eq] at ha hb
    have he : W (t+u)-W t=(W (t+u)-W σ)-(W t-W σ) := by ring
    rw [he]
    exact (abs_sub _ _).trans (by linarith)
  have hB := CaraR.fwdHull_subset_closedBall (A:=fun u => W (t+u)-W t)
    (by fun_prop) (sub_pos.2 htσ) hosc hshift.2
  rw [mem_closedBall,dist_zero_right] at hB
  rw [dist_zero_right]
  linarith

end IGBlueprint.Lib.N4_1
