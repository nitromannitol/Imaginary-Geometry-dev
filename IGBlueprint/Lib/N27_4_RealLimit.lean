import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4CapAngle
import IGBlueprint.Lib.N62_4ActiveComponent
import IGBlueprint.Lib.N62_4ImReflection
import InteractingSLE.Spec.Sec7.SideHeightGeom
import IGBlueprint.Lib.N27_4_FlatCluster
import IGBlueprint.Lib.N27_4_ShoreMiss

/-!
# Node 27.4: the imaginary part of the transition chart vanishes on the real segment (card 36)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open Sec2.Assembly Exist.Param12

theorem real_limit {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {j : LocalRecSpec p} {w : Fld p.obsWin}
    (hp : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)) (hb : MapsTo (localRec_F Ψ j w) (halfDisk 4) (Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)))
    {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0}
    {s₁ t₀ : ℝ} (hc : N27_4HeldCut.PocketCut σ Q P f (fun u => value ((Ψ w).1.run u))
      (fun u => value ((Ψ w).2.run u)) X φ s₁ t₀)
    (ht : localRec_tRec Ψ j w ∈ Ioo t₀ 1)
    {s : ℝ} {K S : Set ℂ}
    (h : N27_4HeldCut.HeldCut σ Q P f K S (fun u => value ((Ψ w).1.run u))
      (fun u => value ((Ψ w).2.run u)) X φ s t₀ (localRec_tRec Ψ j w))
    {G : ℂ → ℂ} (hg : MapsTo G (halfDisk 4) H)
    (hbd : Bornology.IsBounded (G '' halfDisk 4))
    (he : ∀ z ∈ halfDisk 4, f (localRec_F Ψ j w z) = h.shore (G z)) :
    ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 4 →
      Tendsto (fun z => (G z).im) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  intro x hx
  by_contra hcon
  rw [Metric.tendsto_nhdsWithin_nhds] at hcon
  push_neg at hcon
  obtain ⟨ε, hε, hbad⟩ := hcon
  have hx4 : ‖(x : ℂ)‖ < 4 := mem_ball_zero_iff.1 hx
  have hδ : ∀ n : ℕ, (0 : ℝ) < min (1 / ((n : ℝ) + 1)) ((4 - ‖(x : ℂ)‖) / 2) := fun n =>
    lt_min (by positivity) (by linarith)
  choose z hzH hzd hzim using fun n => hbad _ (hδ n)
  have hz4 : ∀ n, z n ∈ halfDisk 4 := fun n => by
    refine ⟨hzH n, mem_ball_zero_iff.2 ?_⟩
    have h1 : ‖z n‖ ≤ ‖(x : ℂ)‖ + dist (z n) (x : ℂ) := by
      rw [dist_eq_norm]
      calc ‖z n‖ = ‖(x : ℂ) + (z n - x)‖ := by congr 1; ring
        _ ≤ ‖(x : ℂ)‖ + ‖z n - x‖ := norm_add_le _ _
    have h2 := (hzd n).trans_le (min_le_right _ _)
    linarith
  have hzt : Tendsto z atTop (𝓝 (x : ℂ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => ((hzd n).trans_le (min_le_left _ _)).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have him : ∀ n, ε ≤ (G (z n)).im := fun n => by
    have h1 := hzim n
    have h2 : 0 < (G (z n)).im := hg (hz4 n)
    rwa [Real.dist_eq, sub_zero, abs_of_pos h2] at h1
  obtain ⟨R, hR⟩ := hbd.subset_closedBall 0
  obtain ⟨y, -, ψ, hψ, hy⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq
    (x := fun n => G (z n)) fun n => hR ⟨z n, hz4 n, rfl⟩
  have hyim : ε ≤ y.im := (isClosed_le continuous_const Complex.continuous_im).mem_of_tendsto hy
    (Eventually.of_forall fun n => him (ψ n))
  have hyH : y ∈ H := lt_of_lt_of_le hε hyim
  obtain ⟨u, hu, ψ', hψ', hFu⟩ :=
    (isCompact_closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)).tendsto_subseq
      (x := fun n => localRec_F Ψ j w (z (ψ n))) fun n => hb (hz4 (ψ n))
  have hr : 0 < (j.D.rad : ℝ) := j.hDv.1
  have huH : u ∈ H := by
    refine SepDisk.cball_subset_H j.hDv ?_
    rw [Metric.mem_closedBall] at hu
    show dist u j.D.center ≤ (j.D.rad : ℝ)
    linarith
  have htr := flat_cluster hp hb (z := fun n => z (ψ (ψ' n))) (x := x) (u := u)
    (fun n => hz4 _) (hzt.comp (hψ.comp hψ').tendsto_atTop) hFu
  have h1 : Tendsto (fun n => f (localRec_F Ψ j w (z (ψ (ψ' n))))) atTop (𝓝 (f u)) :=
    (hc.f_cont.continuousAt (N1_1.isOpen_H.mem_nhds huH)).tendsto.comp hFu
  have h2 : Tendsto (fun n => h.shore (G (z (ψ (ψ' n))))) atTop (𝓝 (h.shore y)) := by
    have h3 : Tendsto (fun n => G (z (ψ (ψ' n)))) atTop (𝓝[Hbar] y) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hy.comp hψ'.tendsto_atTop, Eventually.of_forall fun n => ?_⟩
      have h4 : 0 < (G (z (ψ (ψ' n)))).im := hg (hz4 _)
      exact h4.le
    exact (h.shore_cont y (show 0 ≤ y.im from (hε.le.trans hyim))).tendsto.comp h3
  have h5 : f u = h.shore y :=
    tendsto_nhds_unique (h1.congr fun n => he _ (hz4 _)) h2
  exact shore_miss hc ht h huH hyH h5 htr

end IGBlueprint.Lib.N27_4
