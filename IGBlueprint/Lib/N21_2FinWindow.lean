import IGBlueprint.Lib.N21_2FinEvent
import IGBlueprint.Lib.N21_2FinLevel
import IGBlueprint.Lib.N21_2FinLocal

/-! # Node 21.2: the conditional mean on one window is the bank mean -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N21_3 N20_0

variable {p : Seed} [hg : Fact p.good]
variable {L : CircleWord → Measure DiskPair} (K : Kernel CircleWord DiskPair) [IsMarkovKernel K]
variable {τ : PlaneRay → ℝ}

/-- **The conditional mean on a window is near the exterior means on every ball outside the ray.** -/
theorem ae_window (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    (hτ : RecordStop p.rayLaw PlaneRay.past τ) {s : ℝ} (hs : ∀ᵐ e ∂p.rayLaw, s < τ e) {W : Window}
    (hW : ∀ e : PlaneRay, e.generated → points W ⊆ e.exterior s) (h0 : (0 : ℂ) ∉ points W)
    {μ : PlaneRecord → Fld W} (hμ : ReadS p L K τ s W μ) :
    ∀ᵐ e ∂p.rayLaw, ∃ m : ℤ, ∀ i j : ℕ, closedBall (ctr i) (rad j) ⊆ points W →
      Disjoint (closedBall (ctr i) (rad j)) (e.trace (τ e)) →
      ∀ k (hk : tsupport (tests k : ℂ → ℝ) ⊆ points W), tsupport (tests k : ℂ → ℝ) ⊆ closedBall (ctr i) (rad j) →
        Near p e (τ e) m (closedBall (ctr i) (rad j)) (tests k) (μ (e.record p.ρ (τ e)) (toWin (tests k) hk)) := by
  obtain ⟨g, hgm, hgτ⟩ := exists_stopRead hτ.1
  obtain ⟨R, hR, hRf, hRe⟩ := exists_fine_version (p := p)
  have hT : Measurable fun e : PlaneRay => g (e.U, e.X, e.η) := hgm.comp measurable_triple
  have hread := hμ (EvS p R (fun e => g (e.U, e.X, e.η)) W)
    (measurableSet_evS p hR (fun e => (hRf e).1) hT W) ?_
  · filter_upwards [hread, hgτ, hRe, ae_fine hg.out, ae_cont hg.out] with e h1 h2 h3 h4 h5
    obtain ⟨m, hm⟩ := h1
    simp only [h3, ← h2] at hm
    refine ⟨m, fun i j hB hd k hk hkB => ?_⟩
    have h0B : (0 : ℂ) ∉ closedBall (ctr i) (rad j) := fun h => h0 (hB h)
    exact (hm i j hB ((far_iff h4.1 h0B).2 hd) k hkB hk).real h4.1 h5.2 hg.out.1 (tests k) hkB
  · filter_upwards [ae_fibre K hL hK s (ae_jt K s (hs.and (hgτ.and hRe))), ae_fine hg.out] with e₀ h1 h1' M hM
    obtain ⟨h2, h3, h4⟩ := h1
    have hfst : (K (e₀.initial p.ρ s)).map Prod.fst = radial p.q (p.b/Real.sqrt p.q) (e₀.initial p.ρ s) := by
      rw [hK _ (legal_initial h2.1 p.ρ s).ordered]; exact hM.fst
    have hc := ae_of_ae_map measurable_fst.aemeasurable (hfst ▸ hM.cont)
    have hm := ae_of_ae_map measurable_fst.aemeasurable (hfst ▸ hM.means)
    filter_upwards [h4, hc, hm] with x hx hcx hmx
    obtain ⟨hf', ⟨hsτ, hτg, hRe'⟩, hrec, -, hin⟩ := hx
    set e' := glueRay s (e₀.record p.ρ s, x.1) with he'
    have hini : e'.initial p.ρ s = e₀.initial p.ρ s := congrArg (fun z : PlaneRecord => z.2.2) hrec
    obtain ⟨m, hm'⟩ := exists_int_turn (e'.U s)
    refine ⟨m, fun i j hB hd k hkB hk => ?_⟩
    simp only [hRe', ← hτg] at hd ⊢
    have h0B : (0 : ℂ) ∉ closedBall (ctr i) (rad j) := fun h => h0 (hB h)
    refine (fibre_near hf'.1 hg.out.1 hsτ (hW e' hf'.1) (N := M x.1) hcx ?_ hm' hB
      ((far_iff hf'.1 h0B).1 hd) (toWin (tests k) hk) hkB).rat hf'.1 (isCompact_closedBall _ _)
    rw [hin, hini]; exact hmx

/-- **The bank mean outside the ray, seen in a window.** -/
theorem window_mean {e : PlaneRay} (he : e.generated) (hX : Continuous e.X) {s t : ℝ} (hst : s < t) {W : Window}
    (hW : points W ⊆ e.exterior s) (F : Fld W) {m : ℤ}
    (H : ∀ i j : ℕ, closedBall (ctr i) (rad j) ⊆ points W → Disjoint (closedBall (ctr i) (rad j)) (e.trace t) →
      ∀ k (hk : tsupport (tests k : ℂ → ℝ) ⊆ points W), tsupport (tests k : ℂ → ℝ) ⊆ closedBall (ctr i) (rad j) →
        Near p e t m (closedBall (ctr i) (rad j)) (tests k) (F (toWin (tests k) hk))) :
    (∀ z ∈ e.outside t ∩ points W, z ∉ e.exterior t →
        Tendsto (fun u => e.extMean p u z) (𝓝[<] (e.loss z)) (𝓝 (e.mean p t z))) ∧
      Harmonic (e.outside t ∩ points W) (e.mean p t) ∧
      ∀ z ∈ e.outside t ∩ points W, ∃ δ > 0, ball z δ ⊆ e.outside t ∩ points W ∧ ∀ ψ : Test W,
        tsupport (ψ : ℂ → ℝ) ⊆ ball z δ → F ψ = (∫ z, e.mean p t z * ψ z) - m * p.r * mass ψ := by
  have hO : IsOpen (e.outside t ∩ points W) := (trace_closed he t).isOpen_compl.inter W.isOpen
  have key : ∀ z ∈ e.outside t ∩ points W, ∃ i j, z ∈ ball (ctr i) (rad j / 2) ∧
      closedBall (ctr i) (rad j) ⊆ e.outside t ∩ points W := fun z hz => by
    obtain ⟨i, j, -, h1, h2⟩ := exists_ball_idx hO hz one_pos
    exact ⟨i, j, h1, h2⟩
  have loc : ∀ i j, closedBall (ctr i) (rad j) ⊆ e.outside t ∩ points W → _ := fun i j hB =>
    local_mean (p := p) he hX hg.out.1 hst (rad_pos j) (hB.trans (inter_subset_right.trans hW))
      (disjoint_left.2 fun z hz => (hB hz).1) F (m := m)
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [rad_pos j]))).trans
        (hB.trans inter_subset_right))
      fun k hk hkB => H i j (hB.trans inter_subset_right) (disjoint_left.2 fun z hz => (hB hz).1) k hk
        (hkB.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [rad_pos j]))))
  refine ⟨fun z hz hzt => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨i, j, h1, h2⟩ := key z hz
    exact (loc i j h2).1 z h1 hzt
  · obtain ⟨i, j, h1, h2⟩ := key z hz
    exact (loc i j h2).2.1 z h1
  · obtain ⟨i, j, h1, h2⟩ := key z hz
    obtain ⟨δ, hδ, h3⟩ := Metric.isOpen_iff.1 (isOpen_ball (x := ctr i) (ε := rad j / 2)) z h1
    refine ⟨δ, hδ, (h3.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [rad_pos j])))).trans h2,
      fun ψ hψ => (loc i j h2).2.2 ψ (hψ.trans h3)⟩

end IGBlueprint.Lib.N21_2Fin
