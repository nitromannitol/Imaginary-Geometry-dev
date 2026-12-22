import IGBlueprint.Lib.N33_1FinIClk
import IGBlueprint.Lib.N16_1FinDrv
import IGBlueprint.Lib.N8_1FinHit
import IGBlueprint.Lib.StrongMarkovLive
import InteractingSLE.Foundations.Loewner.TraceClose
import InteractingSLE.Spec.ZhanGT4.CrosscutA3Swallow
import QuantumZipper.Proofs.RS.OnePointFinalKoebe

/-!
# Node 33.1: a visited interior point is reached at its swallowing time

`exists_blow`: if the chord visits `u`, the conformal radius at `u` goes to zero before `u` is swallowed, and the chord
is at `u` at the swallowing time. A point swallowed before the first visit is inside a pocket which the chord never
enters again.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (fwdMap fwdHull logDerivFwd swallowTime fwdMapInv)
open QuantumZipper.FwdClock (fwdLogCR)
open InteractingSLE (fillH IsLoewnerTraceLT)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Nice)

variable {a : Stage} {u : ℂ}

theorem nice_trace (ha : Nice a) (T : ℝ) : IsLoewnerTraceLT a.realDriver T (fun s => a.η s.toNNReal) := by
  refine ⟨by simpa using ha.trace.1, (ha.cont.comp continuous_real_toNNReal).continuousOn, fun t ht _ => ?_⟩
  have h1 := (ha.trace.isLoewnerTraceLT (t₂ := t + 1) ENNReal.ofReal_lt_top).2.2 t ht (by linarith)
  rw [← h1]
  refine InteractingSLE.ZhanGT4.A34.fwdHull_congr_of_lt (T₀ := t + 1) ht (by linarith) fun s hs => ?_
  exact (InteractingSLE.frozenDrive_eq ⟨hs.1, hs.2.le⟩).symm

theorem real_cont (ha : Nice a) : Continuous a.realDriver := ha.2.2.1.comp continuous_real_toNNReal

theorem real_zero (ha : Nice a) : a.realDriver 0 = 0 := by
  show a.W (0 : ℝ).toNNReal = 0
  rw [Real.toNNReal_zero]; exact ha.2.2.2

theorem real_eta (ha : Nice a) : Continuous fun s : ℝ => a.η s.toNNReal := ha.cont.comp continuous_real_toNNReal

/-- The hull of a chord contains the visited points. -/
theorem visited_mem (ha : Nice a) (hu : 0 < u.im) {t : ℝ} (ht : 0 ≤ t) (he : a.η t.toNNReal = u) :
    u ∈ fwdHull a.realDriver t := by
  rcases ht.eq_or_lt with rfl | h0
  · rw [Real.toNNReal_zero, ha.trace.1] at he
    rw [← he] at hu; simp at hu
  · have := InteractingSLE.TraceClose.mem_fwdHull_of_mem_H (nice_trace ha t) (real_cont ha) h0
      (real_eta ha).continuousOn (u := t) ⟨ht, le_rfl⟩ (by rw [he]; exact hu)
    rwa [he] at this

/-- **A visited interior point is reached at its swallowing time.** -/
theorem reach (ha : Nice a) (hu : 0 < u.im) {t : ℝ} (ht : 0 < t) (he : a.η t.toNNReal = u) {σ : ℝ} (hσ : 0 < σ)
    (hm : u ∈ fwdHull a.realDriver σ) : ∃ s ∈ Icc 0 σ, a.η s.toNNReal = u := by
  by_contra hn
  push Not at hn
  have hσt : σ < t := by
    by_contra h
    exact hn t ⟨ht.le, not_lt.1 h⟩ he
  set A := (fun s : ℝ => a.η s.toNNReal) '' Icc 0 σ with hA
  have hAc : IsClosed A := (isCompact_Icc.image (real_eta ha)).isClosed
  have huA : u ∉ A := by rintro ⟨s, hs, e⟩; exact hn s hs e
  have hK := InteractingSLE.TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT (nice_trace ha σ) (real_cont ha)
    (real_zero ha) hσ (real_eta ha).continuousOn
  have huK := hm
  rw [hK] at huK
  obtain ⟨-, h1 | h1⟩ := huK
  · rw [hAc.closure_eq] at h1; exact huA h1
  rw [hAc.closure_eq] at h1
  set O := connectedComponentIn (QuantumZipper.H \ A) u with hO
  have huO : u ∈ O := mem_connectedComponentIn ⟨hu, huA⟩
  have hOo : IsOpen O := ((isOpen_lt continuous_const Complex.continuous_im : IsOpen QuantumZipper.H).sdiff hAc).connectedComponentIn
  have hOK : O ⊆ fwdHull a.realDriver σ := by
    intro z hz
    rw [hK]
    refine ⟨(connectedComponentIn_subset _ _ hz).1, Or.inr ?_⟩
    rw [hAc.closure_eq, ← connectedComponentIn_eq hz]
    exact h1
  have htip := InteractingSLE.TraceClose.tendsto_fwdMapInv_tip_of_isLoewnerTraceLT (nice_trace ha t) (real_cont ha)
    (real_zero ha) ht (real_eta ha).continuousOn
  simp only [he] at htip
  have hev : ∀ᶠ z in 𝓝[QuantumZipper.H] (0 : ℂ), fwdMapInv a.realDriver t z ∈ O := htip (hOo.mem_nhds huO)
  have hne : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((ε / 2 : ℝ) : ℂ) * Complex.I, by show 0 < (((ε / 2 : ℝ) : ℂ) * Complex.I).im; simp; linarith, ?_⟩
    rw [dist_zero_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  obtain ⟨z, hz1, hz2⟩ := (hev.and self_mem_nhdsWithin).exists
  exact (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (real_cont ha) (real_zero ha) ht.le hz2).2
    (InteractingSLE.fwdHull_mono' hσt.le (hOK hz1))

/-- **The conformal radius of a visited point.** -/
theorem exists_blow (ha : Nice a) (hu : 0 < u.im) (hmem : pt u ∈ a.path.trace) :
    ∃ τ, Blow a.realDriver u τ ∧ a.η τ.toNNReal = u := by
  have hW := real_cont ha
  have hW0 := real_zero ha
  obtain ⟨t₁, he₁⟩ : ∃ t : ℝ≥0, a.η t = u := by
    obtain ⟨t, -, e⟩ := N8_1Fin.mem_trace_path ha.1 hmem (by
      rw [StrongMarkov.path_finish' ha.1 ha.2.1]
      exact fun h => OnePoint.infty_ne_coe _ h)
    exact ⟨t, OnePoint.coe_injective e⟩
  have hm₁ := visited_mem ha hu t₁.coe_nonneg (by rwa [Real.toNNReal_coe])
  have hlt : swallowTime a.realDriver u < ⊤ := hm₁.2.trans_lt ENNReal.ofReal_lt_top
  set τ := (swallowTime a.realDriver u).toReal with hτ
  have hτe : swallowTime a.realDriver u = ENNReal.ofReal τ := (ENNReal.ofReal_toReal hlt.ne).symm
  have hdead : ∀ t, τ ≤ t → u ∈ fwdHull a.realDriver t := fun t ht => ⟨hu, by
    rw [hτe]; exact ENNReal.ofReal_le_ofReal ht⟩
  have hlive : ∀ t, 0 ≤ t → t < τ → u ∈ QuantumZipper.H \ fwdHull a.realDriver t := fun t h0 ht => ⟨hu, fun h => by
    have h1 := h.2
    rw [hτe, ENNReal.ofReal_le_ofReal_iff h0] at h1
    linarith⟩
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h => ?_
    have := hdead 0 h.symm.le
    rw [QuantumZipper.RS.fwdHull_zero_eq_empty hW] at this
    exact this
  obtain ⟨s, hs, hes⟩ := reach ha hu (t := t₁) (by
    refine lt_of_le_of_ne t₁.coe_nonneg fun h => ?_
    have h0 := hdead 0
    rw [← h, QuantumZipper.RS.fwdHull_zero_eq_empty hW] at hm₁
    exact hm₁) (by rwa [Real.toNNReal_coe]) hτ0 (hdead τ le_rfl)
  have hsτ : s = τ := by
    refine le_antisymm hs.2 ?_
    by_contra h
    exact (hlive s hs.1 (not_le.1 h)).2 (visited_mem ha hu hs.1 hes)
  rw [hsτ] at hes
  clear hsτ hs
  refine ⟨τ, ⟨hW, hW0, hu, hlive, hdead, fun M => ?_⟩, hes⟩
  have hc0 := QuantumZipper.CA.Koebe.koebeCovConst_pos
  have hlim : Tendsto (fun r : ℝ => dist u (a.η r.toNNReal)) (𝓝[<] τ) (𝓝 0) := by
    have h1 : ContinuousAt (fun r : ℝ => dist u (a.η r.toNNReal)) τ := (continuous_const.dist (real_eta ha)).continuousAt
    have h2 := h1.tendsto
    simp only [hes, dist_self] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hev := hlim.eventually (gt_mem_nhds (mul_pos hc0 (Real.exp_pos (Real.log u.im - M))))
  obtain ⟨r, hr1, hr2⟩ := (hev.and (Ioo_mem_nhdsLT hτ0)).exists
  refine ⟨r, hr2.1.le, hr2.2, ?_⟩
  have htip := InteractingSLE.TraceClose.tendsto_fwdMapInv_tip_of_isLoewnerTraceLT (nice_trace ha r) hW hW0 hr2.1
    (real_eta ha).continuousOn
  have hy : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) (𝓝[>] 0) (𝓝[QuantumZipper.H] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun y (hy : 0 < y) => ?_⟩
    · have : Continuous fun y : ℝ => (y : ℂ) * Complex.I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · show 0 < ((y : ℂ) * Complex.I).im
      simpa using hy
  have h3 := htip.comp hy
  have h4 : QuantumZipper.trace a.realDriver r = a.η r.toNNReal := h3.limUnder_eq
  have h5 := QuantumZipper.RS.koebe_logCR_le_dist hW hW0 hr2.1.le (by rw [h4]; exact h3) (hlive r hr2.1.le hr2.2)
  rw [h4] at h5
  have h6 := lt_of_mul_lt_mul_left (h5.trans_lt hr1) hc0.le
  have h7 := Real.exp_lt_exp.1 h6
  unfold ck
  linarith

end IGBlueprint.Lib.N33_1Fin
