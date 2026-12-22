import IGBlueprint.Lib.ExtWangWuLevelPaste
import IGBlueprint.Lib.ExtWangWuLevelChamber
import InteractingSLE.Spec.AuditFix.FrontierTopology

/-! # Chamber charts as rooms

The landing map of a pocket frame is a `Room`, the chart segment of a third line is a reading, and
the two sides of a simple proper curve. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open QuantumZipper (H Hbar)
open QuantumZipper.CA (cayley cayleyInv)
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE InteractingSLE.WangWu InteractingSLE.Sec7
open InteractingSLE.Sec7.Lemma71N InteractingSLE.Sec7.Lemma71O InteractingSLE.Sec7.Lemma71P
open InteractingSLE.Sec7.Lemma71I (IsSimpleProper NoCommonArc realPath arcRange_realPath)
open InteractingSLE.Sec7.Lemma71K (wallPt)

variable {β α γ : ℝ≥0 → ℂ} {C : Set ℂ} {c : Chart} {Ψ : ℂ → ℂ} {a b : ℝ} {γ' : ℝ → ℂ} {κ : ℝ → ℝ}

theorem land_eqOn (hF : IsPocketFrame β α C c Ψ a b) {z : ℂ} (hz : z ∈ H) : land c z = c.2.1 z := by
  have hne : (𝓝[QuantumZipper.H] z).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]; exact subset_closure hz
  have h1 := PocketFrame.tendsto_land hF (Hbar_sub_H hz)
  have hc : ContinuousOn c.2.1 H := hF.hc.1.continuousOn
  exact tendsto_nhds_unique h1 (hc z hz)

/-- The landing map of a pocket frame is a room. -/
theorem room_of_frame (hF : IsPocketFrame β α C c Ψ a b) : Room (land c) C := by
  refine ⟨PocketFrame.continuousOn_land hF, PocketFrame.injOn_land hF, ?_, ?_, ?_, ?_⟩
  · exact hF.hc.1.congr fun z hz => land_eqOn hF hz
  · intro z hz
    rw [land_eqOn hF hz, ← hF.hdom]
    exact hF.hc.inv_mem_dom hz
  · exact (PocketFrame.injOn_land hF).mono fun z hz => Hbar_sub_H hz
  · intro w hw
    rw [← hF.hdom] at hw
    refine ⟨c.1 w, hF.hc.fwd_mem hw, ?_⟩
    rw [land_eqOn hF (hF.hc.fwd_mem hw), hF.hc.inv_fwd hw]

/-- The chart segment of a third line, run on its own clock, is a reading of the line. -/
theorem reads_of_seg (hP : IsPocketSeg β α γ C c Ψ a b γ' κ) (e : ℝ≥0 ≃o ℝ≥0) {η : ℝ≥0 → ℂ}
    (hη : ∀ s, η s = γ' (e.symm s)) : Reads (land c) γ η := by
  obtain ⟨hc, hi, hm, h0, hinf, -⟩ := hP.seg
  have hη' : η = fun s => γ' (e.symm s : ℝ≥0) := funext hη
  have hecont : Continuous fun s : ℝ≥0 => ((e.symm s : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp e.symm.continuous
  have hetop : Tendsto (fun s : ℝ≥0 => ((e.symm s : ℝ≥0) : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.2 e.symm.tendsto_atTop
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hη']
    exact hc.comp_continuous hecont fun s => (e.symm s).2
  · intro s t hst
    rw [hη, hη] at hst
    exact e.symm.injective (NNReal.coe_injective (hi (e.symm s).2 (e.symm t).2 hst))
  · intro s; rw [hη]; exact hm (e.symm s).2
  · rw [hη']; exact hinf.comp hetop
  · rw [hη, show e.symm 0 = 0 from e.symm.map_bot]; exact h0
  · refine ⟨fun s => (κ (e.symm s : ℝ≥0)).toNNReal, fun s t hst => ?_, fun s => ?_⟩
    · have h1 := hP.hκ (e.symm s).2 (e.symm t).2 (NNReal.coe_lt_coe.2 (e.symm.strictMono hst))
      exact (Real.toNNReal_lt_toNNReal_iff ((hP.κ_nonneg (e.symm s).2).trans_lt h1)).2 h1
    · rw [hη]; exact hP.land_seg (e.symm s).2
  · intro z hz ⟨t, ht⟩
    obtain ⟨w, hw, hwz, -⟩ := PocketFrame.exists_tendsto hP.frame hz
    have h1 := PocketFrame.land_eq hP.frame hz hw hwz
    have hw1 : w ≠ 1 := fun h => hP.frame.one_notMem (h ▸ hw)
    have h2 : cayley (land c z) = w := by rw [h1, QuantumZipper.CA.cayley_cayleyInv hw1]
    have h3 : z ∈ γ' '' Ici 0 := by
      rw [hP.hrange]
      exact ⟨w, ⟨⟨γ t, ⟨t, rfl⟩, by rw [ht, h2]⟩, hw⟩, hwz⟩
    obtain ⟨u, hu, huz⟩ := h3
    have hu0 : (0 : ℝ) ≤ u := hu
    have h5 : e.symm (e u.toNNReal) = u.toNNReal := e.symm_apply_apply _
    refine ⟨e u.toNNReal, ?_⟩
    rw [hη, h5, Real.coe_toNNReal u hu0]
    exact huz

/-- The reading is in the open half-plane at a dense set of times. -/
theorem dense_of_seg (hP : IsPocketSeg β α γ C c Ψ a b γ' κ) (e : ℝ≥0 ≃o ℝ≥0) {η : ℝ≥0 → ℂ}
    (hη : ∀ s, η s = γ' (e.symm s)) (u : ℝ≥0) : η u ∈ closure (range η ∩ H) := by
  obtain ⟨hc, -, hm, -, -, hint⟩ := hP.seg
  have hcont : Continuous fun v : ℝ≥0 => γ' v := hc.comp_continuous NNReal.continuous_coe fun s => s.2
  set v := e.symm u with hv
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hcont v ε hε
  have hsub : ¬ Ioo (v : ℝ) (v + δ) ⊆ {u ∈ Ici (0 : ℝ) | 0 < u ∧ (γ' u).im = 0} := by
    intro h
    have h1 := interior_maximal h isOpen_Ioo
    rw [hint] at h1
    exact h1 (show (v : ℝ) + δ / 2 ∈ Ioo (v : ℝ) (v + δ) from ⟨by linarith, by linarith⟩)
  obtain ⟨t, ht, htn⟩ := Set.not_subset.1 hsub
  have ht0 : 0 < t := lt_of_le_of_lt v.2 ht.1
  have him : 0 < (γ' t).im := by
    refine lt_of_le_of_ne (hm ht0.le) fun h => htn ⟨ht0.le, ht0, h.symm⟩
  have h5 : e.symm (e t.toNNReal) = t.toNNReal := e.symm_apply_apply _
  refine ⟨γ' t, ⟨⟨e t.toNNReal, by rw [hη, h5, Real.coe_toNNReal t ht0.le]⟩, him⟩, ?_⟩
  rw [hη, dist_comm]
  have h6 : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0.le
  have := hball t.toNNReal (by
    rw [NNReal.dist_eq, h6, abs_of_pos (by linarith [ht.1])]
    linarith [ht.2])
  rwa [h6] at this

end IGBlueprint.Lib.ExtWangWuLevel
