import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N4_1ClosedCurveMap

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_3Rep

/-- Read a capacity time in the completed curve's canonical clock. -/
def capacityClock (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (t : ℝ≥0) : unitInterval :=
  Phi (rawOf (ctFun η ζ)) ⟨N1_2.psi t,(by unfold N1_2.psi; positivity),(N1_2.psi_lt_one t.coe_nonneg).le⟩

theorem capacityClock_mono (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) : Monotone (capacityClock η ζ) :=
  fun r t h=>Phi_mono _ (N1_2.psi_le r.coe_nonneg (NNReal.coe_le_coe.2 h))

theorem ct_capacity_positive {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular η ζ)
    (hi : InjOn η {t | (t:ℝ≥0∞)≤ζ}) (hpos : 0<ζ) : 0<Curve.clock (rawOf (ctFun η ζ)) 1 := by
  obtain ⟨t,ht,htζ⟩ : ∃ t : ℝ≥0,0<t ∧ (t:ℝ≥0∞)≤ζ := by
    rcases eq_or_ne ζ ⊤ with h|h
    · exact ⟨1,zero_lt_one,by rw [h]; exact le_top⟩
    · exact ⟨ζ.toNNReal,ENNReal.toNNReal_pos hpos.ne' h,ENNReal.coe_toNNReal_le_self⟩
  let u : unitInterval := ⟨N1_2.psi t,(by unfold N1_2.psi; positivity),(N1_2.psi_lt_one t.coe_nonneg).le⟩
  apply clock_pos_of_ne (rawOf (ctFun η ζ)) (a := u) (b := 0)
  have hp (v : unitInterval) : rawOf (ctFun η ζ) v=ctFun η ζ v := N1_2.ofFun_spec (continuousOn_ctFun hr) v
  rw [hp u,hp 0]
  change ctFun η ζ (N1_2.psi t)≠ctFun η ζ 0
  rw [ctFun_psi_le η htζ,ctFun_zero]
  exact fun h=>ht.ne' (hi htζ (by simp) (OnePoint.coe_injective h))

theorem capacityClock_run {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular η ζ)
    (hL : 0<Curve.clock (rawOf (ctFun η ζ)) 1) {t : ℝ≥0} (ht : (t:ℝ≥0∞)≤ζ) :
    (completedTrace η ζ).run (capacityClock η ζ t)=pt (η t) := by
  rw [completedTrace_eq,capacityClock,run_Phi (continuousOn_ctFun hr) hL]
  exact ctFun_psi_le η ht

/-- All finite physical points of a completed trace come from its
available capacity times, including a finite terminal point. -/
theorem capacity_of_finiteTrace {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular η ζ) {z : ℂ}
    (hz : pt z∈(completedTrace η ζ).trace) : ∃ t : ℝ≥0,(t:ℝ≥0∞)≤ζ ∧ η t=z := by
  rw [completedTrace_eq,N4_1.trace_ofFun_closed (continuousOn_ctFun hr)] at hz
  obtain ⟨r,hr,he⟩ := hz
  rcases lt_or_ge r 1 with hr1|hr1
  · rw [ctFun,if_pos hr1] at he
    exact ⟨_,(ENNReal.coe_toNNReal_le_self).trans (min_le_left _ _),OnePoint.coe_injective he⟩
  · rw [ctFun,if_neg (not_lt_of_ge hr1)] at he
    by_cases ht : ζ=⊤
    · rw [if_pos ht] at he
      exact (OnePoint.coe_ne_infty z he.symm).elim
    · rw [if_neg ht] at he
      exact ⟨ζ.toNNReal,ENNReal.coe_toNNReal_le_self,OnePoint.coe_injective he⟩

/-- A finite point reached at a strict capacity time is strictly before
the terminal canonical clock, and conversely. -/
theorem capacityClock_lt_one {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular η ζ)
    (hi : InjOn η {t | (t:ℝ≥0∞)≤ζ}) (hpos : 0<ζ) {t : ℝ≥0} (ht : (t:ℝ≥0∞)≤ζ) :
    (capacityClock η ζ t : ℝ)<1 ↔ (t:ℝ≥0∞)<ζ := by
  have hL := ct_capacity_positive hr hi hpos
  have hS := ct_simple hr hi hL
  have hEnd : (completedTrace η ζ).finish=if ζ=⊤ then pole else pt (η ζ.toNNReal) := by
    rw [completedTrace_eq]
    change (Curve.ofRaw (rawOf (ctFun η ζ))).finish=_
    have hp (v : unitInterval) : rawOf (ctFun η ζ) v=ctFun η ζ v := N1_2.ofFun_spec (continuousOn_ctFun hr) v
    rw [N4_3Rep.finish_ofRaw,hp]
    change ctFun η ζ 1=_
    simp [ctFun]
  constructor
  · intro h
    by_contra hn
    have he := le_antisymm ht (le_of_not_gt hn)
    have htfin : ζ≠⊤ := by rw [←he]; exact ENNReal.coe_ne_top
    have hEnd' : (completedTrace η ζ).run 1=pt (η t) := by
      change (completedTrace η ζ).finish=_
      rw [hEnd,if_neg htfin,←he,ENNReal.toNNReal_coe]
    exact h.ne (hS (capacityClock η ζ t).2 unitInterval.one_mem ((capacityClock_run hr hL ht).trans hEnd'.symm))
  · intro h
    refine lt_of_le_of_ne (capacityClock η ζ t).2.2 ?_
    intro he
    have hh := capacityClock_run hr hL ht
    rw [he,show (completedTrace η ζ).run 1=(completedTrace η ζ).finish from rfl,hEnd] at hh
    split_ifs at hh with hζ
    · exact OnePoint.coe_ne_infty _ hh.symm
    · have hu : (ζ.toNNReal:ℝ≥0∞)=ζ := ENNReal.coe_toNNReal hζ
      have ht' := hi hu.le ht (OnePoint.coe_injective hh)
      exact h.ne (by rw [←hu,ht'])

end IGBlueprint.Lib.N5_2
