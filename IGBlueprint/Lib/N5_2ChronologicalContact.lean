import IGBlueprint.Lib.N5_2ClockRead
import IGBlueprint.Lib.N5_2JointBank
import InteractingSLE.Frozen.Spec.IsFirstContact

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2
open IGBlueprint InteractingSLE

/-- Infinity can occur only at the finish of a simple available trace. -/
theorem pole_only_terminal {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular η ζ)
    (hc : (completedTrace η ζ).Simple) {s : ℝ} (hs : s∈unitInterval)
    (he : (completedTrace η ζ).run s=pole) : s=1 := by
  have hmem : pole∈(completedTrace η ζ).trace := he ▸ N9_8.run_mem_trace _ s
  rw [completedTrace_eq,N4_1.trace_ofFun_closed (continuousOn_ctFun hr)] at hmem
  obtain ⟨r,hr',he'⟩ := hmem
  by_cases hr1 : r<1
  · rw [ctFun,if_pos hr1] at he'
    exact (OnePoint.coe_ne_infty _ he').elim
  have hζ : ζ=⊤ := by
    by_contra hn
    rw [ctFun,if_neg hr1,if_neg hn] at he'
    exact OnePoint.coe_ne_infty _ he'
  have hf : (completedTrace η ζ).finish=pole := by
    rw [completedTrace_eq]
    change (Curve.ofRaw (rawOf (ctFun η ζ))).finish=pole
    have hp (v : unitInterval) : rawOf (ctFun η ζ) v=ctFun η ζ v := N1_2.ofFun_spec (continuousOn_ctFun hr) v
    rw [N4_3Rep.finish_ofRaw,hp]
    change ctFun η ζ 1=pole
    simp [ctFun,hζ]
  exact hc hs unitInterval.one_mem (he.trans hf.symm)

/-- The common chronological first contact gives the measurable first
physical point in the first seed's coordinates. -/
theorem firstPhysical_of_chronological {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞}
    {u v : ℝ} {s t : ℝ≥0}
    (hr₁ : Regular (fun q=>η₁ q-u) ζ₁) (hr₂ : Regular (fun q=>η₂ q-v) ζ₂)
    (hi₁ : InjOn (fun q=>η₁ q-(u:ℂ)) {q | (q:ℝ≥0∞)≤ζ₁})
    (hi₂ : InjOn (fun q=>η₂ q-(v:ℂ)) {q | (q:ℝ≥0∞)≤ζ₂})
    (hp₁ : 0<ζ₁) (hp₂ : 0<ζ₂) (hfc : IsFirstContact η₁ ζ₁ η₂ ζ₂ s t) :
    firstPhysical (v-u) (completedTrace (fun q=>η₁ q-u) ζ₁) (completedTrace (fun q=>η₂ q-v) ζ₂)
      =pt (η₁ s-u) ∧
    ∀ r∈Ico (0:ℝ) (capacityClock (fun q=>η₂ q-v) ζ₂ t : ℝ),
      translate (↑(v-u):ℂ) ((completedTrace (fun q=>η₂ q-v) ζ₂).run r)∉
        (completedTrace (fun q=>η₁ q-u) ζ₁).trace := by
  let c := completedTrace (fun q=>η₁ q-u) ζ₁
  let d := completedTrace (fun q=>η₂ q-v) ζ₂
  let a := capacityClock (fun q=>η₁ q-u) ζ₁ s
  let b := capacityClock (fun q=>η₂ q-v) ζ₂ t
  have hL₁ := ct_capacity_positive hr₁ hi₁ hp₁
  have hL₂ := ct_capacity_positive hr₂ hi₂ hp₂
  have hS₂ := ct_simple hr₂ hi₂ hL₂
  have ha : c.run a=pt (η₁ s-u) := capacityClock_run hr₁ hL₁ hfc.1
  have hb : d.run b=pt (η₂ t-v) := capacityClock_run hr₂ hL₂ hfc.2.1
  have htrans (z : ℂ) : translate (↑(v-u):ℂ) (pt (z-v))=pt (z-u) := by
    change pt (z-v+↑(v-u))=pt (z-u)
    push_cast
    congr 1; ring
  have hhit : translate (↑(v-u):ℂ) (d.run b)∈c.trace := by
    rw [hb,htrans,←hfc.2.2.1,←ha]
    exact N9_8.run_mem_trace _ _
  have hprior : ∀ r∈Ico (0:ℝ) b,translate (↑(v-u):ℂ) (d.run r)∉c.trace := by
    intro r hr hmem
    have hru : r∈unitInterval := ⟨hr.1,hr.2.le.trans b.2.2⟩
    have hnot : d.run r≠pole := by
      intro he
      have := pole_only_terminal hr₂ hS₂ hru he
      exact (hr.2.trans_le b.2.2).ne this
    obtain ⟨z,hz⟩ : ∃ z : ℂ,d.run r=pt z := by
      generalize h : d.run r=w at hnot ⊢
      induction w using OnePoint.rec with
      | infty => exact (hnot rfl).elim
      | coe z => exact ⟨z,rfl⟩
    obtain ⟨q,hq,hqz⟩ := capacity_of_finiteTrace hr₂ (show pt z∈d.trace from hz ▸ N9_8.run_mem_trace d r)
    have hz' : z=η₂ q-v := hqz.symm
    rw [hz,hz',htrans] at hmem
    obtain ⟨p,hp,hpEq⟩ := capacity_of_finiteTrace hr₁ hmem
    have heq : η₁ p=η₂ q := by linear_combination hpEq
    have hmin := (hfc.2.2.2 p q hp hq heq).2
    have hqrun : d.run (capacityClock (fun r=>η₂ r-v) ζ₂ q)=d.run r := by
      rw [capacityClock_run hr₂ hL₂ hq,hz,hqz]
    have hclock := hS₂ (capacityClock (fun r=>η₂ r-v) ζ₂ q).2 hru hqrun
    have hle := capacityClock_mono (fun r=>η₂ r-v) ζ₂ hmin
    exact hr.2.not_ge (show (b:ℝ)≤r from hclock ▸ hle)
  refine ⟨?_,hprior⟩
  change firstPhysical (v-u) c d=pt (η₁ s-u)
  rw [firstPhysical_eq b.2 hhit hprior,hb,htrans,hfc.2.2.1]

end IGBlueprint.Lib.N5_2
