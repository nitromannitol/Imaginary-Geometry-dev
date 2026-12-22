import IGBlueprint.Lib.N24_3PhysicalLocalEnergy
import IGBlueprint.Lib.N21_3CenterChart

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open scoped Classical
open IGBlueprint IGBlueprint.Lib N21_3

/-- A compact physical plateau support pulls back to compact
support relative to the closed reciprocal disk. The center is
excluded by the actual pole behavior; interior points outside
the physical window have a zero neighborhood. -/
theorem reciprocal_cutoff_support {e : PlaneRay} {s : ℝ} (he : reciprocalDisk (e.trace s) s (e.inv s))
    {U : Window} {ψ H : ℂ→ℝ} (hψ : plateau (e.trace s) U ψ 1)
    (hH : ∀ w∈points U∩e.exterior s,ContDiffAt ℝ ((⊤:ℕ∞):WithTop ℕ∞) H w) :
    let V := {z : ℂ|z∈(puncDisc:Set ℂ) ∧ chart (e.inv s) z∈points U}
    let G (z : ℂ) := if z∈V then ψ (chart (e.inv s) z)*H (chart (e.inv s) z) else 0
    IsOpen V ∧ (∀ z∈D,ContDiffAt ℝ ((⊤:ℕ∞):WithTop ℕ∞) G z) ∧
      ∃ K : Set ℂ,IsCompact K ∧ K∩D⊆V ∧ ∀ z∈D,G z≠0→ z∈K := by
  intro V G
  have hChart := isConformalBijection_chart he
  have hCont := hChart.1.continuousOn
  have hV : IsOpen V := hCont.isOpen_inter_preimage isOpen_puncDisc U.isOpen
  have hcompact : IsCompact (tsupport ψ) := hψ.2.1.isCompact
  have hZeroOutside (z : ℂ) (hz : z∈D) (hzV : z∉V) : G=ᶠ[𝓝 z] 0 := by
    by_cases hz0 : z=0
    · subst z
      have hNear := (tendsto_chart he).eventually hcompact.compl_mem_cocompact
      have hh : ∀ᶠ z : ℂ in 𝓝 (0:ℂ),z≠0→ chart (e.inv s) z∉tsupport ψ := by
        simpa only [eventually_nhdsWithin_iff,mem_compl_iff,mem_singleton_iff] using hNear
      filter_upwards [hh] with z hz'
      by_cases h : z∈V
      · have hn : ψ (chart (e.inv s) z)=0 :=
          image_eq_zero_of_notMem_tsupport (hz' h.1.2)
        simp [G,h,hn]
      · simp [G,h]
    · have hzP : z∈(puncDisc:Set ℂ) := ⟨hz,hz0⟩
      have hout : chart (e.inv s) z∉tsupport ψ :=
        fun hh=>hzV ⟨hzP,hψ.2.2.1 hh⟩
      have hNear := (hCont z hzP).continuousAt (isOpen_puncDisc.mem_nhds hzP)
        |>.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hout)
      filter_upwards [hNear] with u hu
      by_cases h : u∈V
      · simp [G,h,image_eq_zero_of_notMem_tsupport hu]
      · simp [G,h]
  refine ⟨hV,?_,?_⟩
  · intro z hz
    by_cases h : z∈V
    · have hC := ((hChart.1.analyticAt (isOpen_puncDisc.mem_nhds h.1)).contDiffAt (n:=((⊤:ℕ∞):WithTop ℕ∞))).restrict_scalars ℝ
      have hH' := hH _ ⟨h.2,hChart.2.mapsTo h.1⟩
      exact ((hψ.1.contDiffAt.comp z hC).mul (hH'.comp z hC)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hV.mem_nhds h) fun u hu=>by simp [G,hu])
    · exact contDiffAt_const.congr_of_eventuallyEq (hZeroOutside z hz h)
  let K := closure {z : ℂ|z∈D ∧ G z≠0}
  have hK : IsCompact K := (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset isClosed_closure
    (closure_minimal (fun z hz=>ball_subset_closedBall hz.1) isClosed_closedBall)
  refine ⟨K,hK,?_,fun z hz hn=>subset_closure ⟨hz,hn⟩⟩
  intro z hz
  by_contra hn
  have hZero := hZeroOutside z hz.2 hn
  obtain ⟨u,hu,huz⟩ := mem_closure_iff_nhds.1 hz.1 {u : ℂ|G u=0} hZero
  exact huz.2 hu

end IGBlueprint.Lib.N24_3
