import IGBlueprint.Lib.N24_3AnchoredArgumentLimit
import IGBlueprint.Lib.N20_2ColD

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open scoped Classical
open IGBlueprint

/-- The actual interior argument, extended by its radial access
limit. The same definition works with the measurable read from
the actual normalized exterior logarithms. -/
def closedArgument (b : ℂ→ℝ) (z : ℂ) : ℝ :=
  if z∈D then b z else limUnder atTop (fun n=>b (N20_2.rseq z n))

theorem closedArgument_eq_local {b m : ℂ→ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hm : ContinuousOn m U)
    (he : EqOn m b (D∩U)) {z : ℂ} (hz : z∈closure D∩U) :
    closedArgument b z=m z := by
  unfold closedArgument
  split_ifs with hD
  · exact (he ⟨hD,hz.2⟩).symm
  · have hn : ‖z‖=1 := by
      have hle : ‖z‖≤1 := by
        have hz' := hz.1
        rw [show (D:Set ℂ)=Metric.ball 0 1 from rfl,closure_ball _ one_ne_zero] at hz'
        exact mem_closedBall_zero_iff.1 hz'
      exact le_antisymm hle (le_of_not_gt fun ht=>hD (mem_ball_zero_iff.2 ht))
    apply Tendsto.limUnder_eq
    have ht := N20_2.tendsto_rseq z
    have hU' := ht.eventually (hU.mem_nhds hz.2)
    refine ((hm z hz.2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht,hU'⟩)).congr' ?_
    filter_upwards [hU'] with n hn'
    exact he ⟨N20_2.rseq_mem hn n,hn'⟩

/-- A genuine nonvanishing holomorphic phase through the circle
extends the absolute argument continuously and preserves its
phase at every access. Individual logarithms need not extend. -/
theorem closedArgument_spec {b : ℂ→ℝ} {E : ℂ→ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hE : DifferentiableOn ℂ E U) (hn : ∀ z∈U,E z≠0)
    (hb : ContinuousOn b (D∩U)) (hArg : ∀ z∈D∩U,ArgOf (b z) (E z)) :
    ContinuousOn (closedArgument b) (closure D∩U) ∧
    ∀ z∈closure D∩U,ArgOf (closedArgument b z) (E z) := by
  have hlocal (q : ℂ) (hq : q∈closure D∩U) (hqD : q∉D) :
      ∃ r>0,ball q r⊆U ∧ ∃ m : ℂ→ℝ,ContinuousOn m (ball q r) ∧
        EqOn m b (D∩ball q r) := by
    have hq1 : ‖q‖=1 := by
      have hle : ‖q‖≤1 := by
        have h := hq.1
        rw [show (D:Set ℂ)=Metric.ball 0 1 from rfl,closure_ball _ one_ne_zero] at h
        exact mem_closedBall_zero_iff.1 h
      exact le_antisymm hle (le_of_not_gt fun ht=>hqD (mem_ball_zero_iff.2 ht))
    obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hq.2)
    obtain ⟨r,hr,hrR,m,hm,he⟩ := absolute_arg_local_extension hq1 hR
      (hE.mono hRU) (hn q hq.2) (hb.mono (inter_subset_inter_right _ hRU))
      (fun z hz=>hArg z ⟨hz.1,hRU hz.2⟩)
    exact ⟨r,hr,(ball_subset_ball hrR).trans hRU,m,hm.continuousOn,he⟩
  have hbc : ContinuousOn (closedArgument b) (closure D∩U) := by
    intro q hq
    by_cases hqD : q∈D
    · have hnb : D∩U∈𝓝 q := (isOpen_ball.inter hU).mem_nhds ⟨hqD,hq.2⟩
      have h := (hb q ⟨hqD,hq.2⟩).continuousAt hnb
      apply h.continuousWithinAt.congr_of_eventuallyEq
      · filter_upwards [nhdsWithin_le_nhds hnb] with v hv
        simp [closedArgument,hv.1]
      · simp [closedArgument,hqD]
    · obtain ⟨r,hr,hrU,m,hm,he⟩ := hlocal q hq hqD
      have hqB : q∈ball q r := mem_ball_self hr
      have hnb := ball_mem_nhds q hr
      have h := (hm q hqB).continuousAt hnb
      apply h.continuousWithinAt.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hnb] with v hv hvB
        exact closedArgument_eq_local isOpen_ball hm he ⟨hv.1,hvB⟩
      · exact closedArgument_eq_local isOpen_ball hm he ⟨hq.1,hqB⟩
  refine ⟨hbc,?_⟩
  intro z hz
  by_cases hD : z∈D
  · simpa [closedArgument,hD] using hArg z ⟨hD,hz.2⟩
  have hz1 : ‖z‖=1 := by
    have hle : ‖z‖≤1 := by
      have h := hz.1
      rw [show (D:Set ℂ)=Metric.ball 0 1 from rfl,closure_ball _ one_ne_zero] at h
      exact mem_closedBall_zero_iff.1 h
    exact le_antisymm hle (le_of_not_gt fun ht=>hD (mem_ball_zero_iff.2 ht))
  have ht := N20_2.tendsto_rseq z
  have hseq : ∀ᶠ n in atTop,N20_2.rseq z n∈closure D∩U := by
    filter_upwards [ht.eventually (hU.mem_nhds hz.2)] with n hn
    exact ⟨subset_closure (N20_2.rseq_mem hz1 n),hn⟩
  have hbseq := (hbc z hz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht,hseq⟩)
  have hEseq := ((hE.continuousOn z hz.2).continuousAt (hU.mem_nhds hz.2)).tendsto.comp ht
  have hcis : Tendsto (fun n=>cis (closedArgument b (N20_2.rseq z n))) atTop (𝓝 (cis (closedArgument b z))) :=
    (show Continuous cis from Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).continuousAt.tendsto.comp hbseq
  have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp hEseq.norm).mul hcis
  refine ⟨hn z hz.2,tendsto_nhds_unique hEseq (hh.congr' ?_)⟩
  filter_upwards [hseq] with n hn'
  have hnD := N20_2.rseq_mem hz1 n
  simpa [closedArgument,hnD,cis] using (hArg _ ⟨hnD,hn'.2⟩).2.symm

end IGBlueprint.Lib.N24_3
