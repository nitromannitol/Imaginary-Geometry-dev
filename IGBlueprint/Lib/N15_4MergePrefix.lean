import IGBlueprint.Lib.N15_4MergeHit
import IGBlueprint.Lib.N5_2ClockRead
import IGBlueprint.Lib.N5_2ConnectedPrefix

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint N5_2 InteractingSLE

/-- A bounded completed prefix of the infinite original line reaching
any point of the successful test prefix can be continued to the test
landing, using actual equal-angle agreement in capacity coordinates. -/
theorem merge_from_prefix {A B : ℝ≥0→ℂ} {ζ : ℝ≥0∞} {T : ℝ≥0}
    (hA : Regular A ⊤) (hi : Function.Injective A)
    (hmerge : ∀ s t : ℝ≥0,(t:ℝ≥0∞)≤ζ → A s=B t → AgreeAsCurvesAfter A ⊤ s B ζ t)
    (hT : (T:ℝ≥0∞)≤ζ) {U : Set ℂ} (hBU : B '' Icc 0 T⊆U)
    {K : Set Sph} (hBK : pt (B T)∈K)
    (hcontact : ∃ s∈unitInterval,(completedTrace A ⊤).run s∈pt '' (B '' Icc 0 T) ∧
      (completedTrace A ⊤).run '' Icc 0 s⊆pt '' U) :
    ∃ s∈unitInterval,(completedTrace A ⊤).run s∈K ∧ (completedTrace A ⊤).run '' Icc 0 s⊆pt '' U := by
  have hi' : InjOn A {s : ℝ≥0 | (s:ℝ≥0∞)≤⊤} := hi.injOn
  have hL := ct_capacity_positive hA hi' (show (0:ℝ≥0∞)<⊤ from ENNReal.zero_lt_top)
  have hs := ct_simple hA hi' hL
  obtain ⟨q,hq,⟨z,⟨t,ht,rfl⟩,hqt⟩,hqU⟩ := hcontact
  obtain ⟨s,hsL,hst⟩ := capacity_of_finiteTrace hA (show pt (B t)∈(completedTrace A ⊤).trace from by
    rw [hqt]; exact N9_8.run_mem_trace _ _)
  have hsq : (capacityClock A ⊤ s:ℝ)=q :=
    hs (capacityClock A ⊤ s).property hq (by rw [capacityClock_run hA hL hsL,hst,hqt])
  have hAU : A '' Icc 0 s⊆U := by
    rintro _ ⟨r,hr,rfl⟩
    have hp := hqU ⟨capacityClock A ⊤ r,⟨(capacityClock A ⊤ r).property.1,
      hsq ▸ capacityClock_mono A ⊤ hr.2⟩,capacityClock_run hA hL le_top⟩
    obtain ⟨z,hz,he⟩ := hp
    exact OnePoint.coe_injective he ▸ hz
  have hm := hmerge s t ((ENNReal.coe_le_coe.2 ht.2).trans hT) hst
  obtain ⟨s',hs',hse,hsub⟩ := merge_preserves_hit hm ht.2 hT hAU ((image_mono (Icc_subset_Icc_left ht.1)).trans hBU)
  let q' := capacityClock A ⊤ s'
  let Z := pt '' (A '' Icc 0 s')
  have hpre : IsPreconnected Z := (isPreconnected_Icc.image _ (hA.1.mono fun r _=>(show (r:ℝ≥0∞)≤⊤ from le_top))).image _ OnePoint.continuous_coe.continuousOn
  have hZ : Z⊆(completedTrace A ⊤).trace := by
    rintro _ ⟨z,⟨r,hr,rfl⟩,rfl⟩
    rw [←capacityClock_run hA hL (show (r:ℝ≥0∞)≤⊤ from le_top)]
    exact N9_8.run_mem_trace _ _
  have hstart : (completedTrace A ⊤).start∈Z := by
    have h0 := capacityClock_run hA hL (show ((0:ℝ≥0):ℝ≥0∞)≤⊤ from le_top)
    have hc0 : (capacityClock A ⊤ 0:ℝ)=0 := by
      unfold capacityClock
      have he : (⟨N1_2.psi ((0:ℝ≥0):ℝ),by exact ⟨by unfold N1_2.psi; positivity,(N1_2.psi_lt_one (show 0≤((0:ℝ≥0):ℝ) from (0:ℝ≥0).coe_nonneg)).le⟩⟩:unitInterval)=0 := Subtype.ext (by simp [N1_2.psi])
      exact congrArg Subtype.val ((congrArg (N4_3Rep.Phi (rawOf (ctFun A ⊤))) he).trans (N4_3Rep.Phi_zero _ hL))
    rw [hc0] at h0
    change (completedTrace A ⊤).run 0∈Z
    rw [h0]
    exact ⟨A 0,⟨0,⟨le_rfl,bot_le⟩,rfl⟩,rfl⟩
  have hEnd : (completedTrace A ⊤).run q'∈Z := by
    rw [capacityClock_run hA hL (show (s':ℝ≥0∞)≤⊤ from le_top)]
    exact ⟨A s',⟨s',⟨bot_le,le_rfl⟩,rfl⟩,rfl⟩
  refine ⟨q',q'.property,?_,(prefix_subset_of_connected hs hpre hZ hstart q'.property hEnd).trans (image_mono hsub)⟩
  rw [capacityClock_run hA hL (show (s':ℝ≥0∞)≤⊤ from le_top),hse]
  exact hBK

end IGBlueprint.Lib.N15_4
