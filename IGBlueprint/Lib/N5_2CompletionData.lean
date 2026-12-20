import IGBlueprint.Lib.N5_2FiniteExtension
import IGBlueprint.Lib.N5_2ClockRead
import IGBlueprint.Lib.N2_8
import InteractingSLE.Spec.Supplement.GB6HullIdReadout
import InteractingSLE.Spec.Exist.StagedCongr

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2
open IGBlueprint InteractingSLE

/-- A simple completion that changes the finite trace only beyond an
outer real record. The original curve is a directed prefix. -/
def CompletionData (c : Curve) : Prop :=
  ∃ d : Curve,d.Simple ∧ halfChord d ∧ ∃ τ∈Ioc (0:ℝ) 1,d.part 0 τ=c ∧ c.trace⊆d.trace ∧
    ∀ z∈d.trace\c.trace,z=pole ∨ ∃ a : ℝ,z=realPt a ∧
      ∀ r : ℝ,realPt r∈c.trace → 0≤r*a → |r| < |a|

/-- A complete legal chord is its own completion. -/
theorem completion_complete {c : Curve} (hc : c.Simple ∧ halfChord c) : CompletionData c := by
  refine ⟨c,hc.1,hc.2,1,⟨zero_lt_one,le_rfl⟩,N1_1.part_zero_one c,subset_rfl,?_⟩
  intro z hz
  exact (hz.2 hz.1).elim

/-- The actual finite endpoint is an outward record by the generating
trace theorem, so extension by a real ray preserves the earlier gaps. -/
theorem completion_of_generated_trace {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (hr : Regular η ζ) (hi : InjOn η {t | (t:ℝ≥0∞)≤ζ}) (hpos : 0<ζ)
    {W : ℝ≥0 → ℝ} (hg : IsGeneratingTrace W ζ η) (hW : Continuous W) (hW0 : W 0=0)
    (hc : (completedTrace η ζ).Simple) (hstart : (completedTrace η ζ).start=pt 0)
    (hH : (completedTrace η ζ).trace⊆closure half)
    (hterm : ζ≠⊤ → (η ζ.toNNReal).im=0) : CompletionData (completedTrace η ζ) := by
  let c := completedTrace η ζ
  have hEnd : c.finish=if ζ=⊤ then pole else pt (η ζ.toNNReal) := by
    change (Curve.ofRaw (rawOf (ctFun η ζ))).finish=_
    have hp (v : unitInterval) : rawOf (ctFun η ζ) v=ctFun η ζ v := N1_2.ofFun_spec (continuousOn_ctFun hr) v
    rw [N4_3Rep.finish_ofRaw,hp]
    change ctFun η ζ 1=_
    simp [ctFun]
  by_cases hζ : ζ=⊤
  · exact completion_complete ⟨hc,hstart,by rw [hEnd,if_pos hζ],hH⟩
  have hT : 0<ζ.toNNReal := ENNReal.toNNReal_pos hpos.ne' hζ
  have hTζ : (ζ.toNNReal:ℝ≥0∞)=ζ := ENNReal.coe_toNNReal hζ
  let a := (η ζ.toNNReal).re
  have ha : η ζ.toNNReal=(a:ℂ) := Complex.ext rfl (by simp [hterm hζ])
  have ha0 : a≠0 := by
    intro he
    have hEq : η ζ.toNNReal=η 0 := by rw [ha,he,Complex.ofReal_zero,hg.1]
    have h := hi hTζ.le (show ((0:ℝ≥0):ℝ≥0∞)≤ζ by simp) hEq
    exact hT.ne' h
  have hfin : pole∉c.trace := by
    rw [show c=Curve.ofFun (ctFun η ζ) from rfl,N4_1.trace_ofFun_closed (continuousOn_ctFun hr)]
    rintro ⟨r,hr,he⟩
    rcases hr.2.lt_or_eq with hr1|rfl
    · rw [ctFun,if_pos hr1] at he
      exact OnePoint.coe_ne_infty _ he
    · rw [ctFun,if_neg (lt_irrefl _),if_neg hζ] at he
      exact OnePoint.coe_ne_infty _ he
  have hf : c.finish=realPt a := by rw [hEnd,if_neg hζ,ha]; rfl
  have hsRight (ha' : 0<a) : ∀ r : ℝ,realPt r∈c.trace → r≤a := by
    intro r hhit
    obtain ⟨t,ht,he⟩ := capacity_of_finiteTrace hr (show pt (r:ℂ)∈c.trace from hhit)
    have ht' : t≤ζ.toNNReal := ENNReal.coe_le_coe.1 (ht.trans_eq hTζ.symm)
    rcases ht'.lt_or_eq with hlt|heq
    · have h := N2_8.re_lt_of_visit hg hW hW0 hi hT hTζ.le ha' ha t hlt (by simp [he])
      simpa [he] using h.le
    · rw [heq] at he
      have h := Complex.ofReal_injective (he.symm.trans ha)
      exact h.le
  have hsLeft (ha' : a<0) : ∀ r : ℝ,realPt r∈c.trace → a≤r := by
    intro r hhit
    obtain ⟨t,ht,he⟩ := capacity_of_finiteTrace hr (show pt (r:ℂ)∈c.trace from hhit)
    have ht' : t≤ζ.toNNReal := ENNReal.coe_le_coe.1 (ht.trans_eq hTζ.symm)
    rcases ht'.lt_or_eq with hlt|heq
    · have hη : LP.reflectC (η ζ.toNNReal)=((-a:ℝ):ℂ) := by rw [ha,N2_8.reflectC_ofReal]
      have h := N2_8.re_lt_of_visit (LP.isGeneratingTrace_reflect hg) hW.neg (by simp [hW0])
        (N2_8.injOn_reflect hi) hT hTζ.le (neg_pos.mpr ha') hη t hlt (by rw [he,N2_8.reflectC_ofReal]; simp)
      rw [he,N2_8.reflectC_ofReal,Complex.ofReal_re] at h
      linarith
    · rw [heq] at he
      have h := Complex.ofReal_injective (he.symm.trans ha)
      exact h.symm.le
  rcases lt_or_gt_of_ne ha0 with hneg|hpos'
  · obtain ⟨d,hd,hch,τ,hτ,hpre,hsub,hadd⟩ := finite_complete hc hstart hH hfin (s := .left)
      (by simp [Side.ray,Side.sign,hneg]) hf (fun r hr=>by simp only [Side.sign,neg_one_mul]; linarith [hsLeft hneg r hr])
    refine ⟨d,hd,hch,τ,⟨hτ.1,hτ.2.le⟩,hpre,hsub,?_⟩
    intro z hz
    rcases hadd hz with h|⟨b,hb,he⟩
    · exact Or.inl h
    · refine Or.inr ⟨b,he.symm,?_⟩
      intro r hr hsame
      have hb' : b<a := by simpa [Side.sign] using hb
      have hr' : r≤0 := le_of_not_gt fun h=> (mul_neg_of_pos_of_neg h (hb'.trans hneg)).not_ge hsame
      rw [abs_of_nonpos hr',abs_of_neg (hb'.trans hneg)]
      linarith [hsLeft hneg r hr]
  · obtain ⟨d,hd,hch,τ,hτ,hpre,hsub,hadd⟩ := finite_complete hc hstart hH hfin (s := .right)
      (by simp [Side.ray,Side.sign,hpos']) hf (fun r hr=>by simpa [Side.sign] using hsRight hpos' r hr)
    refine ⟨d,hd,hch,τ,⟨hτ.1,hτ.2.le⟩,hpre,hsub,?_⟩
    intro z hz
    rcases hadd hz with h|⟨b,hb,he⟩
    · exact Or.inl h
    · refine Or.inr ⟨b,he.symm,?_⟩
      intro r hr hsame
      have hb' : a<b := by simpa [Side.sign] using hb
      have hr' : 0≤r := le_of_not_gt fun h=> (mul_neg_of_neg_of_pos h (hpos'.trans hb')).not_ge hsame
      rw [abs_of_nonneg hr',abs_of_pos (hpos'.trans hb')]
      linarith [hsRight hpos' r hr]

/-- Completing the driver by its finite left limit does not change
any of the available generating trace. -/
theorem completion_of_live_driver {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (hr : Regular η ζ) (hi : InjOn η {t | (t:ℝ≥0∞)≤ζ}) (hpos : 0<ζ)
    {W : ℝ≥0 → ℝ} (hg : IsGeneratingTrace W ζ η)
    (hW : ContinuousOn W {t | (t:ℝ≥0∞)<ζ}) (hW0 : W 0=0)
    (hlim : ∀ T : ℝ≥0,(T:ℝ≥0∞)=ζ → ∃ a : ℝ,Tendsto W (𝓝[<] T) (𝓝 a))
    (hc : (completedTrace η ζ).Simple) (hstart : (completedTrace η ζ).start=pt 0)
    (hH : (completedTrace η ζ).trace⊆closure half)
    (hterm : ζ≠⊤ → (η ζ.toNNReal).im=0) : CompletionData (completedTrace η ζ) := by
  by_cases hζ : ζ=⊤
  · apply completion_of_generated_trace hr hi hpos hg _ hW0 hc hstart hH hterm
    rw [hζ] at hW
    exact continuousOn_univ.1 (by simpa using hW)
  obtain ⟨a,ha⟩ := hlim ζ.toNNReal (ENNReal.coe_toNNReal hζ)
  let V : ℝ≥0 → ℝ := fun t=>if (t:ℝ≥0∞)<ζ then W t-a else 0
  have hv : Continuous V := by
    apply Supp8.GB6.HullId.continuous_glue (hW.sub continuousOn_const)
    intro T hT
    have hEq : T=ζ.toNNReal := by rw [←hT,ENNReal.toNNReal_coe]
    rw [hEq]
    change Tendsto (fun t=>W t-a) (𝓝[<] ζ.toNNReal) (𝓝 0)
    simpa only [sub_self] using ha.sub (show Tendsto (fun _ : ℝ≥0=>a) (𝓝[<] ζ.toNNReal) (𝓝 a) from tendsto_const_nhds)
  let U : ℝ≥0 → ℝ := fun t=>V t+a
  have hU : Continuous U := hv.add continuous_const
  have hEq (t : ℝ≥0) (ht : (t:ℝ≥0∞)<ζ) : U t=W t := by simp [U,V,ht]
  have hgen : IsGeneratingTrace U ζ η := by
    refine ⟨hg.1,hg.2.1,fun t ht=>?_⟩
    rw [Exist.Staged.fwdHull_eq_of_agree hEq ht]
    exact hg.2.2 t ht
  exact completion_of_generated_trace hr hi hpos hgen hU (by rw [hEq 0 (by simpa using hpos),hW0]) hc hstart hH hterm

end IGBlueprint.Lib.N5_2
