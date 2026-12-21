import IGBlueprint.Lib.N4_1ProtectedImageTrace

/-! The actual image capacity is a continuous strict bijection of the
closed original horizon and its image horizon. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1

theorem ProtectedChartGeometry.image_clock {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ}
    {K : Set ℂ} {φ : ℂ → ℂ} (p : ProtectedChartGeometry W T a l r K φ) :
    let s := fun t : ℝ≥0 => (p.s (p.C t)).toNNReal
    ContinuousOn s (Icc 0 T) ∧ StrictMonoOn s (Icc 0 T) ∧ s 0=0 ∧
    ∀ t∈Icc 0 T, (s t:ℝ)=p.s (p.C t) := by
  intro s
  let d := p.s ∘ p.C
  have hRate := (p.pull.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 p.hTS)).isRate p.pull.pos
  have hd : ContinuousOn d (Icc 0 (T:ℝ)) := p.scont.comp hRate.continuousOn_clk (fun _ ht => p.clock_mem ht)
  have hd0 : d 0=0 := by change p.s (p.C 0)=0; rw [show p.C 0=0 from clk_zero _,p.szero]
  have hdm : StrictMonoOn d (Icc 0 (T:ℝ)) :=
    fun t ht u hu htu => p.smono (p.clock_mem ht) (p.clock_mem hu) (hRate.strictMonoOn_clk ht hu htu)
  have hn (t : ℝ≥0) (ht : t≤T) : 0≤d t := by
    rw [←hd0]
    exact hdm.monotoneOn ⟨le_rfl,T.coe_nonneg⟩ ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩ t.coe_nonneg
  have hcoe (t : ℝ≥0) (ht : t≤T) : (s t:ℝ)=d t := Real.coe_toNNReal _ (hn t ht)
  have hs : ContinuousOn s (Icc 0 T) :=
    continuous_real_toNNReal.comp_continuousOn (hd.comp NNReal.continuous_coe.continuousOn
      (fun t ht => ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩))
  have hsm : StrictMonoOn s (Icc 0 T) := by
    intro t ht u hu htu
    apply NNReal.coe_lt_coe.1
    rw [hcoe t ht.2,hcoe u hu.2]
    exact hdm ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩ ⟨u.coe_nonneg,NNReal.coe_le_coe.2 hu.2⟩ (NNReal.coe_lt_coe.2 htu)
  have hs0 : s 0=0 := by change (d 0).toNNReal=0; rw [hd0,Real.toNNReal_zero]
  exact ⟨hs,hsm,hs0,fun t ht => hcoe t ht.2⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.image_clock
