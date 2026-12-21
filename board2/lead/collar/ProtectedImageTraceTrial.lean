import IGBlueprint.Lib.N4_1ProtectedChartClock
import IGBlueprint.Lib.N4_1ProtectedChartInitial
import IGBlueprint.Lib.N4_1ProtectedFilling
import IGBlueprint.Lib.N4_1ImageTrace
import IGBlueprint.Lib.N4_1AmbientCompositeGeometry
import InteractingSLE.Spec.ZhanGT4.DualD6

/-! The actual centered image driver generates precisely the
conformal image of the original closed protected trace, with its
exact increasing image-capacity parametrization. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 700000 in
theorem ProtectedChartGeometry.image_trace {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ}
    {K C : Set ℂ} (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K (mapOut K))
    (hl : l<0) (hr : 0<r) (hra : r<a) (hK : IsHPHull K)
    (hC : IsCompact C) (hCH : C⊆Hbar) (hfillC : fillH C⊆C) (hCU : C⊆targetChartDomain a l r K)
    (hclear : ∀ y∈Icc (Sec7.targetChangeReal a l) (Sec7.targetChangeReal a r), (y:ℂ)∉closure K)
    {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace (fun t => W t) T η)
    (htrace : ∀ t∈Icc 0 T, η t∈C) :
    let s := fun t : ℝ≥0 => (p.s (p.C t)).toNNReal
    let g := targetInitialChart a (mapOut K)
    IsGeneratingTrace (fun u : ℝ≥0 => p.U u-p.U 0) (s T) (g ∘ η ∘ clockInverse s T) := by
  intro s g
  have hφ := ConformalImage.isMapOut_mapOut hK
  have ha := p.pull.pos
  have hlr := hl.trans hr
  have hηc : ContinuousOn η (Icc 0 T) := hη.2.1.mono fun t ht => ENNReal.coe_le_coe.2 ht.2
  have hloc := targetInitialChart_local ha hlr.le hra hK hφ hclear
  have hg : ContinuousOn g C := fun z hz => (hloc.1 z ⟨hCU hz,hCH hz⟩).continuousAt.continuousWithinAt
  have hg' : ContinuousOn g (η '' Icc 0 T) := hg.mono (by rintro _ ⟨t,ht,rfl⟩; exact htrace t ht)
  have hzero : (0:ℂ)∈C := hη.1 ▸ htrace 0 ⟨bot_le,bot_le⟩
  have hseed : g (η 0)=0 := by
    rw [hη.1]
    apply Complex.ext
    · simp [g,targetInitialChart,Sec7.targetChange]
    · exact (hloc.2.2.2 0 (hCU hzero) (by simp)).trans zero_im.symm
  let d := p.s ∘ p.C
  have hRate := (p.pull.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 p.hTS)).isRate ha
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
  have hU0 : p.U 0=(reflectMapOut (mapOut K) 0).re := by
    have hd' := (p.clock_read hW hW0 hl hr hra hK hφ).2.2.2.1 0 ⟨le_rfl,T.coe_nonneg⟩
    have he : canonicalChart a K (fun v => W v) 0 0=(p.U 0:ℂ) := by
      simpa only [Real.toNNReal_zero,hW0,ofReal_zero,show p.s (p.C 0)=0 from hd0] using hd'.1
    have hinit := p.initial_value hW hK (show (0:ℝ)≠a from ha.ne)
    simp only [ofReal_zero,Sec7.targetChangeReal,zero_div] at hinit
    exact congrArg Complex.re (he.symm.trans hinit)
  apply mapped_generating_trace hη hg' hseed hs hsm hs0 rfl
  intro t ht
  let Γ := η '' Icc 0 t
  have hΓc : IsCompact Γ := isCompact_Icc.image_of_continuousOn (hηc.mono (Icc_subset_Icc_right ht.le))
  have hΓC : Γ⊆C := by rintro _ ⟨u,hu,rfl⟩; exact htrace u ⟨hu.1,hu.2.trans ht.le⟩
  have hHull : fwdHull W t=fillH Γ := by
    have h := hη.2.2 t (ENNReal.coe_lt_coe.2 ht)
    have hf := (fillH_eq_iff_isFilling_of_isClosed (K := fwdHull (fun u : ℝ => W u.toNNReal) t) (A:=Γ)
      hΓc.isBounded hΓc.isClosed (fun z hz => hz.1)).1 h
    have he : fwdHull (fun u : ℝ => W u.toNNReal) t=fwdHull W t :=
      InteractingSLE.fwdHull_eq_of_eqOn t.coe_nonneg (lt_add_one (t:ℝ)) (fun u hu => by rw [Real.coe_toNNReal _ hu.1])
    rwa [he] at hf
  have hΓA : IsHPHull (fillH Γ) := hHull ▸ isHPHull_fwdHull hW t.coe_nonneg
  have hfill := protected_chart_filling hC hCH hfillC hΓc hΓC hΓA ha hlr.le hra hK hφ hclear hCU
  have him := p.ambient_hull_read ht.le
  rw [hcoe t ht.le]
  have hcut : fwdHull (fun r : ℝ => p.U r.toNNReal-p.U 0) (d t)=fwdHull (fun r : ℝ => p.U r-p.U 0) (d t) :=
    InteractingSLE.fwdHull_eq_of_eqOn (hn t ht.le) (lt_add_one _) (fun u hu => by rw [Real.coe_toNNReal _ hu.1])
  rw [hcut,fwdHull_sub_const]
  change fwdHull p.U (d t)=(mapOut K ∘ Sec7.targetChange a) '' fwdHull W t at him
  rw [him,hHull,image_image,hfill]
  apply EqOn.image_eq
  intro z hz
  have hzH := hΓA.1 hz
  have hpH := Sec7.targetChange_mem_H ha hzH
  simp only [Function.comp_apply,g,targetInitialChart,reflectMapOut_of_pos _ hpH,hU0,ofReal_neg,sub_eq_add_neg]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.image_trace
