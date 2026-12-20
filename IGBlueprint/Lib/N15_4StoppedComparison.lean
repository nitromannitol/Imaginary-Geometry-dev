import IGBlueprint.Lib.N15_4SafeLaunch
import IGBlueprint.Lib.N15_4ChartField
import IGBlueprint.Lib.N15_4PhysicalBuffer
import IGBlueprint.Lib.N15_4SurvivingBank

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint InteractingSLE ConformalImage N4_1 N5_2 N5_2L
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull logDerivFwd)

/-- Every selected physical nest buffered in the stopped active region and
untouched left bank has a matched launch, the exact common field reading,
and the inverse-chart identity up to its complete outer closure. -/
theorem stopped_comparison {k x s p₀ b : ℝ} {a : Stage} {t : ℝ≥0}
    (hW : Continuous a.W) (hW0 : a.W 0=0) (hs : 0<s) (hsx : s<x)
    {w v : Word} (hv : v.ready) {N : Nest} (hN : N.valid)
    (hp₀ : fwdMap a.toDrive.realDriver t ((-x:ℝ):ℂ)=(p₀:ℂ))
    (hb : (fwdMap a.toDrive.realDriver t ((-s:ℝ):ℂ)).re=b)
    {F : ℂ→ℂ} (hF : ContinuousOn F Hbar) (hFe : EqOn F (fwdMapInv a.toDrive.realDriver t) H)
    (hclear : ∀ y≤ -s,(y:ℂ)∉closure (fwdHull a.toDrive.realDriver t))
    (hbase : ∀ q<b,(q-p₀∈v.marks ↔ (F q).re+x∈w.marks) ∧
      ((F q).re+x∉w.marks → v.heights k (q-p₀)=w.heights k ((F q).re+x)))
    {G : SphereMap} (hG : ∀ z∈Hbar,G (pt z)=pt (F (z+p₀)+x))
    (hSafe : ∀ z∈closure (points N.outer.inside),z-(x:ℂ)∈(H\fwdHull a.toDrive.realDriver t)∪Complex.ofReal '' Iio (-s)) :
    let W := a.toDrive.realDriver
    let R := fun z=>reflectMapOut (fun z=>fwdMap W t z+(W t:ℂ)) z-(W t:ℂ)
    let E := fun z : ℂ=>R (z-x)-p₀
    let A : Launch := ⟨v,atInfinity E,fun z=>(logDerivFwd W t (z-x)).im⟩
    A.valid N ∧ (⟨w,id,fun _=>0⟩ : Launch).matchesOn N k A ∧
      (∀ H₀ : HField,A.localField N k (pullAdd hWin (fun z=>z+p₀) (fun _=>0)
        (a.active k (pullAdd hWin (fun z=>z+x) (fun _=>0) H₀) t))=
        (⟨w,id,fun _=>0⟩ : Launch).localField N k H₀) ∧
      ∀ z∈closure (onSphere N.outer.inside),G (A.embed z)=z := by
  intro W R E A
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have hW0' : W 0=0 := by simpa [W,Drive.realDriver] using hW0
  obtain ⟨hRc,hRi,hReq,hRreal,hRmono⟩ := forward_extension hW' hW0' t.coe_nonneg hs hclear
  change EqOn R (fwdMap W t) (H\fwdHull W t) at hReq
  change ∀ y< -s,R y=fwdMap W t y ∧ (R y).im=0 at hRreal
  have halive (y : ℝ) (hy : y≤ -s) : ∃ u,QuantumZipper.IsForwardSol W (y:ℂ) t u :=
    Supp8.BHMean.exists_isForwardSol_of_notMem_closure hW' hW0' t.coe_nonneg (hclear y hy) (by linarith)
  have hBase (y : ℝ) (hy : y∈N.outer.flat) : y-x< -s := by
    have h := realPt_mem_closure hN.2.2.1 hy
    rw [closed_cap_image hN.2.2.1] at h
    obtain ⟨z,hz,he⟩ := h
    have hz' : (y:ℂ)∈closure (points N.outer.inside) := (OnePoint.coe_injective he) ▸ hz
    have h := hSafe _ hz'
    rw [←Complex.ofReal_sub] at h
    rcases h with h|⟨q,hq,he⟩
    · have him : 0<(((y-x:ℝ):ℂ)).im := h.1
      simp at him
    · exact Complex.ofReal_injective he ▸ hq
  have hread (y : ℝ) (hy : y∈Ioo N.outer.l N.outer.r) :
      (y∈w.marks ↔ (fwdMap W t ((y-x:ℝ):ℂ)).re-p₀∈v.marks) ∧
      (y∉w.marks → w.heights k y=v.heights k ((fwdMap W t ((y-x:ℝ):ℂ)).re-p₀)) := by
    let q := (fwdMap W t ((y-x:ℝ):ℂ)).re
    have hy' := hBase y (Ioo_subset_Icc_self hy)
    obtain ⟨u,hu⟩ := halive (y-x) hy'.le
    obtain ⟨v',hv'⟩ := halive (-s) le_rfl
    have hqb : q<b := by
      rw [←hb]
      exact WangWu.re_fwdMap_lt_re_fwdMap hW' hW0' t.coe_nonneg hy' (Or.inr (by linarith)) hu hv'
    have hqg : fwdMap W t ((y-x:ℝ):ℂ)=(q:ℂ) := by
      apply Complex.ext
      · simp [q]
      · rw [fwdMap_eq_of_isForwardSol hW' hu ⟨t.coe_nonneg,le_rfl⟩]
        simp [im_eq_zero_of_isForwardSol_real hW' hu ⟨t.coe_nonneg,le_rfl⟩]
    have hqF := closed_inverse_at_surviving_real hW' hW0' t.coe_nonneg hFe hF hu hqg
    have h := hbase q hqb
    rw [hqF,Complex.ofReal_re,sub_add_cancel] at h
    exact ⟨h.1.symm,fun hn=>(h.2 hn).symm⟩
  obtain ⟨hA,hmatch⟩ := safe_launch hW' hW0' t.coe_nonneg hs hsx hclear hp₀ hN hv hSafe hread
  have hLive (z : ℂ) (hz : z∈points N.outer.inside) : z-x∈H\fwdHull W t := by
    rcases hSafe z (subset_closure hz) with h|⟨y,hy,he⟩
    · exact h
    · have h := congrArg Complex.im he
      have hpos : 0<z.im := inside_le_hWin hN.2.2.1 hz
      simp at h
      linarith
  have hEeq (z : ℂ) (hz : z∈points N.outer.inside) : localCoord A.embed z=fwdMap W t (z-x)-p₀ := by
    change R (z-x)-p₀=_
    rw [hReq (hLive z hz)]
  have hback (z : ℂ) (hz : z∈points N.middle.inside) : a.unzip t (localCoord A.embed z+p₀)+x=z := by
    rw [hEeq z (middle_subset_outer hN hz),sub_add_cancel]
    change fwdMapInv W t (fwdMap W t (z-x))+x=z
    rw [QuantumZipper.RS.fwdMapInv_fwdMap hW' hW0' t.coe_nonneg (hLive z (middle_subset_outer hN hz)),sub_add_cancel]
  have hArg (z : ℂ) (hz : z∈points N.middle.inside) : A.arg z=N37_3.logTerm W t (localCoord A.embed z+p₀) := by
    rw [hEeq z (middle_subset_outer hN hz),sub_add_cancel]
    change (logDerivFwd W t (z-x)).im=(logDerivFwd W t (fwdMapInv W t (fwdMap W t (z-x)))).im
    rw [QuantumZipper.RS.fwdMapInv_fwdMap hW' hW0' t.coe_nonneg (hLive z (middle_subset_outer hN hz))]
  refine ⟨hA,hmatch,fun H₀=>chart_field_read hW hW0 hN hA hback hArg H₀,?_⟩
  intro z hz
  rw [closed_cap_image hN.2.2.1] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  change G (pt (R (u-x)-p₀))=pt u
  rcases hSafe u hu with h|⟨y,hy,he⟩
  · rw [hReq h]
    have hh : fwdMap W t (u-x)-p₀∈QuantumZipper.H := by simpa [sub_eq_add_neg] using add_real_mem (QuantumZipper.FwdHolo.mapsTo_fwdMap hW' t.coe_nonneg h) (-p₀)
    rw [hG _ (show fwdMap W t (u-x)-p₀∈Hbar from (show 0<(fwdMap W t (u-x)-p₀).im from hh).le),sub_add_cancel,hFe (QuantumZipper.FwdHolo.mapsTo_fwdMap hW' t.coe_nonneg h),
      QuantumZipper.RS.fwdMapInv_fwdMap hW' hW0' t.coe_nonneg h,sub_add_cancel]
  · rw [←he,(hRreal y hy).1]
    obtain ⟨v',hv'⟩ := halive y hy.le
    let q := (fwdMap W t y).re
    have hqg : fwdMap W t y=(q:ℂ) := by
      apply Complex.ext
      · simp [q]
      · rw [fwdMap_eq_of_isForwardSol hW' hv' ⟨t.coe_nonneg,le_rfl⟩]
        simp [im_eq_zero_of_isForwardSol_real hW' hv' ⟨t.coe_nonneg,le_rfl⟩]
    have hqF := closed_inverse_at_surviving_real hW' hW0' t.coe_nonneg hFe hF hv' hqg
    rw [hqg,hG _ (by simp [Hbar]),sub_add_cancel,hqF]
    exact congrArg pt (by rw [he,sub_add_cancel])

end IGBlueprint.Lib.N15_4
