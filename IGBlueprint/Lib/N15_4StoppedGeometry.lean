import IGBlueprint.Lib.N15_4StageFlankChart
import IGBlueprint.Lib.N15_4ChartCorridor
import IGBlueprint.Lib.N15_4CrosscutTube
import IGBlueprint.Lib.N15_4SurvivingBank
import IGBlueprint.Lib.N15_4OriginalBankRead
import IGBlueprint.Lib.N15_4BaseRead
import IGBlueprint.Lib.N15_4FlankReading
import IGBlueprint.Lib.N4_6ForwardMarks
import IGBlueprint.Lib.N5_2L

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint N5_2 InteractingSLE N15_1M N4_6ForwardMarks
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull)

/-- The successful actual test exposes a chart corridor from the original
opening to a mark-free flank with cumulative weight -2. The chart also
has a genuine untouched base on which the original boundary readings
match after recentering. -/
theorem stopped_geometry {k x r H₀ : ℝ} (hk : flowing k) (hr : 0<r) (hx : r<x) (hh : r<H₀)
    {D : Steps} (hD : D.valid) (hw₀ : (D.word k 0 0).ready)
    {a : Stage} {B : ℝ≥0→ℝ} (hg : a.generated) (hW : Continuous a.W)
    (hp : IsIntegratedSLEPath k (D.word k x 0).xL (D.word k x 0).xR (D.word k x 0).ρL (D.word k x 0).ρR a.W
      (a.toDrive.left (D.word k x 0)) (a.toDrive.right (D.word k x 0)) B a.life)
    (hi : InjOn a.η {s | (s:ℝ≥0∞)<a.life})
    {j : Fin (D.word k x 0).left.length} (hj : (D.word k x 0).xL j=0) (hj₀ : ∀ i,j ≤ i)
    {t : ℝ≥0} (ht : 0<t) (htL : (t:ℝ≥0∞)<a.life)
    {y : ℝ} (hy : 0<y) (hyη : a.η t=(y:ℂ)) (htrack : a.track t⊆closedBall 0 r) :
    let W := a.toDrive.realDriver
    let F := extendFrom H (fwdMapInv W t)
    let d := wordSteps k (a.reword (D.word k x 0) t)
    ∃ s p₀ b l u : ℝ,r<s ∧ s<x ∧ p₀<b ∧ b<l ∧ l<u ∧ u<0 ∧
      fwdMap W t ((-x:ℝ):ℂ)=(p₀:ℂ) ∧ F p₀=(-x:ℝ) ∧ F b=(-s:ℝ) ∧ ContinuousOn F Hbar ∧
      closure (fwdHull W t)⊆closedBall 0 r ∧
      (∀ q ≤ b,∃ z≤ -s,F q=(z:ℂ) ∧ fwdMap W t z=(q:ℂ)) ∧
      StrictMonoOn (fun q : ℝ=>(F q).re) (Iic b) ∧
      (∀ q∈Ioo l u,F q∈H ∧ F q∈a.track t) ∧
      let v := d.word k p₀ 0
      let J := Ioo (l-p₀) (u-p₀)
      v.ready ∧ OpenReading v .right J (-2) ∧ Disjoint J v.marks ∧ (-2:ℝ)∈Ioo (crit k) (avoid k) ∧
      (∀ q<b,(q-p₀∈v.marks ↔ (F q).re+x∈(D.word k 0 0).marks) ∧
        ((F q).re+x∉(D.word k 0 0).marks → v.heights k (q-p₀)=(D.word k 0 0).heights k ((F q).re+x))) ∧
      ∃ c : Curve, Crosscut half c ∧ c.start=pt 0 ∧ c.finish∈realPt '' J ∧
        ∃ T : Region,IsOpen T ∧ c.trace⊆T ∧ T⊆pt '' (univ : Set ℂ) ∧
          ∀ z∈Hbar,pt z∈T → (F (z+p₀)).im<H₀ := by
  intro W F d
  let w := D.word k x 0
  have hw := word_ordered D k x 0
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have hW0' : W 0=0 := by simpa [W,Drive.realDriver] using hp.1
  obtain ⟨T,htT,hη,hHull,l,u,hlu,hu,hL,hFlank⟩ := stage_flank_chart hg hW hp hi hj hj₀ ht htL hy hyη htrack
  have hB := hη.hasBdryLimits hW' hW0' t.coe_nonneg htT
  have hF : EqOn F (fwdMapInv W t) H := fun z hz=>extendFrom_H_eq (QuantumZipper.RS.differentiableOn_fwdMapInv hW' hW0' t.coe_nonneg).continuousOn hz
  let p := (l+u)/2
  have hpI : p∈Ioo l u := ⟨by dsimp [p]; linarith,by dsimp [p]; linarith⟩
  have hp0 : p<0 := hpI.2.trans hu
  have hph : (F p).im ≤ r := by
    have h := htrack (hFlank p hpI).2
    rw [mem_closedBall,dist_zero_right] at h
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans h)
  let h := (r+H₀)/2
  have hrh : r<h := by dsimp [h]; linarith
  have hH : h<H₀ := by dsimp [h]; linarith
  obtain ⟨p₀,hp₀,hpne,hp₀bound,hp₀g,hp₀F,η,hηc,hηi,hη0,hη1,hηH,hηheight⟩ :=
    chart_corridor hη hW' hW0' t.coe_nonneg htT hr hx hrh hHull hp0 (hFlank p hpI).1 hph
  let s := (r+x)/2
  have hrs : r<s := by dsimp [s]; linarith
  have hsx : s<x := by dsimp [s]; linarith
  let b := (fwdMap W t ((-s:ℝ):ℂ)).re
  obtain ⟨hpb,hb0,hbbound,hbF,hpF,hbank,hmono⟩ := surviving_bank hW' hW0' t.coe_nonneg hr hrs hsx hHull hB.continuousOn hF
  change ∀ q ≤ b,∃ z≤ -s,F q=(z:ℂ) ∧ fwdMap W t z=(q:ℂ) at hbank
  change StrictMonoOn (fun q : ℝ=>(F q).re) (Iic b) at hmono
  change F p₀=(-x:ℝ) at hp₀F
  have ep₀ : (fwdMap W t ((-x:ℝ):ℂ)).re=p₀ := by rw [hp₀g,Complex.ofReal_re]
  rw [ep₀] at hpb
  have hbl : b<l := by
    obtain ⟨-,hL'⟩ := force_images_actual hW hp htL
    have h := hL j
    rw [hL' j,hj,neg_zero] at h
    change -MartChar.RealFlow.rightImg (fun s=> -W s) 0 t-a.W t<l at h
    have hWt : W t=a.W t := by simp [W,Drive.realDriver]
    rw [hWt] at hbbound
    exact hbbound.trans_lt h
  have hclear (q : ℝ) (hq : q<b) : ((F q).re:ℂ)∉closure (fwdHull W t) := by
    obtain ⟨z,hz,he,-⟩ := hbank q hq.le
    rw [he,Complex.ofReal_re]
    intro hK
    have h := hHull hK
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)] at h
    linarith
  let f : ℝ→ℝ := fun q=>(F q).re+x
  have hfc : ContinuousOn f (Iio b) := (Complex.continuous_re.comp_continuousOn
    (hB.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun _ _=>by simp [Hbar]))).add continuousOn_const
  have hfm : StrictMonoOn f (Iio b) := by
    intro q hq q' hq' hlt
    exact add_lt_add_of_lt_of_le (hmono (show q∈Iic b from (show q<b from hq).le) (show q'∈Iic b from (show q'<b from hq').le) hlt) le_rfl
  have hf₀ : f p₀=0 := by simp [f,hp₀F]
  have hFreal (q : ℝ) (hq : q∈Iio b) : F q=((f q-x:ℝ):ℂ) := by
    obtain ⟨z,hz,he,-⟩ := hbank q hq.le
    simp [f,he]
  have hfneg (q : ℝ) (hq : q∈Iio b) : f q<x := by
    obtain ⟨z,hz,he,-⟩ := hbank q hq.le
    dsimp [f]
    rw [he,Complex.ofReal_re]
    linarith
  obtain ⟨r₁,V,γ,hr₁,hVc,hV0,hγ,hVeq,-⟩ := N4_6Zip.exists_global_prefix hg hW hp.1 htL
  have hInv : fwdMapInv V t=fwdMapInv W t := fwdMapInv_eq_of_eqOn t.coe_nonneg hr₁ hVeq
  have hHullEq : fwdHull V t=fwdHull W t := fwdHull_eq_of_eqOn t.coe_nonneg hr₁ hVeq
  obtain ⟨S,hS,hread⟩ := original_bank_read hk.1 hD hW hp.1 hp ht htL hVc hV0 hγ
    (hVeq.mono (Icc_subset_Icc_right hr₁.le)) hfm.injOn
    (fun q hq=>by rw [hInv]; exact hFreal q hq) hfneg
    (fun q hq=>by rw [hHullEq]; simpa [f] using hclear q hq)
  obtain ⟨hv,hbase⟩ := recentered_base_read hk.1 hD (wordSteps_valid k _) isOpen_Iio hS hfc hfm hread hpb hf₀ hw₀
  have hheight (q : ℝ) (hq : q∈Ioo l u) : d.value q= -lam k := by
    have hvo := (ready_reword_of_path hp htL).1
    change (a.reword w t).heights k q= -lam k
    apply (unweighted_flank (hq.2.trans hu) ?_ hvo.2.2.2).1
    intro i
    rw [xL_rw]
    exact (hL _).trans hq.1
  obtain ⟨hreadJ,hmarkJ,hcrit⟩ := flank_reading hk (hpb.trans hbl) hlu (wordSteps_valid k _) hheight
  let δ : ℝ→ℂ := fun z=>η z-p₀
  have hδc : ContinuousOn δ unitInterval := hηc.sub continuousOn_const
  have hδi : InjOn δ unitInterval := fun a ha b hb he=>hηi ha hb (sub_left_inj.mp he)
  have hδ0 : δ 0=0 := by simp [δ,hη0]
  have hδ1 : δ 1=((p-p₀:ℝ):ℂ) := by simp [δ,hη1]
  have hδH : MapsTo δ (Ioo 0 1) H := fun z hz=>by
    change δ z∈QuantumZipper.H
    simpa [δ,sub_eq_add_neg] using N5_2L.add_real_mem (hηH hz) (-p₀)
  have hFshift : ContinuousOn (fun z : ℂ=>F (z+p₀)) Hbar := hB.continuousOn.comp
    (continuous_id.add continuous_const).continuousOn (fun z hz=>by simpa [Hbar] using hz)
  obtain ⟨c,hc,hc0,hc1,T',hTo,hTc,hTfin,hTbound⟩ := crosscut_tube hδc hδi hδ0 hδ1 hδH hFshift hH
    (fun z hz=>by
      have hh' : (F (η z)).im ≤ h := hηheight z hz
      simpa [δ] using hh')
  refine ⟨s,p₀,b,l,u,hrs,hsx,hpb,hbl,hlu,hu,hp₀g,hp₀F,hbF,hB.continuousOn,hHull,hbank,hmono,hFlank,
    hv,hreadJ,hmarkJ,hcrit,fun q hq=>hbase q hq,c,hc,hc0,?_,T',hTo,hTc,hTfin,hTbound⟩
  rw [hc1]
  exact ⟨p-p₀,⟨by linarith [hpI.1],by linarith [hpI.2]⟩,rfl⟩

end IGBlueprint.Lib.N15_4
