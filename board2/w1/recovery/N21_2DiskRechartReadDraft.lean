import IGBlueprint.Lib.N21_2LogRead
import IGBlueprint.Lib.N21_2Lift
import IGBlueprint.Lib.N21_1DiskRestartRandomTest
import IGBlueprint.Lib.N21_1DiskJointKernel
import IGBlueprint.Lib.N20_1T

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair LQGMetric
open InteractingSLE.Sec2.Assembly (PCode enc)

/-- The disk inverse transition's actual normalized logarithms are
measurable in the continuous driver at a fixed capacity. -/
theorem measurable_radial_log_reads (t : ℝ≥0) :
    ∀ z∈D,
      Measurable (fun c : PCode=>logRatio D (radialInv (decodeAngle c) t) (-(t:ℝ)) z) ∧
      Measurable (fun c : PCode=>logDeriv D (radialInv (decodeAngle c) t) (-(t:ℝ)) z) := by
  let R (c : PCode) := (⟨decodeAngle c,continuous_decodeAngle c⟩ : C(ℝ≥0,ℝ))
  have hRm : Measurable R := ContinuousMap.measurable_iff_eval.2 fun s=>(measurable_pi_apply s).comp measurable_decodeAngle
  let G (c : PCode) (z : ℂ) := if z∈D then radialInv (decodeAngle c) t z else 0
  have hG (z : ℂ) : Measurable (fun c=>G c z) := by
    by_cases hz : z∈D
    · simp only [G,if_pos hz]
      rw [show (fun c : PCode=>radialInv (decodeAngle c) t z)=(fun w : C(ℝ≥0,ℝ)=>radialInv w t z) ∘ R from rfl]
      exact ((N20_1T.continuous_radialInv_point t (mem_ball_zero_iff.1 hz)).measurable.comp hRm)
    · simp only [G,if_neg hz]
      exact measurable_const
  have hW (c : PCode) : ContinuousOn (fun s : ℝ=>decodeAngle c s.toNNReal) (Icc 0 (t:ℝ)) :=
    ((continuous_decodeAngle c).comp continuous_real_toNNReal).continuousOn
  choose d hdm hd using fun z=>N4_6FieldRandom.exists_measurable_deriv_at hG z
  have hd' (z : ℂ) (hz : z∈D) (c : PCode) : d z c=deriv (radialInv (decodeAngle c) t) z := by
    have he : G c=ᶠ[𝓝 z] radialInv (decodeAngle c) t :=
      Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds hz) fun w hw=>by simp [G,hw]
    have hdiff := ((radialInv_differentiableOn (hW c)).differentiableAt (RadGen.isOpen_D.mem_nhds hz)).congr_of_eventuallyEq he
    rw [hd z c hdiff,he.deriv_eq]
  let L (c : PCode) (z : ℂ) := logRatio D (radialInv (decodeAngle c) t) (-(t:ℝ)) z+(t:ℂ)
  let M (c : PCode) (z : ℂ) := logDeriv D (radialInv (decodeAngle c) t) (-(t:ℝ)) z+(t:ℂ)
  let f (c : PCode) (z : ℂ) := (if z=0 then d z c else G c z/z)*(Real.exp t:ℂ)
  let g (c : PCode) (z : ℂ) := d z c*(Real.exp t:ℂ)
  have hL (c : PCode) := logRatio_radialInv (hW c)
  have hM (c : PCode) := radialInv_logDeriv_spec (hW c)
  have hL0 (c : PCode) : L c 0=0 := by dsimp [L];rw [(hL c).2.1];simp
  have hM0 (c : PCode) : M c 0=0 := by dsimp [M];rw [(hM c).2.1];simp
  have hLf (c : PCode) (z : ℂ) (hz : z∈D) : Complex.exp (L c z)=f c z := by
    dsimp [L,f]
    rw [Complex.exp_add,(hL c).2.2 z hz,hd' z hz c,← Complex.ofReal_exp]
    simp only [G,if_pos hz]
    by_cases h : z=0 <;> simp [h]
  have hMg (c : PCode) (z : ℂ) (hz : z∈D) : Complex.exp (M c z)=g c z := by
    dsimp [M,g]
    rw [Complex.exp_add,(hM c).2.2 z hz,hd' z hz c]
    congr 1
    exact (Complex.ofReal_exp _).symm
  have hfm (z : ℂ) (hz : z∈D) : Measurable (fun c=>f c z) := by
    by_cases h : z=0
    · simp only [f,if_pos h]
      exact (hdm z).mul_const _
    · simp only [f,if_neg h]
      exact ((hG z).div_const _).mul_const _
  have hgm (z : ℂ) (hz : z∈D) : Measurable (fun c=>g c z) := (hdm z).mul_const _
  intro z hz
  have hLm := measurable_normalized_log (fun c=>(hL c).1.continuousOn.add_const _) hL0 hLf hfm hz
  have hMm := measurable_normalized_log (fun c=>(hM c).1.continuousOn.add_const _) hM0 hMg hgm hz
  exact ⟨by simpa only [L,add_sub_cancel_right] using hLm.sub_const (t:ℂ),
    by simpa only [M,add_sub_cancel_right] using hMm.sub_const (t:ℂ)⟩

/-- A single Borel rechart function on continuous driver codes, valid
for every absolute field and every reciprocal-word chart. -/
theorem exists_disk_rechart_read (p : Seed) (t : ℝ≥0) :
    ∃ F : PCode × DiskField→DiskField,Measurable F ∧
      ∀ (r : Radial),Continuous r.W → ∀ h : DiskField,F (enc r.W,h)=r.rechart p.a p.σ p.b t h := by
  let X (c : PCode) : Radial := ⟨decodeAngle c,fun _ _=>0,⊤⟩
  let a := CircleWord.reciprocal 0 0 p.ρ
  have hstrength : a.strength p.q=p.a := reciprocal_strength p _ _
  choose R hRm hR using fun n=>exists_diskRechartTestCode (diskGen n)
  choose ψ hψ hS hRead hP hM hCov using fun n c=>hR n (r:=X c) (continuous_decodeAngle c) a p.q p.b p.C t
  have hψm (n : ℕ) (z : ℂ) : Measurable (fun c=>ψ n c z) := by
    have he : (fun c=>ψ n c z)=fun c=>R n (enc (decodeAngle c),t) z := funext fun c=>(hψ n c z).symm
    rw [he]
    exact (hRm n z).comp ((OneStrong.measurable_enc.comp measurable_decodeAngle).prodMk measurable_const)
  let L (c : PCode) (z : D) := logRatio D (radialInv (decodeAngle c) t) (-(t:ℝ)) z
  let M (c : PCode) (z : D) := logDeriv D (radialInv (decodeAngle c) t) (-(t:ℝ)) z
  have hW (c : PCode) : ContinuousOn (fun s : ℝ=>decodeAngle c s.toNNReal) (Icc 0 (t:ℝ)) :=
    ((continuous_decodeAngle c).comp continuous_real_toNNReal).continuousOn
  letI : LocallyCompactSpace D := RadGen.isOpen_D.locallyCompactSpace
  let l (c : PCode) : C(D,ℂ) := ⟨L c,continuousOn_iff_continuous_restrict.1 (logRatio_radialInv (hW c)).1.continuousOn⟩
  let m (c : PCode) : C(D,ℂ) := ⟨M c,continuousOn_iff_continuous_restrict.1 (radialInv_logDeriv_spec (hW c)).1.continuousOn⟩
  have hlm : Measurable l := ContinuousMap.measurable_iff_eval.2 fun z=>(measurable_radial_log_reads t z z.2).1
  have hmm : Measurable m := ContinuousMap.measurable_iff_eval.2 fun z=>(measurable_radial_log_reads t z z.2).2
  let B (c : PCode) (z : ℂ) := if hz : z∈D then p.a*(l c ⟨z,hz⟩).im-p.σ*(m c ⟨z,hz⟩).im+p.b*(l c ⟨z,hz⟩).re else 0
  have hB : Measurable (fun x : PCode × ℂ =>B x.1 x.2) := by
    let b (x : PCode × D) := p.a*(l x.1 x.2).im-p.σ*(m x.1 x.2).im+p.b*(l x.1 x.2).re
    have hb : Measurable b := by
      have h1 := continuous_eval.measurable.comp ((hlm.comp measurable_fst).prodMk measurable_snd)
      have h2 := continuous_eval.measurable.comp ((hmm.comp measurable_fst).prodMk measurable_snd)
      exact (((Complex.measurable_im.comp h1).const_mul p.a).sub ((Complex.measurable_im.comp h2).const_mul p.σ)).add
        ((Complex.measurable_re.comp h1).const_mul p.b)
    -- Extend the jointly measurable function off the open disk by zero.
    let I (z : ℂ) : D := if hz : z∈D then ⟨z,hz⟩ else ⟨0,Metric.mem_ball_self one_pos⟩
    have hI : Measurable I := by
      apply Measurable.subtype_mk
      have he : (fun z : ℂ=>(I z:ℂ))=fun z : ℂ=>if z∈D then z else 0 := by funext z;by_cases h : z∈D <;> simp [I,h]
      change Measurable (fun z : ℂ=>(I z:ℂ))
      rw [he]
      exact Measurable.ite RadGen.isOpen_D.measurableSet measurable_id measurable_const
    have he : (fun x : PCode × ℂ =>B x.1 x.2)=fun x=>if x.2∈D then b (x.1,I x.2) else 0 := by
      funext x
      by_cases hx : x.2∈D <;> simp [B,I,b,hx]
    rw [he]
    exact Measurable.ite (measurable_snd RadGen.isOpen_D.measurableSet) (hb.comp (measurable_fst.prodMk (hI.comp measurable_snd))) measurable_const
  let V (x : PCode × DiskField) (n : ℕ) := x.2 (ψ n x.1)+∫ z,B x.1 z*diskGen n z
  have hVm : Measurable V := by
    apply Measurable.of_eval
    intro n
    have hInt : Measurable (fun c=>∫ z,B c z*diskGen n z) :=
      ((hB.mul ((diskGen n).continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right).measurable
    exact (measurable_diskRandomPairing (H:=Prod.snd) measurable_snd (fun z=>(hψm n z).comp measurable_fst)).add
      (hInt.comp measurable_fst)
  let F (x : PCode × DiskField) := pairJInv dWin (diskGenLift (V x))
  refine ⟨F,(measurable_pairJInv dWin).comp (measurable_diskGenLift.comp hVm),?_⟩
  intro r hr h
  let c := enc r.W
  have hX : (X c).W=r.W := decodeAngle_enc hr
  have hEq (n : ℕ) : V (c,h) n=diskGenValues (r.rechart p.a p.σ p.b t h) n := by
    have he := hRead n c h
    rw [hstrength] at he
    change ((X c).rechart p.a p.σ p.b t h) (diskGen n)=_ at he
    have hi : (X c).inv t=r.inv t := by unfold Radial.inv;rw [hX]
    have hB' : (∫ z,B c z*diskGen n z)=against (diskRechartShift (X c) a p.q p.b t) (diskGen n) := by
      apply integral_congr_ae
      exact ae_of_all _ fun z=>by
        by_cases hz : z∈D
        · simp only [B,dif_pos hz,diskRechartShift,hstrength,Seed.σ,l,m,L,M,X,Radial.inv]
          rfl
        · have hz' : z∉tsupport (diskGen n) := fun h=>hz (by simpa [dWin,win,RadGen.isOpen_D.interior_eq] using (diskGen n).tsupport_subset h)
          simp [image_eq_zero_of_notMem_tsupport hz']
    change h (ψ n c)+(∫ z,B c z*diskGen n z)=(r.rechart p.a p.σ p.b t h) (diskGen n)
    rw [hB',← he]
    unfold Radial.rechart
    rw [hi]
  change pairJInv dWin (diskGenLift (V (c,h)))=_
  rw [funext hEq,diskGenLift_eval,pairJInv_pairJ]

end IGBlueprint.Lib.N21_2
