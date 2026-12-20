import IGBlueprint.Lib.N21_2DiskRechartEval
import IGBlueprint.Lib.N21_2ReciprocalRead
import IGBlueprint.Lib.N21_1DiskMeanSew

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 LQGMetric RadSew
open InteractingSLE.Sec2.Assembly (PCode enc)

theorem exists_inverse_correction_read (p : Seed) :
    ∃ B : DiskClock × ℂ → ℝ,Measurable B ∧ ∀ (r : Radial),Continuous r.W →
      ∀ (t : ℝ≥0) (z : ℂ),z∈D →
      B ((enc r.W,t),z)=p.a*(logRatio D (r.inv t) (-(t:ℝ)) z).im-
        p.σ*(logDeriv D (r.inv t) (-(t:ℝ)) z).im+p.b*(logRatio D (r.inv t) (-(t:ℝ)) z).re := by
  let L (c : DiskClock) (z : D) := logRatio D (radialInv (decodeAngle c.1) c.2) (-(c.2:ℝ)) z
  let M (c : DiskClock) (z : D) := logDeriv D (radialInv (decodeAngle c.1) c.2) (-(c.2:ℝ)) z
  have hW (c : DiskClock) : ContinuousOn (fun s : ℝ=>decodeAngle c.1 s.toNNReal) (Icc 0 (c.2:ℝ)) :=
    ((continuous_decodeAngle c.1).comp continuous_real_toNNReal).continuousOn
  letI : LocallyCompactSpace D := RadGen.isOpen_D.locallyCompactSpace
  let l (c : DiskClock) : C(D,ℂ) := ⟨L c,continuousOn_iff_continuous_restrict.1 (logRatio_radialInv (hW c)).1.continuousOn⟩
  let m (c : DiskClock) : C(D,ℂ) := ⟨M c,continuousOn_iff_continuous_restrict.1 (radialInv_logDeriv_spec (hW c)).1.continuousOn⟩
  have hlm : Measurable l := ContinuousMap.measurable_iff_eval.2 fun z=>(measurable_radial_log_eval z z.2).1
  have hmm : Measurable m := ContinuousMap.measurable_iff_eval.2 fun z=>(measurable_radial_log_eval z z.2).2
  let B (c : DiskClock) (z : ℂ) := if hz : z∈D then p.a*(l c ⟨z,hz⟩).im-p.σ*(m c ⟨z,hz⟩).im+p.b*(l c ⟨z,hz⟩).re else 0
  have hB : Measurable (fun x : DiskClock × ℂ =>B x.1 x.2) := by
    let b (x : DiskClock × D) := p.a*(l x.1 x.2).im-p.σ*(m x.1 x.2).im+p.b*(l x.1 x.2).re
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
    have he : (fun x : DiskClock × ℂ =>B x.1 x.2)=fun x=>if x.2∈D then b (x.1,I x.2) else 0 := by
      funext x
      by_cases hx : x.2∈D <;> simp [B,I,b,hx]
    rw [he]
    exact Measurable.ite (measurable_snd RadGen.isOpen_D.measurableSet) (hb.comp (measurable_fst.prodMk (hI.comp measurable_snd))) measurable_const
  refine ⟨fun x=>B x.1 x.2,hB,?_⟩
  intro r hc t z hz
  simp only [B,dif_pos hz,l,m,L,M,decodeAngle_enc hc]
  rfl

theorem exists_reciprocal_survivor_read (p : Seed) (t : ℝ≥0) (z : ℂ) :
    ∃ R : Radial → ℝ,Measurable R ∧ ∀ (r : Radial),Continuous r.W → z∈r.dom t →
      ∀ w v : ℝ,R r=r.survivorMean (CircleWord.reciprocal w v p.ρ) p.q p.b p.C t z := by
  obtain ⟨B,hBm,hB⟩ := exists_inverse_correction_read p
  let g (r : Radial) := diskMapRead (enc r.W,t,z)
  have hg : Measurable g := measurable_diskMapRead.comp (measurable_encodeRadial.fst.prodMk (measurable_const.prodMk measurable_const))
  let a (r : Radial) := CircleWord.reciprocal (r.W t) (r.V 0 t) p.ρ
  have ha : Measurable a := (measurable_reciprocal p.ρ).comp ((RadTransfer.measurable_W t).prodMk (RadTransfer.measurable_V 0 t))
  let R (r : Radial) := (a r).harmonic p.q p.C (g r)-B ((enc r.W,t),g r)
  have hm : Measurable R := ((measurable_wordHarmonic p.q p.C).comp (ha.prodMk hg)).sub
    (hBm.comp ((measurable_encodeRadial.fst.prodMk measurable_const).prodMk hg))
  refine ⟨R,hm,fun r hc hz w v=>?_⟩
  have hG : g r=r.g t z := by
    have hz' : z∈radialDomain r.W t := hz
    simp [g,diskMapRead,decodeAngle_enc hc,hz',Radial.g]
  have hW := contW hc t
  have hGD : r.g t z∈D := radialMap_mem hz
  have hi : r.inv t (r.g t z)=z := (RadGen.invOn_radial hW).2 hz
  unfold R
  rw [hG,hB r hc t _ hGD]
  have hcut : r.atCut (CircleWord.reciprocal w v p.ρ) t=a r := by
    rw [reciprocal_eq,atCut_sw,← reciprocal_eq]
  rw [← hcut]
  have h := radial_rechart_mean (r:=r) hc (CircleWord.reciprocal w v p.ρ) p.q p.b p.C t hGD
  rw [hi,reciprocal_strength,← Seed.σ] at h
  linarith

end IGBlueprint.Lib.N21_2
