import IGBlueprint.Lib.N21_2ParamMeanRead

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 LQGMetric
open InteractingSLE.Sec2.Assembly (dyad enc PCode)

theorem exists_joint_mean_read (p : Seed) (hp : p.good) :
    ∃ B : CoordJ→((ℝ×ℝ)×Radial)→PCode, (∀ c,Measurable (B c)) ∧
      ∃ A : ((ℝ×ℝ)×Radial)×ℝ≥0→DiskField,Measurable A ∧
      (∀ z,A z=pairJInv dWin (fun c=>decodeAngle (B c z.1) z.2)) ∧
      ∀ {w v : ℝ},w-v∈Icc 0 (2*π) →
      ∀ {M : Radial×ℝ≥0→DiskField},Measurable M →
      (∀ᵐ r∂radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ),
        ∀ φ : DiskTest,Continuous (fun t=>M (r,t) φ)) →
      (∀ (φ : DiskTest) (t : ℝ≥0),TendstoInMeasure
        (radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ))
        (fun n r=>diskPredRead (CircleWord.reciprocal w v p.ρ) p.q p.b (fun _=>(t:ℝ≥0∞)) φ n (encodeRadial r)) atTop
        (fun r=>against ((CircleWord.reciprocal w v p.ρ).harmonic p.q p.C) φ-M (r,t) φ)) →
      ∀ᵐ r∂radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ),
        (∀ t,A (((w,v),r),t)=M (r,t)) ∧
        (∀ c,B c ((w,v),r)=enc (fun t=>M (r,t) (comb dWin c))) := by
  choose J hJ using fun (c : CoordJ) (i : ℕ×ℕ)=>exists_reciprocal_mean_read p hp (comb dWin c) (dyad i.1 i.2)
  let a (u : ℝ×ℝ) := CircleWord.reciprocal u.1 u.2 p.ρ
  let R (c : CoordJ) (u : ℝ×ℝ) := against ((a u).harmonic p.q p.C) (comb dWin c)
  have hR (c : CoordJ) : Measurable (R c) := by
    unfold R against
    exact (((measurable_wordHarmonic p.q p.C).comp
      (((measurable_reciprocal p.ρ).comp measurable_fst).prodMk measurable_snd) |>.mul
      ((comb dWin c).continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
  let B (c : CoordJ) (z : (ℝ×ℝ)×Radial) : PCode := fun m k=>R c z.1-J c (m,k) z
  have hB (c : CoordJ) : Measurable (B c) := Measurable.of_eval fun m=>Measurable.of_eval fun k=>(hR c |>.comp measurable_fst).sub (hJ c (m,k)).1
  let A (z : ((ℝ×ℝ)×Radial)×ℝ≥0) := pairJInv dWin (fun c=>decodeAngle (B c z.1) z.2)
  have hA : Measurable A := (measurable_pairJInv dWin).comp (Measurable.of_eval fun c=>
    measurable_decodeAngle_eval.comp
      (((hB c).comp measurable_fst).prodMk measurable_snd))
  refine ⟨B,hB,A,hA,fun _=>rfl,?_⟩
  intro w v hw M hMm hCont hLim
  let μ := radial p.q (p.b/Real.sqrt p.q) (a (w,v))
  have hEq (c : CoordJ) (i : ℕ×ℕ) :
      ∀ᵐ r∂μ,B c ((w,v),r) i.1 i.2=M (r,dyad i.1 i.2) (comb dWin c) := by
    have he := tendstoInMeasure_ae_unique ((hJ c i).2 hw) (hLim (comb dWin c) (dyad i.1 i.2))
    filter_upwards [he] with r hr
    change R c (w,v)-J c i ((w,v),r)=_
    change J c i ((w,v),r)=R c (w,v)-M (r,dyad i.1 i.2) (comb dWin c) at hr
    linarith
  filter_upwards [hCont,ae_all_iff.2 fun c=>ae_all_iff.2 (hEq c)] with r hc hE
  have hCode (c : CoordJ) : B c ((w,v),r)=enc (fun t=>M (r,t) (comb dWin c)) := by
    funext m k
    exact hE c (m,k)
  refine ⟨fun t=>?_,hCode⟩
  change pairJInv dWin (fun c=>decodeAngle (B c ((w,v),r)) t)=M (r,t)
  have hfun : (fun c=>decodeAngle (B c ((w,v),r)) t)=pairJ dWin (M (r,t)) := by
    funext c
    rw [hCode,decodeAngle_enc (hc (comb dWin c))]
    rfl
  rw [hfun,pairJInv_pairJ]

end IGBlueprint.Lib.N21_2
