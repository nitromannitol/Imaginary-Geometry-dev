import IGBlueprint.Lib.N42_1StageCurve
import IGBlueprint.Lib.N42_1Announced
import IGBlueprint.Lib.N42_1ClosedNoise
import IGBlueprint.Lib.N42_1ClosedMean
import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N4_5M
import IGBlueprint.Lib.N1_2Mark

/-! The stopped trace and its remaining covariance are read by the same
closed stage that reads the Brownian integral. Thus the full ambient
conditional mean can be conditioned on the actual closed record. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ClosedCurveLaw

open N42_1ClosedNoise N42_1Announced N2_2Integrand N2_2Ito N4_1 InteractingSLE

/-- The full trace at an infinite horizon, and the directed finite
segment at a finite horizon (including zero). -/
def recordedCurve (a : Stage) : Curve :=
  if a.life = ⊤ then Curve.ofRaw (PathMeasurable.raw a) else N42_1StageCurve.segment a a.life.toNNReal

private def curveOf (p : Stage × ℝ≥0∞) : Curve :=
  if p.2=⊤ then Curve.ofRaw (PathMeasurable.raw p.1) else N42_1StageCurve.segment p.1 p.2.toNNReal

set_option maxHeartbeats 6000000 in
private theorem measurable_curveOf : Measurable curveOf := by
  have hE : MeasurableSet {p : Stage × ℝ≥0∞ | p.2=⊤} := measurable_snd (measurableSet_singleton ⊤)
  have hP : Measurable (fun p : Stage × ℝ≥0∞ => Curve.ofRaw (PathMeasurable.raw p.1)) :=
    PathMeasurable.measurable_path'.comp measurable_fst
  have hPair : Measurable (fun p : Stage × ℝ≥0∞ => (p.1,p.2.toNNReal)) :=
    measurable_fst.prodMk (ENNReal.measurable_toNNReal.comp measurable_snd)
  have hSeg : Measurable (fun p : Stage × ℝ≥0 => N42_1StageCurve.segment p.1 p.2) := N42_1StageCurve.measurable_segment
  have hS : Measurable (fun p : Stage × ℝ≥0∞ => N42_1StageCurve.segment p.1 p.2.toNNReal) := hSeg.comp hPair
  unfold curveOf
  exact Measurable.ite hE hP hS

theorem measurable_recordedCurve : Measurable recordedCurve := by
  change Measurable (curveOf ∘ fun a : Stage=>(a,a.life))
  exact measurable_curveOf.comp (measurable_id.prodMk PathMeasurable.measurable_life)

/-- The recorded covariance is precisely the covariance of the actual
trace up to the chosen stop, for both finite and infinite horizons. -/
theorem recorded_domain_eq {a Z : Stage} {σ : ℝ≥0∞} (ha : a.generated)
    (hZη : Continuous Z.η) (hZlife : Z.life = σ)
    (hZW : ∀ t, Z.W t = a.W (min (t:ℝ≥0∞) σ).toNNReal)
    (hZV : ∀ s i t, Z.V s i t = a.V s i (min (t:ℝ≥0∞) σ).toNNReal)
    (hZtrace : ∀ t, Z.η t = a.η (min (t:ℝ≥0∞) σ).toNNReal)
    (hle : σ ≤ a.life) :
    (N4_5K.offTr (recordedCurve Z) : Set ℂ) = stoppedDomain a σ := by
  by_cases htop : σ = ⊤
  · have hlife : a.life = ⊤ := top_unique (htop ▸ hle)
    have hEq : Z = a := by
      apply N2_3.stage_ext
      · apply N2_3.drive_ext
        · funext t
          simpa [htop] using hZW t
        · funext s i t
          simpa [htop] using hZV s i t
        · rw [hZlife,htop,hlife]
      · funext t
        simpa [htop] using hZtrace t
    subst Z
    rw [stoppedDomain,if_pos htop,recordedCurve,if_pos hlife,N42_1StageCurve.path_eq a ha]
  · let s := σ.toNNReal
    have hs : (s:ℝ≥0∞) = σ := ENNReal.coe_toNNReal htop
    have hsegment : Z.segment s = a.segment s := by
      unfold Stage.segment
      apply N1_2.ofFun_congr
      intro u hu
      have ht : ((s:ℝ)*u).toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2
        (mul_le_of_le_one_right s.coe_nonneg hu.2)
      have hcut : (((s:ℝ)*u).toNNReal:ℝ≥0∞) ≤ σ := hs ▸ (ENNReal.coe_le_coe.2 ht)
      rw [hZtrace,min_eq_left hcut,ENNReal.toNNReal_coe]
    rw [recordedCurve,if_neg (hZlife ▸ htop),hZlife,N42_1StageCurve.segment_eq Z _ hZη,
      hsegment,stoppedDomain,if_neg htop,N4_5K.coe_offTr,N4_5L.offAt]
    unfold Curve.finiteTrace
    rw [N4_6PrefixGeom.trace_segment_generated ha]
    ext z
    simp only [mem_diff,mem_inter_iff,mem_preimage]
    have he : pt z ∈ pt '' a.track s ↔ z ∈ a.track s :=
      ⟨fun ⟨y,hy,he⟩ => (OnePoint.coe_injective he) ▸ hy,fun hz => ⟨z,hz,rfl⟩⟩
    rw [he]
    tauto

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X Z : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- With the actual closed-record stochastic-integral read, the
ambient Gaussian conditional character and distribution-valued mean
are readers of that record itself. -/
theorem exists_mean_from_closed_stage (hq : 0<q) (hw : w.ordered)
    (hC : SignedCoupling q w P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive w X) {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime (driveInfo P w X r) σ)
    {G : MeasurableSpace Ω} (hG : G ≤ hσ.measurableSpace) (hZ : Measurable[G] Z)
    (hW : ∀ ω, Continuous (Z ω).W)
    (hD : ∀ᵐ ω ∂P, (N4_5K.offTr (recordedCurve (Z ω)) : Set ℂ) = stoppedDomain (X ω) (σ ω))
    (hV : letI := mΩ; ∀ φ : HTest, ∀ᵐ ω ∂P, vcov P X σ φ φ ω = greenCov (stoppedDomain (X ω) (σ ω)) φ φ)
    (hI : letI := mΩ; ∀ φ : HTest, ∀ n,
      predSum (stoppedProcess (noiseC P B) σ) (integrand P X φ) n =ᵐ[P] closedSum q w φ n ∘ Z) :
    letI := mΩ
    ∃ M : Ω → HField, Measurable[G] M ∧
      (∀ φ : HTest, (fun ω => M ω φ) =ᵐ[P]
        fun ω => meanD w q φ - ilimF hC (isStoppingTime_filt hC r hσ) φ ω) ∧
      (∀ φ : HTest, P[fun ω => cis (h ω φ) | G] =ᵐ[P]
        fun ω => charGaussian (M ω φ) (greenCov (stoppedDomain (X ω) (σ ω)) φ φ)) := by
  letI := mΩ
  have hreadI (φ : HTest) : AEStronglyMeasurable[G] (ilimF hC (isStoppingTime_filt hC r hσ) φ) P :=
    aesm_closed_integral hC hZ hW (isStoppingTime_filt hC r hσ) φ (hI φ)
  have hreadV (φ : HTest) : AEStronglyMeasurable[G] (vcov P X σ φ φ) P := by
    refine ⟨fun ω => greenCov (N4_5K.offTr (recordedCurve (Z ω))) φ φ,
      ((N4_5M.measurable_cov_offTr φ φ).comp (measurable_recordedCurve.comp hZ)).stronglyMeasurable,?_⟩
    filter_upwards [hV φ,hD] with ω hv hd
    rw [hv,hd]
  obtain ⟨M,hM,hm,hχ⟩ := N42_1ClosedMean.exists_closed_mean hq hw hC r hσ hG hreadI hreadV
  refine ⟨M,hM,hm,fun φ => ?_⟩
  have he : (fun ω => cis (h ω φ)) = fun ω => Complex.exp (Complex.I * (h ω φ:ℂ)) := by
    funext ω
    unfold cis
    rw [mul_comm]
  rw [he]
  filter_upwards [hχ φ,hV φ] with ω hc hv
  rw [hc,hv]

end IGBlueprint.Lib.N42_1ClosedCurveLaw

#print axioms IGBlueprint.Lib.N42_1ClosedCurveLaw.recorded_domain_eq
#print axioms IGBlueprint.Lib.N42_1ClosedCurveLaw.exists_mean_from_closed_stage
