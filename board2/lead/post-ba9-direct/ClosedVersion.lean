import IGBlueprint.Lib.N42_1ClosedRead
import IGBlueprint.Lib.N2_2Cond
import IGBlueprint.Lib.N42_1StageCurve
import IGBlueprint.Lib.N42_1Announced
import IGBlueprint.Lib.N42_1ClosedNoise
import IGBlueprint.Lib.N42_1ClosedMean
import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N4_5M
import IGBlueprint.Lib.N1_2Mark


/-! The entire closed stopped stage has a Borel version in the increasing
pre-lifetime record. Every continuous coordinate is sampled at the same
capped stopping time, even if that time is infinite. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1StopVersion

open N42_1ClosedRead N42_1PrefixRead N4_1Hit InteractingSLE

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {w : Word} {X : Ω → Stage}

/-- A continuous representative of an actual real coordinate, whose
value at each deterministic time is reconstructed from the killed record. -/
theorem adapted_regular_coordinate (r : RecordedDrive w X)
    {f : Ω → ℝ≥0 → ℝ} (hm : ∀ t, Measurable fun ω => f ω t)
    (hc : ∀ᵐ ω ∂P, Continuous (f ω))
    {read : ℝ≥0 → PrefixData → ℝ} (hread : ∀ t, Measurable (read t))
    (he : ∀ t, ∀ᵐ ω ∂P, read t (recovered w X t ω) = f ω t) :
    IsStronglyProgressive (driveInfo P w X r) (fun t ω => StageLaw.reg (f ω) t) := by
  apply StronglyAdapted.isStronglyProgressive_of_continuous
  · intro t
    apply Measurable.stronglyMeasurable
    intro A hA
    have hfm : Measurable (fun ω => StageLaw.reg (f ω) t) :=
      (measurable_pi_apply t).comp (StageLaw.measurable_reg hm)
    have hgm : Measurable[killedDrivingFiltration r t] (fun ω => read t (recovered w X t ω)) :=
      (hread t).comp (measurable_recovered r t)
    apply measurableSet_aug_of_ae (hfm hA) (hgm hA)
    filter_upwards [hc,he t] with ω hω hE
    simp only [mem_preimage,StageLaw.reg_eq hω,hE]
  · exact fun ω => StageLaw.continuous_reg (f ω)

/-- A continuous progressive coordinate stopped at any time, also at
infinity, has a measurable evaluation at each finite observation time. -/
theorem measurable_clamped {E : Type} [MeasurableSpace E] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E] {g : ℝ≥0 → Ω → E}
    (r : RecordedDrive w X) (hg : IsStronglyProgressive (driveInfo P w X r) g)
    {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime (driveInfo P w X r) σ) (s : ℝ≥0) :
    Measurable[hσ.measurableSpace] fun ω => g (min (s:ℝ≥0∞) (σ ω)).toNNReal ω := by
  have h := measurable_stoppedValue hg (hσ.min_const s)
  have hle := (hσ.min_const s).measurableSpace_mono hσ fun ω => min_le_left _ _
  apply Measurable.mono ?_ hle le_rfl
  convert h using 1
  funext ω
  unfold stoppedValue
  rw [min_comm]
  exact congrArg (fun t => g t ω) (N2_2Ito.toNNReal_eq_untopA (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)))

/-- A pointwise conditional reading of every finite time of a frozen
stage stopped at a possibly infinite stopping time. -/
theorem exists_closed_stage_version (r : RecordedDrive w X) (hX : Measurable X)
    (hreg : ∀ᵐ ω ∂P, N2_3.Regular w (X ω) ∧ 0 < (X ω).life)
    {τ : ℕ → Ω → ℝ≥0∞} (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n))
    {σ : Ω → ℝ≥0∞} (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω)))
    (hmono : Monotone τ) :
    let G := ⨆ n, (hτ n).measurableSpace
    ∃ Z : Ω → Stage, Measurable[G] Z ∧
      (∀ ω, Continuous (Z ω).W ∧ (∀ s i, Continuous ((Z ω).V s i)) ∧ Continuous (Z ω).η) ∧
      ∀ᵐ ω ∂P, (Z ω).life = σ ω ∧ (∀ t, (Z ω).W t = (X ω).W (min (t:ℝ≥0∞) (σ ω)).toNNReal) ∧
        (∀ s i t, (Z ω).V s i t = (X ω).V s i (min (t:ℝ≥0∞) (σ ω)).toNNReal) ∧
        (∀ t, (Z ω).η t = (X ω).η (min (t:ℝ≥0∞) (σ ω)).toNNReal) := by
  let G := ⨆ n, (hτ n).measurableSpace
  letI := mΩ
  have hW : IsStronglyProgressive (driveInfo P w X r) (fun t ω => StageLaw.reg (X ω).W t) :=
    adapted_regular_coordinate r (fun t => (N4_1Stage.measurable_W_at t).comp hX)
      (hreg.mono fun _ h => h.1.1.1)
      (read := fun t p => p.1 t) (fun t => (measurable_pi_apply t).comp measurable_fst) fun t => by
        filter_upwards [hreg] with ω ⟨h,hp⟩
        rw [recovered_eq h hp t]
        simp [Stage.readAt]
  have hV (s : Side) (i : ℕ) : IsStronglyProgressive (driveInfo P w X r)
      (fun t ω => StageLaw.reg ((X ω).V s i) t) :=
    adapted_regular_coordinate r (fun t => (N4_1Stage.measurable_V_at s i t).comp hX)
      (hreg.mono fun _ h => h.1.1.2.1 s i)
      (read := fun t p => p.2.1 s i t) (fun t => (measurable_pi_apply t).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd)))) fun t => by
        filter_upwards [hreg] with ω ⟨h,hp⟩
        rw [recovered_eq h hp t]
        simp [Stage.readAt]
  have hη : IsStronglyProgressive (driveInfo P w X r) (etaC X) :=
    isStronglyProgressive_etaC r hX (hreg.mono fun _ h => ⟨h.1.1.1.continuousOn,h.1.2.2.1,h.1.2.1⟩)
  let L : Ω → ℝ≥0∞ := fun ω => ⨆ n, τ n ω
  let W : Ω → ℝ≥0 → ℝ := fun ω t => limUnder atTop fun n => StageLaw.reg (X ω).W (min (t:ℝ≥0∞) (τ n ω)).toNNReal
  let V : Ω → Side → ℕ → ℝ≥0 → ℝ := fun ω s i t => limUnder atTop fun n => StageLaw.reg ((X ω).V s i) (min (t:ℝ≥0∞) (τ n ω)).toNNReal
  let η : Ω → ℝ≥0 → ℂ := fun ω t => limUnder atTop fun n => etaC X (min (t:ℝ≥0∞) (τ n ω)).toNNReal ω
  have hle (n : ℕ) : (hτ n).measurableSpace ≤ G :=
    le_iSup (fun n => (hτ n).measurableSpace) n
  have hLm : Measurable[G] L := Measurable.iSup fun n => (hτ n).measurable.mono (hle n) le_rfl
  have hWclamp (n : ℕ) (t : ℝ≥0) : Measurable[G] fun ω =>
      StageLaw.reg (X ω).W (min (t:ℝ≥0∞) (τ n ω)).toNNReal :=
    (measurable_clamped r hW (hτ n) t).mono (hle n) le_rfl
  have hVclamp (n : ℕ) (s : Side) (i : ℕ) (t : ℝ≥0) : Measurable[G] fun ω =>
      StageLaw.reg ((X ω).V s i) (min (t:ℝ≥0∞) (τ n ω)).toNNReal :=
    (measurable_clamped r (hV s i) (hτ n) t).mono (hle n) le_rfl
  have hηclamp (n : ℕ) (t : ℝ≥0) : Measurable[G] fun ω =>
      etaC X (min (t:ℝ≥0∞) (τ n ω)).toNNReal ω :=
    (measurable_clamped r hη (hτ n) t).mono (hle n) le_rfl
  have hWm : Measurable[G] W := by
    letI := G
    exact measurable_pi_iff.2 fun t => (StronglyMeasurable.limUnder fun n =>
      (hWclamp n t).stronglyMeasurable).measurable
  have hVm : Measurable[G] V := by
    letI := G
    exact measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t =>
      (StronglyMeasurable.limUnder fun n => (hVclamp n s i t).stronglyMeasurable).measurable
  have hηm : Measurable[G] η := by
    letI := G
    exact measurable_pi_iff.2 fun t => (StronglyMeasurable.limUnder fun n =>
      (hηclamp n t).stronglyMeasurable).measurable
  let Z : Ω → Stage := fun ω => stageOfPrefix (W ω,V ω,η ω,L ω)
  refine ⟨Z,measurable_stageOfPrefix.comp (hWm.prodMk (hVm.prodMk (hηm.prodMk hLm))),
    fun ω => ⟨StageLaw.continuous_reg _,fun s i => StageLaw.continuous_reg _,StageLaw.continuous_creg _⟩,?_⟩
  filter_upwards [hreg,hlim] with ω ⟨h,p⟩ hl
  have hLe : L ω = σ ω := tendsto_nhds_unique (tendsto_atTop_iSup (fun n m hnm => hmono hnm ω)) hl
  have hmin (t : ℝ≥0) : Tendsto (fun n => (min (t:ℝ≥0∞) (τ n ω)).toNNReal) atTop
      (𝓝 (min (t:ℝ≥0∞) (σ ω)).toNNReal) :=
    (ENNReal.tendsto_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).comp (tendsto_const_nhds.min hl)
  have hWread : W ω = fun t : ℝ≥0 => (X ω).W (min (t:ℝ≥0∞) (σ ω)).toNNReal := by
    funext t
    unfold W
    rw [StageLaw.reg_eq h.1.1]
    exact ((h.1.1.continuousAt.tendsto).comp (hmin t)).limUnder_eq
  have hVread (s : Side) (i : ℕ) : V ω s i = fun t : ℝ≥0 => (X ω).V s i (min (t:ℝ≥0∞) (σ ω)).toNNReal := by
    funext t
    unfold V
    rw [StageLaw.reg_eq (h.1.2.1 s i)]
    exact (((h.1.2.1 s i).continuousAt.tendsto).comp (hmin t)).limUnder_eq
  have hηc := N4_3Start.eta_continuous h.2.1
  have hηread : η ω = fun t : ℝ≥0 => (X ω).η (min (t:ℝ≥0∞) (σ ω)).toNNReal := by
    funext t
    unfold η
    exact ((hηc.continuousAt.tendsto.comp (hmin t)).congr (fun n => (etaC_eq hηc _).symm)).limUnder_eq
  have htime : Continuous (fun t : ℝ≥0 => (min (t:ℝ≥0∞) (σ ω)).toNNReal) := by
    by_cases hσ : σ ω = ⊤
    · rw [hσ]
      simpa only [min_eq_left le_top,ENNReal.toNNReal_coe] using (continuous_id : Continuous (id : ℝ≥0→ℝ≥0))
    · have he : ((σ ω).toNNReal:ℝ≥0∞) = σ ω := ENNReal.coe_toNNReal hσ
      have hfun : (fun t : ℝ≥0 => (min (t:ℝ≥0∞) (σ ω)).toNNReal) =
          fun t : ℝ≥0 => min t (σ ω).toNNReal := by
        funext t
        calc
          (min (t:ℝ≥0∞) (σ ω)).toNNReal =
              (min (t:ℝ≥0∞) ((σ ω).toNNReal:ℝ≥0∞)).toNNReal := by rw [he]
          _ = min t (σ ω).toNNReal := by rw [←ENNReal.coe_min,ENNReal.toNNReal_coe]
      rw [hfun]
      exact continuous_id.min continuous_const
  have hZ : Z ω = ⟨⟨W ω,V ω,L ω⟩,η ω⟩ := by
    apply stageOfPrefix_eq
    · rw [hWread]; exact h.1.1.comp htime
    · intro s i
      change Continuous (V ω s i)
      rw [hVread]; exact (h.1.2.1 s i).comp htime
    · rw [hηread]; exact hηc.comp htime
  rw [hZ]
  exact ⟨hLe,congrFun hWread,fun s i => congrFun (hVread s i),congrFun hηread⟩

end IGBlueprint.Lib.N42_1StopVersion

#print axioms IGBlueprint.Lib.N42_1StopVersion.adapted_regular_coordinate
#print axioms IGBlueprint.Lib.N42_1StopVersion.measurable_clamped
#print axioms IGBlueprint.Lib.N42_1StopVersion.exists_closed_stage_version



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

set_option maxHeartbeats 2000000 in
theorem measurable_recordedCurve : Measurable recordedCurve := by
  have hE : MeasurableSet {a : Stage | a.life=⊤} := PathMeasurable.measurable_life (measurableSet_singleton ⊤)
  have hP : Measurable (fun a : Stage => Curve.ofRaw (PathMeasurable.raw a)) := PathMeasurable.measurable_path'
  have hT : Measurable (fun a : Stage => a.life.toNNReal) := ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life
  have hPair : Measurable (fun a : Stage => (a,a.life.toNNReal)) := measurable_id.prodMk hT
  have hSeg : Measurable (fun p : Stage × ℝ≥0 => N42_1StageCurve.segment p.1 p.2) := N42_1StageCurve.measurable_segment
  have hS : Measurable (fun a : Stage => N42_1StageCurve.segment a a.life.toNNReal) := hSeg.comp hPair
  unfold recordedCurve
  exact Measurable.ite hE hP hS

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
