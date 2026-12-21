import IGBlueprint.Lib.N42_1StopVersion
import IGBlueprint.Lib.N42_1ClosedCurveLaw
import IGBlueprint.Lib.N42_1ClosedHarmonic
import IGBlueprint.Lib.N42_1EndFlags
import IGBlueprint.Lib.N42_1StageCode
import IGBlueprint.Lib.N42_1Announced
import IGBlueprint.Lib.N2_2

/-! At one actual flow launch, any own test gives a standard Borel
closed event record. That same record reads the conditional Gaussian
field mean and covariance off the complete stopped trace, and the mean
is harmonic on that open set. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1LaunchClosedLaw

open N42_1Announced N42_1ClosedCurveLaw N42_1ClosedHarmonic N42_1ClosedNoise
open N42_1StopVersion N42_1EndFlags N42_1StageCode N2_2Integrand
open InteractingSLE InteractingSLE.LocalSets

abbrev Event := Code × Bool × Bool

def stage (e : Event) : Stage := decode e.1

theorem measurable_stage : Measurable stage := measurable_decode.comp measurable_fst

def curve (e : Event) : Curve := recordedCurve (stage e)

theorem measurable_curve : Measurable curve := measurable_recordedCurve.comp measurable_stage

/-- Finite closed prefixes and infinite completions use exactly the
frozen retained-stage definition. -/
theorem eq_retained {a Z : Stage} {w : Word} (hf : a.toDrive.frozen w) (hg : a.generated)
    {s : ℝ≥0∞} (hs : s ≤ a.life) (hl : Z.life=s)
    (hW : ∀ t, Z.W t=a.W (min (t:ℝ≥0∞) s).toNNReal)
    (hV : ∀ e i t, Z.V e i t=a.V e i (min (t:ℝ≥0∞) s).toNNReal)
    (hη : ∀ t, Z.η t=a.η (min (t:ℝ≥0∞) s).toNNReal) :
    Z = if s=⊤ then a else RootData.stopped a s.toNNReal := by
  by_cases ht : s=⊤
  · rw [if_pos ht]
    have he : s=a.life := le_antisymm hs (ht.symm ▸ le_top)
    rw [he] at hl hW hV hη
    exact eq_original_at_life hf hg hl hW hV hη
  · rw [if_neg ht]
    have hc : (s.toNNReal:ℝ≥0∞)=s := ENNReal.coe_toNNReal ht
    apply N2_3.stage_ext
    · apply N2_3.drive_ext
      · funext t
        rw [hW,←hc,←ENNReal.coe_min,ENNReal.toNNReal_coe,min_comm]
        rfl
      · funext e i t
        rw [hV,←hc,←ENNReal.coe_min,ENNReal.toNNReal_coe,min_comm]
        rfl
      · exact hl.trans hc.symm
    · funext t
      rw [hη,←hc,←ENNReal.coe_min,ENNReal.toNNReal_coe,min_comm]
      rfl

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {w : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- An arbitrary announcing sequence of the capped own test gives the
same actual retained event, including both flags. This version can be
used with the announcing sequence of a separate active-law theorem. -/
theorem exists_event_read (r : RecordedDrive w X) (hX : Measurable X)
    (hreg : ∀ᵐ ω ∂P, N2_3.Regular w (X ω) ∧ 0 < (X ω).life)
    {test : Stage → ℝ≥0∞} (htest : Measurable test)
    (hT : IsStoppingTime (driveInfo P w X r) (test ∘ X))
    {τ : ℕ → Ω → ℝ≥0∞} (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n))
    (hmono : Monotone τ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop
      (𝓝 (min (test (X ω)) (X ω).life)))
    (hflag : ∀ᵐ ω ∂P, (∀ n, τ n ω < test (X ω)) ↔ (X ω).life ≤ test (X ω)) :
    let σ := fun ω => min (test (X ω)) (X ω).life
    let G := ⨆ n, (hτ n).measurableSpace
    ∃ R : Ω → Event, Measurable[G] R ∧
      (∀ ω, encode (stage (R ω)) = (R ω).1) ∧
      (∀ᵐ ω ∂P, stage (R ω) = (if σ ω=⊤ then X ω else RootData.stopped (X ω) (σ ω).toNNReal) ∧
        (R ω).2.1=decide ((X ω).life ≤ test (X ω)) ∧ (R ω).2.2=decide (test (X ω) ≤ (X ω).life)) := by
  let σ := fun ω => min (test (X ω)) (X ω).life
  let G := ⨆ n, (hτ n).measurableSpace
  letI := mΩ
  have hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated := hreg.mono fun _ hg => ⟨hg.1.1,hg.1.2.1⟩
  obtain ⟨Z,hZ,hZcont,hread⟩ := exists_closed_stage_version r hX hreg hτ hlim hmono
  obtain ⟨N,U,hN,hU,hNread,hUread⟩ := exists_end_flags r htest hT hτ hflag hfg hZ hread
  let R : Ω → Event := fun ω => (encode (Z ω),N ω,U ω)
  have hRG : Measurable[G] R := (measurable_encode.comp hZ).prodMk (hN.prodMk hU)
  have hZR (ω : Ω) : stage (R ω)=Z ω := decode_encode (hZcont ω).1 (hZcont ω).2.1 (hZcont ω).2.2
  refine ⟨R,hRG,fun ω => congrArg encode (hZR ω),?_⟩
  filter_upwards [hfg,hread,hNread,hUread] with ω hg hr hn hu
  exact ⟨(hZR ω).trans (eq_retained hg.1 hg.2 (min_le_right _ _) hr.1 hr.2.1 hr.2.2.1 hr.2.2.2),hn,hu⟩

/-- The original coupling, without changing its field or Brownian
innovation, gives the full conditional field law read only by the
retained event, including both simultaneous-end flags. -/
theorem exists_stopped_record_mean (hq : 0<q) (hw : w.ready)
    (hC : SignedCoupling q w P F X B h) [IsProbabilityMeasure P]
    (hX : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated)
    {test : Stage → ℝ≥0∞} (htest : Measurable test)
    (hRule : ∀ a b (t : ℝ≥0), Stage.readAt a t=Stage.readAt b t →
      (test a ≤ (t:ℝ≥0∞) ↔ test b ≤ (t:ℝ≥0∞))) :
    let σ := fun ω => min (test (X ω)) (X ω).life
    ∃ R : Ω → Event, Measurable R ∧
      (∀ ω, encode (stage (R ω)) = (R ω).1) ∧
      (∀ᵐ ω ∂P, stage (R ω) = (if σ ω=⊤ then X ω else RootData.stopped (X ω) (σ ω).toNNReal) ∧
        (R ω).2.1=decide ((X ω).life ≤ test (X ω)) ∧ (R ω).2.2=decide (test (X ω) ≤ (X ω).life)) ∧
      ∃ M : Ω → HField, Measurable[observed R] M ∧
        (∀ φ : HTest, P[fun ω => cis (h ω φ)|observed R] =ᵐ[P]
          fun ω => charGaussian (M ω φ) (greenCov (N4_5K.offTr (curve (R ω))) φ φ)) ∧
        ∀ᵐ ω ∂P, IsHarmonicDistOn (M ω) (N4_5K.offTr (curve (R ω))) := by
  let r := N2_2.recordedDrive_of_coupling hC
  have hreg : ∀ᵐ ω ∂P, N2_3.Regular w (X ω) ∧ 0<(X ω).life := by
    filter_upwards [hfg,hC.2.1.1.2.2.2.2] with ω hg hp
    exact ⟨⟨hg.1,hg.2,hp.isForcePath.w_zero,hp.isForcePath.vL_zero,hp.isForcePath.vR_zero⟩,
      pos_iff_ne_zero.2 fun he => hw.2 (hp.isForcePath.threshold_of_eq_zero he)⟩
  let T := test ∘ X
  let σ := fun ω => min (T ω) (X ω).life
  have hT : IsStoppingTime (driveInfo P w X r) T :=
    N42_1ClosedRead.stoppingTime_of_own_test r hX hreg htest hRule
  have hσ : IsStoppingTime (driveInfo P w X r) σ := hT.min (isStoppingTime_life r)
  have hs : ∀ ω, σ ω ≤ (X ω).life := fun ω => min_le_right _ _
  obtain ⟨τ,hτ,hτζ,hmono,hle,hlim,hflag⟩ := announce_capped_stop hq hw hC r hT
  let G := ⨆ n, (hτ n).measurableSpace
  letI := mΩ
  have hGσ : G ≤ hσ.measurableSpace := iSup_le fun n => (hτ n).measurableSpace_mono hσ (hle n)
  obtain ⟨Z,hZ,hZcont,hread⟩ := exists_closed_stage_version r hX hreg hτ hlim hmono
  obtain ⟨N,U,hN,hU,hNread,hUread⟩ := exists_end_flags r htest hT hτ hflag hfg hZ hread
  let R : Ω → Event := fun ω => (encode (Z ω),N ω,U ω)
  have hRG : Measurable[G] R := (measurable_encode.comp hZ).prodMk (hN.prodMk hU)
  have hR : Measurable R := hRG.mono (hGσ.trans (stop_le hσ)) le_rfl
  have hobs : observed R ≤ hσ.measurableSpace := hRG.comap_le.trans hGσ
  have hZR (ω : Ω) : stage (R ω)=Z ω := decode_encode (hZcont ω).1 (hZcont ω).2.1 (hZcont ω).2.2
  have hZO : Measurable[observed R] Z := by
    have he : Z=stage ∘ R := funext fun ω => (hZR ω).symm
    rw [he]
    exact measurable_stage.comp (comap_measurable R)
  have hD : ∀ᵐ ω ∂P, (N4_5K.offTr (recordedCurve (Z ω)):Set ℂ)=stoppedDomain (X ω) (σ ω) := by
    filter_upwards [hfg,hread] with ω hg hr
    exact recorded_domain_eq hg.2 (hZcont ω).2.2 hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 (hs ω)
  have hV (φ : HTest) := vcov_stoppedDomain hC (hfg.mono fun _ hg => hg.2) hτζ
    (ae_of_all _ hs) hmono hle hlim φ
  have hp : ∀ᵐ ω ∂P, IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (X ω).W
      (fun i t => (X ω).toDrive.left w i t) (fun i t => (X ω).toDrive.right w i t) (B · ω) (X ω).life ∧
      Continuous (X ω).W ∧ (∀ i, Continuous ((X ω).toDrive.left w i)) ∧
      (∀ i, Continuous ((X ω).toDrive.right w i)) ∧ 0 < (X ω).life ∧ σ ω ≤ (X ω).life := by
    filter_upwards [hreg,hC.2.1.1.2.2.2.2] with ω hg hp
    exact ⟨hp,hg.1.1.1,fun i => hg.1.1.2.1 _ _,fun i => hg.1.1.2.1 _ _,hg.2,hs ω⟩
  have hI (φ : HTest) (n : ℕ) := closed_sum_read hq hC hp
    (hread.mono fun _ hr => ⟨hr.1,hr.2.1,hr.2.2.1⟩) φ n
  obtain ⟨M,hM,hm,hχ⟩ := exists_mean_from_closed_stage hq hw.1 hC r hσ hobs hZO
    (fun ω => (hZcont ω).1) hD hV hI
  have hh := ae_harmonic_closed hq hw.1 hC r hτ hτζ hmono hσ hle hlim
    (ae_of_all _ hs) (hfg.mono fun _ hg => hg.2) hm
  refine ⟨R,hR,?_,?_,M,hM,?_,?_⟩
  · intro ω
    rw [hZR]
  · filter_upwards [hfg,hread,hNread,hUread] with ω hg hr hn hu
    exact ⟨(hZR ω).trans (eq_retained hg.1 hg.2 (hs ω) hr.1 hr.2.1 hr.2.2.1 hr.2.2.2),hn,hu⟩
  · intro φ
    filter_upwards [hχ φ,hD] with ω hc hd
    rw [hc,curve,hZR,hd]
  · filter_upwards [hh,hD] with ω hh hd
    rwa [curve,hZR,hd]

end IGBlueprint.Lib.N42_1LaunchClosedLaw

#print axioms IGBlueprint.Lib.N42_1LaunchClosedLaw.eq_retained
#print axioms IGBlueprint.Lib.N42_1LaunchClosedLaw.exists_stopped_record_mean
