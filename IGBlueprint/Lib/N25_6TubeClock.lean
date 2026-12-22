import IGBlueprint.Lib.N25_6TubeWindow
import IGBlueprint.Lib.N25_6TubeStop
import IGBlueprint.Lib.N24_1ChordalMart
import IGBlueprint.Lib.N21_1PairStoppedRead

/-! The actual fixed natural-filtration time change with a configurable
continuous safe driver, pole clearance and finite measured stop. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.ChartPath
  IGBlueprint.Lib.ChartProc IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath IGBlueprint.Lib.ChartAC
  InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
  InteractingSLE.Sec7.PhaseSelFull QuantumZipper.K3 N24_1

structure TubeClockConfig (o : Opening) where
  bound : ℝ
  time : Radial→ℝ≥0
  measurable_time : Measurable time

private lemma measurable_eval_of_cont {α : Type*} [mα : MeasurableSpace α]
    {f : ℝ≥0 → α → ℝ} (hc : ∀ a, Continuous fun t => f t a)
    (hm : ∀ t, Measurable[mα] (f t)) {τ : α → ℝ≥0} (hτ : Measurable[mα] τ) :
    Measurable[mα] fun a => f (τ a) a :=
  (measurable_uncurry_of_continuous_of_measurable (m := mα) hc hm).comp (hτ.prodMk measurable_id)

section
variable {o : Opening} (cfg : TubeClockConfig o)

def tubePO : Prm := ⟨tubeEps o cfg.bound, o.a.w + o.pivot, 0⟩

theorem y0_tubePO_wSafe (r : Radial) :
    ChartProc.y0 (tubePO cfg) (fun t r' => wSafe o r' t) r = o.pivot := by
  unfold ChartProc.y0 tubePO
  dsimp only
  rw [wSafe_zero]
  ring

/-- Safe chordal capacity clock `up` using `wSafe`. -/
def tubeClockM (r : Radial) (t : ℝ) : ℝ :=
  up o.z.im (tubeEps o cfg.bound) o.pivot (fun s => wSafe o r s.toNNReal) t

/-- Measurable exit capacity `u(cfg.time r)`. -/
def tubeStopCap (r : Radial) : ℝ≥0 :=
  (tubeClockM cfg r (cfg.time r : ℝ)).toNNReal

/-- Inverse chordal clock capped at `cfg.time r`, mapping chordal time `s` to radial time `≤ cfg.time r`. -/
def tubeTauCh (s : ℝ≥0) (r : Radial) : ℝ≥0 :=
  (max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) (s : ℝ)))).toNNReal

/-- Globally continuous chordal driver frozen at `cfg.time r`. -/
def tubeDrvM (r : Radial) (s : ℝ) : ℝ :=
  chD o.z.im (tubeEps o cfg.bound) o.pivot (fun u => wSafe o r u.toNNReal) (cfg.time r : ℝ) s

/-- Left chordal force-point image of `tubeDrvM cfg r`. -/
def tubeVLm (j : Fin o.word.left.length) (s : ℝ≥0) (r : Radial) : ℝ :=
  IGBlueprint.Lib.N6_1.limg (tubeDrvM cfg r) (o.word.xL j) s

/-- Right chordal force-point image of `tubeDrvM cfg r`. -/
def tubeVRm (j : Fin o.word.right.length) (s : ℝ≥0) (r : Radial) : ℝ :=
  rightImg (tubeDrvM cfg r) (o.word.xR j) s

theorem continuous_tubeDrvM (hz : 0 < o.z.im) (r : Radial) : Continuous (tubeDrvM cfg r) := by
  have hε := tubeEps_pos (B := cfg.bound) hz
  have hεπ := tubeEps_lt_pi (B := cfg.bound) hz
  have hw : Continuous (fun u : ℝ => wSafe o r u.toNNReal) :=
    (continuous_wSafe o r).comp continuous_real_toNNReal
  have hT : 0 ≤ (cfg.time r : ℝ) := (cfg.time r).2
  have huc : ContinuousOn (tubeClockM cfg r) (Icc 0 (cfg.time r : ℝ)) := fun t ht =>
    (hasDerivWithinAt_up hw hε hεπ hT ht).continuousWithinAt
  have hum : StrictMonoOn (tubeClockM cfg r) (Icc 0 (cfg.time r : ℝ)) :=
    (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw hε hεπ hz).mono Icc_subset_Ici_self
  have hinv_c : Continuous (fun s => max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) s))) :=
    continuous_const.max (continuous_const.min (continuous_invClock hT huc hum up_zero))
  have hmaps : MapsTo (fun s => max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) s)))
      univ (Icc 0 (cfg.time r : ℝ)) := fun s _ => ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hAp_c := continuousOn_Ap (A0 := o.z.im) (y0 := o.pivot) hw hε hεπ hT
  have hZp_c := continuousOn_Zp (y0 := o.pivot) hw hε hεπ hT
  have hCp_c : ContinuousOn (Cp o.z.im (tubeEps o cfg.bound) o.pivot (fun u => wSafe o r u.toNNReal))
      (Icc 0 (cfg.time r : ℝ)) := fun s hs =>
    (hasDerivWithinAt_Cp (A0 := o.z.im) (y0 := o.pivot) hw hε hεπ hT hs).continuousWithinAt
  have heq : tubeDrvM cfg r = fun s =>
      Ap o.z.im (tubeEps o cfg.bound) o.pivot (fun u => wSafe o r u.toNNReal)
        (max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) s))) *
      Zp (tubeEps o cfg.bound) o.pivot (fun u => wSafe o r u.toNNReal)
        (max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) s))) +
      Cp o.z.im (tubeEps o cfg.bound) o.pivot (fun u => wSafe o r u.toNNReal)
        (max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) s))) := rfl
  rw [heq]
  exact (((hAp_c.comp_continuous hinv_c fun s => hmaps (mem_univ s)).mul
    (hZp_c.comp_continuous hinv_c fun s => hmaps (mem_univ s))).add
    (hCp_c.comp_continuous hinv_c fun s => hmaps (mem_univ s)))

theorem tubeDrvM_zero (hz : 0 < o.z.im) (r : Radial) : tubeDrvM cfg r 0 = 0 := by
  have hε := tubeEps_pos (B := cfg.bound) hz
  have hεπ := tubeEps_lt_pi (B := cfg.bound) hz
  have hw : Continuous (fun u : ℝ => wSafe o r u.toNNReal) :=
    (continuous_wSafe o r).comp continuous_real_toNNReal
  have hT : 0 ≤ (cfg.time r : ℝ) := (cfg.time r).2
  have huc : ContinuousOn (tubeClockM cfg r) (Icc 0 (cfg.time r : ℝ)) := fun t ht =>
    (hasDerivWithinAt_up hw hε hεπ hT ht).continuousWithinAt
  have hum : StrictMonoOn (tubeClockM cfg r) (Icc 0 (cfg.time r : ℝ)) :=
    (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw hε hεπ hz).mono Icc_subset_Ici_self
  have hinv0 : invClock (tubeClockM cfg r) (cfg.time r : ℝ) 0 = 0 := by
    have := invClock_clock hT huc hum up_zero (left_mem_Icc.2 hT)
    rwa [show tubeClockM cfg r 0 = 0 from up_zero] at this
  unfold tubeDrvM chD
  change Ap o.z.im (tubeEps o cfg.bound) o.pivot (fun u => wSafe o r u.toNNReal)
      (max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) 0))) *
    Zp (tubeEps o cfg.bound) o.pivot (fun u => wSafe o r u.toNNReal)
      (max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) 0))) +
    Cp o.z.im (tubeEps o cfg.bound) o.pivot (fun u => wSafe o r u.toNNReal)
      (max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) 0))) = 0
  rw [hinv0, min_eq_right hT, max_self, Ap_zero, Cp_zero]
  ring

theorem tubeDrvM_frozen (hz : 0 < o.z.im) (r : Radial) {s : ℝ}
    (hs : (tubeStopCap cfg r : ℝ) ≤ s) : tubeDrvM cfg r s = tubeDrvM cfg r (tubeStopCap cfg r : ℝ) := by
  have hε := tubeEps_pos (B := cfg.bound) hz
  have hεπ := tubeEps_lt_pi (B := cfg.bound) hz
  have hw : Continuous (fun u : ℝ => wSafe o r u.toNNReal) :=
    (continuous_wSafe o r).comp continuous_real_toNNReal
  have hT : 0 ≤ (cfg.time r : ℝ) := (cfg.time r).2
  have hu_nn : 0 ≤ tubeClockM cfg r (cfg.time r : ℝ) := up_nonneg hw hε hεπ hz hT
  have hstop_eq : (tubeStopCap cfg r : ℝ) = tubeClockM cfg r (cfg.time r : ℝ) := Real.coe_toNNReal _ hu_nn
  have huc : ContinuousOn (tubeClockM cfg r) (Icc 0 (cfg.time r : ℝ)) := fun t ht =>
    (hasDerivWithinAt_up hw hε hεπ hT ht).continuousWithinAt
  have hum : StrictMonoOn (tubeClockM cfg r) (Icc 0 (cfg.time r : ℝ)) :=
    (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw hε hεπ hz).mono Icc_subset_Ici_self
  have hinv_T : invClock (tubeClockM cfg r) (cfg.time r : ℝ) (tubeClockM cfg r (cfg.time r : ℝ)) = (cfg.time r : ℝ) :=
    invClock_clock hT huc hum up_zero (right_mem_Icc.2 hT)
  have hinv_s : max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) s)) = (cfg.time r : ℝ) := by
    rcases eq_or_lt_of_le (hstop_eq ▸ hs) with rfl | hlt
    · rw [hinv_T, min_self, max_eq_right hT]
    · have hnot0 : ¬ s < 0 := not_lt.2 (hu_nn.trans hlt.le)
      have hnotle : ¬ s ≤ tubeClockM cfg r (cfg.time r : ℝ) := not_le.2 hlt
      have heq : invClock (tubeClockM cfg r) (cfg.time r : ℝ) s =
          (cfg.time r : ℝ) + (s - tubeClockM cfg r (cfg.time r : ℝ)) := by
        simp only [invClock, if_neg hnot0, if_neg hnotle]
      rw [heq, min_eq_left (by linarith), max_eq_right hT]
  unfold tubeDrvM chD
  change Ap o.z.im (tubeEps o cfg.bound) o.pivot _ (max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) s))) *
      Zp (tubeEps o cfg.bound) o.pivot _ (max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) s))) +
      Cp o.z.im (tubeEps o cfg.bound) o.pivot _ (max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) s))) =
    Ap o.z.im (tubeEps o cfg.bound) o.pivot _ (max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) (tubeStopCap cfg r : ℝ)))) *
      Zp (tubeEps o cfg.bound) o.pivot _ (max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) (tubeStopCap cfg r : ℝ)))) +
      Cp o.z.im (tubeEps o cfg.bound) o.pivot _ (max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) (tubeStopCap cfg r : ℝ))))
  rw [hinv_s, hstop_eq, hinv_T, min_self, max_eq_right hT]

/-! ### Measurability of `tubeClockM`, `tubeStopCap`, `tubeTauCh`, `tubeDrvM`, `tubeVLm`, `tubeVRm` -/

theorem measurable_tubeClockM (hz : 0 < o.z.im) (t : ℝ≥0) :
    Measurable fun r : Radial => tubeClockM cfg r (t : ℝ) := by
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Radial) := Filtration.const ℝ≥0 _ le_rfl
  have hwm : StronglyAdapted F (fun s r => wSafe o r s) := fun s => (measurable_wSafe o s).stronglyMeasurable
  have hm := measurable_ut (p := tubePO cfg) (a0 := fun _ => o.z.im) hwm (continuous_wSafe o) measurable_const
    (tubeEps_pos (B := cfg.bound) hz) (tubeEps_lt_pi (B := cfg.bound) hz) t
  have e : (fun r : Radial => tubeClockM cfg r (t : ℝ)) =
      ut (tubePO cfg) (fun _ => o.z.im) (fun s r => wSafe o r s) t := funext fun r => by
    unfold ut tubeClockM; rw [y0_tubePO_wSafe]; rfl
  rw [e]; exact hm

theorem measurable_tubeStopCap (hz : 0 < o.z.im) : Measurable (tubeStopCap cfg) := by
  have hcont : ∀ r, Continuous fun t : ℝ≥0 => tubeClockM cfg r (t : ℝ) := fun r => by
    have hw := (continuous_wSafe o r).comp continuous_real_toNNReal
    exact continuous_iff_continuousAt.2 fun t => by
      have hc := (hasDerivWithinAt_up hw (tubeEps_pos (B := cfg.bound) hz) (tubeEps_lt_pi (B := cfg.bound) hz) (by positivity : (0 : ℝ) ≤ t + 1)
        (A0 := o.z.im) (y0 := o.pivot) ⟨t.2, by simp⟩).continuousWithinAt
      have h1 : ContinuousWithinAt (tubeClockM cfg r) (Ici (0 : ℝ)) (t : ℝ) :=
        hc.mono_of_mem_nhdsWithin (Filter.mem_of_superset
          (inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (by linarith : (t : ℝ) < (t : ℝ) + 1)))
          fun u hu => ⟨hu.1, hu.2.le⟩)
      rw [← continuousWithinAt_univ]
      exact h1.comp NNReal.continuous_coe.continuousAt.continuousWithinAt (fun x _ => x.2)
  have hm_u : Measurable fun r : Radial => tubeClockM cfg r (cfg.time r : ℝ) :=
    (measurable_uncurry_of_continuous_of_measurable hcont (measurable_tubeClockM cfg hz)).comp
      ((cfg.measurable_time).prodMk measurable_id)
  exact continuous_real_toNNReal.measurable.comp hm_u

theorem tubeTauCh_le_time (s : ℝ≥0) (r : Radial) : tubeTauCh cfg s r ≤ cfg.time r := by
  unfold tubeTauCh
  rw [Real.toNNReal_le_iff_le_coe]
  exact max_le (cfg.time r).2 (min_le_left _ _)

theorem measurable_tubeTauCh (hz : 0 < o.z.im) (s : ℝ≥0) : Measurable (tubeTauCh cfg s) := by
  have hε := tubeEps_pos (B := cfg.bound) hz
  have hεπ := tubeEps_lt_pi (B := cfg.bound) hz
  refine measurable_of_Iic fun t => ?_
  have heq : tubeTauCh cfg s ⁻¹' Iic t =
      {r : Radial | cfg.time r ≤ t} ∪ {r : Radial | (s : ℝ) ≤ tubeClockM cfg r (t : ℝ)} := by
    ext r
    simp only [mem_preimage, mem_Iic, mem_union, mem_setOf_eq]
    have hw := (continuous_wSafe o r).comp continuous_real_toNNReal
    have hT : 0 ≤ (cfg.time r : ℝ) := (cfg.time r).2
    have huc : ContinuousOn (tubeClockM cfg r) (Icc 0 (cfg.time r : ℝ)) := fun x hx =>
      (hasDerivWithinAt_up hw hε hεπ hT hx).continuousWithinAt
    have hum : StrictMonoOn (tubeClockM cfg r) (Icc 0 (cfg.time r : ℝ)) :=
      (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw hε hεπ hz).mono Icc_subset_Ici_self
    unfold tubeTauCh
    rw [Real.toNNReal_le_iff_le_coe, max_le_iff]
    simp only [NNReal.coe_nonneg, true_and, min_le_iff]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl (NNReal.coe_le_coe.1 h1)
      · by_cases hlt : cfg.time r ≤ t
        · exact Or.inl hlt
        · push_neg at hlt
          right
          have htIcc : (t : ℝ) ∈ Icc 0 (cfg.time r : ℝ) := ⟨t.2, (NNReal.coe_lt_coe.2 hlt).le⟩
          have hinv_t : invClock (tubeClockM cfg r) (cfg.time r : ℝ) (tubeClockM cfg r (t : ℝ)) = (t : ℝ) :=
            invClock_clock hT huc hum up_zero htIcc
          apply (strictMono_invClock hT huc hum up_zero).le_iff_le.mp
          rw [invClock_clock hT huc hum up_zero htIcc]
          exact h2
    · rintro (h1 | h2)
      · exact Or.inl (NNReal.coe_le_coe.2 h1)
      · by_cases hlt : cfg.time r ≤ t
        · exact Or.inl (NNReal.coe_le_coe.2 hlt)
        · push_neg at hlt
          right
          have htIcc : (t : ℝ) ∈ Icc 0 (cfg.time r : ℝ) := ⟨t.2, (NNReal.coe_lt_coe.2 hlt).le⟩
          have hinv_t : invClock (tubeClockM cfg r) (cfg.time r : ℝ) (tubeClockM cfg r (t : ℝ)) = (t : ℝ) :=
            invClock_clock hT huc hum up_zero htIcc
          have hst := (strictMono_invClock hT huc hum up_zero).monotone h2
          rwa [hinv_t] at hst
  rw [heq]
  exact (measurableSet_le (cfg.measurable_time) measurable_const).union
    (measurableSet_le measurable_const (measurable_tubeClockM cfg hz t))

/-- `tubeTauCh cfg s` is a `RecordStop (J.map Prod.fst) Radial.past` for every chordal time `s : ℝ≥0`. -/
theorem recordStop_tubeTauCh {q b C : ℝ} (hq : 0 < q) (hv : o.valid)
    {J : Measure DiskPair} (hDS : DiskSurvival q b C o.a J) (htime : RecordStop (J.map Prod.fst) Radial.past cfg.time) (s : ℝ≥0) :
    RecordStop (J.map Prod.fst) Radial.past (tubeTauCh cfg s) := by
  have hz_pos : 0 < o.z.im := by linarith [hv.2.1,hv.2.2.1]
  have hε := tubeEps_pos (B := cfg.bound) hz_pos
  have hεπ := tubeEps_lt_pi (B := cfg.bound) hz_pos
  haveI : IsProbabilityMeasure J := hDS.1
  refine ⟨(measurable_tubeTauCh cfg hz_pos s).aemeasurable, fun t => ?_⟩
  obtain ⟨B₁,hB₁_m,hB₁_ae⟩ := htime.2 t
  have hrad_ae := survivor_path_data hq hv hDS
  -- Part 2: `{r | (s : ℝ) ≤ tubeClockM cfg r (t : ℝ)}` agrees `J.map Prod.fst`-a.e. with a `Radial.past t`-measurable set `B₂`!
  let Ωc := {r : Radial // Continuous r.W ∧ r.W 0 = o.a.w}
  let 𝓗c : Filtration ℝ≥0 (MeasurableSpace.comap (Subtype.val : Ωc → Radial) inferInstance) :=
    { seq := fun u => MeasurableSpace.comap (fun p : Ωc => p.1.past u) inferInstance
      mono' := fun u v huv => by
        -- `p.1.past u` is a measurable function of `p.1.past v`!
        let f : (Angle × (ℕ → Angle) × ℝ≥0∞) → (Angle × (ℕ → Angle) × ℝ≥0∞) := fun z =>
          (fun a => z.1 (min u a), fun i a => z.2.1 i (min u a), if z.2.2 ≤ (u : ℝ≥0∞) then z.2.2 else ⊤)
        have hf : Measurable f := by
          refine Measurable.prodMk (measurable_pi_iff.2 fun a => ?_)
            (Measurable.prodMk (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a => ?_) ?_)
          · exact (measurable_pi_apply _).comp measurable_fst
          · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp
              (measurable_fst.comp measurable_snd))
          · exact Measurable.ite (measurableSet_le (measurable_snd.comp measurable_snd) measurable_const)
              (measurable_snd.comp measurable_snd) measurable_const
        have hcomp : (fun p : Ωc => p.1.past u) = f ∘ (fun p : Ωc => p.1.past v) := funext fun p => by
          dsimp only [f, Function.comp_apply, Radial.past]
          refine Prod.ext (funext fun a => by dsimp only; rw [← min_assoc, min_eq_right huv])
            (Prod.ext (funext fun i => funext fun a => by
              dsimp only; rw [← min_assoc, min_eq_right huv]) ?_)
          dsimp only
          by_cases h1 : p.1.life ≤ (v : ℝ≥0∞)
          · rw [if_pos h1]
          · rw [if_neg h1, if_neg (fun h2 => h1 (h2.trans (ENNReal.coe_le_coe.2 huv))), if_neg (not_le.2 ENNReal.coe_lt_top)]
        change MeasurableSpace.comap (fun p : Ωc => p.1.past u) inferInstance ≤
          MeasurableSpace.comap (fun p : Ωc => p.1.past v) inferInstance
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hf.comap_le
      le' := fun u => by
        have hm : Measurable (fun r : Radial => r.past u) := by
          refine Measurable.prodMk
            (measurable_pi_iff.2 fun a => (measurable_pi_apply _).comp N20_1T.measurable_W)
            (Measurable.prodMk (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a =>
              (measurable_pi_apply _).comp ((measurable_pi_apply i).comp N20_1Z.measurable_V))
              (Measurable.ite (measurableSet_le N20_1Z.measurable_life measurable_const)
                N20_1Z.measurable_life measurable_const))
        change MeasurableSpace.comap (fun p : Ωc => p.1.past u) inferInstance ≤
          MeasurableSpace.comap (Subtype.val : Ωc → Radial) inferInstance
        rw [show (fun p : Ωc => p.1.past u) = (fun r : Radial => r.past u) ∘ Subtype.val from rfl,
          ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hm.comap_le }
  have hw_ad : StronglyAdapted 𝓗c (fun u (p : Ωc) => p.1.W u) := fun u => by
    have heq : (fun p : Ωc => p.1.W u) = (fun z : Angle × (ℕ → Angle) × ℝ≥0∞ => z.1 u) ∘ (fun p : Ωc => p.1.past u) :=
      funext fun p => by simp [Radial.past]
    change StronglyMeasurable[𝓗c u] (fun p : Ωc => p.1.W u)
    rw [heq]
    exact (((measurable_pi_apply u).comp measurable_fst).comp
      (comap_measurable (fun p : Ωc => p.1.past u))).stronglyMeasurable
  have hm_clock_c : Measurable[𝓗c t] (fun p : Ωc => up o.z.im (tubeEps o cfg.bound) o.pivot (fun v => p.1.W v.toNNReal) t) := by
    have hm := measurable_ut (𝓗 := 𝓗c) (p := tubePO cfg) (a0 := fun _ => o.z.im) hw_ad (fun p => p.2.1)
      measurable_const hε hεπ t
    convert hm using 1
    funext p
    unfold ut ChartProc.y0 tubePO
    dsimp only
    rw [p.2.2]
    simp only [Int.cast_zero,mul_zero,sub_zero,add_sub_cancel_left]
    rfl
  have hmem_c : MeasurableSet[𝓗c t] {p : Ωc | (s : ℝ) ≤ up o.z.im (tubeEps o cfg.bound) o.pivot (fun v => p.1.W v.toNNReal) t} :=
    measurableSet_le measurable_const hm_clock_c
  obtain ⟨S_past, hS_m, hS_eq⟩ := hmem_c
  let B₂ : Set Radial := (fun r : Radial => r.past t) ⁻¹' S_past
  have hB₂_m : MeasurableSet[observed fun r : Radial => r.past t] B₂ := ⟨S_past, hS_m, rfl⟩
  have hB₂_ae : {r : Radial | (s : ℝ) ≤ tubeClockM cfg r (t : ℝ)} =ᵐ[J.map Prod.fst] B₂ := by
    filter_upwards [hrad_ae] with r ⟨_, _, hWc, hVc, hW0⟩
    let p : Ωc := ⟨r, hWc, hW0⟩
    have hp_eq : r ∈ B₂ ↔ p ∈ {p' : Ωc | (s : ℝ) ≤ up o.z.im (tubeEps o cfg.bound) o.pivot (fun v => p'.1.W v.toNNReal) t} := by
      rw [← hS_eq]; rfl
    have hw_eq : (fun v : ℝ => wSafe o r v.toNNReal) = fun v => r.W v.toNNReal := funext fun v => by
      simp [wSafe, RadTransfer.Cont, hWc, hVc, hW0]
    simp only [eq_iff_iff, mem_setOf_eq, tubeClockM, hw_eq]
    exact hp_eq.symm
  -- Combine `B₁ ∪ B₂`!
  refine ⟨B₁ ∪ B₂, hB₁_m.union hB₂_m, ?_⟩
  have htau_eq : {r : Radial | tubeTauCh cfg s r ≤ t} = {r : Radial | cfg.time r ≤ t} ∪ {r : Radial | (s : ℝ) ≤ tubeClockM cfg r (t : ℝ)} := by
    have := measurable_tubeTauCh cfg hz_pos s
    ext r
    simp only [mem_setOf_eq, mem_union]
    have hw := (continuous_wSafe o r).comp continuous_real_toNNReal
    have hT : 0 ≤ (cfg.time r : ℝ) := (cfg.time r).2
    have huc : ContinuousOn (tubeClockM cfg r) (Icc 0 (cfg.time r : ℝ)) := fun x hx =>
      (hasDerivWithinAt_up hw hε hεπ hT hx).continuousWithinAt
    have hum : StrictMonoOn (tubeClockM cfg r) (Icc 0 (cfg.time r : ℝ)) :=
      (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw hε hεπ hz_pos).mono Icc_subset_Ici_self
    unfold tubeTauCh
    rw [Real.toNNReal_le_iff_le_coe, max_le_iff]
    simp only [NNReal.coe_nonneg, true_and, min_le_iff]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl (NNReal.coe_le_coe.1 h1)
      · by_cases hlt : cfg.time r ≤ t
        · exact Or.inl hlt
        · push_neg at hlt; right
          have htIcc : (t : ℝ) ∈ Icc 0 (cfg.time r : ℝ) := ⟨t.2, (NNReal.coe_lt_coe.2 hlt).le⟩
          apply (strictMono_invClock hT huc hum up_zero).le_iff_le.mp
          rw [invClock_clock hT huc hum up_zero htIcc]
          exact h2
    · rintro (h1 | h2)
      · exact Or.inl (NNReal.coe_le_coe.2 h1)
      · by_cases hlt : cfg.time r ≤ t
        · exact Or.inl (NNReal.coe_le_coe.2 hlt)
        · push_neg at hlt; right
          have htIcc : (t : ℝ) ∈ Icc 0 (cfg.time r : ℝ) := ⟨t.2, (NNReal.coe_lt_coe.2 hlt).le⟩
          have hinv_t := invClock_clock hT huc hum up_zero htIcc
          have hst := (strictMono_invClock hT huc hum up_zero).monotone h2
          rwa [hinv_t] at hst
  rw [htau_eq]
  filter_upwards [hB₁_ae, hB₂_ae] with r h1 h2
  simp only [eq_iff_iff] at h1 h2
  simp only [mem_union]
  exact ⟨fun h => h.elim (fun a => Or.inl (h1.1 a)) (fun b => Or.inr (h2.1 b)),
    fun h => h.elim (fun a => Or.inl (h1.2 a)) (fun b => Or.inr (h2.2 b))⟩

/-! ### The chordal filtration `tubeFiltration o Q` and adaptedness -/

theorem tubeTauCh_mono (hz : 0 < o.z.im) {s₁ s₂ : ℝ≥0} (h12 : s₁ ≤ s₂) (r : Radial) :
    tubeTauCh cfg s₁ r ≤ tubeTauCh cfg s₂ r := by
  have hε := tubeEps_pos (B := cfg.bound) hz
  have hεπ := tubeEps_lt_pi (B := cfg.bound) hz
  have hw := (continuous_wSafe o r).comp continuous_real_toNNReal
  have hT : 0 ≤ (cfg.time r : ℝ) := (cfg.time r).2
  have huc : ContinuousOn (tubeClockM cfg r) (Icc 0 (cfg.time r : ℝ)) := fun x hx =>
    (hasDerivWithinAt_up hw hε hεπ hT hx).continuousWithinAt
  have hum : StrictMonoOn (tubeClockM cfg r) (Icc 0 (cfg.time r : ℝ)) :=
    (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw hε hεπ hz).mono Icc_subset_Ici_self
  unfold tubeTauCh
  exact Real.toNNReal_mono (max_le_max le_rfl (min_le_min le_rfl
    ((strictMono_invClock hT huc hum up_zero).monotone (NNReal.coe_le_coe.2 h12))))

/-- Helper: on the `Q`-a.e. continuous event, `r.record o.a (tubeTauCh cfg s₁ r)` is a measurable
function of `r.record o.a (tubeTauCh cfg s₂ r)` for `s₁ ≤ s₂`, hence `readSigma` is monotone in `s`. -/
theorem tubeDrvM_of_nonpos (hz : 0 < o.z.im) (r : Radial) {u : ℝ} (hu : u ≤ 0) :
    tubeDrvM cfg r u = 0 := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · exact tubeDrvM_zero cfg hz r
  · have hT : 0 ≤ (cfg.time r : ℝ) := (cfg.time r).2
    have hinv : invClock (tubeClockM cfg r) (cfg.time r : ℝ) u = u := by simp [invClock, hlt]
    unfold tubeDrvM chD
    change Ap o.z.im (tubeEps o cfg.bound) o.pivot _ (max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) u))) *
        Zp (tubeEps o cfg.bound) o.pivot _ (max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) u))) +
        Cp o.z.im (tubeEps o cfg.bound) o.pivot _ (max 0 (min (cfg.time r : ℝ) (invClock (tubeClockM cfg r) (cfg.time r : ℝ) u))) = 0
    rw [hinv, min_eq_right (hlt.le.trans hT), max_eq_left hlt.le, Ap_zero, Cp_zero]
    ring


def tubeFiltration {q b C : ℝ} (hq : 0 < q) (hv : o.valid)
    {J Q : Measure DiskPair} (hDS : DiskSurvival q b C o.a J) (hEquiv : Equivalent Q J) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace DiskPair) where
  seq s := readSigma Q (fun x : DiskPair => x.1.record o.a (tubeTauCh cfg s x.1))
  mono' s₁ s₂ h12 := by
    have hR : 0 < o.R := hv.2.1
    have hz : 8 * o.R < o.z.im := hv.2.2.1
    have hz_pos : 0 < o.z.im := by linarith
    have hε := tubeEps_pos (B := cfg.bound) hz_pos
    have hεπ := tubeEps_lt_pi (B := cfg.bound) hz_pos
    let rec1 : DiskPair → _ := fun x => x.1.record o.a (tubeTauCh cfg s₁ x.1)
    let rec2 : DiskPair → _ := fun x => x.1.record o.a (tubeTauCh cfg s₂ x.1)
    -- Show `rec1` is `observed rec2`-measurable on `Ω_r := {x : DiskPair // Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i) ∧ x.1.W 0 = o.a.w}`!
    let Ωr := {x : DiskPair // Continuous x.1.W ∧ (∀ i, Continuous (x.1.V i)) ∧ x.1.W 0 = o.a.w}
    let m2 : MeasurableSpace Ωr := MeasurableSpace.comap (fun p : Ωr => rec2 p.1) inferInstance
    let F2 : Filtration ℝ≥0 m2 := Filtration.const ℝ≥0 m2 le_rfl
    let w2 : ℝ≥0 → Ωr → ℝ := fun u p => (rec2 p.1).2.1.1 u
    have hw2_c : ∀ p : Ωr, Continuous (w2 · p) := fun p => p.2.1.comp (continuous_const.min continuous_id)
    have hw2_a : StronglyAdapted F2 w2 := fun u => by
      change StronglyMeasurable[m2] (w2 u)
      have hm_w2 : Measurable[m2] (w2 u) :=
        ((measurable_pi_apply u).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).comp
          (comap_measurable (fun p : Ωr => rec2 p.1))
      exact hm_w2.stronglyMeasurable
    have hclock2_m : ∀ u : ℝ≥0, Measurable[m2] fun p : Ωr => up o.z.im (tubeEps o cfg.bound) o.pivot (rp w2 p) u := fun u => by
      have hm := measurable_ut (𝓗 := F2) (p := tubePO cfg) (a0 := fun _ => o.z.im) hw2_a hw2_c measurable_const hε hεπ u
      have heq : ut (tubePO cfg) (fun _ => o.z.im) w2 u = fun p : Ωr => up o.z.im (tubeEps o cfg.bound) o.pivot (rp w2 p) u :=
        funext fun p => by
          have hw0 : w2 0 p = o.a.w := by dsimp only [w2, rec2, Radial.record, Radial.past]; simp [p.2.2.2]
          unfold ut ChartProc.y0 tubePO; simp only [hw0]; ring_nf
      rwa [← heq]
    have htau1_m : Measurable[m2] fun p : Ωr => tubeTauCh cfg s₁ p.1.1 := by
      refine measurable_of_Iic fun t => ?_
      have heq : (fun p : Ωr => tubeTauCh cfg s₁ p.1.1) ⁻¹' Iic t =
          {p : Ωr | (rec2 p.1).1 ≤ t} ∪ {p : Ωr | (s₁ : ℝ) ≤ up o.z.im (tubeEps o cfg.bound) o.pivot (rp w2 p) t} := by
        ext p
        simp only [mem_preimage, mem_Iic, mem_union, mem_setOf_eq]
        have hw_eq : (fun u : ℝ => wSafe o p.1.1 u.toNNReal) = fun u => p.1.1.W u.toNNReal := funext fun u => by
          simp [wSafe, RadTransfer.Cont, p.2.1, p.2.2.1, p.2.2.2]
        have hT2_eq : (rec2 p.1).1 = tubeTauCh cfg s₂ p.1.1 := rfl
        have hle12 : tubeTauCh cfg s₁ p.1.1 ≤ tubeTauCh cfg s₂ p.1.1 := tubeTauCh_mono cfg hz_pos h12 p.1.1
        have hw_orig : Continuous (fun u : ℝ => p.1.1.W u.toNNReal) := p.2.1.comp continuous_real_toNNReal
        have hw_p : Continuous (rp w2 p) := (hw2_c p).comp continuous_real_toNNReal
        have hT : 0 ≤ (cfg.time p.1.1 : ℝ) := (cfg.time p.1.1).2
        have huc : ContinuousOn (up o.z.im (tubeEps o cfg.bound) o.pivot (fun u => p.1.1.W u.toNNReal))
            (Icc 0 (cfg.time p.1.1 : ℝ)) := fun x hx =>
          (hasDerivWithinAt_up (A0 := o.z.im) (y0 := o.pivot) hw_orig hε hεπ hT hx).continuousWithinAt
        have hum : StrictMonoOn (up o.z.im (tubeEps o cfg.bound) o.pivot (fun u => p.1.1.W u.toNNReal))
            (Icc 0 (cfg.time p.1.1 : ℝ)) :=
          (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw_orig hε hεπ hz_pos).mono Icc_subset_Ici_self
        have hck_eq : tubeClockM cfg p.1.1 = up o.z.im (tubeEps o cfg.bound) o.pivot (fun u => p.1.1.W u.toNNReal) :=
          funext fun u => by unfold tubeClockM; simp [hw_eq]
        have hcongr : ∀ u ≤ tubeTauCh cfg s₂ p.1.1,
            up o.z.im (tubeEps o cfg.bound) o.pivot (rp w2 p) u = tubeClockM cfg p.1.1 u := fun u hu => by
          have h1 := (N21_1Pair.chart_parameters_congr (A := o.z.im) (y := o.pivot) hw_p hw_orig hε hεπ u.2
            (fun x hx => by
              show p.1.1.W (min (tubeTauCh cfg s₂ p.1.1) x.toNNReal) = p.1.1.W x.toNNReal
              rw [min_eq_right ((Real.toNNReal_le_iff_le_coe.2 hx.2).trans hu)])).2.2.2.2 (right_mem_Icc.2 u.2)
          rw [hck_eq]; exact h1
        constructor
        · intro h1
          by_cases ht2 : tubeTauCh cfg s₂ p.1.1 ≤ t
          · exact Or.inl ht2
          · push_neg at ht2; right
            rw [hcongr t ht2.le, hck_eq]
            have htT : t < cfg.time p.1.1 := lt_of_lt_of_le ht2 (tubeTauCh_le_time cfg s₂ p.1.1)
            have htIcc : (t : ℝ) ∈ Icc 0 (cfg.time p.1.1 : ℝ) := ⟨t.2, (NNReal.coe_lt_coe.2 htT).le⟩
            apply (strictMono_invClock hT huc hum up_zero).le_iff_le.mp
            rw [invClock_clock hT huc hum up_zero htIcc]
            unfold tubeTauCh at h1
            rw [hck_eq, Real.toNNReal_le_iff_le_coe, max_le_iff] at h1
            rcases min_le_iff.1 h1.2 with h3 | h3
            · exact absurd h3 (not_le.2 (NNReal.coe_lt_coe.2 htT))
            · exact h3
        · rintro (h2 | h2)
          · exact hle12.trans h2
          · by_cases ht2 : tubeTauCh cfg s₂ p.1.1 ≤ t
            · exact hle12.trans ht2
            · push_neg at ht2
              rw [hcongr t ht2.le, hck_eq] at h2
              have htT : t < cfg.time p.1.1 := lt_of_lt_of_le ht2 (tubeTauCh_le_time cfg s₂ p.1.1)
              have htIcc : (t : ℝ) ∈ Icc 0 (cfg.time p.1.1 : ℝ) := ⟨t.2, (NNReal.coe_lt_coe.2 htT).le⟩
              have hinv_t := invClock_clock hT huc hum up_zero htIcc
              have hst := (strictMono_invClock hT huc hum up_zero).monotone h2
              rw [hinv_t] at hst
              unfold tubeTauCh; rw [hck_eq, Real.toNNReal_le_iff_le_coe, max_le_iff]
              exact ⟨t.2, min_le_of_right_le hst⟩
      rw [heq]
      exact (measurableSet_le (measurable_fst.comp (comap_measurable _)) measurable_const).union
        (measurableSet_le measurable_const (hclock2_m t))
    -- Hence `rec1 ∘ Subtype.val` is `m2`-measurable on `Ωr`!
    have hrec1_m : Measurable[m2] fun p : Ωr => rec1 p.1 := by
      have hm_W : Measurable[m2] fun p : Ωr => (rec1 p.1).2.1.1 := by
        refine measurable_pi_iff.2 fun u => ?_
        have heq : (fun p : Ωr => (rec1 p.1).2.1.1 u) = fun p : Ωr => w2 (min (tubeTauCh cfg s₁ p.1.1) u) p := funext fun p => by
          dsimp only [w2, rec1, rec2, Radial.record, Radial.past]
          rw [min_eq_right ((min_le_left _ _).trans (tubeTauCh_mono cfg hz_pos h12 p.1.1))]
        rw [heq]
        exact measurable_eval_of_cont hw2_c (fun v => (hw2_a v).measurable) (htau1_m.min measurable_const)
      have hm_V : Measurable[m2] fun p : Ωr => (rec1 p.1).2.1.2.1 := by
        refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun u => ?_
        let v2 : ℝ≥0 → Ωr → ℝ := fun a p => (rec2 p.1).2.1.2.1 i a
        have hv2_c : ∀ p : Ωr, Continuous (v2 · p) := fun p => (p.2.2.1 i).comp (continuous_const.min continuous_id)
        have hv2_m : ∀ a : ℝ≥0, Measurable[m2] (v2 a) := fun a => by
          have h1 : Measurable fun z : ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord => z.2.1.2.1 i a :=
            (measurable_pi_apply a).comp ((measurable_pi_apply i).comp
              (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))))
          exact h1.comp (comap_measurable (fun p : Ωr => rec2 p.1))
        have heq : (fun p : Ωr => (rec1 p.1).2.1.2.1 i u) = fun p : Ωr => v2 (min (tubeTauCh cfg s₁ p.1.1) u) p := funext fun p => by
          dsimp only [v2, rec1, rec2, Radial.record, Radial.past]
          rw [min_eq_right ((min_le_left _ _).trans (tubeTauCh_mono cfg hz_pos h12 p.1.1))]
        rw [heq]
        exact measurable_eval_of_cont hv2_c hv2_m (htau1_m.min measurable_const)
      have hm_life : Measurable[m2] fun p : Ωr => (rec1 p.1).2.1.2.2 := by
        have heq : (fun p : Ωr => (rec1 p.1).2.1.2.2) =
            fun p : Ωr => if (rec2 p.1).2.1.2.2 ≤ (tubeTauCh cfg s₁ p.1.1 : ℝ≥0∞) then (rec2 p.1).2.1.2.2 else ⊤ := funext fun p => by
          dsimp only [rec1, rec2, Radial.record, Radial.past]
          have h12' := ENNReal.coe_le_coe.2 (tubeTauCh_mono cfg hz_pos h12 p.1.1)
          by_cases h : p.1.1.life ≤ (tubeTauCh cfg s₂ p.1.1 : ℝ≥0∞)
          · simp only [h, ↓reduceIte]
          · simp only [h, ↓reduceIte, show ¬ p.1.1.life ≤ (tubeTauCh cfg s₁ p.1.1 : ℝ≥0∞) from fun h' => h (h'.trans h12'),
              not_le.2 (ENNReal.coe_lt_top (r := tubeTauCh cfg s₁ p.1.1))]
        rw [heq]
        exact Measurable.ite (measurableSet_le ((measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))).comp
            (comap_measurable (fun p : Ωr => rec2 p.1)))
          (ENNReal.continuous_coe.measurable.comp htau1_m))
          ((measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))).comp
            (comap_measurable (fun p : Ωr => rec2 p.1)))
          measurable_const
      have hm_cut : Measurable[m2] fun p : Ωr => (rec1 p.1).2.2 := by
        let f_cut : ℝ × (o.a.Idx → ℝ) → CircleWord := fun z =>
          ⟨z.1, List.ofFn fun i : o.a.Idx => (z.2 i, o.a.ρ i, o.a.turns i)⟩
        have hf_cut : Measurable f_cut :=
          (N21_1Pair.measurable_paramWord o.a.data.length).comp
            (measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
              ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_const))
        have hcomp : (fun p : Ωr => (rec1 p.1).2.2) =
            f_cut ∘ fun p : Ωr => (w2 (tubeTauCh cfg s₁ p.1.1) p, fun i : o.a.Idx => (rec2 p.1).2.1.2.1 i.val (tubeTauCh cfg s₁ p.1.1)) := by
          funext p; dsimp only [f_cut, w2, rec1, rec2, Radial.record, Radial.atCut, Radial.past]
          have h12' := tubeTauCh_mono cfg hz_pos h12 p.1.1
          simp [min_eq_right h12']
        rw [hcomp]
        refine hf_cut.comp (((measurable_uncurry_of_continuous_of_measurable (m := m2) hw2_c
          (fun v => (hw2_a v).measurable)).comp (htau1_m.prodMk measurable_id)).prodMk
          (measurable_pi_iff.2 fun i => ?_))
        let v2 : ℝ≥0 → Ωr → ℝ := fun a p => (rec2 p.1).2.1.2.1 i.val a
        exact measurable_eval_of_cont
          (fun p => (p.2.2.1 i.val).comp (continuous_const.min continuous_id))
          (fun a => (((measurable_pi_apply a).comp (measurable_pi_apply i.val)).comp
            (show Measurable fun z : ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord => z.2.1.2.1 from
              measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))).comp
            (comap_measurable (fun p : Ωr => rec2 p.1)))
          htau1_m
      exact htau1_m.prodMk ((hm_W.prodMk (hm_V.prodMk hm_life)).prodMk hm_cut)
    -- Transfer `Known Q (observed rec1) S → Known Q (observed rec2) S`!
    refine MeasurableSpace.generateFrom_le fun S ⟨hSm, B, hBm, hBae⟩ =>
      MeasurableSpace.measurableSet_generateFrom ⟨hSm, ?_⟩
    obtain ⟨U, hUm, hUeq⟩ := hBm
    have hpre_m : MeasurableSet[m2] ((fun p : Ωr => rec1 p.1) ⁻¹' U) := hrec1_m hUm
    obtain ⟨V, hVm, hVeq⟩ := hpre_m
    refine ⟨rec2 ⁻¹' V, ⟨V, hVm, rfl⟩, ?_⟩
    have hrad_Q : ∀ᵐ x ∂Q, Continuous x.1.W ∧ (∀ i, Continuous (x.1.V i)) ∧ x.1.W 0 = o.a.w := by
      haveI : IsProbabilityMeasure J := hDS.1
      have hJ := ae_of_ae_map measurable_fst.aemeasurable
        (hDS.2.1.1.symm ▸ ae_radial_solves_all (μ := b / Real.sqrt q) hq hv.1)
      exact hEquiv.1.ae_eq (by filter_upwards [hJ] with x hx; exact eq_true ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1⟩)
        |>.mono fun _ h => of_eq_true h
    filter_upwards [hBae, hrad_Q] with x hxB hxr
    have h1 : (x ∈ B) = (rec1 x ∈ U) := by rw [← hUeq]; rfl
    have h2 : (rec1 x ∈ U) = (rec2 x ∈ V) := by
      let p : Ωr := ⟨x, hxr⟩
      have := congrArg (fun T => p ∈ T) hVeq
      exact this.symm
    exact hxB.trans (iff_of_eq (h1.trans h2))
  le' _ := MeasurableSpace.generateFrom_le fun _ h => h.1

theorem adapted_tubeDrvM {q b C : ℝ} (hq : 0 < q) (hv : o.valid)
    {J Q : Measure DiskPair} (hDS : DiskSurvival q b C o.a J) (hEquiv : Equivalent Q J) :
    StronglyAdapted (tubeFiltration cfg hq hv hDS hEquiv) (fun s (x : DiskPair) => tubeDrvM cfg x.1 s) := by
  intro s
  have hR : 0 < o.R := hv.2.1
  have hz : 8 * o.R < o.z.im := hv.2.2.1
  have hz_pos : 0 < o.z.im := by linarith
  have hε := tubeEps_pos (B := cfg.bound) hz_pos
  have hεπ := tubeEps_lt_pi (B := cfg.bound) hz_pos
  -- Show `fun x => tubeDrvM cfg x.1 s` is `readSigma Q (rec at tubeTauCh cfg s)`-measurable!
  let recd := fun x : DiskPair => x.1.record o.a (tubeTauCh cfg s x.1)
  have hm_amb : Measurable fun x : DiskPair => tubeDrvM cfg x.1 s := by
    let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Radial) := Filtration.const ℝ≥0 _ le_rfl
    have hwm : StronglyAdapted F (fun t r => wSafe o r t) := fun t => (measurable_wSafe o t).stronglyMeasurable
    have hpair : Measurable fun r : Radial => (tubeTauCh cfg s r, r) := (measurable_tubeTauCh cfg hz_pos s).prodMk measurable_id
    have hA := (measurable_uncurry_of_continuous_of_measurable (continuous_At (p := tubePO cfg) (a0 := fun _ => o.z.im)
        (continuous_wSafe o) hε hεπ)
      (fun t => measurable_At hwm (continuous_wSafe o) measurable_const hε hεπ t)).comp
      ((measurable_tubeTauCh cfg hz_pos s).prodMk measurable_id)
    have hZ := (measurable_uncurry_of_continuous_of_measurable (continuous_Zt (p := tubePO cfg)
        (continuous_wSafe o) hε hεπ)
      (fun t => measurable_Zt hwm (continuous_wSafe o) hε hεπ t)).comp
      ((measurable_tubeTauCh cfg hz_pos s).prodMk measurable_id)
    have hC := (measurable_uncurry_of_continuous_of_measurable (continuous_Ct (p := tubePO cfg) (a0 := fun _ => o.z.im)
        (continuous_wSafe o) hε hεπ)
      (fun t => measurable_Ct hwm (continuous_wSafe o) measurable_const hε hεπ t)).comp
      ((measurable_tubeTauCh cfg hz_pos s).prodMk measurable_id)
    have heq_drv : (fun r : Radial => tubeDrvM cfg r s) = fun r =>
        At (tubePO cfg) (fun _ => o.z.im) (fun t r' => wSafe o r' t) (tubeTauCh cfg s r) r *
        Zt (tubePO cfg) (fun t r' => wSafe o r' t) (tubeTauCh cfg s r) r +
        Ct (tubePO cfg) (fun _ => o.z.im) (fun t r' => wSafe o r' t) (tubeTauCh cfg s r) r := funext fun r => by
      unfold tubeDrvM chD At Zt Ct tubeTauCh
      rw [y0_tubePO_wSafe, Real.coe_toNNReal _ (le_max_left _ _)]; rfl
    have hm_r : Measurable fun r : Radial => tubeDrvM cfg r s := by
      rw [heq_drv]; exact (hA.mul hZ).add hC
    exact hm_r.comp measurable_fst
  refine Measurable.stronglyMeasurable ?_
  intro A hA
  change MeasurableSet[readSigma Q fun x : DiskPair => x.1.record o.a (tubeTauCh cfg s x.1)] _
  refine MeasurableSpace.measurableSet_generateFrom ⟨hm_amb hA, ?_⟩
  -- On `Ωr`, `tubeDrvM cfg x.1 s` equals `At (w_rec) (recd x).1 * Zt (w_rec) (recd x).1 + Ct (w_rec) (recd x).1` (measurable in `recd x`)!
  let Ωr := {x : DiskPair // Continuous x.1.W ∧ (∀ i, Continuous (x.1.V i)) ∧ x.1.W 0 = o.a.w}
  let mr : MeasurableSpace Ωr := MeasurableSpace.comap (fun p : Ωr => recd p.1) inferInstance
  let Fr : Filtration ℝ≥0 mr := Filtration.const ℝ≥0 mr le_rfl
  let wr : ℝ≥0 → Ωr → ℝ := fun u p => (recd p.1).2.1.1 u
  have hwr_c : ∀ p : Ωr, Continuous (wr · p) := fun p => p.2.1.comp (continuous_const.min continuous_id)
  have hwr_a : StronglyAdapted Fr wr := fun u => by
    change StronglyMeasurable[mr] (wr u)
    have hm_wr : Measurable[mr] (wr u) :=
      ((measurable_pi_apply u).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).comp
        (comap_measurable (fun p : Ωr => recd p.1))
    exact hm_wr.stronglyMeasurable
  have ht_m : Measurable[mr] fun p : Ωr => (recd p.1).1 := measurable_fst.comp (comap_measurable _)
  have hAr := (measurable_uncurry_of_continuous_of_measurable (m := mr)
      (continuous_At (p := tubePO cfg) (a0 := fun _ => o.z.im) hwr_c hε hεπ)
      (fun u => measurable_At (𝓗 := Fr) hwr_a hwr_c measurable_const hε hεπ u)).comp (ht_m.prodMk measurable_id)
  have hZr := (measurable_uncurry_of_continuous_of_measurable (m := mr)
      (continuous_Zt (p := tubePO cfg) hwr_c hε hεπ)
      (fun u => measurable_Zt (𝓗 := Fr) hwr_a hwr_c hε hεπ u)).comp (ht_m.prodMk measurable_id)
  have hCr := (measurable_uncurry_of_continuous_of_measurable (m := mr)
      (continuous_Ct (p := tubePO cfg) (a0 := fun _ => o.z.im) hwr_c hε hεπ)
      (fun u => measurable_Ct (𝓗 := Fr) hwr_a hwr_c measurable_const hε hεπ u)).comp (ht_m.prodMk measurable_id)
  have hdrv_r : Measurable[mr] fun p : Ωr => tubeDrvM cfg p.1.1 s := by
    have heq_p : (fun p : Ωr => tubeDrvM cfg p.1.1 s) = fun p =>
        At (tubePO cfg) (fun _ => o.z.im) wr (recd p.1).1 p *
        Zt (tubePO cfg) wr (recd p.1).1 p +
        Ct (tubePO cfg) (fun _ => o.z.im) wr (recd p.1).1 p := funext fun p => by
      have hhw : (fun u : ℝ => wSafe o p.1.1 u.toNNReal) = fun u => p.1.1.W u.toNNReal := funext fun u => by
        simp [wSafe, RadTransfer.Cont, p.2.1, p.2.2.1, p.2.2.2]
      have hpar := N21_1Pair.chart_parameters_congr (A := o.z.im) (y := o.pivot)
        ((hwr_c p).comp continuous_real_toNNReal) (p.2.1.comp continuous_real_toNNReal) hε hεπ (tubeTauCh cfg s p.1.1).2
        (fun u hu => by
          show p.1.1.W (min (tubeTauCh cfg s p.1.1) u.toNNReal) = p.1.1.W u.toNNReal
          rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hu.2)])
      have hw0 : wr 0 p = o.a.w := by dsimp only [wr, recd, Radial.record, Radial.past]; simp [p.2.2.2]
      have hy0 : ChartProc.y0 (tubePO cfg) wr p = o.pivot := by unfold ChartProc.y0 tubePO; rw [hw0]; ring
      unfold tubeDrvM chD At Zt Ct
      have ht_eq : max 0 (min (cfg.time p.1.1 : ℝ) (invClock (tubeClockM cfg p.1.1) (cfg.time p.1.1 : ℝ) s)) =
          (tubeTauCh cfg s p.1.1 : ℝ) := by
        unfold tubeTauCh; rw [Real.coe_toNNReal _ (le_max_left _ _)]
      change Ap o.z.im (tubeEps o cfg.bound) o.pivot (fun u => wSafe o p.1.1 u.toNNReal)
            (max 0 (min (cfg.time p.1.1 : ℝ) (invClock (tubeClockM cfg p.1.1) (cfg.time p.1.1 : ℝ) s))) *
          Zp (tubeEps o cfg.bound) o.pivot (fun u => wSafe o p.1.1 u.toNNReal)
            (max 0 (min (cfg.time p.1.1 : ℝ) (invClock (tubeClockM cfg p.1.1) (cfg.time p.1.1 : ℝ) s))) +
          Cp o.z.im (tubeEps o cfg.bound) o.pivot (fun u => wSafe o p.1.1 u.toNNReal)
            (max 0 (min (cfg.time p.1.1 : ℝ) (invClock (tubeClockM cfg p.1.1) (cfg.time p.1.1 : ℝ) s))) =
        Ap o.z.im (tubeEps o cfg.bound) (ChartProc.y0 (tubePO cfg) wr p) (rp wr p) (tubeTauCh cfg s p.1.1) *
          Zp (tubeEps o cfg.bound) (ChartProc.y0 (tubePO cfg) wr p) (rp wr p) (tubeTauCh cfg s p.1.1) +
          Cp o.z.im (tubeEps o cfg.bound) (ChartProc.y0 (tubePO cfg) wr p) (rp wr p) (tubeTauCh cfg s p.1.1)
      rw [hy0, ht_eq, hhw]
      exact congrArg₂ (· + ·)
        (congrArg₂ (· * ·) (hpar.2.2.1 (right_mem_Icc.2 (tubeTauCh cfg s p.1.1).2)).symm
          (hpar.2.1 (right_mem_Icc.2 (tubeTauCh cfg s p.1.1).2)).symm)
        (hpar.2.2.2.1 (right_mem_Icc.2 (tubeTauCh cfg s p.1.1).2)).symm
    rw [heq_p]; exact (hAr.mul hZr).add hCr
  obtain ⟨V, hVm, hVeq⟩ := hdrv_r hA
  refine ⟨recd ⁻¹' V, ⟨V, hVm, rfl⟩, ?_⟩
  have hrad_Q : ∀ᵐ x ∂Q, Continuous x.1.W ∧ (∀ i, Continuous (x.1.V i)) ∧ x.1.W 0 = o.a.w := by
    haveI : IsProbabilityMeasure J := hDS.1
    have hJ := ae_of_ae_map measurable_fst.aemeasurable
      (hDS.2.1.1.symm ▸ ae_radial_solves_all (μ := b / Real.sqrt q) hq hv.1)
    exact hEquiv.1.ae_eq (by filter_upwards [hJ] with x hx; exact eq_true ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1⟩)
      |>.mono fun _ h => of_eq_true h
  filter_upwards [hrad_Q] with x hxr
  let p : Ωr := ⟨x, hxr⟩
  have := congrArg (fun T => p ∈ T) hVeq
  exact iff_of_eq this.symm

theorem adapted_tubeVLm {q b C : ℝ} (hq : 0 < q) (hv : o.valid)
    {J Q : Measure DiskPair} (hDS : DiskSurvival q b C o.a J) (hEquiv : Equivalent Q J)
    (j : Fin o.word.left.length) :
    StronglyAdapted (tubeFiltration cfg hq hv hDS hEquiv) (fun s (x : DiskPair) => tubeVLm cfg j s x.1) := by
  have hz_pos : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  have hWa := adapted_tubeDrvM cfg hq hv hDS hEquiv
  have h1 := InteractingSLE.MartChar.stronglyAdapted_geomL hWa
    (fun x => (continuous_tubeDrvM cfg hz_pos x.1).comp NNReal.continuous_coe) o.word.xL j
  intro s
  change StronglyMeasurable[tubeFiltration cfg hq hv hDS hEquiv s] (fun x : DiskPair => tubeVLm cfg j s x.1)
  have heq : (fun x : DiskPair => tubeVLm cfg j s x.1) =
      InteractingSLE.MartChar.geomL (fun t (x : DiskPair) => tubeDrvM cfg x.1 t) o.word.xL j s := by
    funext x
    unfold tubeVLm InteractingSLE.MartChar.geomL N6_1.limg
    have hpath : InteractingSLE.Bessel.realPath (fun t (y : DiskPair) => -tubeDrvM cfg y.1 t) x = fun u => -tubeDrvM cfg x.1 u := by
      funext u; simp only [InteractingSLE.Bessel.realPath]
      by_cases hu : 0 ≤ u
      · rw [Real.coe_toNNReal _ hu]
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge hu), NNReal.coe_zero, tubeDrvM_zero cfg hz_pos, tubeDrvM_of_nonpos cfg hz_pos _ (le_of_not_ge hu)]
    rw [hpath]
  rw [heq]; exact h1 s

theorem adapted_tubeVRm {q b C : ℝ} (hq : 0 < q) (hv : o.valid)
    {J Q : Measure DiskPair} (hDS : DiskSurvival q b C o.a J) (hEquiv : Equivalent Q J)
    (j : Fin o.word.right.length) :
    StronglyAdapted (tubeFiltration cfg hq hv hDS hEquiv) (fun s (x : DiskPair) => tubeVRm cfg j s x.1) := by
  have hz_pos : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  have hWa := adapted_tubeDrvM cfg hq hv hDS hEquiv
  have h1 := InteractingSLE.MartChar.stronglyAdapted_geomR hWa
    (fun x => (continuous_tubeDrvM cfg hz_pos x.1).comp NNReal.continuous_coe) o.word.xR j
  intro s
  change StronglyMeasurable[tubeFiltration cfg hq hv hDS hEquiv s] (fun x : DiskPair => tubeVRm cfg j s x.1)
  have heq : (fun x : DiskPair => tubeVRm cfg j s x.1) =
      InteractingSLE.MartChar.geomR (fun t (x : DiskPair) => tubeDrvM cfg x.1 t) o.word.xR j s := by
    funext x
    unfold tubeVRm InteractingSLE.MartChar.geomR
    have hpath : InteractingSLE.Bessel.realPath (fun t (y : DiskPair) => tubeDrvM cfg y.1 t) x = tubeDrvM cfg x.1 := by
      funext u; simp only [InteractingSLE.Bessel.realPath]
      by_cases hu : 0 ≤ u
      · rw [Real.coe_toNNReal _ hu]
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge hu), NNReal.coe_zero, tubeDrvM_zero cfg hz_pos, tubeDrvM_of_nonpos cfg hz_pos _ (le_of_not_ge hu)]
    rw [hpath]
  rw [heq]; exact h1 s

/-- The clipped inverse time reaches its endpoint exactly when chordal
capacity reaches the terminal capacity. This holds for the safe clock
on every sample. -/
theorem tubeTauCh_eq_time_iff (hz : 0<o.z.im) (s : ℝ≥0) (r : Radial) :
    tubeTauCh cfg s r=cfg.time r ↔ tubeStopCap cfg r≤ s := by
  have hε := tubeEps_pos (B:=cfg.bound) hz
  have hεπ := tubeEps_lt_pi (B:=cfg.bound) hz
  have hw := (continuous_wSafe o r).comp continuous_real_toNNReal
  have hT : 0≤(cfg.time r:ℝ) := (cfg.time r).2
  have huc : ContinuousOn (tubeClockM cfg r) (Icc 0 (cfg.time r:ℝ)) := fun t ht=>
    (hasDerivWithinAt_up hw hε hεπ hT ht).continuousWithinAt
  have hum : StrictMonoOn (tubeClockM cfg r) (Icc 0 (cfg.time r:ℝ)) :=
    (up_strictMonoOn (A0:=o.z.im) (y0:=o.pivot) hw hε hεπ hz).mono Icc_subset_Ici_self
  have hnon : 0≤tubeClockM cfg r (cfg.time r) := by
    have h := hum.monotoneOn (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
    simpa [tubeClockM,up_zero] using h
  have hcap : (tubeStopCap cfg r:ℝ)=tubeClockM cfg r (cfg.time r) := Real.coe_toNNReal _ hnon
  have hEnd := invClock_clock hT huc hum up_zero (right_mem_Icc.2 hT)
  have hmono := (strictMono_invClock hT huc hum up_zero).monotone
  constructor
  · intro he
    by_contra! hlt
    have hlt' : (s:ℝ)<tubeClockM cfg r (cfg.time r) := by rw [←hcap];exact_mod_cast hlt
    obtain ⟨hMem,hInv⟩ := invClock_spec hT huc up_zero ⟨s.2,hlt'.le⟩
    have hInvLt := strictMono_invClock hT huc hum up_zero hlt'
    rw [hEnd] at hInvLt
    have hRaw : (tubeTauCh cfg s r:ℝ)=invClock (tubeClockM cfg r) (cfg.time r:ℝ) (s:ℝ) := by
      unfold tubeTauCh
      have h0 := hMem.1
      have h1 := hMem.2
      simp only [Real.coe_toNNReal']
      refine le_antisymm (max_le (max_le h0 (min_le_right _ _)) h0)
        (le_max_of_le_left (le_max_of_le_right (le_min h1 le_rfl)))
    rw [he] at hRaw
    linarith
  · intro h
    have h' : tubeClockM cfg r (cfg.time r)≤(s:ℝ) := by rw [←hcap];exact_mod_cast h
    have hInv := hmono h'
    rw [hEnd] at hInv
    unfold tubeTauCh
    rw [min_eq_left hInv,max_eq_right hT]
    simp


end
end IGBlueprint.Lib.N25_6
