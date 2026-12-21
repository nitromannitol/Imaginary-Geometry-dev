import IGBlueprint.Lib.N24_1SurvivorCond
import IGBlueprint.Lib.N24_1MeasurableCut
import IGBlueprint.Lib.N21_1PairChartMeas
import IGBlueprint.Lib.N6_1Path
import InteractingSLE.Spec.Sec7.PhaseSelFullWord
import InteractingSLE.Spec.Sec7.SideHeightHull
import InteractingSLE.Spec.Sec2.MartingaleFinalGeom
import InteractingSLE.Spec.Sec2.AddMarksGirsanov
import InteractingSLE.Stochastic.Martingale.OptionalSampling
import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-! # Node 24.1: Chordal time-changed filtration, stopped martingale characterization, and `IsSLEEvolutionUpTo`

1. `wSafe`, `clockM`, `stopCap`, `tauCh`, `drvM`, `VLm`, `VRm`: measurable, globally continuous
   chordal driver, force-point images, and capacity clock frozen at `timeM o r`.
2. `recordStop_tauCh` & `chordalFiltration`: for every chordal capacity time `s : ℝ≥0`, `tauCh o s`
   is a `RecordStop (J.map Prod.fst) Radial.past` and `s ↦ readSigma Q (record at tauCh o s)` is a
   filtration `chordalFiltration o Q` to which `drvM`, `VLm`, `VRm` are strongly adapted and `stopCap`
   is a stopping time.
3. `harmBumpH` & `condExp_tiltedField_bump_eq_couplingMean`: normalized radial smooth bump `ψ_z`
   giving `Q[h' ψ_z | chordalFiltration o Q s] = couplingMean ... z` a.e. for all `z ∈ H` with
   `o.R < ‖z‖`.
4. `exists_isSLEEvolutionUpTo_opening`: applies `PhaseSelFull.martingale_driftProc_quadProc_of_setIntegral`,
   `martingale_exp_lifeLoc`, and `WholeField.IsTCExpMartingale.isFilteredBrownianReal_complNoise` to
   produce an independent Brownian extension `(Ω₀, P₀, 𝓦, B)` on `DiskPair × Ω₀` under `Q.prod P₀`
   satisfying `Sec2.IsSLEEvolutionUpTo q o.word.xL o.word.xR o.word.ρL o.word.ρR`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.ChartPath
  IGBlueprint.Lib.ChartProc IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath IGBlueprint.Lib.ChartAC
  InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
  InteractingSLE.Sec7.PhaseSelFull QuantumZipper.K3

/-! ### Safe continuous chordal driver, clock, and force-point coordinates -/

/-- The radial angle `r.W` on the measurable continuous-initial-value event, and constant `o.a.w` off it. -/
def wSafe (o : Opening) (r : Radial) (t : ℝ≥0) : ℝ :=
  if r ∈ RadTransfer.Cont ∧ r.W 0 = o.a.w then r.W t else o.a.w

theorem continuous_wSafe (o : Opening) (r : Radial) : Continuous (wSafe o r) := by
  by_cases h : r ∈ RadTransfer.Cont ∧ r.W 0 = o.a.w
  · have : wSafe o r = r.W := funext fun t => by simp [wSafe, h]
    rw [this]; exact h.1.1
  · have : wSafe o r = fun _ => o.a.w := funext fun t => by simp [wSafe, h]
    rw [this]; exact continuous_const

theorem wSafe_zero (o : Opening) (r : Radial) : wSafe o r 0 = o.a.w := by
  unfold wSafe; split_ifs with h <;> [exact h.2; rfl]

theorem measurable_wSafe (o : Opening) (t : ℝ≥0) : Measurable fun r : Radial => wSafe o r t := by
  have hm_set : MeasurableSet {r : Radial | r ∈ RadTransfer.Cont ∧ r.W 0 = o.a.w} :=
    RadTransfer.measurableSet_cont.inter
      (measurableSet_eq_fun (N20_1T.measurable_W.eval 0) measurable_const)
  exact Measurable.ite hm_set (N20_1T.measurable_W.eval t) measurable_const

/-- Fixed opening chart parameters `Prm` with `y0 (pO o) (wSafe o) r = o.pivot` everywhere. -/
def pO (o : Opening) : Prm := ⟨openingEps o, o.a.w + o.pivot, 0⟩

theorem y0_pO_wSafe (o : Opening) (r : Radial) :
    ChartProc.y0 (pO o) (fun t r' => wSafe o r' t) r = o.pivot := by
  unfold ChartProc.y0 pO
  rw [wSafe_zero]
  ring

/-- Safe chordal capacity clock `up` using `wSafe`. -/
def clockM (o : Opening) (r : Radial) (t : ℝ) : ℝ :=
  up o.z.im (openingEps o) o.pivot (fun s => wSafe o r s.toNNReal) t

/-- Measurable exit capacity `u(timeM o r)`. -/
def stopCap (o : Opening) (r : Radial) : ℝ≥0 :=
  (clockM o r (timeM o r : ℝ)).toNNReal

/-- Inverse chordal clock capped at `timeM o r`, mapping chordal time `s` to radial time `≤ timeM o r`. -/
def tauCh (o : Opening) (s : ℝ≥0) (r : Radial) : ℝ≥0 :=
  (max 0 (min (timeM o r : ℝ) (invClock (clockM o r) (timeM o r : ℝ) (s : ℝ)))).toNNReal

/-- Globally continuous chordal driver frozen at `timeM o r`. -/
def drvM (o : Opening) (r : Radial) (s : ℝ) : ℝ :=
  chD o.z.im (openingEps o) o.pivot (fun u => wSafe o r u.toNNReal) (timeM o r : ℝ) s

/-- Left chordal force-point image of `drvM o r`. -/
def VLm (o : Opening) (j : Fin o.word.left.length) (s : ℝ≥0) (r : Radial) : ℝ :=
  limg (drvM o r) (o.word.xL j) s

/-- Right chordal force-point image of `drvM o r`. -/
def VRm (o : Opening) (j : Fin o.word.right.length) (s : ℝ≥0) (r : Radial) : ℝ :=
  rightImg (drvM o r) (o.word.xR j) s

theorem continuous_drvM {o : Opening} (hz : 0 < o.z.im) (r : Radial) : Continuous (drvM o r) := by
  have hε := openingEps_pos hz
  have hεπ := openingEps_lt_pi hz
  have hw : Continuous (fun u : ℝ => wSafe o r u.toNNReal) :=
    (continuous_wSafe o r).comp continuous_real_toNNReal
  have hT : 0 ≤ (timeM o r : ℝ) := (timeM o r).2
  have huc : ContinuousOn (clockM o r) (Icc 0 (timeM o r : ℝ)) := fun t ht =>
    (hasDerivWithinAt_up hw hε hεπ hT ht).continuousWithinAt
  have hum : StrictMonoOn (clockM o r) (Icc 0 (timeM o r : ℝ)) :=
    (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw hε hεπ hz).mono Icc_subset_Ici_self
  have hinv_c : Continuous (fun s => max 0 (min (timeM o r : ℝ) (invClock (clockM o r) (timeM o r : ℝ) s))) :=
    continuous_const.max (continuous_const.min (continuous_invClock hT huc hum up_zero))
  have hmaps : MapsTo (fun s => max 0 (min (timeM o r : ℝ) (invClock (clockM o r) (timeM o r : ℝ) s)))
      univ (Icc 0 (timeM o r : ℝ)) := fun s _ => ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hAp_c := continuousOn_Ap (A0 := o.z.im) (y0 := o.pivot) hw hε hεπ hT
  have hZp_c := continuousOn_Zp (y0 := o.pivot) hw hε hεπ hT
  have hCp_c := continuousOn_Cp (A0 := o.z.im) (y0 := o.pivot) hw hε hεπ hT
  have heq : drvM o r = fun s =>
      Ap o.z.im (openingEps o) o.pivot (fun u => wSafe o r u.toNNReal)
        (max 0 (min (timeM o r : ℝ) (invClock (clockM o r) (timeM o r : ℝ) s))) *
      Zp (openingEps o) o.pivot (fun u => wSafe o r u.toNNReal)
        (max 0 (min (timeM o r : ℝ) (invClock (clockM o r) (timeM o r : ℝ) s))) +
      Cp o.z.im (openingEps o) o.pivot (fun u => wSafe o r u.toNNReal)
        (max 0 (min (timeM o r : ℝ) (invClock (clockM o r) (timeM o r : ℝ) s))) := rfl
  rw [heq]
  exact (((hAp_c.comp_continuous hinv_c fun s => hmaps (mem_univ s)).mul
    (hZp_c.comp_continuous hinv_c fun s => hmaps (mem_univ s))).add
    (hCp_c.comp_continuous hinv_c fun s => hmaps (mem_univ s)))

theorem drvM_zero {o : Opening} (hz : 0 < o.z.im) (r : Radial) : drvM o r 0 = 0 := by
  have hε := openingEps_pos hz
  have hεπ := openingEps_lt_pi hz
  have hw : Continuous (fun u : ℝ => wSafe o r u.toNNReal) :=
    (continuous_wSafe o r).comp continuous_real_toNNReal
  have hT : 0 ≤ (timeM o r : ℝ) := (timeM o r).2
  have huc : ContinuousOn (clockM o r) (Icc 0 (timeM o r : ℝ)) := fun t ht =>
    (hasDerivWithinAt_up hw hε hεπ hT ht).continuousWithinAt
  have hum : StrictMonoOn (clockM o r) (Icc 0 (timeM o r : ℝ)) :=
    (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw hε hεπ hz).mono Icc_subset_Ici_self
  have hinv0 : invClock (clockM o r) (timeM o r : ℝ) 0 = 0 := by
    have := invClock_clock hT huc hum up_zero (left_mem_Icc.2 hT)
    rwa [show clockM o r 0 = 0 from up_zero] at this
  unfold drvM chD
  change Ap o.z.im (openingEps o) o.pivot (fun u => wSafe o r u.toNNReal)
      (max 0 (min (timeM o r : ℝ) (invClock (clockM o r) (timeM o r : ℝ) 0))) *
    Zp (openingEps o) o.pivot (fun u => wSafe o r u.toNNReal)
      (max 0 (min (timeM o r : ℝ) (invClock (clockM o r) (timeM o r : ℝ) 0))) +
    Cp o.z.im (openingEps o) o.pivot (fun u => wSafe o r u.toNNReal)
      (max 0 (min (timeM o r : ℝ) (invClock (clockM o r) (timeM o r : ℝ) 0))) = 0
  rw [hinv0, min_eq_right hT, max_self, Ap_zero, Cp_zero]
  ring

theorem drvM_frozen {o : Opening} (hz : 0 < o.z.im) (r : Radial) {s : ℝ}
    (hs : (stopCap o r : ℝ) ≤ s) : drvM o r s = drvM o r (stopCap o r : ℝ) := by
  have hε := openingEps_pos hz
  have hεπ := openingEps_lt_pi hz
  have hw : Continuous (fun u : ℝ => wSafe o r u.toNNReal) :=
    (continuous_wSafe o r).comp continuous_real_toNNReal
  have hT : 0 ≤ (timeM o r : ℝ) := (timeM o r).2
  have hu_nn : 0 ≤ clockM o r (timeM o r : ℝ) := up_nonneg hw hε hεπ hz hT
  have hstop_eq : (stopCap o r : ℝ) = clockM o r (timeM o r : ℝ) := Real.coe_toNNReal _ hu_nn
  have huc : ContinuousOn (clockM o r) (Icc 0 (timeM o r : ℝ)) := fun t ht =>
    (hasDerivWithinAt_up hw hε hεπ hT ht).continuousWithinAt
  have hum : StrictMonoOn (clockM o r) (Icc 0 (timeM o r : ℝ)) :=
    (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw hε hεπ hz).mono Icc_subset_Ici_self
  have hinv_T : invClock (clockM o r) (timeM o r : ℝ) (clockM o r (timeM o r : ℝ)) = (timeM o r : ℝ) :=
    invClock_clock hT huc hum up_zero (right_mem_Icc.2 hT)
  have hinv_s : max 0 (min (timeM o r : ℝ) (invClock (clockM o r) (timeM o r : ℝ) s)) = (timeM o r : ℝ) := by
    rcases eq_or_lt_of_le (hstop_eq ▸ hs) with rfl | hlt
    · rw [hinv_T, min_self, max_eq_right hT]
    · have hnot0 : ¬ s < 0 := not_lt.2 (hu_nn.trans hlt.le)
      have hnotle : ¬ s ≤ clockM o r (timeM o r : ℝ) := not_le.2 hlt
      have heq : invClock (clockM o r) (timeM o r : ℝ) s = (timeM o r : ℝ) := by
        simp [invClock, hnot0, hnotle]
      rw [heq, min_self, max_eq_right hT]
  unfold drvM chD
  change Ap o.z.im (openingEps o) o.pivot _ (max 0 (min (timeM o r : ℝ) (invClock (clockM o r) (timeM o r : ℝ) s))) *
      Zp (openingEps o) o.pivot _ (max 0 (min (timeM o r : ℝ) (invClock (clockM o r) (timeM o r : ℝ) s))) +
      Cp o.z.im (openingEps o) o.pivot _ (max 0 (min (timeM o r : ℝ) (invClock (clockM o r) (timeM o r : ℝ) s))) =
    Ap o.z.im (openingEps o) o.pivot _ (max 0 (min (timeM o r : ℝ) (invClock (clockM o r) (timeM o r : ℝ) (stopCap o r : ℝ)))) *
      Zp (openingEps o) o.pivot _ (max 0 (min (timeM o r : ℝ) (invClock (clockM o r) (timeM o r : ℝ) (stopCap o r : ℝ)))) +
      Cp o.z.im (openingEps o) o.pivot _ (max 0 (min (timeM o r : ℝ) (invClock (clockM o r) (timeM o r : ℝ) (stopCap o r : ℝ))))
  rw [hinv_s, hstop_eq, hinv_T, min_self, max_eq_right hT]

/-! ### Measurability of `clockM`, `stopCap`, `tauCh`, `drvM`, `VLm`, `VRm` -/

theorem measurable_clockM {o : Opening} (hz : 0 < o.z.im) (t : ℝ≥0) :
    Measurable fun r : Radial => clockM o r (t : ℝ) := by
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Radial) := Filtration.const ℝ≥0 _ le_rfl
  have hwm : StronglyAdapted F (fun s r => wSafe o r s) := fun s => (measurable_wSafe o s).stronglyMeasurable
  have hm := measurable_ut (p := pO o) (a0 := fun _ => o.z.im) hwm (continuous_wSafe o) measurable_const
    (openingEps_pos hz) (openingEps_lt_pi hz) t
  refine hm.congr fun r => ?_
  unfold ut clockM; rw [y0_pO_wSafe]; rfl

theorem measurable_stopCap {o : Opening} (hz : 0 < o.z.im) : Measurable (stopCap o) := by
  have hcont : ∀ r, Continuous fun t : ℝ≥0 => clockM o r (t : ℝ) := fun r => by
    have hw := (continuous_wSafe o r).comp continuous_real_toNNReal
    exact continuous_iff_continuousAt.2 fun t => by
      have hc := (hasDerivWithinAt_up hw (openingEps_pos hz) (openingEps_lt_pi hz) (by positivity : (0 : ℝ) ≤ t + 1)
        (A0 := o.z.im) (y0 := o.pivot) ⟨t.2, by linarith⟩).continuousWithinAt
      have h1 : ContinuousWithinAt (clockM o r) (Ici (0 : ℝ)) (t : ℝ) :=
        hc.mono_of_mem_nhdsWithin (mem_nhdsWithin_Ici_iff_exists_Icc_subset.2 ⟨t + 1, by linarith, subset_rfl⟩)
      exact h1.comp NNReal.continuous_coe.continuousAt.continuousWithinAt (fun x => x.2)
  have hm_u : Measurable fun r : Radial => clockM o r (timeM o r : ℝ) :=
    (measurable_uncurry_of_continuous_of_measurable hcont (measurable_clockM hz)).comp
      ((measurable_timeM o).prodMk measurable_id)
  exact continuous_real_toNNReal.measurable.comp hm_u

theorem tauCh_le_timeM (o : Opening) (s : ℝ≥0) (r : Radial) : tauCh o s r ≤ timeM o r := by
  unfold tauCh
  rw [Real.toNNReal_le_iff_le_coe]
  exact max_le (timeM o r).2 (min_le_left _ _)

theorem measurable_tauCh {o : Opening} (hz : 0 < o.z.im) (s : ℝ≥0) : Measurable (tauCh o s) := by
  have hε := openingEps_pos hz
  have hεπ := openingEps_lt_pi hz
  refine measurable_of_Iic fun t => ?_
  have heq : tauCh o s ⁻¹' Iic t =
      {r : Radial | timeM o r ≤ t} ∪ {r : Radial | (s : ℝ) ≤ clockM o r (t : ℝ)} := by
    ext r
    simp only [mem_preimage, mem_Iic, mem_union, mem_setOf_eq]
    have hw := (continuous_wSafe o r).comp continuous_real_toNNReal
    have hT : 0 ≤ (timeM o r : ℝ) := (timeM o r).2
    have huc : ContinuousOn (clockM o r) (Icc 0 (timeM o r : ℝ)) := fun x hx =>
      (hasDerivWithinAt_up hw hε hεπ hT hx).continuousWithinAt
    have hum : StrictMonoOn (clockM o r) (Icc 0 (timeM o r : ℝ)) :=
      (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw hε hεπ hz).mono Icc_subset_Ici_self
    unfold tauCh
    rw [Real.toNNReal_le_iff_le_coe, max_le_iff]
    simp only [t.2, true_and, min_le_iff]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl (NNReal.coe_le_coe.1 h1)
      · by_cases hlt : timeM o r ≤ t
        · exact Or.inl hlt
        · push_neg at hlt
          right
          have htIcc : (t : ℝ) ∈ Icc 0 (timeM o r : ℝ) := ⟨t.2, (NNReal.coe_lt_coe.2 hlt).le⟩
          have hinv_t : invClock (clockM o r) (timeM o r : ℝ) (clockM o r (t : ℝ)) = (t : ℝ) :=
            invClock_clock hT huc hum up_zero htIcc
          by_contra hgt; push_neg at hgt
          have hle_T : (s : ℝ) ≤ clockM o r (timeM o r : ℝ) :=
            hgt.le.trans (hum.monotoneOn htIcc (right_mem_Icc.2 hT) (NNReal.coe_lt_coe.2 hlt).le)
          have hs_mem : (s : ℝ) ∈ Icc 0 (clockM o r (timeM o r : ℝ)) := ⟨s.2, hle_T⟩
          obtain ⟨h1, h2'⟩ := invClock_spec hT huc up_zero hs_mem
          have hle_u : clockM o r (invClock (clockM o r) (timeM o r : ℝ) (s : ℝ)) ≤ clockM o r (t : ℝ) :=
            hum.monotoneOn h1 htIcc h2
          linarith
    · rintro (h1 | h2)
      · exact Or.inl (NNReal.coe_le_coe.2 h1)
      · by_cases hlt : timeM o r ≤ t
        · exact Or.inl (NNReal.coe_le_coe.2 hlt)
        · push_neg at hlt
          right
          have htIcc : (t : ℝ) ∈ Icc 0 (timeM o r : ℝ) := ⟨t.2, (NNReal.coe_lt_coe.2 hlt).le⟩
          have hinv_t : invClock (clockM o r) (timeM o r : ℝ) (clockM o r (t : ℝ)) = (t : ℝ) :=
            invClock_clock hT huc hum up_zero htIcc
          have hst := (strictMono_invClock hT huc hum up_zero).monotone h2
          rwa [hinv_t] at hst
  rw [heq]
  exact (measurableSet_le (measurable_timeM o) measurable_const).union
    (measurableSet_le measurable_const (measurable_clockM hz t))

/-- `tauCh o s` is a `RecordStop (J.map Prod.fst) Radial.past` for every chordal time `s : ℝ≥0`. -/
theorem recordStop_tauCh {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    {J : Measure DiskPair} (hDS : DiskSurvival q b C o.a J) (s : ℝ≥0) :
    RecordStop (J.map Prod.fst) Radial.past (tauCh o s) := by
  have hR : 0 < o.R := hv.2.1
  have hz : 8 * o.R < o.z.im := hv.2.2.1
  have hz_pos : 0 < o.z.im := by linarith
  have hε := openingEps_pos hz_pos
  have hεπ := openingEps_lt_pi hz_pos
  haveI : IsProbabilityMeasure J := hDS.1
  refine ⟨(measurable_tauCh hz_pos s).aemeasurable, fun t => ?_⟩
  -- Part 1: `{r | timeM o r ≤ t}` agrees `J.map Prod.fst`-a.e. with a `Radial.past t`-measurable set `B₁`!
  let B₁ : Set Radial :=
    ⋂ n : ℕ, ⋃ (q' : ℚ) (_ : 0 ≤ q' ∧ (q' : ℝ) ≤ (t : ℝ)),
      {r : Radial | o.R - 1 / ((n : ℝ) + 1) < ‖o.inv (N20_1T.tipM (q' : ℝ).toNNReal (r.past t).1)‖}
  have hB₁_m : MeasurableSet[observed fun r : Radial => r.past t] B₁ := by
    have hp_m : Measurable[observed fun r : Radial => r.past t] (fun r : Radial => (r.past t).1) :=
      measurable_fst.comp (comap_measurable _)
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q' => MeasurableSet.iUnion fun _ => ?_
    have hinv_m : Measurable o.inv := by
      unfold Opening.inv
      exact ((measurable_id.mul measurable_const).sub measurable_const).div (measurable_id.sub measurable_const)
    exact measurableSet_lt measurable_const ((hinv_m.comp (N20_1T.measurable_tipM (q' : ℝ).toNNReal)).norm.comp hp_m)
  have hrad_ae : ∀ᵐ r ∂(J.map Prod.fst),
      r.life = ⊤ ∧ r.valid ∧ Continuous r.W ∧ (∀ i, Continuous (r.V i)) ∧ r.W 0 = o.a.w := by
    have hlife : ∀ᵐ r ∂(J.map Prod.fst), r.life = ⊤ := by
      have hlm : MeasurableSet {r : Radial | r.life = ⊤} :=
        measurableSet_eq_fun (N20_1T.measurable_life) measurable_const
      exact (ae_map_iff measurable_fst.aemeasurable hlm).2 hDS.2.2.1
    have hsol := hDS.2.1.2.1.symm ▸ ae_radial_solves_all (μ := b / Real.sqrt q) hq hv.1
    filter_upwards [hlife, hsol] with r hl hs
    exact ⟨hl, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  have hB₁_ae : {r : Radial | timeM o r ≤ t} =ᵐ[J.map Prod.fst] B₁ := by
    filter_upwards [hrad_ae] with r ⟨hlife, hval, hWc, _, hW0⟩
    have htm_eq : timeM o r = o.time r := timeM_eq hR hz hval hlife hWc hW0
    simp only [eq_iff_iff, mem_setOf_eq, htm_eq, B₁, mem_iInter, mem_iUnion, exists_prop]
    have htip_eq : ∀ q' : ℚ, 0 ≤ q' → (q' : ℝ) ≤ (t : ℝ) →
        N20_1T.tipM (q' : ℝ).toNNReal (r.past t).1 = r.tip (q' : ℝ).toNNReal := fun q' hq0 hqt => by
      have hqt' : (q' : ℝ).toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hqt
      have h1 : N20_1T.tipM (q' : ℝ).toNNReal (r.past t).1 = N20_1T.tipM (q' : ℝ).toNNReal r.W := by
        -- `tipM u W` depends only on `W |_{[0, u]}`, and `(r.past t).1 = fun s => r.W (min t s)` agrees on `[0, q']`!
        have hW_p : Continuous (r.past t).1 := hWc.comp (continuous_const.min continuous_id)
        have hval_p : diskGenerated (r.past t).1 (q' : ℝ).toNNReal := by
          have heq_on : ∀ u ∈ Icc (0 : ℝ) ((q' : ℝ).toNNReal : ℝ), (r.past t).1 u.toNNReal = r.W u.toNNReal := fun u hu => by
            show r.W (min t u.toNNReal) = r.W u.toNNReal
            rw [min_eq_right ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans hqt')]
          have horig := hval.2 (q' : ℝ).toNNReal (by rw [hlife]; exact ENNReal.coe_lt_top)
          -- `radialDomain`, `radialMap`, `radialInv`, `radialTip` depend only on `W` on `Icc 0 q'`!
          have hsol_iff : ∀ z y, DiskSol (r.past t).1 (q' : ℝ).toNNReal z y ↔ DiskSol r.W (q' : ℝ).toNNReal z y := fun z y => by
            unfold DiskSol; constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun u hu => ?_⟩
            · simpa only [heq_on u hu] using h3 u hu
            · simpa only [← heq_on u hu] using h3 u hu
          have hdom : radialDomain (r.past t).1 (q' : ℝ).toNNReal = radialDomain r.W (q' : ℝ).toNNReal := by
            ext z; exact exists_congr fun y => hsol_iff z y
          have hmap : radialMap (r.past t).1 (q' : ℝ).toNNReal = radialMap r.W (q' : ℝ).toNNReal := by
            funext z; unfold radialMap; simp only [hsol_iff]
          have hinv : radialInv (r.past t).1 (q' : ℝ).toNNReal = radialInv r.W (q' : ℝ).toNNReal := by
            funext v; unfold radialInv; simp only [hdom, hmap]
          have htip_f : ∀ u ≤ (q' : ℝ).toNNReal, radialTip (r.past t).1 u = radialTip r.W u := fun u hu => by
            have heq_u : ∀ x ∈ Icc (0 : ℝ) (u : ℝ), (r.past t).1 x.toNNReal = r.W x.toNNReal := fun x hx =>
              heq_on x ⟨hx.1, hx.2.trans (NNReal.coe_le_coe.2 hu)⟩
            have hs_u : ∀ z y, DiskSol (r.past t).1 u z y ↔ DiskSol r.W u z y := fun z y => by
              unfold DiskSol; constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun x hx => ?_⟩
              · simpa only [heq_u x hx] using h3 x hx
              · simpa only [← heq_u x hx] using h3 x hx
            unfold radialTip radialInv radialDomain radialMap
            simp only [hs_u, show (r.past t).1 u = r.W u from by
              show r.W (min t u) = r.W u; rw [min_eq_right (hu.trans hqt')]]
          unfold diskGenerated
          rw [hinv, hmap, hdom]
          refine ⟨horig.1, horig.2.1, horig.2.2.1, horig.2.2.2.1, horig.2.2.2.2.1, ?_⟩
          rw [horig.2.2.2.2.2]; congr 2; ext z; simp only [mem_image, mem_Icc]
          exact exists_congr fun u => and_congr_right fun hu => by rw [htip_f u hu.2]
        rw [N20_1T.tipM_eq hW_p hval_p, N20_1T.tipM_eq hWc (hval.2 (q' : ℝ).toNNReal (by rw [hlife]; exact ENNReal.coe_lt_top))]
        -- Both equal `radialTip r.W (q' : ℝ).toNNReal`!
        have heq_on : ∀ u ∈ Icc (0 : ℝ) ((q' : ℝ).toNNReal : ℝ), (r.past t).1 u.toNNReal = r.W u.toNNReal := fun u hu => by
          show r.W (min t u.toNNReal) = r.W u.toNNReal
          rw [min_eq_right ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans hqt')]
        have hsol_iff : ∀ z y, DiskSol (r.past t).1 (q' : ℝ).toNNReal z y ↔ DiskSol r.W (q' : ℝ).toNNReal z y := fun z y => by
          unfold DiskSol; constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun u hu => ?_⟩
          · simpa only [heq_on u hu] using h3 u hu
          · simpa only [← heq_on u hu] using h3 u hu
        unfold radialTip radialInv radialDomain radialMap
        simp only [hsol_iff, show (r.past t).1 (q' : ℝ).toNNReal = r.W (q' : ℝ).toNNReal from by
          show r.W (min t (q' : ℝ).toNNReal) = r.W (q' : ℝ).toNNReal; rw [min_eq_right hqt']]
      rw [h1, N20_1T.tipM_eq hWc (hval.2 (q' : ℝ).toNNReal (by rw [hlife]; exact ENNReal.coe_lt_top))]
      rfl
    have hnorm_cont : ContinuousOn (fun u : ℝ≥0 => ‖o.inv (r.tip u)‖) (Icc 0 (o.time r)) := by
      have h1 : ContinuousOn r.tip (Icc 0 (o.time r)) :=
        hval.1.mono fun u _ => by rw [hlife]; exact ENNReal.coe_lt_top
      have h2 : ContinuousOn o.inv (r.tip '' Icc 0 (o.time r)) := fun v ⟨u, hu, huv⟩ => by
        subst huv
        have hne : r.tip u ≠ o.poleImage := by
          intro heq
          have htip_c : ContinuousOn r.tip (Icc 0 (o.time r)) :=
            hval.1.mono fun x _ => by rw [hlife]; exact ENNReal.coe_lt_top
          let Bad : Set ℝ≥0 := {x ∈ Icc 0 (o.time r) | r.tip x = o.poleImage}
          have hBad_ne : Bad.Nonempty := ⟨u, hu, heq⟩
          have hBad_cl : IsClosed Bad :=
            isClosed_Icc.inter (htip_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
          let u₀ := sInf Bad
          have hu₀_mem : u₀ ∈ Bad := hBad_cl.csInf_mem hBad_ne (OrderBot.bddBelow _)
          have hu₀_pos : 0 < u₀ := by
            by_contra h0; push_neg at h0
            have h0' : u₀ = 0 := le_antisymm h0 (bot_le)
            have htip0_ne : r.tip 0 ≠ o.poleImage := by
              have hexit := opening_exit_norm hR hz hval hlife hWc hW0
              have hinv0_lt : ‖o.inv (r.tip 0)‖ < o.R := by
                rcases eq_or_lt_of_le (zero_le (o.time r)) with h0t | hpt
                · -- `r.tip 0 = cis o.a.w` so `o.inv (r.tip 0) = 0`, contradicting `hexit.1`!
                  exfalso
                  have hW0' := (hWc.comp continuous_real_toNNReal).continuousOn (s := Icc 0 (0 : ℝ))
                  have hgen := hval.2 0 (by simp [hlife])
                  have hinv0_D : ∀ z ∈ D, r.inv 0 z = z := fun z hzD => by
                    have hsol : DiskSol r.W 0 z (fun _ => z) :=
                      ⟨rfl, fun _ _ => hzD, fun x hx => by have := le_antisymm hx.2 hx.1; subst this; simp [Icc_self]⟩
                    have hg0 : r.g 0 z = z := (Classical.epsilon_spec (p := DiskSol r.W 0 z) ⟨_, hsol⟩).1
                    rw [← hg0]; exact (RadGen.invOn_radial hW0').2 ⟨_, hsol⟩
                  have htip0 : r.tip 0 = cis o.a.w := by
                    have h1 : Tendsto (r.inv 0) (𝓝[D] (cis (r.W 0))) (𝓝 (cis (r.W 0))) :=
                      (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
                        (Eventually.mono self_mem_nhdsWithin fun z hzD => (hinv0_D z hzD).symm)
                    have h2 : Tendsto (r.inv 0) (𝓝[D] (cis (r.W 0))) (𝓝 (r.inv 0 (cis (r.W 0)))) :=
                      (hgen.1 _ (by rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_cis])).tendsto.mono_left
                        (nhdsWithin_mono _ subset_closure)
                    haveI : (𝓝[D] (cis (r.W 0))).NeBot := by
                      rw [mem_closure_iff_nhdsWithin_neBot, D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_cis]
                    simpa [Radial.tip, radialTip, hW0] using tendsto_nhds_unique h2 h1
                  have hinv_zero : o.inv (r.tip 0) = 0 := by
                    rw [htip0]; unfold Opening.inv Opening.poleImage
                    have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
                    have hne_p : cis o.a.w - cis o.a.w * star o.z / o.z ≠ 0 := by
                      intro h; have h1 : o.z = star o.z := by
                        have h2 : cis o.a.w * (o.z - star o.z) = 0 := by
                          have := congrArg (· * o.z) h; field_simp [hz0] at this; linear_combination this
                        rcases mul_eq_zero.1 h2 with hc | hs
                        · exact absurd hc (Complex.exp_ne_zero _)
                        · exact sub_eq_zero.1 hs
                      have := congrArg Complex.im h1; simp at this; linarith
                    field_simp [hz0, hne_p]; ring
                  rw [← h0t, hinv_zero, norm_zero] at hexit
                  linarith [hexit.1]
                · exact hexit.2 0 hpt
              intro hp
              -- Actually `r.tip 0 = cis o.a.w ≠ o.poleImage = cis o.a.w * star o.z / o.z` since `o.z ≠ star o.z`!
              have hW0' := (hWc.comp continuous_real_toNNReal).continuousOn (s := Icc 0 (0 : ℝ))
              have hgen := hval.2 0 (by simp [hlife])
              have hinv0_D : ∀ z ∈ D, r.inv 0 z = z := fun z hzD => by
                have hsol : DiskSol r.W 0 z (fun _ => z) :=
                  ⟨rfl, fun _ _ => hzD, fun x hx => by have := le_antisymm hx.2 hx.1; subst this; simp [Icc_self]⟩
                have hg0 : r.g 0 z = z := (Classical.epsilon_spec (p := DiskSol r.W 0 z) ⟨_, hsol⟩).1
                rw [← hg0]; exact (RadGen.invOn_radial hW0').2 ⟨_, hsol⟩
              have htip0 : r.tip 0 = cis o.a.w := by
                have h1 : Tendsto (r.inv 0) (𝓝[D] (cis (r.W 0))) (𝓝 (cis (r.W 0))) :=
                  (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
                    (Eventually.mono self_mem_nhdsWithin fun z hzD => (hinv0_D z hzD).symm)
                have h2 : Tendsto (r.inv 0) (𝓝[D] (cis (r.W 0))) (𝓝 (r.inv 0 (cis (r.W 0)))) :=
                  (hgen.1 _ (by rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_cis])).tendsto.mono_left
                    (nhdsWithin_mono _ subset_closure)
                haveI : (𝓝[D] (cis (r.W 0))).NeBot := by
                  rw [mem_closure_iff_nhdsWithin_neBot, D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_cis]
                simpa [Radial.tip, radialTip, hW0] using tendsto_nhds_unique h2 h1
              rw [htip0] at hp; unfold Opening.poleImage at hp
              have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
              have h1 : o.z = star o.z := by
                have := congrArg (· * o.z) hp; field_simp [hz0] at this
                exact mul_left_cancel₀ (Complex.exp_ne_zero _) (by linear_combination this)
              have := congrArg Complex.im h1; simp at this; linarith
            exact htip0_ne (h0' ▸ hu₀_mem.2)
          -- As `x ↑ u₀`, `r.tip x → o.poleImage` and `r.tip x ≠ o.poleImage`, so `‖o.inv (r.tip x)‖ → ∞`,
          -- contradicting `‖o.inv (r.tip x)‖ < o.R` for `x < u₀ ≤ o.time r`!
          have hnum_ne : o.poleImage * star o.z - o.poleImage * o.z ≠ 0 := by
            have h1 : o.poleImage * star o.z - o.poleImage * o.z = o.poleImage * (star o.z - o.z) := by ring
            rw [h1]
            have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
            refine mul_ne_zero (by unfold Opening.poleImage; exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) hz0) ?_
            intro h; have := congrArg Complex.im h; simp at this; linarith
          have hlim_tip : Tendsto r.tip (𝓝[<] u₀) (𝓝 o.poleImage) := by
            rw [← hu₀_mem.2]
            exact (htip_c u₀ hu₀_mem.1).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2
              (mem_of_superset (Ioo_mem_nhdsLT hu₀_pos) fun x hx => ⟨hx.1.le, hx.2.le.trans hu₀_mem.1.2⟩)))
          have hnum_lim : Tendsto (fun x => ‖r.tip x * star o.z - o.poleImage * o.z‖) (𝓝[<] u₀)
              (𝓝 ‖o.poleImage * star o.z - o.poleImage * o.z‖) :=
            (((hlim_tip.mul tendsto_const_nhds).sub tendsto_const_nhds).norm)
          have hden_lim : Tendsto (fun x => ‖r.tip x - o.poleImage‖) (𝓝[<] u₀) (𝓝 0) := by
            simpa using (hlim_tip.sub tendsto_const_nhds).norm
          have hexit := opening_exit_norm hR hz hval hlife hWc hW0
          have hnum_pos : 0 < ‖o.poleImage * star o.z - o.poleImage * o.z‖ := norm_pos_iff.2 hnum_ne
          have hev1 := hnum_lim.eventually (Ioi_mem_nhds (half_pos hnum_pos))
          have hev2 := hden_lim.eventually (Iio_mem_nhds (by positivity : 0 < ‖o.poleImage * star o.z - o.poleImage * o.z‖ / (4 * o.R)))
          haveI : (𝓝[<] u₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu₀_pos⟩
          obtain ⟨x, hxlt, hx1, hx2⟩ := ((self_mem_nhdsWithin.and hev1).and hev2).exists
          have hx_ne : r.tip x ≠ o.poleImage := fun h => not_lt_of_ge (csInf_le (OrderBot.bddBelow _)
            ⟨⟨bot_le, hxlt.1.le.trans hu₀_mem.1.2⟩, h⟩) hxlt.1
          have hden_pos : 0 < ‖r.tip x - o.poleImage‖ := norm_pos_iff.2 (sub_ne_zero.2 hx_ne)
          have hnorm_big : o.R < ‖o.inv (r.tip x)‖ := by
            unfold Opening.inv; rw [norm_div]
            rw [lt_div_iff₀ hden_pos]
            have hmul : o.R * ‖r.tip x - o.poleImage‖ < o.R * (‖o.poleImage * star o.z - o.poleImage * o.z‖ / (4 * o.R)) :=
              mul_lt_mul_of_pos_left hx2 hR
            have hsimp : o.R * (‖o.poleImage * star o.z - o.poleImage * o.z‖ / (4 * o.R)) =
                ‖o.poleImage * star o.z - o.poleImage * o.z‖ / 4 := by field_simp [hR.ne']
            linarith
          have hnorm_lt : ‖o.inv (r.tip x)‖ < o.R := hexit.2 x (hxlt.1.trans_le hu₀_mem.1.2)
          linarith
        unfold Opening.inv
        exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
          (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hne) |>.continuousWithinAt
      exact (h2.comp h1 (mapsTo_image _ _)).norm
    constructor
    · intro hle n
      have hexit := opening_exit_norm hR hz hval hlife hWc hW0
      -- `0 < o.time r` since `o.inv (r.tip 0) = 0` has norm `0 < o.R`!
      have hpos_t : 0 < o.time r := by
        by_contra h0; push_neg at h0
        have h0' : o.time r = 0 := le_antisymm h0 (bot_le)
        rw [h0'] at hexit
        have hW0' := (hWc.comp continuous_real_toNNReal).continuousOn (s := Icc 0 (0 : ℝ))
        have hgen := hval.2 0 (by simp [hlife])
        have hinv0_D : ∀ z ∈ D, r.inv 0 z = z := fun z hzD => by
          have hsol : DiskSol r.W 0 z (fun _ => z) :=
            ⟨rfl, fun _ _ => hzD, fun x hx => by have := le_antisymm hx.2 hx.1; subst this; simp [Icc_self]⟩
          have hg0 : r.g 0 z = z := (Classical.epsilon_spec (p := DiskSol r.W 0 z) ⟨_, hsol⟩).1
          rw [← hg0]; exact (RadGen.invOn_radial hW0').2 ⟨_, hsol⟩
        have htip0 : r.tip 0 = cis o.a.w := by
          have h1 : Tendsto (r.inv 0) (𝓝[D] (cis (r.W 0))) (𝓝 (cis (r.W 0))) :=
            (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
              (Eventually.mono self_mem_nhdsWithin fun z hzD => (hinv0_D z hzD).symm)
          have h2 : Tendsto (r.inv 0) (𝓝[D] (cis (r.W 0))) (𝓝 (r.inv 0 (cis (r.W 0)))) :=
            (hgen.1 _ (by rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_cis])).tendsto.mono_left
              (nhdsWithin_mono _ subset_closure)
          haveI : (𝓝[D] (cis (r.W 0))).NeBot := by
            rw [mem_closure_iff_nhdsWithin_neBot, D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_cis]
          simpa [Radial.tip, radialTip, hW0] using tendsto_nhds_unique h2 h1
        have hinv_zero : o.inv (r.tip 0) = 0 := by
          rw [htip0]; unfold Opening.inv Opening.poleImage
          have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
          have hne_p : cis o.a.w - cis o.a.w * star o.z / o.z ≠ 0 := by
            intro h; have h1 : o.z = star o.z := by
              have h2 : cis o.a.w * (o.z - star o.z) = 0 := by
                have := congrArg (· * o.z) h; field_simp [hz0] at this; linear_combination this
              rcases mul_eq_zero.1 h2 with hc | hs
              · exact absurd hc (Complex.exp_ne_zero _)
              · exact sub_eq_zero.1 hs
            have := congrArg Complex.im h1; simp at this; linarith
          field_simp [hz0, hne_p]; ring
        rw [hinv_zero, norm_zero] at hexit
        linarith [hexit.1]
      have hc_at : ContinuousWithinAt (fun u : ℝ≥0 => ‖o.inv (r.tip u)‖) (Icc 0 (o.time r)) (o.time r) :=
        hnorm_cont (o.time r) (right_mem_Icc.2 (bot_le))
      have hev := (hc_at.tendsto.eventually (Ioi_mem_nhds (by rw [hexit]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])))
      obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhdsWithin_iff.1 hev
      obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn (show max 0 ((o.time r : ℝ) - δ) < (o.time r : ℝ) from
        max_lt (NNReal.coe_pos.2 hpos_t) (by linarith))
      have hq'0 : 0 ≤ q' := by exact_mod_cast (le_max_left 0 ((o.time r : ℝ) - δ)).trans_lt hq'1 |>.le
      have hq'le : (q' : ℝ) ≤ (t : ℝ) := hq'2.le.trans (NNReal.coe_le_coe.2 hle)
      refine ⟨q', hq'0, hq'le, ?_⟩
      rw [htip_eq q' hq'0 hq'le]
      have hmem : (q' : ℝ).toNNReal ∈ Icc 0 (o.time r) := ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hq'2.le⟩
      have hdist : dist (q' : ℝ).toNNReal (o.time r) < δ := by
        rw [NNReal.dist_eq, Real.coe_toNNReal _ (by exact_mod_cast hq'0), abs_of_neg (by linarith)]
        linarith [(le_max_right 0 ((o.time r : ℝ) - δ)).trans_lt hq'1]
      exact hδb hdist hmem
    · intro hall
      -- Compactness on `Icc 0 t`: if `o.time r > t`, then `sup_{u ∈ [0, t]} ‖o.inv (r.tip u)‖ < o.R`!
      by_contra hgt; push_neg at hgt
      have hsub : Icc 0 t ⊆ Icc 0 (o.time r) := Icc_subset_Icc_right hgt.le
      obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 (bot_le)⟩ (hnorm_cont.mono hsub)
      have hlt_R : ‖o.inv (r.tip u₀)‖ < o.R := by
        by_contra hge; push_neg at hge
        have hle_time : o.time r ≤ u₀ := csInf_le (OrderBot.bddBelow _) hge
        exact not_lt_of_ge (hle_time.trans hu₀.2) hgt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt_R)
      obtain ⟨q', hq'0, hq't, hq'gt⟩ := hall n
      rw [htip_eq q' hq'0 hq't] at hq'gt
      have hle_max := hmax ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hq't⟩
      linarith
  -- Part 2: `{r | (s : ℝ) ≤ clockM o r (t : ℝ)}` agrees `J.map Prod.fst`-a.e. with a `Radial.past t`-measurable set `B₂`!
  let Ωc := {r : Radial // Continuous r.W ∧ r.W 0 = o.a.w}
  let 𝓗c : Filtration ℝ≥0 (MeasurableSpace.comap (Subtype.val : Ωc → Radial) inferInstance) :=
    { seq := fun u => MeasurableSpace.comap (fun p : Ωc => p.1.past u) inferInstance
      mono' := fun u v huv => by
        -- `p.1.past u` is a measurable function of `p.1.past v`!
        let f : (Angle × (ℕ → Angle) × ℝ≥0∞) → (Angle × (ℕ → Angle) × ℝ≥0∞) := fun z =>
          (fun a => z.1 (min u a), fun i a => z.2.1 i (min u a), if z.2.2 ≤ (u : ℝ≥0∞) then z.2.2 else ⊤)
        have hf : Measurable f :=
          (measurable_pi_lambda _ fun a => (measurable_pi_apply _).comp measurable_fst).prodMk
            ((measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun a =>
              (measurable_pi_apply _).comp ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))).prodMk
              (Measurable.ite (measurableSet_le (measurable_snd.comp measurable_snd) measurable_const)
                (measurable_snd.comp measurable_snd) measurable_const))
        have hcomp : (fun p : Ωc => p.1.past u) = f ∘ (fun p : Ωc => p.1.past v) := funext fun p => by
          dsimp only [f, Function.comp_apply, Radial.past]
          refine Prod.ext (funext fun a => by rw [min_left_comm, min_eq_left huv])
            (Prod.ext (funext fun i => funext fun a => by rw [min_left_comm, min_eq_left huv]) ?_)
          by_cases h1 : p.1.life ≤ (v : ℝ≥0∞)
          · rw [if_pos h1]
          · rw [if_neg h1, if_neg (fun h2 => h1 (h2.trans (ENNReal.coe_le_coe.2 huv))), if_neg (not_le.2 ENNReal.coe_lt_top)]
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hf.comap_le
      le' := fun u => by
        have hm : Measurable (fun r : Radial => r.past u) :=
          (measurable_pi_lambda _ fun a => N20_1T.measurable_W.eval _).prodMk
            ((measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun a =>
              (N20_1T.measurable_V i).eval _).prodMk
              (Measurable.ite (measurableSet_le N20_1T.measurable_life measurable_const)
                N20_1T.measurable_life measurable_const))
        rw [show (fun p : Ωc => p.1.past u) = (fun r : Radial => r.past u) ∘ Subtype.val from rfl,
          ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hm.comap_le }
  have hw_ad : StronglyAdapted 𝓗c (fun u (p : Ωc) => p.1.W u) := fun u => by
    have heq : (fun p : Ωc => p.1.W u) = (fun z : Angle × (ℕ → Angle) × ℝ≥0∞ => z.1 u) ∘ (fun p : Ωc => p.1.past u) :=
      funext fun p => by simp [Radial.past]
    rw [heq]
    exact (((measurable_pi_apply u).comp measurable_fst).comp (comap_measurable _)).stronglyMeasurable
  have hm_clock_c : Measurable[𝓗c t] (fun p : Ωc => up o.z.im (openingEps o) o.pivot (fun v => p.1.W v.toNNReal) t) := by
    have hm := measurable_ut (𝓗 := 𝓗c) (p := pO o) (a0 := fun _ => o.z.im) hw_ad (fun p => p.2.1)
      measurable_const hε hεπ t
    refine hm.congr fun p => ?_
    unfold ut ChartProc.y0 pO; rw [p.2.2]; ring_nf; rfl
  have hmem_c : MeasurableSet[𝓗c t] {p : Ωc | (s : ℝ) ≤ up o.z.im (openingEps o) o.pivot (fun v => p.1.W v.toNNReal) t} :=
    measurableSet_le measurable_const hm_clock_c
  obtain ⟨S_past, hS_m, hS_eq⟩ := hmem_c
  let B₂ : Set Radial := (fun r : Radial => r.past t) ⁻¹' S_past
  have hB₂_m : MeasurableSet[observed fun r : Radial => r.past t] B₂ := ⟨S_past, hS_m, rfl⟩
  have hB₂_ae : {r : Radial | (s : ℝ) ≤ clockM o r (t : ℝ)} =ᵐ[J.map Prod.fst] B₂ := by
    filter_upwards [hrad_ae] with r ⟨_, _, hWc, hVc, hW0⟩
    let p : Ωc := ⟨r, hWc, hW0⟩
    have hp_eq : r ∈ B₂ ↔ p ∈ {p' : Ωc | (s : ℝ) ≤ up o.z.im (openingEps o) o.pivot (fun v => p'.1.W v.toNNReal) t} := by
      rw [← hS_eq]; rfl
    have hw_eq : (fun v : ℝ => wSafe o r v.toNNReal) = fun v => r.W v.toNNReal := funext fun v => by
      simp [wSafe, RadTransfer.Cont, hWc, hVc, hW0]
    simp only [eq_iff_iff, mem_setOf_eq, clockM, hw_eq]
    exact hp_eq.symm
  -- Combine `B₁ ∪ B₂`!
  refine ⟨B₁ ∪ B₂, hB₁_m.union hB₂_m, ?_⟩
  have htau_eq : {r : Radial | tauCh o s r ≤ t} = {r : Radial | timeM o r ≤ t} ∪ {r : Radial | (s : ℝ) ≤ clockM o r (t : ℝ)} := by
    have := measurable_tauCh hz_pos s
    ext r
    simp only [mem_setOf_eq, mem_union]
    have hw := (continuous_wSafe o r).comp continuous_real_toNNReal
    have hT : 0 ≤ (timeM o r : ℝ) := (timeM o r).2
    have huc : ContinuousOn (clockM o r) (Icc 0 (timeM o r : ℝ)) := fun x hx =>
      (hasDerivWithinAt_up hw hε hεπ hT hx).continuousWithinAt
    have hum : StrictMonoOn (clockM o r) (Icc 0 (timeM o r : ℝ)) :=
      (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw hε hεπ hz_pos).mono Icc_subset_Ici_self
    unfold tauCh
    rw [Real.toNNReal_le_iff_le_coe, max_le_iff]
    simp only [t.2, true_and, min_le_iff]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl (NNReal.coe_le_coe.1 h1)
      · by_cases hlt : timeM o r ≤ t
        · exact Or.inl hlt
        · push_neg at hlt; right
          have htIcc : (t : ℝ) ∈ Icc 0 (timeM o r : ℝ) := ⟨t.2, (NNReal.coe_lt_coe.2 hlt).le⟩
          by_contra hgt; push_neg at hgt
          have hle_T : (s : ℝ) ≤ clockM o r (timeM o r : ℝ) :=
            hgt.le.trans (hum.monotoneOn htIcc (right_mem_Icc.2 hT) (NNReal.coe_lt_coe.2 hlt).le)
          obtain ⟨h1, h2'⟩ := invClock_spec hT huc up_zero ⟨s.2, hle_T⟩
          linarith [hum.monotoneOn h1 htIcc h2]
    · rintro (h1 | h2)
      · exact Or.inl (NNReal.coe_le_coe.2 h1)
      · by_cases hlt : timeM o r ≤ t
        · exact Or.inl (NNReal.coe_le_coe.2 hlt)
        · push_neg at hlt; right
          have htIcc : (t : ℝ) ∈ Icc 0 (timeM o r : ℝ) := ⟨t.2, (NNReal.coe_lt_coe.2 hlt).le⟩
          have hinv_t := invClock_clock hT huc hum up_zero htIcc
          have hst := (strictMono_invClock hT huc hum up_zero).monotone h2
          rwa [hinv_t] at hst
  rw [htau_eq]
  filter_upwards [hB₁_ae, hB₂_ae] with r h1 h2
  simp only [eq_iff_iff, mem_union] at h1 h2 ⊢
  exact ⟨fun h => h.elim (fun a => Or.inl (h1.1 a)) (fun b => Or.inr (h2.1 b)),
    fun h => h.elim (fun a => Or.inl (h1.2 a)) (fun b => Or.inr (h2.2 b))⟩

/-! ### The chordal filtration `chordalFiltration o Q` and adaptedness -/

theorem tauCh_mono {o : Opening} (hz : 0 < o.z.im) {s₁ s₂ : ℝ≥0} (h12 : s₁ ≤ s₂) (r : Radial) :
    tauCh o s₁ r ≤ tauCh o s₂ r := by
  have hε := openingEps_pos hz
  have hεπ := openingEps_lt_pi hz
  have hw := (continuous_wSafe o r).comp continuous_real_toNNReal
  have hT : 0 ≤ (timeM o r : ℝ) := (timeM o r).2
  have huc : ContinuousOn (clockM o r) (Icc 0 (timeM o r : ℝ)) := fun x hx =>
    (hasDerivWithinAt_up hw hε hεπ hT hx).continuousWithinAt
  have hum : StrictMonoOn (clockM o r) (Icc 0 (timeM o r : ℝ)) :=
    (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw hε hεπ hz).mono Icc_subset_Ici_self
  unfold tauCh
  exact Real.toNNReal_mono (max_le_max le_rfl (min_le_min le_rfl
    ((strictMono_invClock hT huc hum up_zero).monotone (NNReal.coe_le_coe.2 h12))))

/-- Helper: on the `Q`-a.e. continuous event, `r.record o.a (tauCh o s₁ r)` is a measurable
function of `r.record o.a (tauCh o s₂ r)` for `s₁ ≤ s₂`, hence `readSigma` is monotone in `s`. -/
def chordalFiltration {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    {J Q : Measure DiskPair} (hDS : DiskSurvival q b C o.a J) (hEquiv : Equivalent Q J) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace DiskPair) where
  seq s := readSigma Q (fun x : DiskPair => x.1.record o.a (tauCh o s x.1))
  mono' s₁ s₂ h12 := by
    have hR : 0 < o.R := hv.2.1
    have hz : 8 * o.R < o.z.im := hv.2.2.1
    have hz_pos : 0 < o.z.im := by linarith
    have hε := openingEps_pos hz_pos
    have hεπ := openingEps_lt_pi hz_pos
    let rec1 : DiskPair → _ := fun x => x.1.record o.a (tauCh o s₁ x.1)
    let rec2 : DiskPair → _ := fun x => x.1.record o.a (tauCh o s₂ x.1)
    -- Show `rec1` is `observed rec2`-measurable on `Ω_r := {x : DiskPair // Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i) ∧ x.1.W 0 = o.a.w}`!
    let Ωr := {x : DiskPair // Continuous x.1.W ∧ (∀ i, Continuous (x.1.V i)) ∧ x.1.W 0 = o.a.w}
    let m2 : MeasurableSpace Ωr := MeasurableSpace.comap (fun p : Ωr => rec2 p.1) inferInstance
    let F2 : Filtration ℝ≥0 m2 := Filtration.const ℝ≥0 m2 le_rfl
    let w2 : ℝ≥0 → Ωr → ℝ := fun u p => (rec2 p.1).2.1.1 u
    have hw2_c : ∀ p : Ωr, Continuous (w2 · p) := fun p => p.2.1.comp (continuous_const.min continuous_id)
    have hw2_a : StronglyAdapted F2 w2 := fun u =>
      (((measurable_pi_apply u).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).comp
        (comap_measurable _)).stronglyMeasurable
    have hclock2_m : ∀ u : ℝ≥0, Measurable[m2] fun p : Ωr => up o.z.im (openingEps o) o.pivot (rp w2 p) u := fun u => by
      have hm := measurable_ut (𝓗 := F2) (p := pO o) (a0 := fun _ => o.z.im) hw2_a hw2_c measurable_const hε hεπ u
      refine hm.congr fun p => ?_
      have hw0 : w2 0 p = o.a.w := by dsimp only [w2, rec2, Radial.record, Radial.past]; simp [p.2.2.2]
      unfold ut ChartProc.y0 pO; rw [hw0]; ring_nf; rfl
    have htau1_m : Measurable[m2] fun p : Ωr => tauCh o s₁ p.1.1 := by
      refine measurable_of_Iic fun t => ?_
      have heq : (fun p : Ωr => tauCh o s₁ p.1.1) ⁻¹' Iic t =
          {p : Ωr | (rec2 p.1).1 ≤ t} ∪ {p : Ωr | (s₁ : ℝ) ≤ up o.z.im (openingEps o) o.pivot (rp w2 p) t} := by
        ext p
        simp only [mem_preimage, mem_Iic, mem_union, mem_setOf_eq]
        have hw_eq : (fun u : ℝ => wSafe o p.1.1 u.toNNReal) = fun u => p.1.1.W u.toNNReal := funext fun u => by
          simp [wSafe, RadTransfer.Cont, p.2.1, p.2.2.1, p.2.2.2]
        have hT2_eq : (rec2 p.1).1 = tauCh o s₂ p.1.1 := rfl
        have hle12 : tauCh o s₁ p.1.1 ≤ tauCh o s₂ p.1.1 := tauCh_mono hz_pos h12 p.1.1
        have hw_orig : Continuous (fun u : ℝ => p.1.1.W u.toNNReal) := p.2.1.comp continuous_real_toNNReal
        have hw_p : Continuous (rp w2 p) := (hw2_c p).comp continuous_real_toNNReal
        have hT : 0 ≤ (timeM o p.1.1 : ℝ) := (timeM o p.1.1).2
        have huc := fun x hx => (hasDerivWithinAt_up (A0 := o.z.im) (y0 := o.pivot) hw_orig hε hεπ hT hx).continuousWithinAt
        have hum := (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw_orig hε hεπ hz_pos).mono Icc_subset_Ici_self
        have hcongr : ∀ u ≤ tauCh o s₂ p.1.1,
            up o.z.im (openingEps o) o.pivot (rp w2 p) u = clockM o p.1.1 u := fun u hu => by
          have h1 := (N21_1Pair.chart_parameters_congr (A := o.z.im) (y := o.pivot) hw_p hw_orig hε hεπ u.2
            (fun x hx => by
              show p.1.1.W (min (tauCh o s₂ p.1.1) x.toNNReal) = p.1.1.W x.toNNReal
              rw [min_eq_right ((Real.toNNReal_le_iff_le_coe.2 hx.2).trans hu)])).2.2.2.2 (right_mem_Icc.2 u.2)
          simpa only [clockM, hw_eq] using h1
        constructor
        · intro h1
          by_cases ht2 : tauCh o s₂ p.1.1 ≤ t
          · exact Or.inl ht2
          · push_neg at ht2; right
            rw [hcongr t ht2.le]
            have htT : t < timeM o p.1.1 := lt_of_lt_of_le ht2 (tauCh_le_timeM o s₂ p.1.1)
            have htIcc : (t : ℝ) ∈ Icc 0 (timeM o p.1.1 : ℝ) := ⟨t.2, (NNReal.coe_lt_coe.2 htT).le⟩
            have hinv_t : invClock (clockM o p.1.1) (timeM o p.1.1 : ℝ) (clockM o p.1.1 t) = t := by
              simpa only [clockM, hw_eq] using invClock_clock hT huc hum up_zero htIcc
            by_contra hgt; push_neg at hgt
            have hs1_le : (s₁ : ℝ) ≤ clockM o p.1.1 (timeM o p.1.1 : ℝ) := by
              have hle := hum.monotoneOn htIcc (right_mem_Icc.2 hT) (NNReal.coe_lt_coe.2 htT).le
              simpa only [clockM, hw_eq] using hgt.le.trans hle
            obtain ⟨hm1, hm2⟩ := invClock_spec hT huc up_zero ⟨s₁.2, by simpa only [clockM, hw_eq] using hs1_le⟩
            have htau_eq : (tauCh o s₁ p.1.1 : ℝ) = invClock (clockM o p.1.1) (timeM o p.1.1 : ℝ) s₁ := by
              unfold tauCh; rw [min_eq_right hm1.2, max_eq_right hm1.1, Real.coe_toNNReal _ hm1.1]
            have hle' : invClock (clockM o p.1.1) (timeM o p.1.1 : ℝ) s₁ ≤ t := by
              rw [← htau_eq]; exact NNReal.coe_le_coe.2 h1
            have := hum.monotoneOn hm1 htIcc hle'
            simpa only [clockM, hw_eq, hm2] using not_lt.2 this |>.elim (by linarith)
        · rintro (h2 | h2)
          · exact hle12.trans h2
          · by_cases ht2 : tauCh o s₂ p.1.1 ≤ t
            · exact hle12.trans ht2
            · push_neg at ht2
              rw [hcongr t ht2.le] at h2
              have htT : t < timeM o p.1.1 := lt_of_lt_of_le ht2 (tauCh_le_timeM o s₂ p.1.1)
              have htIcc : (t : ℝ) ∈ Icc 0 (timeM o p.1.1 : ℝ) := ⟨t.2, (NNReal.coe_lt_coe.2 htT).le⟩
              have hinv_t : invClock (clockM o p.1.1) (timeM o p.1.1 : ℝ) (clockM o p.1.1 t) = t := by
                simpa only [clockM, hw_eq] using invClock_clock hT huc hum up_zero htIcc
              have hst := (strictMono_invClock hT huc hum up_zero).monotone h2
              rw [show clockM o p.1.1 = up o.z.im (openingEps o) o.pivot (fun u => p.1.1.W u.toNNReal) from by
                funext x; simp [clockM, hw_eq]] at hinv_t hst ⊢
              rw [hinv_t] at hst
              unfold tauCh; rw [Real.toNNReal_le_iff_le_coe, max_le_iff]
              exact ⟨t.2, min_le_of_right_le (by simpa only [clockM, hw_eq] using hst)⟩
      rw [heq]
      exact (measurableSet_le (measurable_fst.comp (comap_measurable _)) measurable_const).union
        (measurableSet_le measurable_const (hclock2_m t))
    -- Hence `rec1 ∘ Subtype.val` is `m2`-measurable on `Ωr`!
    have hrec1_m : Measurable[m2] fun p : Ωr => rec1 p.1 := by
      have hm_W : Measurable[m2] fun p : Ωr => (rec1 p.1).2.1.1 := by
        refine measurable_pi_lambda _ fun u => ?_
        have heq : (fun p : Ωr => (rec1 p.1).2.1.1 u) = fun p : Ωr => w2 (min (tauCh o s₁ p.1.1) u) p := funext fun p => by
          dsimp only [w2, rec1, rec2, Radial.record, Radial.past]
          rw [min_eq_right ((min_le_left _ _).trans (tauCh_mono hz_pos h12 p.1.1))]
        rw [heq]
        exact (@measurable_uncurry_of_continuous_of_measurable _ _ _ _ m2 _ _ _ _ _ hw2_c
          (fun v => (hw2_a v).measurable)).comp ((htau1_m.min measurable_const).prodMk measurable_id)
      have hm_V : Measurable[m2] fun p : Ωr => (rec1 p.1).2.1.2.1 := by
        refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun u => ?_
        let v2 : ℝ≥0 → Ωr → ℝ := fun a p => (rec2 p.1).2.1.2.1 i a
        have hv2_c : ∀ p : Ωr, Continuous (v2 · p) := fun p => (p.2.2.1 i).comp (continuous_const.min continuous_id)
        have hv2_m : ∀ a : ℝ≥0, Measurable[m2] (v2 a) := fun a =>
          ((measurable_pi_apply a).comp ((measurable_pi_apply i).comp
            (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))))).comp (comap_measurable _)
        have heq : (fun p : Ωr => (rec1 p.1).2.1.2.1 i u) = fun p : Ωr => v2 (min (tauCh o s₁ p.1.1) u) p := funext fun p => by
          dsimp only [v2, rec1, rec2, Radial.record, Radial.past]
          rw [min_eq_right ((min_le_left _ _).trans (tauCh_mono hz_pos h12 p.1.1))]
        rw [heq]
        exact (@measurable_uncurry_of_continuous_of_measurable _ _ _ _ m2 _ _ _ _ _ hv2_c hv2_m).comp
          ((htau1_m.min measurable_const).prodMk measurable_id)
      have hm_life : Measurable[m2] fun p : Ωr => (rec1 p.1).2.1.2.2 := by
        have heq : (fun p : Ωr => (rec1 p.1).2.1.2.2) =
            fun p : Ωr => if (rec2 p.1).2.1.2.2 ≤ (tauCh o s₁ p.1.1 : ℝ≥0∞) then (rec2 p.1).2.1.2.2 else ⊤ := funext fun p => by
          dsimp only [rec1, rec2, Radial.record, Radial.past]
          have h12' := ENNReal.coe_le_coe.2 (tauCh_mono hz_pos h12 p.1.1)
          by_cases h : p.1.1.life ≤ (tauCh o s₂ p.1.1 : ℝ≥0∞)
          · rw [if_pos h]
          · rw [if_neg h, if_neg (fun h' => h (h'.trans h12')), if_neg (not_le.2 ENNReal.coe_lt_top)]
        rw [heq]
        exact Measurable.ite (measurableSet_le ((measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))).comp (comap_measurable _))
          (ENNReal.measurable_coe.comp htau1_m))
          ((measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))).comp (comap_measurable _))
          measurable_const
      have hm_cut : Measurable[m2] fun p : Ωr => (rec1 p.1).2.2 := by
        -- `atCut` is `(w, List.ofFn ...)` whose entries are evaluations of `(rec1 p.1).2.1.1` and `.2.1.2.1` at `tauCh o s₁`!
        let f_cut : ℝ × (o.a.Idx → ℝ) → CircleWord := fun z =>
          ⟨z.1, List.ofFn fun i : o.a.Idx => (z.2 i, o.a.ρ i, o.a.turns i)⟩
        have hf_cut : Measurable f_cut := by
          refine measurable_iff_comap_le.2 (MeasurableSpace.comap_le_iff_le_map.2 ?_)
          -- `CircleWord` has `observed (fun a => (a.w, a.data))`!
          have hm_w : Measurable (fun z : ℝ × (o.a.Idx → ℝ) => (f_cut z).w) := measurable_fst
          have hm_d : Measurable (fun z : ℝ × (o.a.Idx → ℝ) => (f_cut z).data) := by
            have h1 : ∀ l : List o.a.Idx, Measurable fun z : ℝ × (o.a.Idx → ℝ) =>
                l.map (fun i => (z.2 i, o.a.ρ i, o.a.turns i)) := by
              intro l; induction l with
              | nil => exact measurable_const
              | cons a t ih =>
                exact measurable_cons.comp (((((measurable_pi_apply a).comp measurable_snd).prodMk
                  measurable_const)).prodMk ih)
            simpa only [f_cut, ← List.map_finRange] using h1 (List.finRange o.a.data.length)
          exact Measurable.comap_le (hm_w.prodMk hm_d)
        have hcomp : (fun p : Ωr => (rec1 p.1).2.2) =
            f_cut ∘ fun p : Ωr => (w2 (tauCh o s₁ p.1.1) p, fun i : o.a.Idx => (rec2 p.1).2.1.2.1 i.val (tauCh o s₁ p.1.1)) := by
          funext p; dsimp only [f_cut, w2, rec1, rec2, Radial.record, Radial.atCut, Radial.past]
          have h12' := tauCh_mono hz_pos h12 p.1.1
          simp [min_eq_right h12']
        rw [hcomp]
        refine hf_cut.comp (((@measurable_uncurry_of_continuous_of_measurable _ _ _ _ m2 _ _ _ _ _ hw2_c
          (fun v => (hw2_a v).measurable)).comp (htau1_m.prodMk measurable_id)).prodMk
          (measurable_pi_lambda _ fun i => ?_))
        let v2 : ℝ≥0 → Ωr → ℝ := fun a p => (rec2 p.1).2.1.2.1 i.val a
        exact (@measurable_uncurry_of_continuous_of_measurable _ _ _ _ m2 _ _ _ _ _
          (fun p => (p.2.2.1 i.val).comp (continuous_const.min continuous_id))
          (fun a => ((measurable_pi_apply a).comp ((measurable_pi_apply i.val).comp
            (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))))).comp (comap_measurable _))).comp
          (htau1_m.prodMk measurable_id)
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
        (hDS.2.1.2.1.symm ▸ ae_radial_solves_all (μ := b / Real.sqrt q) hq hv.1)
      exact hEquiv.1.ae_eq (by filter_upwards [hJ] with x hx; exact eq_true ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1⟩)
        |>.mono fun _ h => of_eq_true h
    filter_upwards [hBae, hrad_Q] with x hxB hxr
    have h1 : (x ∈ B) = (rec1 x ∈ U) := by rw [← hUeq]; rfl
    have h2 : (rec1 x ∈ U) = (rec2 x ∈ V) := by
      let p : Ωr := ⟨x, hxr⟩
      have := congrArg (fun T => p ∈ T) hVeq
      exact this.symm
    exact hxB.trans (h1.trans h2)
  le' _ := MeasurableSpace.generateFrom_le fun _ h => h.1

theorem adapted_drvM_chordalFiltration {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    {J Q : Measure DiskPair} (hDS : DiskSurvival q b C o.a J) (hEquiv : Equivalent Q J) :
    StronglyAdapted (chordalFiltration hq hv hDS hEquiv) (fun s (x : DiskPair) => drvM o x.1 s) := by
  intro s
  have hR : 0 < o.R := hv.2.1
  have hz : 8 * o.R < o.z.im := hv.2.2.1
  have hz_pos : 0 < o.z.im := by linarith
  have hε := openingEps_pos hz_pos
  have hεπ := openingEps_lt_pi hz_pos
  -- Show `fun x => drvM o x.1 s` is `readSigma Q (rec at tauCh o s)`-measurable!
  let rec := fun x : DiskPair => x.1.record o.a (tauCh o s x.1)
  have hm_amb : Measurable fun x : DiskPair => drvM o x.1 s := by
    let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Radial) := Filtration.const ℝ≥0 _ le_rfl
    have hwm : StronglyAdapted F (fun t r => wSafe o r t) := fun t => (measurable_wSafe o t).stronglyMeasurable
    have hpair := (tauCh o s).prodMk id
    have hA := (measurable_uncurry_of_continuous_of_measurable (continuous_At (p := pO o) (a0 := fun _ => o.z.im)
        (continuous_wSafe o) hε hεπ)
      (fun t => measurable_At hwm (continuous_wSafe o) measurable_const hε hεπ t)).comp
      ((measurable_tauCh hz_pos s).prodMk measurable_id)
    have hZ := (measurable_uncurry_of_continuous_of_measurable (continuous_Zt (p := pO o)
        (continuous_wSafe o) hε hεπ)
      (fun t => measurable_Zt hwm (continuous_wSafe o) hε hεπ t)).comp
      ((measurable_tauCh hz_pos s).prodMk measurable_id)
    have hC := (measurable_uncurry_of_continuous_of_measurable (continuous_Ct (p := pO o) (a0 := fun _ => o.z.im)
        (continuous_wSafe o) hε hεπ)
      (fun t => measurable_Ct hwm (continuous_wSafe o) measurable_const hε hεπ t)).comp
      ((measurable_tauCh hz_pos s).prodMk measurable_id)
    have heq : (fun r : Radial => drvM o r s) = fun r =>
        At (pO o) (fun _ => o.z.im) (fun t r' => wSafe o r' t) (tauCh o s r) r *
        Zt (pO o) (fun t r' => wSafe o r' t) (tauCh o s r) r +
        Ct (pO o) (fun _ => o.z.im) (fun t r' => wSafe o r' t) (tauCh o s r) r := funext fun r => by
      unfold drvM chD At Zt Ct tauCh
      rw [y0_pO_wSafe, Real.coe_toNNReal _ (le_max_left _ _)]; rfl
    exact (heq ▸ (hA.mul hZ).add hC).comp measurable_fst
  refine Measurable.stronglyMeasurable ?_
  intro A hA
  refine MeasurableSpace.measurableSet_generateFrom ⟨hm_amb hA, ?_⟩
  -- On `Ωr`, `drvM o x.1 s` equals `At (w_rec) (rec x).1 * Zt (w_rec) (rec x).1 + Ct (w_rec) (rec x).1` (measurable in `rec x`)!
  let Ωr := {x : DiskPair // Continuous x.1.W ∧ (∀ i, Continuous (x.1.V i)) ∧ x.1.W 0 = o.a.w}
  let mr : MeasurableSpace Ωr := MeasurableSpace.comap (fun p : Ωr => rec p.1) inferInstance
  let Fr : Filtration ℝ≥0 mr := Filtration.const ℝ≥0 mr le_rfl
  let wr : ℝ≥0 → Ωr → ℝ := fun u p => (rec p.1).2.1.1 u
  have hwr_c : ∀ p : Ωr, Continuous (wr · p) := fun p => p.2.1.comp (continuous_const.min continuous_id)
  have hwr_a : StronglyAdapted Fr wr := fun u =>
    (((measurable_pi_apply u).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).comp
      (comap_measurable _)).stronglyMeasurable
  have ht_m : Measurable[mr] fun p : Ωr => (rec p.1).1 := measurable_fst.comp (comap_measurable _)
  have hAr := (@measurable_uncurry_of_continuous_of_measurable _ _ _ _ mr _ _ _ _ _
      (continuous_At (p := pO o) (a0 := fun _ => o.z.im) hwr_c hε hεπ)
      (fun u => measurable_At (𝓗 := Fr) hwr_a hwr_c measurable_const hε hεπ u)).comp (ht_m.prodMk measurable_id)
  have hZr := (@measurable_uncurry_of_continuous_of_measurable _ _ _ _ mr _ _ _ _ _
      (continuous_Zt (p := pO o) hwr_c hε hεπ)
      (fun u => measurable_Zt (𝓗 := Fr) hwr_a hwr_c hε hεπ u)).comp (ht_m.prodMk measurable_id)
  have hCr := (@measurable_uncurry_of_continuous_of_measurable _ _ _ _ mr _ _ _ _ _
      (continuous_Ct (p := pO o) (a0 := fun _ => o.z.im) hwr_c hε hεπ)
      (fun u => measurable_Ct (𝓗 := Fr) hwr_a hwr_c measurable_const hε hεπ u)).comp (ht_m.prodMk measurable_id)
  have hdrv_r : Measurable[mr] fun p : Ωr => drvM o p.1.1 s := by
    refine ((hAr.mul hZr).add hCr).congr fun p => ?_
    have hhw : (fun u : ℝ => wSafe o p.1.1 u.toNNReal) = fun u => p.1.1.W u.toNNReal := funext fun u => by
      simp [wSafe, RadTransfer.Cont, p.2.1, p.2.2.1, p.2.2.2]
    have hpar := N21_1Pair.chart_parameters_congr (A := o.z.im) (y := o.pivot)
      ((hwr_c p).comp continuous_real_toNNReal) (p.2.1.comp continuous_real_toNNReal) hε hεπ (tauCh o s p.1.1).2
      (fun u hu => by
        show p.1.1.W (min (tauCh o s p.1.1) u.toNNReal) = p.1.1.W u.toNNReal
        rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hu.2)])
    have hw0 : wr 0 p = o.a.w := by dsimp only [wr, rec, Radial.record, Radial.past]; simp [p.2.2.2]
    have hy0 : ChartProc.y0 (pO o) wr p = o.pivot := by unfold ChartProc.y0 pO; rw [hw0]; ring
    unfold drvM chD At Zt Ct
    have ht_eq : max 0 (min (timeM o p.1.1 : ℝ) (invClock (clockM o p.1.1) (timeM o p.1.1 : ℝ) s)) =
        (tauCh o s p.1.1 : ℝ) := by
      unfold tauCh; rw [Real.coe_toNNReal _ (le_max_left _ _)]
    change Ap o.z.im (openingEps o) (ChartProc.y0 (pO o) wr p) (rp wr p) (tauCh o s p.1.1) *
        Zp (openingEps o) (ChartProc.y0 (pO o) wr p) (rp wr p) (tauCh o s p.1.1) +
        Cp o.z.im (openingEps o) (ChartProc.y0 (pO o) wr p) (rp wr p) (tauCh o s p.1.1) = _
    rw [hy0, ht_eq, hpar.2.1 (right_mem_Icc.2 _), hpar.2.2.1 (right_mem_Icc.2 _), hpar.2.2.2.1 (right_mem_Icc.2 _), hhw]
  obtain ⟨V, hVm, hVeq⟩ := hdrv_r hA
  refine ⟨rec ⁻¹' V, ⟨V, hVm, rfl⟩, ?_⟩
  have hrad_Q : ∀ᵐ x ∂Q, Continuous x.1.W ∧ (∀ i, Continuous (x.1.V i)) ∧ x.1.W 0 = o.a.w := by
    haveI : IsProbabilityMeasure J := hDS.1
    have hJ := ae_of_ae_map measurable_fst.aemeasurable
      (hDS.2.1.2.1.symm ▸ ae_radial_solves_all (μ := b / Real.sqrt q) hq hv.1)
    exact hEquiv.1.ae_eq (by filter_upwards [hJ] with x hx; exact eq_true ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1⟩)
      |>.mono fun _ h => of_eq_true h
  filter_upwards [hrad_Q] with x hxr
  let p : Ωr := ⟨x, hxr⟩
  have := congrArg (fun T => p ∈ T) hVeq
  exact this.symm

theorem adapted_VLm_chordalFiltration {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    {J Q : Measure DiskPair} (hDS : DiskSurvival q b C o.a J) (hEquiv : Equivalent Q J)
    (j : Fin o.word.left.length) :
    StronglyAdapted (chordalFiltration hq hv hDS hEquiv) (fun s (x : DiskPair) => VLm o j s x.1) := by
  have hz_pos : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  have hWa := adapted_drvM_chordalFiltration hq hv hDS hEquiv
  intro s
  have h1 := InteractingSLE.WangWu.stronglyAdapted_geomL (xL := o.word.xL)
    (fun x => (continuous_drvM hz_pos x.1).comp NNReal.continuous_coe)
    (fun x => drvM_zero hz_pos x.1) hWa j s
  exact h1

theorem adapted_VRm_chordalFiltration {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    {J Q : Measure DiskPair} (hDS : DiskSurvival q b C o.a J) (hEquiv : Equivalent Q J)
    (j : Fin o.word.right.length) :
    StronglyAdapted (chordalFiltration hq hv hDS hEquiv) (fun s (x : DiskPair) => VRm o j s x.1) := by
  have hz_pos : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  have hWa := adapted_drvM_chordalFiltration hq hv hDS hEquiv
  intro s
  exact InteractingSLE.WangWu.stronglyAdapted_geomR (xR := o.word.xR)
    (fun x => (continuous_drvM hz_pos x.1).comp NNReal.continuous_coe)
    (fun x => drvM_zero hz_pos x.1) hWa j s

theorem isStoppingTime_stopCap {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    {J Q : Measure DiskPair} (hDS : DiskSurvival q b C o.a J) (hEquiv : Equivalent Q J) :
    IsStoppingTime (chordalFiltration hq hv hDS hEquiv) (fun x : DiskPair => (stopCap o x.1 : WithTop ℝ≥0)) := by
  intro s
  have hR : 0 < o.R := hv.2.1
  have hz : 8 * o.R < o.z.im := hv.2.2.1
  have hz_pos : 0 < o.z.im := by linarith
  have hε := openingEps_pos hz_pos
  have hεπ := openingEps_lt_pi hz_pos
  have hm_set : MeasurableSet {x : DiskPair | (stopCap o x.1 : WithTop ℝ≥0) ≤ s} :=
    measurableSet_le (WithTop.measurable_coe.comp ((measurable_stopCap hz_pos).comp measurable_fst)) measurable_const
  refine MeasurableSpace.measurableSet_generateFrom ⟨hm_set, ?_⟩
  -- On the `Q`-a.e. regular event, `stopCap o x.1 ≤ s ↔ o.R ≤ ‖o.inv (tipM (tauCh o s x.1) (rec x).2.1.1)‖`!
  -- Even simpler: `stopCap o x.1 ≤ s ↔ ∀ n, ∃ q' : ℚ, 0 ≤ q' ∧ q' ≤ (rec x).1 ∧ o.R - 1/(n+1) < ‖o.inv (tipM q' (rec x).2.1.1)‖`!
  let rec := fun x : DiskPair => x.1.record o.a (tauCh o s x.1)
  let B : Set DiskPair :=
    ⋂ n : ℕ, ⋃ q' : ℚ,
      {x : DiskPair | 0 ≤ q' ∧ (q' : ℝ) ≤ ((rec x).1 : ℝ) ∧
        o.R - 1 / ((n : ℝ) + 1) < ‖o.inv (N20_1T.tipM (q' : ℝ).toNNReal (rec x).2.1.1)‖}
  have hB_m : MeasurableSet[observed rec] B := by
    have hrec_m : Measurable[observed rec] rec := comap_measurable _
    have hinv_m : Measurable o.inv := by
      unfold Opening.inv
      exact ((measurable_id.mul measurable_const).sub measurable_const).div (measurable_id.sub measurable_const)
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q' => ?_
    refine (MeasurableSet.const _).inter
      ((measurableSet_le measurable_const (NNReal.measurable_coe.comp (measurable_fst.comp hrec_m))).inter
        (measurableSet_lt measurable_const ((hinv_m.comp (N20_1T.measurable_tipM (q' : ℝ).toNNReal)).norm.comp
          (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp hrec_m))))))
  refine ⟨B, hB_m, ?_⟩
  have hrad_Q : ∀ᵐ x ∂Q, x.1.life = ⊤ ∧ x.1.valid ∧ Continuous x.1.W ∧ (∀ i, Continuous (x.1.V i)) ∧ x.1.W 0 = o.a.w := by
    haveI : IsProbabilityMeasure J := hDS.1
    have hJ := ae_of_ae_map measurable_fst.aemeasurable
      (hDS.2.1.2.1.symm ▸ ae_radial_solves_all (μ := b / Real.sqrt q) hq hv.1)
    exact hEquiv.1.ae_eq (by
      filter_upwards [hDS.2.2.1, hJ] with x hl hs
      exact eq_true ⟨hl, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩) |>.mono fun _ h => of_eq_true h
  filter_upwards [hrad_Q] with x ⟨hlife, hval, hWc, hVc, hW0⟩
  have hw_eq : (fun u : ℝ => wSafe o x.1 u.toNNReal) = fun u => x.1.W u.toNNReal := funext fun u => by
    simp [wSafe, RadTransfer.Cont, hWc, hVc, hW0]
  have htm : timeM o x.1 = o.time x.1 := timeM_eq hR hz hval hlife hWc hW0
  have hhw : Continuous (fun u : ℝ => x.1.W u.toNNReal) := hWc.comp continuous_real_toNNReal
  have hT : 0 ≤ (o.time x.1 : ℝ) := (o.time x.1).2
  have huc := fun u hu => (hasDerivWithinAt_up (A0 := o.z.im) (y0 := o.pivot) hhw hε hεπ hT hu).continuousWithinAt
  have hum := (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hhw hε hεπ hz_pos).mono Icc_subset_Ici_self
  have hstop_iff : (stopCap o x.1 : WithTop ℝ≥0) ≤ s ↔ tauCh o s x.1 = o.time x.1 := by
    rw [WithTop.coe_le_coe]
    unfold stopCap tauCh
    rw [htm, show clockM o x.1 (o.time x.1 : ℝ) = up o.z.im (openingEps o) o.pivot (fun u => x.1.W u.toNNReal) (o.time x.1) from by
      simp [clockM, hw_eq]]
    have hu_nn : 0 ≤ up o.z.im (openingEps o) o.pivot (fun u => x.1.W u.toNNReal) (o.time x.1) :=
      up_nonneg hhw hε hεπ hz_pos hT
    rw [Real.toNNReal_le_iff_le_coe]
    constructor
    · intro hle
      have hinv : invClock (clockM o x.1) (o.time x.1 : ℝ) (s : ℝ) = (o.time x.1 : ℝ) := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [← heq]; simpa only [clockM, hw_eq] using invClock_clock hT huc hum up_zero (right_mem_Icc.2 hT)
        · have hnot0 : ¬ (s : ℝ) < 0 := not_lt.2 s.2
          have hnotle : ¬ (s : ℝ) ≤ clockM o x.1 (o.time x.1 : ℝ) := by simpa only [clockM, hw_eq] using not_le.2 hlt
          simp [invClock, hnot0, hnotle]
      rw [hinv, min_self, max_eq_right hT, Real.toNNReal_coe]
    · intro heq
      by_contra hlt; push_neg at hlt
      obtain ⟨h1, h2⟩ := invClock_spec hT huc up_zero ⟨s.2, hlt.le⟩
      have hlt_T : invClock (up o.z.im (openingEps o) o.pivot (fun u => x.1.W u.toNNReal)) (o.time x.1 : ℝ) s < o.time x.1 := by
        by_contra hge; push_neg at hge
        have heq_t : invClock (up o.z.im (openingEps o) o.pivot (fun u => x.1.W u.toNNReal)) (o.time x.1 : ℝ) s = o.time x.1 :=
          le_antisymm h1.2 hge
        rw [heq_t] at h2; linarith
      have htau_eq : (tauCh o s x.1 : ℝ) = invClock (clockM o x.1) (o.time x.1 : ℝ) s := by
        unfold tauCh; rw [htm]
        have h1' : invClock (clockM o x.1) (o.time x.1 : ℝ) s ∈ Icc 0 (o.time x.1 : ℝ) := by simpa only [clockM, hw_eq] using h1
        rw [min_eq_right h1'.2, max_eq_right h1'.1, Real.coe_toNNReal _ h1'.1]
      have := congrArg NNReal.toReal heq
      rw [htau_eq] at this
      simpa only [clockM, hw_eq] using lt_irrefl (o.time x.1 : ℝ) (this ▸ hlt_T)
  -- Match `tauCh o s x.1 = o.time x.1 ↔ x ∈ B` (identical to `hB₁_ae` in `recordStop_tauCh`!)
  simp only [eq_iff_iff, mem_setOf_eq, hstop_iff, B, mem_iInter, mem_iUnion]
  have htip_eq : ∀ q' : ℚ, 0 ≤ q' → (q' : ℝ) ≤ (tauCh o s x.1 : ℝ) →
      N20_1T.tipM (q' : ℝ).toNNReal (rec x).2.1.1 = x.1.tip (q' : ℝ).toNNReal := fun q' hq0 hqt => by
    have hqt' : (q' : ℝ).toNNReal ≤ tauCh o s x.1 := Real.toNNReal_le_iff_le_coe.2 hqt
    have heq_on : ∀ u ∈ Icc (0 : ℝ) ((q' : ℝ).toNNReal : ℝ), (rec x).2.1.1 u.toNNReal = x.1.W u.toNNReal := fun u hu => by
      show x.1.W (min (tauCh o s x.1) u.toNNReal) = x.1.W u.toNNReal
      rw [min_eq_right ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans hqt')]
    have hsol_iff : ∀ z y, DiskSol (rec x).2.1.1 (q' : ℝ).toNNReal z y ↔ DiskSol x.1.W (q' : ℝ).toNNReal z y := fun z y => by
      unfold DiskSol; constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun u hu => ?_⟩
      · simpa only [heq_on u hu] using h3 u hu
      · simpa only [← heq_on u hu] using h3 u hu
    have hW_p : Continuous (rec x).2.1.1 := hWc.comp (continuous_const.min continuous_id)
    have hval_p : diskGenerated (rec x).2.1.1 (q' : ℝ).toNNReal := by
      have horig := hval.2 (q' : ℝ).toNNReal (by rw [hlife]; exact ENNReal.coe_lt_top)
      have hdom : radialDomain (rec x).2.1.1 (q' : ℝ).toNNReal = radialDomain x.1.W (q' : ℝ).toNNReal := by
        ext z; exact exists_congr fun y => hsol_iff z y
      have hmap : radialMap (rec x).2.1.1 (q' : ℝ).toNNReal = radialMap x.1.W (q' : ℝ).toNNReal := by
        funext z; unfold radialMap; simp only [hsol_iff]
      have hinv : radialInv (rec x).2.1.1 (q' : ℝ).toNNReal = radialInv x.1.W (q' : ℝ).toNNReal := by
        funext v; unfold radialInv; simp only [hdom, hmap]
      have htip_f : ∀ u ≤ (q' : ℝ).toNNReal, radialTip (rec x).2.1.1 u = radialTip x.1.W u := fun u hu => by
        have hs_u : ∀ z y, DiskSol (rec x).2.1.1 u z y ↔ DiskSol x.1.W u z y := fun z y => by
          unfold DiskSol; constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun v hv => ?_⟩
          · simpa only [heq_on v ⟨hv.1, hv.2.trans (NNReal.coe_le_coe.2 hu)⟩] using h3 v hv
          · simpa only [← heq_on v ⟨hv.1, hv.2.trans (NNReal.coe_le_coe.2 hu)⟩] using h3 v hv
        unfold radialTip radialInv radialDomain radialMap
        simp only [hs_u, show (rec x).2.1.1 u = x.1.W u from by
          show x.1.W (min (tauCh o s x.1) u) = x.1.W u; rw [min_eq_right (hu.trans hqt')]]
      unfold diskGenerated; rw [hinv, hmap, hdom]
      refine ⟨horig.1, horig.2.1, horig.2.2.1, horig.2.2.2.1, horig.2.2.2.2.1, ?_⟩
      rw [horig.2.2.2.2.2]; congr 2; ext z; simp only [mem_image, mem_Icc]
      exact exists_congr fun u => and_congr_right fun hu => by rw [htip_f u hu.2]
    rw [N20_1T.tipM_eq hW_p hval_p]
    unfold radialTip radialInv radialDomain radialMap Radial.tip
    simp only [hsol_iff, show (rec x).2.1.1 (q' : ℝ).toNNReal = x.1.W (q' : ℝ).toNNReal from by
      show x.1.W (min (tauCh o s x.1) (q' : ℝ).toNNReal) = x.1.W (q' : ℝ).toNNReal; rw [min_eq_right hqt']]
  have hexit := opening_exit_norm hR hz hval hlife hWc hW0
  have htau_le : tauCh o s x.1 ≤ o.time x.1 := htm ▸ tauCh_le_timeM o s x.1
  constructor
  · intro heq n
    have htm_def := timeM_eq hR hz hval hlife hWc hW0
    -- Use density of rationals below `o.time x.1` and continuity of `‖o.inv (x.1.tip u)‖`
    have hpos_t : 0 < o.time x.1 := by
      by_contra h0; push_neg at h0
      have h0' : o.time x.1 = 0 := le_antisymm h0 (bot_le)
      have h1 := hexit.1; rw [h0'] at h1
      have hgen := hval.2 0 (by simp [hlife])
      have hinv0_D : ∀ z ∈ D, x.1.inv 0 z = z := fun z hzD => by
        have hsol : DiskSol x.1.W 0 z (fun _ => z) :=
          ⟨rfl, fun _ _ => hzD, fun v hv => by have := le_antisymm hv.2 hv.1; subst this; simp [Icc_self]⟩
        have hg0 : x.1.g 0 z = z := (Classical.epsilon_spec (p := DiskSol x.1.W 0 z) ⟨_, hsol⟩).1
        rw [← hg0]; exact (RadGen.invOn_radial (hWc.comp continuous_real_toNNReal).continuousOn).2 ⟨_, hsol⟩
      have htip0 : x.1.tip 0 = cis o.a.w := by
        have h1' : Tendsto (x.1.inv 0) (𝓝[D] (cis (x.1.W 0))) (𝓝 (cis (x.1.W 0))) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
            (Eventually.mono self_mem_nhdsWithin fun z hzD => (hinv0_D z hzD).symm)
        have h2' : Tendsto (x.1.inv 0) (𝓝[D] (cis (x.1.W 0))) (𝓝 (x.1.inv 0 (cis (x.1.W 0)))) :=
          (hgen.1 _ (by rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_cis])).tendsto.mono_left
            (nhdsWithin_mono _ subset_closure)
        haveI : (𝓝[D] (cis (x.1.W 0))).NeBot := by
          rw [mem_closure_iff_nhdsWithin_neBot, D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_cis]
        simpa [Radial.tip, radialTip, hW0] using tendsto_nhds_unique h2' h1'
      have hinv_zero : o.inv (x.1.tip 0) = 0 := by
        rw [htip0]; unfold Opening.inv Opening.poleImage
        have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
        have hne_p : cis o.a.w - cis o.a.w * star o.z / o.z ≠ 0 := by
          intro h; have h1' : o.z = star o.z := by
            have h2' : cis o.a.w * (o.z - star o.z) = 0 := by
              have := congrArg (· * o.z) h; field_simp [hz0] at this; linear_combination this
            rcases mul_eq_zero.1 h2' with hc | hs
            · exact absurd hc (Complex.exp_ne_zero _)
            · exact sub_eq_zero.1 hs
          have := congrArg Complex.im h1'; simp at this; linarith
        field_simp [hz0, hne_p]; ring
      rw [hinv_zero, norm_zero] at h1; linarith
    -- `r.tip (o.time x.1) ≠ o.poleImage` since `‖o.inv (r.tip (o.time x.1))‖ = o.R > 0` while `o.inv o.poleImage = 0`!
    have hne_end : x.1.tip (o.time x.1) ≠ o.poleImage := fun hp => by
      have h0 : o.inv o.poleImage = 0 := by unfold Opening.inv; simp
      rw [hp, h0, norm_zero] at hexit; linarith [hexit.1]
    have hinv_c : ContinuousAt o.inv (x.1.tip (o.time x.1)) := by
      unfold Opening.inv
      exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hne_end)
    have hc_at : ContinuousWithinAt (fun u : ℝ≥0 => ‖o.inv (x.1.tip u)‖) (Icc 0 (o.time x.1)) (o.time x.1) :=
      (hinv_c.norm.comp_continuousWithinAt ((hval.1 (o.time x.1) (by rw [hlife]; exact ENNReal.coe_lt_top)).mono
        fun u _ => by rw [hlife]; exact ENNReal.coe_lt_top))
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhdsWithin_iff.1
      (hc_at.tendsto.eventually (Ioi_mem_nhds (by rw [hexit.1]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])))
    obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn (show max 0 ((o.time x.1 : ℝ) - δ) < (o.time x.1 : ℝ) from
      max_lt (NNReal.coe_pos.2 hpos_t) (by linarith))
    have hq'0 : 0 ≤ q' := by exact_mod_cast (le_max_left 0 ((o.time x.1 : ℝ) - δ)).trans_lt hq'1 |>.le
    refine ⟨q', hq'0, by change (q' : ℝ) ≤ (tauCh o s x.1 : ℝ); rw [heq]; exact hq'2.le, ?_⟩
    rw [htip_eq q' hq'0 (by rw [heq]; exact hq'2.le)]
    have hdist : dist (q' : ℝ).toNNReal (o.time x.1) < δ := by
      rw [NNReal.dist_eq, Real.coe_toNNReal _ (by exact_mod_cast hq'0), abs_of_neg (by linarith)]
      linarith [(le_max_right 0 ((o.time x.1 : ℝ) - δ)).trans_lt hq'1]
    exact hδb hdist ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hq'2.le⟩
  · intro hall
    refine le_antisymm htau_le ?_
    by_contra hlt; push_neg at hlt
    -- `sup_{u ∈ [0, tauCh o s x.1]} ‖o.inv (x.1.tip u)‖ < o.R` by compactness!
    have hne_all : ∀ u ∈ Icc 0 (tauCh o s x.1), x.1.tip u ≠ o.poleImage := fun u hu hp => by
      have h0 : o.inv o.poleImage = 0 := by unfold Opening.inv; simp
      -- Wait: `x.1.tip u` never hits `o.poleImage` on `[0, tauCh o s x.1]` since `tauCh o s x.1 < o.time x.1` and `‖o.inv (x.1.tip v)‖ < o.R` for all `v < o.time x.1`!
      have htip_c : ContinuousOn x.1.tip (Icc 0 (tauCh o s x.1)) :=
        hval.1.mono fun v _ => by rw [hlife]; exact ENNReal.coe_lt_top
      let Bad : Set ℝ≥0 := {v ∈ Icc 0 (tauCh o s x.1) | x.1.tip v = o.poleImage}
      have hBad_cl : IsClosed Bad := isClosed_Icc.inter (htip_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      let u₀ := sInf Bad
      have hu₀_mem : u₀ ∈ Bad := hBad_cl.csInf_mem ⟨u, hu, hp⟩ (OrderBot.bddBelow _)
      have hu₀_pos : 0 < u₀ := by
        by_contra h0'; push_neg at h0'
        have h0'' : u₀ = 0 := le_antisymm h0' (bot_le)
        have hgen := hval.2 0 (by simp [hlife])
        have hinv0_D : ∀ z ∈ D, x.1.inv 0 z = z := fun z hzD => by
          have hsol : DiskSol x.1.W 0 z (fun _ => z) :=
            ⟨rfl, fun _ _ => hzD, fun v hv => by have := le_antisymm hv.2 hv.1; subst this; simp [Icc_self]⟩
          have hg0 : x.1.g 0 z = z := (Classical.epsilon_spec (p := DiskSol x.1.W 0 z) ⟨_, hsol⟩).1
          rw [← hg0]; exact (RadGen.invOn_radial (hWc.comp continuous_real_toNNReal).continuousOn).2 ⟨_, hsol⟩
        have htip0 : x.1.tip 0 = cis o.a.w := by
          have h1' : Tendsto (x.1.inv 0) (𝓝[D] (cis (x.1.W 0))) (𝓝 (cis (x.1.W 0))) :=
            (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
              (Eventually.mono self_mem_nhdsWithin fun z hzD => (hinv0_D z hzD).symm)
          have h2' : Tendsto (x.1.inv 0) (𝓝[D] (cis (x.1.W 0))) (𝓝 (x.1.inv 0 (cis (x.1.W 0)))) :=
            (hgen.1 _ (by rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_cis])).tendsto.mono_left
              (nhdsWithin_mono _ subset_closure)
          haveI : (𝓝[D] (cis (x.1.W 0))).NeBot := by
            rw [mem_closure_iff_nhdsWithin_neBot, D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_cis]
          simpa [Radial.tip, radialTip, hW0] using tendsto_nhds_unique h2' h1'
        have h1' := hu₀_mem.2; rw [h0'', htip0] at h1'; unfold Opening.poleImage at h1'
        have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
        have h2' : o.z = star o.z := by
          have := congrArg (· * o.z) h1'; field_simp [hz0] at this
          exact mul_left_cancel₀ (Complex.exp_ne_zero _) (by linear_combination this)
        have := congrArg Complex.im h2'; simp at this; linarith
      have hnum_ne : o.poleImage * star o.z - o.poleImage * o.z ≠ 0 := by
        rw [show o.poleImage * star o.z - o.poleImage * o.z = o.poleImage * (star o.z - o.z) by ring]
        have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
        refine mul_ne_zero (by unfold Opening.poleImage; exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) hz0) ?_
        intro h; have := congrArg Complex.im h; simp at this; linarith
      have hlim_tip : Tendsto x.1.tip (𝓝[<] u₀) (𝓝 o.poleImage) := by
        rw [← hu₀_mem.2]
        exact (htip_c u₀ hu₀_mem.1).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2
          (mem_of_superset (Ioo_mem_nhdsLT hu₀_pos) fun v hv => ⟨hv.1.le, hv.2.le.trans hu₀_mem.1.2⟩)))
      have hnum_pos : 0 < ‖o.poleImage * star o.z - o.poleImage * o.z‖ := norm_pos_iff.2 hnum_ne
      have hev1 := (((hlim_tip.mul tendsto_const_nhds).sub tendsto_const_nhds).norm).eventually (Ioi_mem_nhds (half_pos hnum_pos))
      have hev2 := (by simpa using (hlim_tip.sub tendsto_const_nhds).norm : Tendsto (fun v => ‖x.1.tip v - o.poleImage‖) (𝓝[<] u₀) (𝓝 0)).eventually
        (Iio_mem_nhds (by positivity : 0 < ‖o.poleImage * star o.z - o.poleImage * o.z‖ / (4 * o.R)))
      haveI : (𝓝[<] u₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu₀_pos⟩
      obtain ⟨v, hvlt, hv1, hv2⟩ := ((self_mem_nhdsWithin.and hev1).and hev2).exists
      have hv_ne : x.1.tip v ≠ o.poleImage := fun h => not_lt_of_ge (csInf_le (OrderBot.bddBelow _)
        ⟨⟨bot_le, hvlt.1.le.trans hu₀_mem.1.2⟩, h⟩) hvlt.1
      have hbig : o.R < ‖o.inv (x.1.tip v)‖ := by
        unfold Opening.inv; rw [norm_div, lt_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hv_ne))]
        have := mul_lt_mul_of_pos_left hv2 hR
        have hsimp : o.R * (‖o.poleImage * star o.z - o.poleImage * o.z‖ / (4 * o.R)) =
            ‖o.poleImage * star o.z - o.poleImage * o.z‖ / 4 := by field_simp [hR.ne']
        linarith
      linarith [hexit.2 v ((hvlt.1.trans_le hu₀_mem.1.2).trans_lt hlt)]
    have hcont_norm : ContinuousOn (fun u : ℝ≥0 => ‖o.inv (x.1.tip u)‖) (Icc 0 (tauCh o s x.1)) :=
      (ContinuousOn.comp (fun v ⟨u, hu, huv⟩ => by
        subst huv; unfold Opening.inv
        exact (((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
          (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 (hne_all u hu))).continuousWithinAt)
        (hval.1.mono fun v _ => by rw [hlife]; exact ENNReal.coe_lt_top) (mapsTo_image _ _)).norm
    obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 (bot_le)⟩ hcont_norm
    have hlt_R : ‖o.inv (x.1.tip u₀)‖ < o.R := hexit.2 u₀ (hu₀.2.trans_lt hlt)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt_R)
    obtain ⟨q', hq'0, hq'le, hq'gt⟩ := hall n
    rw [htip_eq q' hq'0 hq'le] at hq'gt
    have hle_max := hmax ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hq'le⟩
    linarith

/-! ### Normalized radial bump `harmBumpH` and closed `Q`-martingale of `couplingMean` -/

/-- Normalized smooth radial bump supported in `closedBall z δ ⊆ H`. -/
def harmBumpH (z : ℂ) {δ : ℝ} (hδ : 0 < δ) (hsub : Metric.closedBall z δ ⊆ QuantumZipper.H) : HTest :=
  let c : ℝ := (∫ w, rbump z δ w)⁻¹
  ⟨fun w => c * rbump z δ w,
   contDiff_const.mul (contDiff_rbump z δ),
   (hasCompactSupport_rbump hδ).mul_left,
   (tsupport_mul_subset_right _ _).trans ((tsupport_rbump_subset hδ).trans hsub)⟩

theorem integral_rbump_pos (z : ℂ) {δ : ℝ} (hδ : 0 < δ) : 0 < ∫ w, rbump z δ w := by
  have hcont : Continuous (rbump z δ) := (contDiff_rbump z δ).continuous
  have hint : Integrable (rbump z δ) volume := hcont.integrable_of_hasCompactSupport (hasCompactSupport_rbump hδ)
  have hnn : ∀ w, 0 ≤ rbump z δ w := fun w => Real.smoothTransition.nonneg _
  have hpos_z : 0 < rbump z δ z := by
    unfold rbump; simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, sub_zero]
    rw [Real.smoothTransition.one_of_one_le le_rfl]; exact zero_lt_one
  exact (integral_pos_iff_support_of_nonneg hnn hint).2
    (IsOpen.measure_pos volume (isOpen_ne_fun hcont continuous_const) ⟨z, hpos_z.ne'⟩)

theorem integral_mul_harmBumpH_eq {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℝ} (hu : Harmonic U u)
    {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hsubH : Metric.closedBall z δ ⊆ QuantumZipper.H)
    (hsubU : Metric.closedBall z δ ⊆ U) :
    ∫ w, u w * harmBumpH z hδ hsubH w = u z := by
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_one, hχ_supp⟩ := InteractingSLE.GFF.exists_cutoff (isCompact_closedBall z δ) hU hsubU
  let u_ext : ℂ → ℝ := fun w => χ w * u w
  have hu_ext_c : Continuous u_ext := by
    rw [continuous_iff_continuousAt]; intro w
    by_cases hwU : w ∈ U
    · exact hχ_cd.continuous.continuousAt.mul (hu w hwU).1.continuousAt
    · exact continuousAt_const.congr (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm => hwU (hχ_supp hm))
        fun y hy => by simp [u_ext, hy])
  have heq_int : ∫ w, u w * harmBumpH z hδ hsubH w = ∫ w, u_ext w * harmBumpH z hδ hsubH w := by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ Metric.closedBall z δ
    · simp [u_ext, hχ_one hw]
    · have h0 : harmBumpH z hδ hsubH w = 0 := by
        dsimp only [harmBumpH, LQGMetric.TestOn.coe_mk]
        have : rbump z δ w = 0 := image_eq_zero_of_notMem_tsupport fun hm => hw (tsupport_rbump_subset hδ hm)
        rw [this, mul_zero]
      simp [h0]
  rw [heq_int]
  have hmv : ∀ s, 0 < s → s < δ → ∫ w, u_ext w ∂circleUnif z s = u_ext z := fun s hs hsδ => by
    have hcl : Metric.closedBall z |s| ⊆ U := by
      rw [abs_of_pos hs]; exact (Metric.closedBall_subset_closedBall hsδ.le).trans hsubU
    have heq_c : u_ext =ᶠ[𝓝ˢ (Metric.closedBall z |s|)] u := by
      -- On `closedBall z |s|`, `ball z δ` is open and `u_ext = u` on `ball z δ`!
      have hopen : IsOpen (Metric.ball z δ) := isOpen_ball
      have hsub_b : Metric.closedBall z |s| ⊆ Metric.ball z δ := by
        rw [abs_of_pos hs]; exact Metric.closedBall_subset_ball hsδ
      filter_upwards [hopen.mem_nhdsSet.2 hsub_b] with w hw
      simp [u_ext, hχ_one (Metric.ball_subset_closedBall hw)]
    have hharm_ext : InnerProductSpace.HarmonicOnNhd u_ext (Metric.closedBall z |s|) := fun w hw =>
      (hu w (hcl hw)).congr_of_eventuallyEq (Eventually.mono (isOpen_ball.mem_nhds
        (by rw [abs_of_pos hs] at hw; exact Metric.closedBall_subset_ball hsδ hw))
        fun y hy => by simp [u_ext, hχ_one (Metric.ball_subset_closedBall hy)])
    rw [circleUnif_eq_circMeas_k3, LQGDimension.Coupling.integral_circMeas_eq_circleAverage
      hu_ext_c.aestronglyMeasurable]
    exact hharm_ext.circleAverage_eq
  have hrad_g : IsRadialAt (harmBumpH z hδ hsubH : ℂ → ℝ) z := fun x y hxy => by
    dsimp only [harmBumpH, LQGMetric.TestOn.coe_mk]
    rw [isRadialAt_rbump z δ hxy]
  have hsupp_g : ∀ w, δ ≤ ‖w - z‖ → (harmBumpH z hδ hsubH : ℂ → ℝ) w = 0 := fun w hw => by
    dsimp only [harmBumpH, LQGMetric.TestOn.coe_mk]
    have h1 : 1 - ‖w - z‖ ^ 2 / δ ^ 2 ≤ 0 := by
      rw [sub_nonpos, one_le_div (by positivity)]
      exact pow_le_pow_left₀ hδ.le hw 2
    rw [rbump, Real.smoothTransition.zero_of_nonpos h1, mul_zero]
  have hmul := integral_mul_radial hu_ext_c (harmBumpH z hδ hsubH).continuous hδ hrad_g hsupp_g hmv
  have hint_one : ∫ w, (harmBumpH z hδ hsubH : ℂ → ℝ) w = 1 := by
    change ∫ w, (∫ y, rbump z δ y)⁻¹ * rbump z δ w = 1
    rw [integral_const_mul, inv_mul_cancel₀ (integral_rbump_pos z hδ).ne']
  rw [hmul, hint_one, mul_one]
  simp [u_ext, hχ_one (Metric.mem_closedBall_self hδ.le)]

/-- Differentiating the conditional Gaussian characteristic function at `0` gives the conditional expectation
without assuming `μ` is a priori `m`-measurable or integrable. -/
theorem condExp_eq_of_condExp_cis_eq_charGaussian {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {X μ v : Ω → ℝ}
    (hX_int : Integrable X P)
    (hv_nn : ∀ᵐ ω ∂P, 0 ≤ v ω)
    (hcf : ∀ t : ℝ, condExp m P (fun ω => cis (t * X ω)) =ᵐ[P] fun ω => charGaussian (t * μ ω) (t ^ 2 * v ω)) :
    condExp m P X =ᵐ[P] μ := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp only [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hre_cis : ∀ (t x : ℝ), t ≠ 0 → ((cis (t * x) - 1) / (I * (t : ℂ))).re = Real.sin (t * x) / t := fun t x ht => by
    unfold cis
    have hdiv : (Complex.exp ((t * x : ℝ) * I) - 1) / (I * (t : ℂ)) =
        (-I * (Complex.exp ((t * x : ℝ) * I) - 1)) / (t : ℂ) := by field_simp [I_ne_zero, ofReal_ne_zero.2 ht]; ring_nf; simp
    rw [hdiv, Complex.div_ofReal_re]
    simp [Complex.mul_re, Complex.exp_ofReal_mul_I_im]
  have hre_cg : ∀ (t m0 v0 : ℝ), t ≠ 0 →
      ((charGaussian (t * m0) (t ^ 2 * v0) - 1) / (I * (t : ℂ))).re =
      Real.exp (-(t ^ 2 * v0) / 2) * Real.sin (t * m0) / t := fun t m0 v0 ht => by
    unfold charGaussian
    have hdiv : (Complex.exp (I * ↑(t * m0) - ↑(t ^ 2 * v0) / 2) - 1) / (I * (t : ℂ)) =
        (-I * (Complex.exp (I * ↑(t * m0) - ↑(t ^ 2 * v0) / 2) - 1)) / (t : ℂ) := by
      field_simp [I_ne_zero, ofReal_ne_zero.2 ht]; ring_nf; simp
    rw [hdiv, Complex.div_ofReal_re, Complex.exp_sub, Complex.mul_comm I,
      ← Complex.ofReal_exp, show (↑(t ^ 2 * v0) : ℂ) / 2 = ↑(t ^ 2 * v0 / 2) by push_cast; rfl,
      ← Complex.ofReal_exp, ← div_eq_mul_inv]
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, Complex.sub_re,
      Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, zero_mul, Complex.neg_im,
      Complex.I_im, Complex.sub_im, Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im,
      Complex.one_im, sub_zero, neg_one_mul, zero_sub, neg_neg]
    rw [Real.exp_neg, div_eq_mul_inv, inv_div, ← mul_div_assoc]; ring_nf
  let g : ℕ → Ω → ℝ := fun n ω => ((condExp m P (fun y => cis (ε n * X y)) ω - 1) / (I * (ε n : ℂ))).re
  have hg_m : ∀ n, Measurable[m] (g n) := fun n =>
    Complex.continuous_re.measurable.comp
      ((((@stronglyMeasurable_condExp _ _ _ _ _ m _ _ _).measurable).sub measurable_const).div_const _)
  have hcf_all : ∀ᵐ ω ∂P, 0 ≤ v ω ∧ ∀ n, condExp m P (fun y => cis (ε n * X y)) ω =
      charGaussian (ε n * μ ω) (ε n ^ 2 * v ω) := by
    filter_upwards [hv_nn, ae_all_iff.2 fun n => hcf (ε n)] with ω hv0 hall
    exact ⟨hv0, hall⟩
  have hg_lim : ∀ᵐ ω ∂P, Tendsto (fun n => g n ω) atTop (𝓝 (μ ω)) ∧ ∀ n, |g n ω| ≤ |μ ω| := by
    filter_upwards [hcf_all] with ω ⟨hvn, hall⟩
    have hval : ∀ n, g n ω = Real.exp (-(ε n ^ 2 * v ω) / 2) * Real.sin (ε n * μ ω) / ε n := fun n => by
      dsimp only [g]; rw [hall n, hre_cg (ε n) (μ ω) (v ω) (hε_pos n).ne']
    refine ⟨?_, fun n => ?_⟩
    · have h1 : Tendsto (fun n => Real.exp (-(ε n ^ 2 * v ω) / 2) * (Real.sin (ε n * μ ω) / ε n)) atTop (𝓝 (1 * μ ω)) := by
        refine Tendsto.mul ?_ ?_
        · have h0 : Tendsto (fun n => -(ε n ^ 2 * v ω) / 2) atTop (𝓝 0) := by
            simpa using (((hε_lim.pow 2).mul_const (v ω)).neg).div_const 2
          simpa using Real.continuous_exp.continuousAt.tendsto.comp h0
        · by_cases hμ0 : μ ω = 0
          · simp [hμ0]
          · have hsin := Real.hasDerivAt_sin 0; rw [Real.cos_zero] at hsin
            have hd : Tendsto (fun t : ℝ => Real.sin (t * μ ω) / t) (𝓝[≠] 0) (𝓝 (μ ω)) := by
              have h2 := (hsin.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ) |>.mul_const (μ ω))).tendsto_slope_zero
              simpa [slope_def_field, Real.sin_zero] using h2
            exact hd.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
              (Eventually.of_forall fun n => (hε_pos n).ne'))
      rw [one_mul] at h1
      exact h1.congr fun n => by rw [hval n, mul_div_assoc]
    · rw [hval n, abs_div, abs_mul, abs_of_pos (hε_pos n), abs_of_pos (Real.exp_pos _)]
      have he1 : Real.exp (-(ε n ^ 2 * v ω) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (ε n)])
      have hs1 : |Real.sin (ε n * μ ω)| ≤ ε n * |μ ω| := by
        have := Real.abs_sin_le_abs (x := ε n * μ ω); rwa [abs_mul, abs_of_pos (hε_pos n)] at this
      have hmul : Real.exp (-(ε n ^ 2 * v ω) / 2) * |Real.sin (ε n * μ ω)| ≤ ε n * |μ ω| :=
        (mul_le_mul he1 hs1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (div_le_iff₀ (hε_pos n)).2 (by linarith)
  let μ' : Ω → ℝ := fun ω => (limsup (fun n => (g n ω : EReal)) atTop).toReal
  have hμ'_m : Measurable[m] μ' :=
    EReal.measurable_toReal.comp (Measurable.limsup fun n => measurable_coe_real_ereal.comp (hg_m n))
  have hμ'_ae : μ' =ᵐ[P] μ := by
    filter_upwards [hg_lim] with ω ⟨hlim, -⟩
    have hE : Tendsto (fun n => (g n ω : EReal)) atTop (𝓝 (μ ω : EReal)) :=
      EReal.continuous_coe_iff.2 continuous_id |>.continuousAt.tendsto.comp hlim
    dsimp only [μ']; rw [hE.limsup_eq, EReal.toReal_coe]
  -- On every `m`-measurable truncation `E k = {|μ'| ≤ k}`, `(E k).indicator (condExp m P X) =ᵐ[P] (E k).indicator μ'`!
  have hEq_k : ∀ k : ℕ,
      (fun ω => ({y | |μ' y| ≤ (k : ℝ)}).indicator (condExp m P X) ω) =ᵐ[P]
      (fun ω => ({y | |μ' y| ≤ (k : ℝ)}).indicator μ' ω) := by
    intro k
    let Ek : Set Ω := {y | |μ' y| ≤ (k : ℝ)}
    have hEk_m : MeasurableSet[m] Ek := measurableSet_le (continuous_abs.measurable.comp hμ'_m) measurable_const
    have hμ'_int : Integrable (Ek.indicator μ') P :=
      (integrable_const (k : ℝ)).mono' ((hμ'_m.indicator hEk_m).mono hm le_rfl).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          by_cases hω : ω ∈ Ek
          · rw [indicator_of_mem hω, Real.norm_eq_abs]; exact hω
          · rw [indicator_of_notMem hω, norm_zero]; exact Nat.cast_nonneg k)
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm
      (fun s _ _ => (integrable_condExp.indicator (hm _ hEk_m)).integrableOn)
      (fun s _ _ => hμ'_int.integrableOn)
      (fun s hs _ => ?_)
      (stronglyMeasurable_condExp.indicator hEk_m).aestronglyMeasurable
      (hμ'_m.indicator hEk_m).stronglyMeasurable.aestronglyMeasurable
    let s' : Set Ω := s ∩ Ek
    have hs'_m : MeasurableSet[m] s' := hs.inter hEk_m
    rw [setIntegral_indicator (hm _ hEk_m), setIntegral_indicator (hm _ hEk_m),
      setIntegral_condExp hm hX_int hs'_m]
    have hEq_n : ∀ n : ℕ,
        ∫ ω in s', ((cis (ε n * X ω) - 1) / (I * (ε n : ℂ))).re ∂P =
        ∫ ω in s', g n ω ∂P := by
      intro n
      have hcis_int : Integrable (fun ω => cis (ε n * X ω)) P :=
        (integrable_const (1 : ℝ)).mono' ((Continuous.measurable (by unfold cis; fun_prop)).comp
          (hX_int.aemeasurable.const_mul (ε n))).aestronglyMeasurable (ae_of_all _ fun _ => by simp [cis])
      have hsi : ∫ ω in s', cis (ε n * X ω) ∂P = ∫ ω in s', condExp m P (fun y => cis (ε n * X y)) ω ∂P :=
        (setIntegral_condExp hm hcis_int hs'_m).symm
      have hsub : ∫ ω in s', (cis (ε n * X ω) - 1) ∂P =
          ∫ ω in s', (condExp m P (fun y => cis (ε n * X y)) ω - 1) ∂P := by
        rw [integral_sub hcis_int.integrableOn (integrableOn_const (hs := measure_lt_top P _)),
          integral_sub integrable_condExp.integrableOn (integrableOn_const (hs := measure_lt_top P _)), hsi]
      have hdiv := congrArg (fun z : ℂ => (z / (I * (ε n : ℂ))).re) hsub
      have hl : (∫ ω in s', ((cis (ε n * X ω) - 1) / (I * (ε n : ℂ))).re ∂P) =
          ((∫ ω in s', (cis (ε n * X ω) - 1) ∂P) / (I * (ε n : ℂ))).re := by
        rw [← Complex.reCLM.integral_comp_comm ((hcis_int.integrableOn.sub (integrableOn_const (hs := measure_lt_top P _))).div_const _)]
        congr 1; exact (integral_div _ _).symm
      have hr : (∫ ω in s', g n ω ∂P) =
          ((∫ ω in s', (condExp m P (fun y => cis (ε n * X y)) ω - 1) ∂P) / (I * (ε n : ℂ))).re := by
        rw [← Complex.reCLM.integral_comp_comm ((integrable_condExp.integrableOn.sub (integrableOn_const (hs := measure_lt_top P _))).div_const _)]
        congr 1; exact (integral_div _ _).symm
      rw [hl, hr, hdiv]
    have hLHS : Tendsto (fun n => ∫ ω in s', ((cis (ε n * X ω) - 1) / (I * (ε n : ℂ))).re ∂P) atTop
        (𝓝 (∫ ω in s', X ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω => |X ω|)
        (fun n => (Complex.continuous_re.measurable.comp
          ((((Continuous.measurable (by unfold cis; fun_prop)).comp (hX_int.aemeasurable.const_mul (ε n))).sub
            aemeasurable_const).div_const _)).aestronglyMeasurable.restrict)
        hX_int.norm.integrableOn
        (fun n => ae_of_all _ fun ω => by
          rw [hre_cis (ε n) (X ω) (hε_pos n).ne', Real.norm_eq_abs, abs_div, abs_of_pos (hε_pos n)]
          have h1 : |Real.sin (ε n * X ω)| ≤ |ε n * X ω| := Real.abs_sin_le_abs
          rw [abs_mul, abs_of_pos (hε_pos n)] at h1
          exact (div_le_iff₀ (hε_pos n)).2 (by linarith))
        (ae_of_all _ fun ω => by
          have h1 : Tendsto (fun n => Real.sin (ε n * X ω) / ε n) atTop (𝓝 (X ω)) := by
            by_cases hX0 : X ω = 0
            · simp [hX0]
            · have hsin := Real.hasDerivAt_sin 0; rw [Real.cos_zero] at hsin
              have hd : Tendsto (fun t : ℝ => Real.sin (t * X ω) / t) (𝓝[≠] 0) (𝓝 (X ω)) := by
                have h2 := (hsin.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ) |>.mul_const (X ω))).tendsto_slope_zero
                simpa [slope_def_field, Real.sin_zero] using h2
              exact hd.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
                (Eventually.of_forall fun n => (hε_pos n).ne'))
          exact h1.congr fun n => (hre_cis (ε n) (X ω) (hε_pos n).ne').symm)
    have hRHS : Tendsto (fun n => ∫ ω in s', g n ω ∂P) atTop (𝓝 (∫ ω in s', μ' ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (k : ℝ))
        (fun n => ((hg_m n).mono hm le_rfl).aestronglyMeasurable.restrict)
        (integrableOn_const (hs := measure_lt_top P _))
        (fun n => by
          filter_upwards [ae_restrict_of_ae hg_lim, ae_restrict_of_ae hμ'_ae, ae_restrict_mem (hm _ hs'_m)] with ω hgl hmeq hmem
          rw [Real.norm_eq_abs]
          exact (hgl.2 n).trans (by rw [← hmeq]; exact hmem.2))
        (by
          filter_upwards [ae_restrict_of_ae hg_lim, ae_restrict_of_ae hμ'_ae] with ω hgl hmeq
          rwa [hmeq])
    exact tendsto_nhds_unique (hLHS.congr hEq_n) hRHS
  filter_upwards [ae_all_iff.2 hEq_k, hμ'_ae] with ω hEq hmeq
  obtain ⟨k, hk⟩ := exists_nat_ge |μ' ω|
  have h1 := hEq k
  simp only [indicator_of_mem (show ω ∈ {y | |μ' y| ≤ (k : ℝ)} from hk)] at h1
  rw [h1, hmeq]

/-! ### Main `Sec2.IsSLEEvolutionUpTo` theorem for the opening chordal driver under `Q.prod P₀` -/

/-- **Main stopped chordal evolution theorem**: on `DiskPair × Ω₀` under `Q.prod P₀`,
`(drvM, VLm, VRm)` with the continued Brownian motion `B` satisfies
`Sec2.IsSLEEvolutionUpTo q o.word.xL o.word.xR o.word.ρL o.word.ρR` up to `stopCap o`. -/
/-- The stopped word evolution follows from continuous far-point martingales and
the actual adapted driver and force-point reads. The geometric construction of
the stopping clock and the field conditional expectation can be supplied independently. -/
theorem exists_isSLEEvolutionUpTo_of_far_martingales {q : ℝ} (hq : 0 < q)
    {o : Opening} (hv : o.valid) {Q : Measure DiskPair} [IsProbabilityMeasure Q]
    (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace DiskPair))
    (R : ℝ) (hR : 0 ≤ R) (D : DiskPair → ℝ → ℝ) (cap : DiskPair → ℝ≥0)
    (hD0 : ∀ x, D x 0 = 0) (hDc : ∀ x, Continuous (D x))
    (hDa : StronglyAdapted 𝓕 (fun s x => D x s))
    (hLa : ∀ j : Fin o.word.left.length, StronglyAdapted 𝓕
      (fun s x => limg (D x) (o.word.xL j) s))
    (hRa : ∀ j : Fin o.word.right.length, StronglyAdapted 𝓕
      (fun s x => rightImg (D x) (o.word.xR j) s))
    (hcap : IsStoppingTime 𝓕 (fun x => (cap x : WithTop ℝ≥0)))
    (hFar_mart : ∀ z ∈ QuantumZipper.H, R < ‖z‖ →
      ∃ Y : ℝ≥0 → DiskPair → ℝ, (∀ x, Continuous fun s => Y s x) ∧ Martingale Y 𝓕 Q ∧
        ∀ᵐ x ∂Q, ∀ s : ℝ≥0, Y s x =
          coupProc q o.word.ρL o.word.ρR (fun s x => D x s)
            (fun j s x => limg (D x) (o.word.xL j) s)
            (fun j s x => rightImg (D x) (o.word.xR j) s) z (min s (cap x)) x) :
    ∃ (Ω₀ : Type) (m₀ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
      (𝓦 : Filtration ℝ≥0 m₀) (B : ℝ≥0 → DiskPair × Ω₀ → ℝ),
      Sec2.IsSLEEvolutionUpTo q o.word.xL o.word.xR o.word.ρL o.word.ρR
        (Q.prod P₀) (WholeField.prodFiltration 𝓕 𝓦)
        (fun s p => D p.1 s)
        (fun j s p => limg (D p.1) (o.word.xL j) s)
        (fun j s p => rightImg (D p.1) (o.word.xR j) s)
        B (fun p => (cap p.1 : ℝ≥0∞)) := by
  let W : ℝ≥0 → DiskPair → ℝ := fun s x => D x s
  let VL : Fin o.word.left.length → ℝ≥0 → DiskPair → ℝ := fun j s x => limg (D x) (o.word.xL j) s
  let VR : Fin o.word.right.length → ℝ≥0 → DiskPair → ℝ := fun j s x => rightImg (D x) (o.word.xR j) s
  let V := jointV VL VR
  let ρ := jointρ o.word.ρL o.word.ρR
  let T : DiskPair → WithTop ℝ≥0 := fun x => (cap x : WithTop ℝ≥0)
  have hW0 : ∀ x, W 0 x = 0 := fun x => hD0 x
  have hWc : ∀ x, Continuous fun s => W s x := fun x => (hDc x).comp NNReal.continuous_coe
  have hpathL : ∀ x j, IsForcePath (fun s => W s x) (fun s => VL j s x) := fun x j =>
    N6_1.isForcePath_limg (hDc x) (o.word.xL j)
  have hpathR : ∀ x j, IsForcePath (fun s => W s x) (fun s => VR j s x) := fun x j =>
    N6_1.isForcePath_rightImg (hDc x) (o.word.xR j)
  have hVLc : ∀ j x, Continuous fun s => VL j s x := fun j x => (hpathL x j).1
  have hVRc : ∀ j x, Continuous fun s => VR j s x := fun j x => (hpathR x j).1
  have hVc : ∀ j x, Continuous fun s => V j s x := fun j x => by cases j with | inl i => exact hVLc i x | inr i => exact hVRc i x
  have hWa : StronglyAdapted 𝓕 W := hDa
  have hVLa : ∀ j, StronglyAdapted 𝓕 (VL j) := hLa
  have hVRa : ∀ j, StronglyAdapted 𝓕 (VR j) := hRa
  have hVa : ∀ j, StronglyAdapted 𝓕 (V j) := fun j => by cases j with | inl i => exact hVLa i | inr i => exact hVRa i
  have hordL : ∀ x s j, VL j s x ≤ W s x := fun x s j => by
    dsimp only [VL, W, limg]
    have := le_rightImg (hDc x).neg (-o.word.xL j) s.2
    linarith
  have hordR : ∀ x s j, W s x ≤ VR j s x := fun x s j =>
    le_rightImg (hDc x) (o.word.xR j) s.2
  have hT_st : IsStoppingTime 𝓕 T := hcap
  -- For every `n : ℕ`, apply `PhaseSelFull.martingale_driftProc_quadProc_of_setIntegral` at `τ_n = lifeLoc W V T n`!
  have hword_ord : IsOrderedForceWord o.word.xL o.word.xR := (opening_word_legal hv).1
  have hVL0 : ∀ i x, VL i 0 x = o.word.xL i := fun i x => by
    dsimp only [VL, limg]
    rw [NNReal.coe_zero, rightImg_zero (hDc x).neg (by simp [hD0])
      (neg_nonneg.2 (hword_ord.2.1 i)), neg_neg]
  have hVR0 : ∀ j x, VR j 0 x = o.word.xR j := fun j x => by
    dsimp only [VR]
    rw [NNReal.coe_zero, rightImg_zero (hDc x) (hD0 x) (hword_ord.2.2.2 j)]
  let C₀ : ℝ := ∑ j, |jointV o.word.xL o.word.xR j|
  have hV0_le : ∀ x j, |V j 0 x| ≤ C₀ := fun x j => by
    have hEq : V j 0 x = jointV o.word.xL o.word.xR j := by
      cases j with
      | inl i => exact hVL0 i x
      | inr i => exact hVR0 i x
    rw [hEq]
    exact Finset.single_le_sum (f := fun k => |jointV o.word.xL o.word.xR k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hpathV : ∀ x j, IsForcePath (fun s => W s x) (fun s => V j s x) := fun x j => by
    cases j with | inl i => exact hpathL x i | inr i => exact hpathR x i
  have hMM_n : ∀ n : ℕ,
      Martingale (stoppedProcess (martProc ρ W V) (lifeLoc W V T n)) 𝓕 Q ∧
      Martingale (stoppedProcess (fun t x => martProc ρ W V t x ^ 2 - q * t) (lifeLoc W V T n)) 𝓕 Q := by
    intro n
    let τ_n := lifeLoc W V T n
    let K_n : ℝ := max (max (n : ℝ) C₀) (R + 1)
    have hτ_st : IsStoppingTime 𝓕 τ_n := isStoppingTime_lifeLoc hWc hVc hWa hVa hT_st n
    have hτ_le_n : ∀ x, τ_n x ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := lifeLoc_le_n W V T n
    have hbd_n : ∀ x (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ_n x → |W t x| ≤ K_n ∧ ∀ j, |V j t x| ≤ K_n := fun x t ht => by
      by_cases hx : x ∈ initEvent W V n
      · have hb := abs_le_of_le_lifeLoc hWc hVc hx ht
        exact ⟨hb.1.trans ((le_max_left _ _).trans (le_max_left _ _)),
          fun j => (hb.2 j).trans ((le_max_left _ _).trans (le_max_left _ _))⟩
      · rw [lifeLoc_of_notMem hx] at ht
        have ht0 : t = 0 := le_antisymm (WithTop.coe_le_coe.1 ht) bot_le
        subst ht0
        refine ⟨?_, fun j => (hV0_le x j).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
        rw [hW0 x, abs_zero]
        exact (by linarith : (0 : ℝ) ≤ R + 1).trans (le_max_right _ _)
    have hset_n : ∀ z ∈ QuantumZipper.H, laurentRadius K_n (n : ℝ≥0) ≤ ‖z‖ →
        (∀ t, Integrable (stoppedProcess (coupProc q o.word.ρL o.word.ρR W VL VR z) τ_n t) Q) ∧
        ∀ s t : ℝ≥0, s ≤ t → ∀ A, MeasurableSet[𝓕 s] A →
          ∫ x in A, stoppedProcess (coupProc q o.word.ρL o.word.ρR W VL VR z) τ_n t x ∂Q =
          ∫ x in A, stoppedProcess (coupProc q o.word.ρL o.word.ρR W VL VR z) τ_n s x ∂Q := by
      intro z hzH hzR
      have hK_le : K_n ≤ laurentRadius K_n (n : ℝ≥0) := by
        have h1 : K_n + 3 * Real.sqrt (n : ℝ≥0) + 1 ≤ laurentRadius K_n (n : ℝ≥0) :=
          (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        linarith [Real.sqrt_nonneg ((n : ℝ≥0) : ℝ)]
      have hoR_lt : R < ‖z‖ := by
        have : R + 1 ≤ K_n := le_max_right _ _
        linarith
      obtain ⟨Y, hYc, hYm, hYae⟩ := hFar_mart z hzH hoR_lt
      have hY_stop : Martingale (stoppedProcess Y τ_n) 𝓕 Q :=
        Martingale.stoppedProcess_of_rightContinuous hYm (fun x t => (hYc x).continuousAt.continuousWithinAt) hτ_st
      have hEq_stop : ∀ t, stoppedProcess Y τ_n t =ᵐ[Q]
          stoppedProcess (coupProc q o.word.ρL o.word.ρR W VL VR z) τ_n t := by
        intro t
        have hτT : ∀ x, (min (t : WithTop ℝ≥0) (τ_n x)).untopA ≤ cap x := fun x => by
          have h1 : (((min (t : WithTop ℝ≥0) (τ_n x)).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ T x := by
            rw [coe_untopA_of_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))]
            exact (min_le_right _ _).trans (lifeLoc_le_T W V T n x)
          exact WithTop.coe_le_coe.1 h1
        filter_upwards [hYae] with x hx
        simp only [stoppedProcess]
        rw [hx ((min (t : WithTop ℝ≥0) (τ_n x)).untopA), min_eq_left (hτT x)]
      refine ⟨fun t => (hY_stop.integrable t).congr (hEq_stop t), fun s t hst A hA => ?_⟩
      rw [← integral_congr_ae (ae_restrict_of_ae (hEq_stop t)),
        ← integral_congr_ae (ae_restrict_of_ae (hEq_stop s))]
      exact (hY_stop.setIntegral_eq hst hA).symm
    have hNQ := PhaseSelFull.martingale_driftProc_quadProc_of_setIntegral hq hW0 hWc hVLc hVRc
      hWa hVLa hVRa hordL hordR hτ_st hτ_le_n hbd_n hset_n
    exact ⟨martingale_stoppedProcess_martProc (ρ := ρ) (W := W) (V := V) hτ_le_n hNQ.1,
      martingale_stoppedProcess_martProc_sq_sub (κ := q) (ρ := ρ) hτ_st hτ_le_n hbd_n hWc hWa hVa
        hpathV hNQ.1 hNQ.2⟩
  -- Build the continued Brownian motion `B` on `DiskPair × Ω₀` via `PhaseSelFull.martingale_exp_lifeLoc`!
  set S : ℕ → DiskPair → ℝ≥0 := lifeLocN W V T
  set Bv : ℝ≥0 → DiskPair → ℝ := fun t x => martProc ρ W V t x / Real.sqrt q
  have hSmono : ∀ x, Monotone fun m => S m x := fun x m m' hmm' => by
    have h := lifeLoc_mono (T := T) hWc hVc x hmm'
    simp only at h; rw [← coe_lifeLocN, ← coe_lifeLocN] at h; exact WithTop.coe_le_coe.1 h
  have hSm : ∀ (m : ℕ) (u : ℝ≥0), Measurable[𝓕 u] fun x => min u (S m x) := by
    intro m u
    have hσ := isStoppingTime_lifeLoc hWc hVc hWa hVa hT_st m
    refine measurable_of_Iic (mδ := 𝓕 u) fun c => ?_
    by_cases hc : u ≤ c
    · have : (fun x => min u (S m x)) ⁻¹' Iic c = univ := by
        ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]; exact (min_le_left _ _).trans hc
      rw [this]; exact @MeasurableSet.univ _ (𝓕 u)
    · push_neg at hc
      have : (fun x => min u (S m x)) ⁻¹' Iic c = {x | lifeLoc W V T m x ≤ c} := by
        ext x; simp only [mem_preimage, mem_Iic, min_le_iff, mem_setOf_eq, S, ← coe_lifeLocN W V T m x, WithTop.coe_le_coe]
        exact ⟨fun h => h.resolve_left (not_le.2 hc), Or.inr⟩
      rw [this]; exact 𝓕.mono hc.le _ (hσ c)
  have hTC := WholeField.isTCExpMartingale_annClock (𝒢 := fun _ : ℕ => 𝓕) (fun _ => monotone_const)
    hSmono hSm (fun x => (continuous_martProc hWc hVc x).div_const _)
    (fun x => by simp [Bv, martProc, martValue])
    (fun m a => martingale_exp_lifeLoc hq hWc hVc (hMM_n m).1 (hMM_n m).2 a)
  rw [iSupFiltration_const] at hTC
  obtain ⟨Ω₀, m₀, P₀, hP₀, 𝓦, β, hβ, hβc, hβ0⟩ := OneForce.exists_filteredBrownian
  obtain ⟨hB, hBc⟩ := WholeField.IsTCExpMartingale.isFilteredBrownianReal_complNoise hTC
    (LocalTime.isFilteredPreBrownian_of_isFilteredBrownianReal hβ) hβc hβ0
  let B := WholeField.complNoise Bv (WholeField.annClock S) β
  have hB_eq : ∀ (p : DiskPair × Ω₀) (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ T p.1 →
      B t p = martProc ρ W V t p.1 / Real.sqrt q := fun p t ht => by
    have hc : WholeField.annClock S t p.1 = t := annClock_lifeLocN_eq hWc hVc ht
    dsimp only [B]; rw [WholeField.complNoise_of_eq hc, hc]
  -- Assemble `Sec2.IsSLEEvolutionUpTo` on `(DiskPair × Ω₀, Q.prod P₀, prodFiltration 𝓕 𝓦)`!
  refine ⟨Ω₀, m₀, P₀, hP₀, 𝓦, B, ?_⟩
  let 𝓖 := WholeField.prodFiltration 𝓕 𝓦
  have hT_fst_st : IsStoppingTime 𝓖 (fun p : DiskPair × Ω₀ => T p.1) := isStoppingTime_fst hT_st
  have hT_le_m : ∀ t : ℝ≥0, MeasurableSet[𝓖 t] {p : DiskPair × Ω₀ | (cap p.1 : ℝ≥0∞) ≤ t} := fun t => by
    have heq : {p : DiskPair × Ω₀ | (cap p.1 : ℝ≥0∞) ≤ t} = {p : DiskPair × Ω₀ | T p.1 ≤ t} := by
      ext p; simp [T, WithTop.coe_le_coe]
    rw [heq]; exact hT_fst_st t
  have hantiL : ∀ x i, Antitone fun t => VL i t x := fun x i a b hab => by
    dsimp only [VL, limg]; exact neg_le_neg (rightImg_mono_time (hDc x).neg _ a.2 hab)
  have hmonoR : ∀ x j, Monotone fun t => VR j t x := fun x j a b hab =>
    rightImg_mono_time (hDc x) _ a.2 hab
  have hidxL : ∀ x t, Antitone fun i => VL i t x := fun x t i j hij => by
    dsimp only [VL, limg]; exact neg_le_neg (rightImg_mono_index (hDc x).neg t.2 (neg_le_neg (hword_ord.1 hij)))
  have hidxR : ∀ x t, Monotone fun j => VR j t x := fun x t i j hij =>
    rightImg_mono_index (hDc x) t.2 (hword_ord.2.2.1 hij)
  have hmergeL : ∀ x i j s t, s ≤ t → VL i s x = VL j s x → VL i t x = VL j t x := fun x i j s t hst h => by
    dsimp only [VL, limg] at h ⊢; rw [neg_inj] at h ⊢
    exact rightImg_eq_of_eq' (hDc x).neg s.2 hst h
  have hmergeR : ∀ x i j s t, s ≤ t → VR i s x = VR j s x → VR i t x = VR j t x := fun x i j s t hst h =>
    rightImg_eq_of_eq' (hDc x) s.2 hst h
  have hsep : ∀ x t, 0 < t → ∀ i j, VL i t x = W t x → VR j t x ≠ W t x := fun x t ht i j hL hR' => by
    have hsum := rightImg_add_rightImg_neg_ge (hDc x) (o.word.xR j) (-o.word.xL i) t.2
    dsimp only [VL, VR, W, limg] at hL hR'
    have hpos : 0 < Real.sqrt t := Real.sqrt_pos.2 (by exact_mod_cast ht)
    linarith
  -- Legal word `o.word` never triggers `ThresholdCondition`!
  have hnot_thr : ∀ x t, ¬ ForceWord.ThresholdCondition o.word.ρL o.word.ρR (W t x) (fun i => VL i t x) (fun j => VR j t x) := by
    intro x t
    have hleg := (opening_word_legal hv).2
    rintro (hL | hR')
    · let SL := Finset.univ.filter (fun i : Fin o.word.left.length => VL i t x = W t x)
      by_cases hne : SL.Nonempty
      · let iM := SL.max' hne
        have hiM : VL iM t x = W t x := (Finset.mem_filter.1 (Finset.max'_mem SL hne)).2
        have hSL_eq : SL = Finset.univ.filter (fun i : Fin o.word.left.length => |o.word.xL i| ≤ |o.word.xL iM|) := by
          ext i; simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [abs_of_nonpos (hword_ord.2.1 i), abs_of_nonpos (hword_ord.2.1 iM), neg_le_neg_iff]
          constructor
          · intro hi; exact hword_ord.1 (Finset.le_max' SL i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
          · intro hle
            have h1 : VL iM t x ≤ VL i t x := by
              dsimp only [VL, limg]
              exact neg_le_neg (rightImg_mono_index (hDc x).neg t.2 (neg_le_neg hle))
            exact le_antisymm (hordL x t i) (hiM ▸ h1)
        have hsum_eq : (∑ i ∈ SL, o.word.ρL i) = o.word.cum .left |o.word.xL iM| := by
          rw [hSL_eq, Word.cum, Finset.sum_filter]; rfl
        linarith [hleg .left |o.word.xL iM| (abs_nonneg _)]
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty] at hL; linarith
    · let SR := Finset.univ.filter (fun j : Fin o.word.right.length => VR j t x = W t x)
      by_cases hne : SR.Nonempty
      · let jM := SR.max' hne
        have hjM : VR jM t x = W t x := (Finset.mem_filter.1 (Finset.max'_mem SR hne)).2
        have hSR_eq : SR = Finset.univ.filter (fun j : Fin o.word.right.length => |o.word.xR j| ≤ |o.word.xR jM|) := by
          ext j; simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [abs_of_nonneg (hword_ord.2.2.2 j), abs_of_nonneg (hword_ord.2.2.2 jM)]
          constructor
          · intro hj; exact hword_ord.2.2.1 (Finset.le_max' SR j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))
          · intro hle
            have h1 : VR j t x ≤ VR jM t x := rightImg_mono_index (hDc x) t.2 hle
            exact le_antisymm (hjM ▸ h1) (hordR x t j)
        have hsum_eq : (∑ j ∈ SR, o.word.ρR j) = o.word.cum .right |o.word.xR jM| := by
          rw [hSR_eq, Word.cum, Finset.sum_filter]; rfl
        linarith [hleg .right |o.word.xR jM| (abs_nonneg _)]
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty] at hR'; linarith
  -- Vanishing singular defects up to `T` via `PhaseSelFull.ae_forceDefect_{left,right}_eq_zero_before`!
  have hsk : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hW_dec : ∀ (t : ℝ≥0) (p : DiskPair × Ω₀), (t : WithTop ℝ≥0) ≤ T p.1 →
      W t p.1 = Real.sqrt q * B t p -
        (1 / 2) * ((∑ i, o.word.ρL i * (VL i t p.1 - o.word.xL i)) +
          ∑ j, o.word.ρR j * (VR j t p.1 - o.word.xR j)) := fun t p ht => by
    rw [hB_eq p t ht]; exact driver_eq_sqrt_mul_sub hq hW0 hVL0 hVR0 t p.1
  have hdefL := ae_forceDefect_left_eq_zero_before (P := Q.prod P₀) (𝓕 := 𝓖) (ρL := o.word.ρL) (ρR := o.word.ρR)
    (xL := fun _ => o.word.xL) (xR := fun _ => o.word.xR) (W := fun t p => W t p.1)
    (VL := fun i t p => VL i t p.1) (VR := fun j t p => VR j t p.1) hsk
    (LocalTime.isFilteredPreBrownian_of_isFilteredBrownianReal hB) hT_fst_st hW_dec
    (fun p => hWc p.1) (stronglyAdapted_fst hWa) (fun i => stronglyAdapted_fst (hVLa i))
    (fun j => stronglyAdapted_fst (hVRa j)) (fun p => hpathL p.1) (fun p => hpathR p.1)
    (fun p => hordL p.1) (fun p => hantiL p.1) (fun p => hmonoR p.1) (fun p => hmergeL p.1)
    (fun p => hidxL p.1) (fun p => hsep p.1)
  have hdefR := ae_forceDefect_right_eq_zero_before (P := Q.prod P₀) (𝓕 := 𝓖) (ρL := o.word.ρL) (ρR := o.word.ρR)
    (xL := fun _ => o.word.xL) (xR := fun _ => o.word.xR) (W := fun t p => W t p.1)
    (VL := fun i t p => VL i t p.1) (VR := fun j t p => VR j t p.1) hsk
    (LocalTime.isFilteredPreBrownian_of_isFilteredBrownianReal hB) hT_fst_st hW_dec
    (fun p => hWc p.1) (stronglyAdapted_fst hWa) (fun i => stronglyAdapted_fst (hVLa i))
    (fun j => stronglyAdapted_fst (hVRa j)) (fun p => hpathL p.1) (fun p => hpathR p.1)
    (fun p => hordR p.1) (fun p => hantiL p.1) (fun p => hmonoR p.1) (fun p => hmergeR p.1)
    (fun p => hidxR p.1) (fun p => hsep p.1)
  refine ⟨hB, adaptedBefore_of_stronglyAdapted hT_le_m (stronglyAdapted_fst hWa),
    fun i => adaptedBefore_of_stronglyAdapted hT_le_m (stronglyAdapted_fst (hVLa i)),
    fun j => adaptedBefore_of_stronglyAdapted hT_le_m (stronglyAdapted_fst (hVRa j)), ?_⟩
  filter_upwards [hdefL, hdefR] with p hLp hRp
  have hdL : ∀ {t : ℝ≥0}, (t : ℝ≥0∞) < cap p.1 → ∀ i, forceDefect (fun s => W s p.1) (fun s => VL i s p.1) t = 0 :=
    fun {t} ht i => hLp t (WithTop.coe_le_coe.2 (ENNReal.coe_lt_coe.1 ht).le)
      (fun u _ _ => (Aux117.colliderNe_of_not_thresholdCondition (hnot_thr p.1 u)).1) i
  have hdR : ∀ {t : ℝ≥0}, (t : ℝ≥0∞) < cap p.1 → ∀ j, forceDefect (fun s => W s p.1) (fun s => VR j s p.1) t = 0 :=
    fun {t} ht j => hRp t (WithTop.coe_le_coe.2 (ENNReal.coe_lt_coe.1 ht).le)
      (fun u _ _ => (Aux117.colliderNe_of_not_thresholdCondition (hnot_thr p.1 u)).2) j
  refine ⟨hW0 p.1, fun i => hVL0 i p.1, fun j => hVR0 j p.1,
    (hWc p.1).continuousOn, fun i => (hVLc i p.1).continuousOn, fun j => (hVRc j p.1).continuousOn,
    fun _ => hidxL p.1 _, fun _ i => hordL p.1 _ i, fun _ j => hordR p.1 _ j, fun _ => hidxR p.1 _,
    fun _ i => (hpathL p.1 i).intervalIntegrable_inv_sub _,
    fun _ j => (hpathR p.1 j).intervalIntegrable_inv_sub _,
    fun {t} ht => ?_, fun {t} ht i => ?_, fun {t} ht j => ?_,
    fun i => measure_mono_null (fun s hs => ⟨hs.1, hs.2.2.symm⟩) (hpathL p.1 i).2.2.2,
    fun j => measure_mono_null (fun s hs => ⟨hs.1, hs.2.2.symm⟩) (hpathR p.1 j).2.2.2,
    fun _ => hnot_thr p.1 _⟩
  · rw [Finset.sum_congr rfl fun i _ => integral_weight_div_eq (o.word.ρL i) (o.word.xL i) (hVL0 i p.1) (hdL ht i),
      Finset.sum_congr rfl fun j _ => integral_weight_div_eq (o.word.ρR j) (o.word.xR j) (hVR0 j p.1) (hdR ht j),
      ← Finset.mul_sum, ← Finset.mul_sum, hW_dec t p (WithTop.coe_le_coe.2 (ENNReal.coe_lt_coe.1 ht).le)]
    ring
  · have h := hdL ht i; simp only [forceDefect, hVL0 i p.1] at h; linarith
  · have h := hdR ht j; simp only [forceDefect, hVR0 j p.1] at h; linarith

theorem exists_isSLEEvolutionUpTo_opening {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    {J Q : Measure DiskPair} (hDS : DiskSurvival q b C o.a J)
    [IsProbabilityMeasure Q] (hEquiv : Equivalent Q J)
    (hQ_law :
      let hz_pos : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
      Q.map (tiltedField o q b C hz_pos) = o.word.field q)
    (hQ_dir :
      let hz_pos : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
      ∀ τ : Radial → ℝ≥0, RecordStop (J.map Prod.fst) Radial.past τ →
        let recd := fun x : DiskPair => x.1.record o.a (τ x.1)
        let A := fun x : DiskPair => QuantumZipper.H ∩ o.f ⁻¹' (x.1.dom (τ x.1))
        ∀ η : HTest, ∀ᵐ x ∂Q, tsupport (η : ℂ → ℝ) ⊆ A x →
          condExp (readSigma Q recd) Q (fun y => cis (pulledCentered o q C hz_pos y (dirTest η))) x =
            charGaussian (-∫ z, openingShift o q b z * dirTest η z) (energy QuantumZipper.H η)) :
    let 𝓕 := chordalFiltration hq hv hDS hEquiv
    ∃ (Ω₀ : Type) (m₀ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
      (𝓦 : Filtration ℝ≥0 m₀) (B : ℝ≥0 → DiskPair × Ω₀ → ℝ),
      Sec2.IsSLEEvolutionUpTo q o.word.xL o.word.xR o.word.ρL o.word.ρR
        (Q.prod P₀) (WholeField.prodFiltration 𝓕 𝓦)
        (fun s p => drvM o p.1.1 s)
        (fun j s p => VLm o j s p.1.1)
        (fun j s p => VRm o j s p.1.1)
        B (fun p => (stopCap o p.1.1 : ℝ≥0∞)) := by
  intro 𝓕
  have hR : 0 < o.R := hv.2.1
  have hz : 8 * o.R < o.z.im := hv.2.2.1
  have hz_pos : 0 < o.z.im := by linarith
  have hε := openingEps_pos hz_pos
  have hεπ := openingEps_lt_pi hz_pos
  let W : ℝ≥0 → DiskPair → ℝ := fun s x => drvM o x.1 s
  let VL : Fin o.word.left.length → ℝ≥0 → DiskPair → ℝ := fun j s x => VLm o j s x.1
  let VR : Fin o.word.right.length → ℝ≥0 → DiskPair → ℝ := fun j s x => VRm o j s x.1
  let V := jointV VL VR
  let ρ := jointρ o.word.ρL o.word.ρR
  let T : DiskPair → WithTop ℝ≥0 := fun x => (stopCap o x.1 : WithTop ℝ≥0)
  have hW0 : ∀ x, W 0 x = 0 := fun x => drvM_zero hz_pos x.1
  have hWc : ∀ x, Continuous fun s => W s x := fun x => (continuous_drvM hz_pos x.1).comp NNReal.continuous_coe
  have hpathL : ∀ x j, IsForcePath (fun s => W s x) (fun s => VL j s x) := fun x j =>
    N6_1.isForcePath_limg (continuous_drvM hz_pos x.1) (o.word.xL j)
  have hpathR : ∀ x j, IsForcePath (fun s => W s x) (fun s => VR j s x) := fun x j =>
    N6_1.isForcePath_rightImg (continuous_drvM hz_pos x.1) (o.word.xR j)
  have hVLc : ∀ j x, Continuous fun s => VL j s x := fun j x => (hpathL x j).1
  have hVRc : ∀ j x, Continuous fun s => VR j s x := fun j x => (hpathR x j).1
  have hVc : ∀ j x, Continuous fun s => V j s x := fun j x => by cases j with | inl i => exact hVLc i x | inr i => exact hVRc i x
  have hWa : StronglyAdapted 𝓕 W := adapted_drvM_chordalFiltration hq hv hDS hEquiv
  have hVLa : ∀ j, StronglyAdapted 𝓕 (VL j) := adapted_VLm_chordalFiltration hq hv hDS hEquiv
  have hVRa : ∀ j, StronglyAdapted 𝓕 (VR j) := adapted_VRm_chordalFiltration hq hv hDS hEquiv
  have hVa : ∀ j, StronglyAdapted 𝓕 (V j) := fun j => by cases j with | inl i => exact hVLa i | inr i => exact hVRa i
  have hordL : ∀ x s j, VL j s x ≤ W s x := fun x s j => by
    dsimp only [VL, VLm, W, limg]
    have := le_rightImg (continuous_drvM hz_pos x.1).neg (-o.word.xL j) s.2
    linarith
  have hordR : ∀ x s j, W s x ≤ VR j s x := fun x s j =>
    le_rightImg (continuous_drvM hz_pos x.1) (o.word.xR j) s.2
  have hT_st : IsStoppingTime 𝓕 T := isStoppingTime_stopCap hq hv hDS hEquiv
  have hPath_Q : ∀ᵐ x ∂Q,
      x.1.life = ⊤ ∧ x.1.valid ∧ Continuous x.1.W ∧ (∀ i, Continuous (x.1.V i)) ∧
      x.1.W 0 = o.a.w ∧ (∀ i : o.a.Idx, x.1.V i.val 0 = o.a.v i) ∧
      (∀ (i : o.a.Idx) (T' : ℝ≥0), (T' : ℝ≥0∞) ≤ x.1.life →
        GapOn (fun s => x.1.W s.toNNReal) (fun s => x.1.gap o.a i s.toNNReal) T') := by
    haveI : IsProbabilityMeasure J := hDS.1
    have hrad := ae_of_ae_map measurable_fst.aemeasurable
      (hDS.2.1.2.1.symm ▸ ae_radial_solves_all (μ := b / Real.sqrt q) hq hv.1)
    exact hEquiv.1.ae_eq (by
      filter_upwards [hDS.2.2.1, hrad] with x hl hr
      exact eq_true ⟨hl, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩) |>.mono fun _ h => of_eq_true h
  -- For any `z ∈ H` with `o.R < ‖z‖`, there is a continuous `𝓕`-martingale `Y` agreeing `Q`-a.e. simultaneously
  -- for all `s` with `coupProc q o.word.ρL o.word.ρR W VL VR z (min s (stopCap o x.1)) x`!
  have hFar_mart : ∀ z ∈ QuantumZipper.H, o.R < ‖z‖ →
      ∃ Y : ℝ≥0 → DiskPair → ℝ, (∀ x, Continuous fun s => Y s x) ∧ Martingale Y 𝓕 Q ∧
        ∀ᵐ x ∂Q, ∀ s : ℝ≥0, Y s x = coupProc q o.word.ρL o.word.ρR W VL VR z (min s (stopCap o x.1)) x := by
    intro z hzH hzR
    let δ : ℝ := min (z.im / 2) ((‖z‖ - o.R) / 2)
    have hδ : 0 < δ := lt_min (by linarith [show 0 < z.im from hzH]) (by linarith)
    have hsubH : Metric.closedBall z δ ⊆ QuantumZipper.H := fun w hw => by
      have h1 := (Complex.abs_im_le_norm (w - z)).trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
      rw [Complex.sub_im, abs_le] at h1
      show 0 < w.im; linarith [min_le_left (z.im / 2) ((‖z‖ - o.R) / 2)]
    have hsubOut : Metric.closedBall z δ ⊆ (Metric.closedBall (0 : ℂ) o.R)ᶜ := fun w hw hm => by
      have h1 : ‖w - z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have h2 : ‖w‖ ≤ o.R := mem_closedBall_zero_iff.1 hm
      have h3 := norm_sub_norm_le z w
      rw [norm_sub_rev] at h3
      linarith [min_le_right (z.im / 2) ((‖z‖ - o.R) / 2)]
    let ψ := harmBumpH z hδ hsubH
    -- `tiltedField o q b C hz_pos · ψ` is Gaussian under `Q` (since `Q.map h' = o.word.field q`), hence integrable!
    have hψ_int : Integrable (fun x : DiskPair => tiltedField o q b C hz_pos x ψ) Q := by
      have hlaw := hQ_law
      have hm := (N25_2.measurable_eval ψ).comp (measurable_tiltedField o q b C hz_pos)
      have hG : GFF (o.word.field q) id (o.word.mean q) := by
        have hloc : LocallyIntegrableOn (o.word.mean q) (points hWin) := by
          obtain ⟨u₀, hu₀, -⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData
            q o.word.ρL o.word.ρR o.word.xL o.word.xR
          have hm' := Classical.epsilon_spec (p := IsBoundedHarmonicExtension (o.word.heights q) o.word.marks) ⟨u₀, hu₀⟩
          exact ContinuousOn.locallyIntegrableOn
            (fun w hw => (hm'.1 w hw).1.continuousAt.continuousWithinAt) QuantumZipper.isOpen_H.measurableSet
        exact N25_2.gff_gffLaw (zbAdmissible_of_subset_H subset_rfl) hloc
      have hgauss : HasLaw (fun f : HField => f ψ - ∫ w, o.word.mean q w * ψ w)
          (gaussianReal 0 (greenCov (points hWin) ψ ψ).toNNReal) (o.word.field q) := by
        have hloc : LocallyIntegrableOn (o.word.mean q) (points hWin) := by
          obtain ⟨u₀, hu₀, -⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData
            q o.word.ρL o.word.ρR o.word.xL o.word.xR
          have hm' := Classical.epsilon_spec (p := IsBoundedHarmonicExtension (o.word.heights q) o.word.marks) ⟨u₀, hu₀⟩
          exact ContinuousOn.locallyIntegrableOn
            (fun w hw => (hm'.1 w hw).1.continuousAt.continuousWithinAt) QuantumZipper.isOpen_H.measurableSet
        have hZ := ((N25_2.gff_iff hloc).1 hG).2
        simpa [N25_2.regular_apply hloc] using hZ.2 ψ
      have hsub_int : Integrable (fun x : DiskPair => tiltedField o q b C hz_pos x ψ - ∫ w, o.word.mean q w * ψ w) Q := by
        have hmap_law : (Q.map (fun x => tiltedField o q b C hz_pos x ψ - ∫ w, o.word.mean q w * ψ w)) =
            gaussianReal 0 (greenCov (points hWin) ψ ψ).toNNReal := by
          rw [← hgauss.map_eq, ← hlaw, Measure.map_map
            ((N25_2.measurable_eval ψ).sub measurable_const) (measurable_tiltedField o q b C hz_pos)]
          rfl
        have hgi : Integrable (id : ℝ → ℝ) (gaussianReal 0 (greenCov (points hWin) ψ ψ).toNNReal) :=
          ProbabilityTheory.integrable_id_gaussianReal
        rw [← hmap_law] at hgi
        exact hgi.comp_measurable (hm.sub measurable_const)
      simpa using hsub_int.add (integrable_const (∫ w, o.word.mean q w * ψ w))
    -- Show `Q[h' ψ | 𝓕 s] =ᵐ[Q] fun x => coupProc ... z (min s (stopCap o x.1)) x` for EVERY `s : ℝ≥0`!
    have hce_eq : ∀ s : ℝ≥0,
        condExp (𝓕 s) Q (fun x : DiskPair => tiltedField o q b C hz_pos x ψ) =ᵐ[Q]
          fun x => coupProc q o.word.ρL o.word.ρR W VL VR z (min s (stopCap o x.1)) x := by
      intro s
      have hτ_rs := recordStop_tauCh hq hv hDS s
      have hτ_le : ∀ᵐ x ∂Q, tauCh o s x.1 ≤ o.time x.1 := by
        filter_upwards [hPath_Q] with x hpx
        rw [← timeM_eq hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1]
        exact tauCh_le_timeM o s x.1
      let A : DiskPair → Set ℂ := fun x => QuantumZipper.H ∩ o.f ⁻¹' (x.1.dom (tauCh o s x.1))
      refine condExp_eq_of_condExp_cis_eq_charGaussian (𝓕.le s) hψ_int
        (v := fun x => greenCov (A x) ψ ψ)
        (by
          filter_upwards [hPath_Q] with x hpx
          exact InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg
            ((opening_full_disk o hz_pos).1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H
              (RadGen.isOpen_radialDomain (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn))
            inter_subset_left ψ)
        fun t => ?_
      have hcond := condExp_tiltedField_eq_couplingMean hq hv hDS hEquiv hQ_dir (tauCh o s) hτ_rs hτ_le (t • ψ)
      filter_upwards [hcond, hPath_Q] with x hcx hpx
      have hw_eq : wSafe o x.1 = x.1.W := funext fun u => by
        unfold wSafe; rw [if_pos ⟨⟨hpx.2.2.1, hpx.2.2.2.1⟩, hpx.2.2.2.2.1⟩]
      have htm_eq : timeM o x.1 = o.time x.1 :=
        timeM_eq hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1
      have hck_eq : clockM o x.1 = openingClock o x.1 := funext fun u => by
        unfold clockM openingClock; simp [hw_eq]
      have hdrv_eq : drvM o x.1 = openingChordalDriver o x.1 := by
        funext u; unfold drvM chD openingChordalDriver chordDriver
        simp only [hw_eq, htm_eq, Zp]
        have hZp_eq : ∀ v, Zp (openingEps o) o.pivot (fun r => x.1.W r.toNNReal) v =
            Real.tan ((x.1.W v.toNNReal - θp (o.a.w + o.pivot) (openingEps o) o.pivot (fun r => x.1.W r.toNNReal) v) / 2) := fun v => by
          unfold Zp θp; ring_nf
        simp only [hZp_eq]; rfl
      have hwpath_eq : wpath W x = openingChordalDriver o x.1 := funext fun u => by
        by_cases hu : 0 ≤ u
        · simp only [wpath, W, Real.coe_toNNReal _ hu, hdrv_eq]
        · push_neg at hu
          simp only [wpath, W, Real.toNNReal_of_nonpos hu.le, NNReal.coe_zero, drvM_zero hz_pos]
          have hch := opening_chordal_window hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1
          -- `openingChordalDriver o x.1 u = 0` for `u ≤ 0` since `max 0 (min T (invClock ... u)) = 0`!
          unfold openingChordalDriver chordDriver
          have huc : ContinuousOn (openingClock o x.1) (Icc 0 (o.time x.1 : ℝ)) := fun v hv' =>
            (hasDerivWithinAt_up (hpx.2.2.1.comp continuous_real_toNNReal) hε hεπ (o.time x.1).2 hv').continuousWithinAt
          have hum : StrictMonoOn (openingClock o x.1) (Icc 0 (o.time x.1 : ℝ)) :=
            (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) (hpx.2.2.1.comp continuous_real_toNNReal) hε hεπ hz_pos).mono Icc_subset_Ici_self
          have hinv0 : invClock (openingClock o x.1) (o.time x.1 : ℝ) u = 0 := by simp [invClock, hu]
          rw [hinv0, min_eq_right (o.time x.1).2, max_self, Ap_zero, Cp_zero]; ring
      have hclock_tau : openingClock o x.1 (tauCh o s x.1) = (min s (stopCap o x.1) : ℝ) := by
        have hw' := hpx.2.2.1.comp continuous_real_toNNReal
        have hT' : 0 ≤ (o.time x.1 : ℝ) := (o.time x.1).2
        have huc : ContinuousOn (openingClock o x.1) (Icc 0 (o.time x.1 : ℝ)) := fun v hv' =>
          (hasDerivWithinAt_up hw' hε hεπ hT' hv').continuousWithinAt
        have hum : StrictMonoOn (openingClock o x.1) (Icc 0 (o.time x.1 : ℝ)) :=
          (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw' hε hεπ hz_pos).mono Icc_subset_Ici_self
        have hstop_eq : (stopCap o x.1 : ℝ) = openingClock o x.1 (o.time x.1 : ℝ) := by
          unfold stopCap; rw [hck_eq, htm_eq, Real.coe_toNNReal _ (up_nonneg hw' hε hεπ hz_pos hT')]
        by_cases hle : (s : ℝ) ≤ (stopCap o x.1 : ℝ)
        · have hs_mem : (s : ℝ) ∈ Icc 0 (openingClock o x.1 (o.time x.1 : ℝ)) := ⟨s.2, hstop_eq ▸ hle⟩
          obtain ⟨h1, h2⟩ := invClock_spec hT' huc up_zero hs_mem
          have htau_eq : (tauCh o s x.1 : ℝ) = invClock (openingClock o x.1) (o.time x.1 : ℝ) (s : ℝ) := by
            unfold tauCh; rw [hck_eq, htm_eq, min_eq_right h1.2, max_eq_right h1.1, Real.coe_toNNReal _ h1.1]
          rw [htau_eq, h2, min_eq_left (NNReal.coe_le_coe.1 hle)]
        · push_neg at hle
          have hnot0 : ¬ (s : ℝ) < 0 := not_lt.2 s.2
          have hnotle : ¬ (s : ℝ) ≤ openingClock o x.1 (o.time x.1 : ℝ) := not_le.2 (hstop_eq ▸ hle)
          have htau_eq : (tauCh o s x.1 : ℝ) = (o.time x.1 : ℝ) := by
            unfold tauCh; rw [hck_eq, htm_eq]
            have hinv : invClock (openingClock o x.1) (o.time x.1 : ℝ) (s : ℝ) = (o.time x.1 : ℝ) := by
              simp [invClock, hnot0, hnotle]
            rw [hinv, min_self, max_eq_right hT', Real.coe_toNNReal _ hT']
          rw [htau_eq, ← hstop_eq, min_eq_right (NNReal.coe_le_coe.1 hle.le)]
      have htau_le_x : tauCh o s x.1 ≤ o.time x.1 := htm_eq ▸ tauCh_le_timeM o s x.1
      have hA_eq_D : A x = QuantumZipper.H \ QuantumZipper.fwdHull (wpath W x) (min s (stopCap o x.1)) := by
        ext w; dsimp only [A]; simp only [mem_inter_iff, mem_preimage, mem_diff, hwpath_eq, ← hclock_tau]
        exact ⟨fun ⟨hwH, hwd⟩ => ⟨hwH, ((opening_fwdMap_chart hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1 htau_le_x).1 w hwH).1 hwd⟩,
          fun ⟨hwH, hwd⟩ => ⟨hwH, ((opening_fwdMap_chart hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1 htau_le_x).1 w hwH).2 hwd⟩⟩
      -- `H \ closedBall 0 o.R` is connected, contains `o.z` (`o.z.im > 8 o.R > o.R`, so `‖o.z‖ > o.R` and `o.f o.z = 0`),
      -- and its `o.f`-image is disjoint from `x.1.trace (tauCh o s x.1)` (since `‖o.inv (x.1.tip v)‖ ≤ o.R` for all `v ≤ o.time x.1`!).
      -- Since `x.1.dom u` is the connected component of `0` in `D \ x.1.trace u`, `o.f '' (H \ closedBall 0 o.R) ⊆ x.1.dom u`!
      have hsubA' : Metric.closedBall z δ ⊆ A x := by
        have hconn : IsConnected (QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R) := by
          -- Image of `{r : ℝ | o.R < r} × Ioo 0 π` under `(r, θ) ↦ r * cis θ`!
          have hprod : IsConnected (Ioi o.R ×ˢ Ioo (0 : ℝ) π) :=
            (isPreconnected_Ioi.prod isPreconnected_Ioo).isConnected
              ⟨(o.R + 1, π / 2), by linarith, by constructor <;> linarith [Real.pi_pos]⟩
          have himg : (fun p : ℝ × ℝ => (p.1 : ℂ) * cis p.2) '' (Ioi o.R ×ˢ Ioo (0 : ℝ) π) =
              QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R := by
            ext w; simp only [mem_image, mem_prod, mem_Ioi, mem_Ioo, mem_diff, mem_closedBall_zero_iff, not_le]
            constructor
            · rintro ⟨⟨r, θ⟩, ⟨hr, hθ0, hθπ⟩, rfl⟩
              have hr0 : 0 < r := hR.trans hr
              refine ⟨?_, ?_⟩
              · show 0 < ((r : ℂ) * cis θ).im
                simp only [cis, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
                  Complex.exp_ofReal_mul_I_im]
                exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, norm_cis, mul_one]; exact hr
            · rintro ⟨hwH, hwR⟩
              have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hwH; exact lt_irrefl _ hwH
              refine ⟨(‖w‖, w.arg), ⟨hwR, Complex.arg_pos_iff.2 (Or.inl hwH), ?_⟩, ?_⟩
              · exact lt_of_le_of_ne (Complex.arg_le_pi w) fun h => by
                  have := (Complex.arg_eq_pi_iff.1 h).2; linarith [show 0 < w.im from hwH]
              · unfold cis; exact Complex.norm_mul_exp_arg_mul_I w
          rw [← himg]
          exact hprod.image _ (Continuous.continuousOn (by unfold cis; fun_prop))
        have hdisj : Disjoint (o.f '' (QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R)) (x.1.trace (tauCh o s x.1)) := by
          rw [Set.disjoint_left]
          rintro _ ⟨w, ⟨hwH, hwR⟩, rfl⟩ ⟨v, hv_le, hv_eq⟩
          have hv_ot : v ≤ o.time x.1 := hv_le.trans htau_le_x
          have hnorm_v : ‖o.inv (x.1.tip v)‖ ≤ o.R := by
            rcases hv_ot.eq_or_lt with rfl | hv_lt
            · exact (opening_exit_norm hv hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1).1.le
            · exact (opening_exit_norm hv hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1).2 v hv_lt |>.le
          rw [hv_eq, (opening_mob_maps hR hz).1.1 hwH] at hnorm_v
          exact hwR (mem_closedBall_zero_iff.2 hnorm_v)
        have hsub_diff : o.f '' (QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R) ⊆ D \ x.1.trace (tauCh o s x.1) :=
          subset_diff.2 ⟨fun _ ⟨w, hw, hEq⟩ => hEq ▸ (opening_mob_maps hR hz).2.mapsTo hw.1, hdisj⟩
        have h0_mem : (0 : ℂ) ∈ o.f '' (QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R) :=
          ⟨o.z, ⟨hz_pos, fun h => by
            have h1 : o.z.im ≤ ‖o.z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm o.z)
            have h2 : ‖o.z‖ ≤ o.R := mem_closedBall_zero_iff.1 h
            linarith⟩, by unfold Opening.f; simp⟩
        have hconn_im : IsPreconnected (o.f '' (QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R)) :=
          hconn.isPreconnected.image _ ((opening_mob_maps hR hz).1.2.continuousOn.mono diff_subset)
        have hdom_sub : o.f '' (QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R) ⊆ x.1.dom (tauCh o s x.1) := by
          have hcomp := hconn_im.subset_connectedComponentIn h0_mem hsub_diff
          exact hcomp.trans (by
            -- `x.1.dom u = connectedComponentIn (D \ x.1.trace u) 0` for valid `r`!
            have hgen := hpx.2.1.2 (tauCh o s x.1) (by rw [hpx.1]; exact ENNReal.coe_lt_top)
            exact ((hpx.2.1.2 (tauCh o s x.1) (by rw [hpx.1]; exact ENNReal.coe_lt_top)).2.2.2.2.2).symm.subset)
        intro w hw
        exact ⟨hsubH hw, hdom_sub ⟨w, ⟨hsubH hw, hsubOut hw⟩, rfl⟩⟩
      have hts_sub : tsupport ((t • ψ : HTest) : ℂ → ℝ) ⊆ A x := by
        have h1 : tsupport ((t • ψ : HTest) : ℂ → ℝ) ⊆ tsupport (ψ : ℂ → ℝ) := tsupport_smul_subset_right t (ψ : ℂ → ℝ)
        have h2 : tsupport (ψ : ℂ → ℝ) ⊆ Metric.closedBall z δ :=
          (tsupport_mul_subset_right _ _).trans (tsupport_rbump_subset hδ)
        exact h1.trans (h2.trans hsubA')
      have hce_t := hcx hts_sub
      -- Match `openingChordalHarm` with `meanExt` on `H` and apply `integral_mul_harmBumpH_eq`!
      have hVL_eq : openingShiftVL o x.1 (tauCh o s x.1) =
          fun i => VL i (min s (stopCap o x.1)) x - W (min s (stopCap o x.1)) x := funext fun i => by
        unfold openingShiftVL; rw [← hdrv_eq, hclock_tau]; rfl
      have hVR_eq : openingShiftVR o x.1 (tauCh o s x.1) =
          fun j => VR j (min s (stopCap o x.1)) x - W (min s (stopCap o x.1)) x := funext fun j => by
        unfold openingShiftVR; rw [← hdrv_eq, hclock_tau]; rfl
      have hharm_eq : ∀ ξ ∈ QuantumZipper.H,
          openingChordalHarm o q x.1 (tauCh o s x.1) ξ =
          meanExt q o.word.ρL o.word.ρR (W (min s (stopCap o x.1)) x)
            (fun i => VL i (min s (stopCap o x.1)) x) (fun j => VR j (min s (stopCap o x.1)) x) ξ := by
        obtain ⟨-, -, huniq⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData
          q o.word.ρL o.word.ρR (openingShiftVL o x.1 (tauCh o s x.1)) (openingShiftVR o x.1 (tauCh o s x.1))
        have h1 := openingChordalHarm_spec o q x.1 (tauCh o s x.1)
        have h2 : IsBoundedHarmonicExtension
            (forceBoundaryData q o.word.ρL o.word.ρR (openingShiftVL o x.1 (tauCh o s x.1)) (openingShiftVR o x.1 (tauCh o s x.1)))
            (forceJumpSet (openingShiftVL o x.1 (tauCh o s x.1)) (openingShiftVR o x.1 (tauCh o s x.1)))
            (meanExt q o.word.ρL o.word.ρR (W (min s (stopCap o x.1)) x)
              (fun i => VL i (min s (stopCap o x.1)) x) (fun j => VR j (min s (stopCap o x.1)) x)) := by
          rw [hVL_eq, hVR_eq]
          exact isBoundedHarmonicExtension_meanExt q o.word.ρL o.word.ρR _ _ _
        intro ξ hξ
        exact (huniq _ h1 ξ hξ).trans (huniq _ h2 ξ hξ).symm
      have hint_eq : ∫ w, couplingMean q (openingChordalDriver o x.1) (openingClock o x.1 (tauCh o s x.1))
            (openingChordalHarm o q x.1 (tauCh o s x.1)) w * ((t • ψ : HTest) : ℂ → ℝ) w =
          t * coupProc q o.word.ρL o.word.ρR W VL VR z (min s (stopCap o x.1)) x := by
        have hsmul : ∀ w, couplingMean q (openingChordalDriver o x.1) (openingClock o x.1 (tauCh o s x.1))
              (openingChordalHarm o q x.1 (tauCh o s x.1)) w * ((t • ψ : HTest) : ℂ → ℝ) w =
            t * (coupProc q o.word.ρL o.word.ρR W VL VR w (min s (stopCap o x.1)) x * (ψ : ℂ → ℝ) w) := by
          intro w
          change _ * (t * (ψ : ℂ → ℝ) w) = _
          by_cases hw : w ∈ Metric.closedBall z δ
          · have hwD : w ∈ QuantumZipper.H \ QuantumZipper.fwdHull (wpath W x) (min s (stopCap o x.1)) :=
              hA_eq_D ▸ hsubA' hw
            have hfH : QuantumZipper.fwdMap (wpath W x) (min s (stopCap o x.1)) w ∈ QuantumZipper.H :=
              Ito.im_fwdMap_pos (continuous_wpath hWc x) (min s (stopCap o x.1)).2 hwD ⟨(min s (stopCap o x.1)).2, le_rfl⟩
            have hcm_eq : couplingMean q (openingChordalDriver o x.1) (openingClock o x.1 (tauCh o s x.1))
                (openingChordalHarm o q x.1 (tauCh o s x.1)) w =
                coupProc q o.word.ρL o.word.ρR W VL VR w (min s (stopCap o x.1)) x := by
              unfold couplingMean coupProc
              rw [hclock_tau, ← hwpath_eq, hharm_eq _ hfH]
            rw [hcm_eq]; ring
          · have hψ0 : (ψ : ℂ → ℝ) w = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
              hw ((tsupport_mul_subset_right _ _).trans (tsupport_rbump_subset hδ) hm)
            simp [hψ0]
        simp_rw [hsmul, integral_const_mul]
        congr 1
        -- `w ↦ coupProc ... w (min s (stopCap o x.1)) x` is harmonic on `A x = H \ fwdHull`!
        let D_s : Set ℂ := QuantumZipper.H \ QuantumZipper.fwdHull (wpath W x) (min s (stopCap o x.1))
        have hDs_open : IsOpen D_s := (isHPHull_fwdHull (continuous_wpath hWc x) (min s (stopCap o x.1)).2).isOpen
        have hharm_cp : Harmonic D_s (fun w => coupProc q o.word.ρL o.word.ρR W VL VR w (min s (stopCap o x.1)) x) :=
          InteractingSLE.Sec7.SideHeight.harmonicOnNhd_couplingMean (continuous_wpath hWc x) (min s (stopCap o x.1)).2
            (isBoundedHarmonicExtension_meanExt q o.word.ρL o.word.ρR _ _ _).1
        exact integral_mul_harmBumpH_eq hDs_open hharm_cp hδ hsubH (hA_eq_D ▸ hsubA')
      have hcov_eq : greenCov (A x) (t • ψ) (t • ψ) = t ^ 2 * greenCov (A x) ψ ψ := by
        have hA_op : IsOpen (A x) :=
          (opening_full_disk o hz_pos).1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H
            (RadGen.isOpen_radialDomain (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn)
        have hcov_smul : N2_2Integrand.covVec (A x) ⇑(t • ψ) = t • N2_2Integrand.covVec (A x) ψ := by
          simpa [N2_2Integrand.covL_apply] using (N2_2Integrand.covL hA_op inter_subset_left).map_smul t ψ
        rw [N2_2Integrand.greenCov_eq_inner hA_op inter_subset_left,
          N2_2Integrand.greenCov_eq_inner hA_op inter_subset_left,
          hcov_smul, inner_smul_left, inner_smul_right]
        simp [sq]; ring
      have hsmul_f : (fun y : DiskPair => cis (tiltedField o q b C hz_pos y (t • ψ))) =
          fun y => cis (t * tiltedField o q b C hz_pos y ψ) := funext fun y => by
        rw [map_smul, smul_eq_mul]
      rw [← hsmul_f, hce_t, hint_eq, hcov_eq]
    -- Construct the continuous `𝓕`-martingale modification `Y_z` using rational times!
    have hRat_ae : ∀ᵐ x ∂Q,
        (x.1.life = ⊤ ∧ x.1.valid ∧ Continuous x.1.W ∧ (∀ i, Continuous (x.1.V i)) ∧
          x.1.W 0 = o.a.w ∧ (∀ i : o.a.Idx, x.1.V i.val 0 = o.a.v i)) ∧
        (∀ r : ℚ≥0, condExp (𝓕 (r : ℝ≥0)) Q (fun y => tiltedField o q b C hz_pos y ψ) x =
          coupProc q o.word.ρL o.word.ρR W VL VR z (min (r : ℝ≥0) (stopCap o x.1)) x) := by
      filter_upwards [hPath_Q, ae_all_iff.2 fun r : ℚ≥0 => hce_eq (r : ℝ≥0)] with x hpx hrat
      exact ⟨⟨hpx.1, hpx.2.1, hpx.2.2.1, hpx.2.2.2.1, hpx.2.2.2.2.1, hpx.2.2.2.2.2.1⟩, hrat⟩
    obtain ⟨N, hN_sub, hN_m, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.1 hRat_ae)
    let E_ok : Set DiskPair := Nᶜ
    have hE_ok_m0 : MeasurableSet[𝓕 0] E_ok := by
      have hE_m : MeasurableSet E_ok := hN_m.compl
      have hKnown : Known Q (observed fun x : DiskPair => x.1.record o.a (tauCh o 0 x.1)) E_ok := by
        refine ⟨univ, MeasurableSet.univ, ?_⟩
        rw [MeasureTheory.ae_eq_set]
        have h1 : E_ok \ univ = ∅ := diff_univ _
        have h2 : univ \ E_ok = N := by simp [E_ok]
        rw [h1, h2, measure_empty, hN_null]; exact ⟨rfl, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨hE_m, hKnown⟩
    let Y : ℝ≥0 → DiskPair → ℝ := fun s => E_ok.indicator (fun x =>
      coupProc q o.word.ρL o.word.ρR W VL VR z (min s (stopCap o x.1)) x)
    have hY_cont : ∀ x, Continuous fun s => Y s x := by
      intro x
      by_cases hx : x ∈ E_ok
      · have hpx : x.1.life = ⊤ ∧ x.1.valid ∧ Continuous x.1.W ∧ (∀ i, Continuous (x.1.V i)) ∧
            x.1.W 0 = o.a.w ∧ (∀ i : o.a.Idx, x.1.V i.val 0 = o.a.v i) := by
          by_contra hnot; exact hx (hN_sub fun h => hnot h.1)
        have hEq_fun : (fun s => Y s x) = fun s =>
            coupProc q o.word.ρL o.word.ρR W VL VR z (min s (stopCap o x.1)) x :=
          funext fun s => indicator_of_mem hx _
        rw [hEq_fun]
        -- `z` is never swallowed up to `stopCap o x.1` since `‖z‖ > o.R` while `fwdHull ⊆ closedBall 0 o.R`!
        have hnot_sw : (stopCap o x.1 : WithTop ℝ≥0) < (QuantumZipper.swallowTime (wpath W x) z : WithTop ℝ≥0) := by
          -- Directly from `hsubA'` at `s = stopCap o x.1`: `z ∈ D_{stopCap o x.1} = H \ fwdHull (wpath W x) (stopCap o x.1)`!
          have hzD : z ∈ QuantumZipper.H \ QuantumZipper.fwdHull (wpath W x) (stopCap o x.1) := by
            have hw_eq : wSafe o x.1 = x.1.W := funext fun u => by
              unfold wSafe; rw [if_pos ⟨⟨hpx.2.2.1, hpx.2.2.2.1⟩, hpx.2.2.2.2.1⟩]
            have htm_eq : timeM o x.1 = o.time x.1 := timeM_eq hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1
            have hck_eq : clockM o x.1 = openingClock o x.1 := funext fun u => by unfold clockM openingClock; simp [hw_eq]
            have hdrv_eq : drvM o x.1 = openingChordalDriver o x.1 := by
              funext u; unfold drvM chD openingChordalDriver chordDriver
              simp only [hw_eq, htm_eq, Zp]
              have hZp_eq : ∀ v, Zp (openingEps o) o.pivot (fun r => x.1.W r.toNNReal) v =
                  Real.tan ((x.1.W v.toNNReal - θp (o.a.w + o.pivot) (openingEps o) o.pivot (fun r => x.1.W r.toNNReal) v) / 2) := fun v => by
                unfold Zp θp; ring_nf
              simp only [hZp_eq]; rfl
            have hwpath_eq : wpath W x = openingChordalDriver o x.1 := funext fun u => by
              by_cases hu : 0 ≤ u
              · simp only [wpath, W, Real.coe_toNNReal _ hu, hdrv_eq]
              · push_neg at hu
                simp only [wpath, W, Real.toNNReal_of_nonpos hu.le, NNReal.coe_zero, drvM_zero hz_pos]
                unfold openingChordalDriver chordDriver
                have hinv0 : invClock (openingClock o x.1) (o.time x.1 : ℝ) u = 0 := by simp [invClock, hu]
                rw [hinv0, min_eq_right (o.time x.1).2, max_self, Ap_zero, Cp_zero]; ring
            have hstop_eq : (stopCap o x.1 : ℝ) = openingClock o x.1 (o.time x.1 : ℝ) := by
              unfold stopCap; rw [hck_eq, htm_eq, Real.coe_toNNReal _ (up_nonneg (hpx.2.2.1.comp continuous_real_toNNReal) hε hεπ hz_pos (o.time x.1).2)]
            rw [hwpath_eq, hstop_eq]
            refine ⟨hzH, fun hm => ?_⟩
            have hnotd : o.f z ∉ x.1.dom (o.time x.1) := fun hd =>
              ((opening_fwdMap_chart hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1 le_rfl).1 z hzH).1 hd hm
            -- Connectedness of `H \ closedBall 0 o.R` puts `o.f z ∈ x.1.dom (o.time x.1)`!
            have hconn : IsConnected (QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R) := by
              have hprod : IsConnected (Ioi o.R ×ˢ Ioo (0 : ℝ) π) :=
                (isPreconnected_Ioi.prod isPreconnected_Ioo).isConnected
                  ⟨(o.R + 1, π / 2), by linarith, by constructor <;> linarith [Real.pi_pos]⟩
              have himg : (fun p : ℝ × ℝ => (p.1 : ℂ) * cis p.2) '' (Ioi o.R ×ˢ Ioo (0 : ℝ) π) =
                  QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R := by
                ext w; simp only [mem_image, mem_prod, mem_Ioi, mem_Ioo, mem_diff, mem_closedBall_zero_iff, not_le]
                constructor
                · rintro ⟨⟨r, θ⟩, ⟨hr, hθ0, hθπ⟩, rfl⟩
                  refine ⟨?_, ?_⟩
                  · show 0 < ((r : ℂ) * cis θ).im
                    simp only [cis, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
                    exact mul_pos (hR.trans hr) (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
                  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR.trans hr), norm_cis, mul_one]; exact hr
                · rintro ⟨hwH, hwR⟩
                  refine ⟨(‖w‖, w.arg), ⟨hwR, Complex.arg_pos_iff.2 (Or.inl hwH),
                    lt_of_le_of_ne (Complex.arg_le_pi w) fun h => by
                      have := (Complex.arg_eq_pi_iff.1 h).2; linarith [show 0 < w.im from hwH]⟩,
                    by unfold cis; exact Complex.norm_mul_exp_arg_mul_I w⟩
              rw [← himg]; exact hprod.image _ (Continuous.continuousOn (by unfold cis; fun_prop))
            have hdisj : Disjoint (o.f '' (QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R)) (x.1.trace (o.time x.1)) := by
              rw [Set.disjoint_left]; rintro _ ⟨w, ⟨hwH, hwR⟩, rfl⟩ ⟨v, hv_le, hv_eq⟩
              have hnv : ‖o.inv (x.1.tip v)‖ ≤ o.R := by
                rcases hv_le.eq_or_lt with rfl | hv_lt
                · exact (opening_exit_norm hv hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1).1.le
                · exact (opening_exit_norm hv hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1).2 v hv_lt |>.le
              rw [hv_eq, (opening_mob_maps hR hz).1.1 hwH] at hnv
              exact hwR (mem_closedBall_zero_iff.2 hnv)
            have h0_mem : (0 : ℂ) ∈ o.f '' (QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R) :=
              ⟨o.z, ⟨hz_pos, fun h => by
                have h1 : o.z.im ≤ ‖o.z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm o.z)
                have h2 : ‖o.z‖ ≤ o.R := mem_closedBall_zero_iff.1 h; linarith⟩, by unfold Opening.f; simp⟩
            have hdom_sub := (hconn.isPreconnected.image _ ((opening_mob_maps hR hz).1.2.continuousOn.mono diff_subset)).subset_connectedComponentIn
              h0_mem (subset_diff.2 ⟨fun _ ⟨w, hw, hEq⟩ => hEq ▸ (opening_mob_maps hR hz).2.mapsTo hw.1, hdisj⟩)
            rw [← (hpx.2.1.2 (o.time x.1) (by rw [hpx.1]; exact ENNReal.coe_lt_top)).2.2.2.2.2] at hdom_sub
            exact hnotd (hdom_sub ⟨z, ⟨hzH, fun h => by linarith [mem_closedBall_zero_iff.1 h]⟩, rfl⟩)
          have hnot : ¬ QuantumZipper.swallowTime (wpath W x) z ≤ ENNReal.ofReal (stopCap o x.1 : ℝ) :=
            fun h => hzD.2 ⟨hzH, h⟩
          rwa [not_le, ENNReal.ofReal_coe_nnreal] at hnot
        refine continuous_iff_continuousAt.2 fun s => ?_
        have hlt : ((min s (stopCap o x.1) : ℝ≥0) : WithTop ℝ≥0) < (QuantumZipper.swallowTime (wpath W x) z : WithTop ℝ≥0) :=
          (WithTop.coe_le_coe.2 (min_le_right _ _)).trans_lt hnot_sw
        exact (continuousAt_coupProc hWc hVLc hVRc hordL hordR hzH x hlt).comp
          (continuous_id.min continuous_const).continuousAt
      · have hEq_fun : (fun s => Y s x) = fun _ => 0 := funext fun s => indicator_of_notMem hx _
        rw [hEq_fun]; exact continuous_const
    have hY_adap : StronglyAdapted 𝓕 Y := fun s => by
      rcases eq_or_lt_of_le (zero_le s) with rfl | hs_pos
      · have hEq0 : Y 0 = E_ok.indicator (condExp (𝓕 0) Q (fun y => tiltedField o q b C hz_pos y ψ)) := by
          funext x; by_cases hx : x ∈ E_ok
          · have hok := by by_contra hnot; exact hx (hN_sub hnot)
            simp only [Y, indicator_of_mem hx, ← hok.2 0]; rfl
          · simp [Y, indicator_of_notMem hx]
        rw [hEq0]; exact stronglyMeasurable_condExp.indicator hE_ok_m0
      · -- Approximate `s` from below by rationals `r_k : ℚ≥0`, `r_k ≤ s`, `r_k → s`!
        have hex : ∀ k : ℕ, ∃ r : ℚ≥0, (r : ℝ≥0) ≤ s ∧ (s : ℝ) - 1 / ((k : ℝ) + 1) < (r : ℝ) := fun k => by
          obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn (show max 0 ((s : ℝ) - 1 / ((k : ℝ) + 1)) < (s : ℝ) from
            max_lt (NNReal.coe_pos.2 hs_pos) (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]))
          have hq0 : 0 ≤ q' := by exact_mod_cast (le_max_left 0 _).trans_lt hq1 |>.le
          refine ⟨⟨q', hq0⟩, ?_, (le_max_right 0 _).trans_lt hq1⟩
          exact_mod_cast hq2.le
        choose r hr_le hr_gt using hex
        have hr_lim : Tendsto (fun k => (r k : ℝ≥0)) atTop (𝓝 s) := by
          rw [← NNReal.tendsto_coe]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le
            (by simpa using tendsto_const_nhds.sub ((tendsto_const_div_atTop_nhds_zero_nat 1).comp
              (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)))
            tendsto_const_nhds (fun k => (hr_gt k).le) (fun k => NNReal.coe_le_coe.2 (hr_le k))
        have hY_lim : ∀ x, Tendsto (fun k => E_ok.indicator (condExp (𝓕 (r k : ℝ≥0)) Q (fun y => tiltedField o q b C hz_pos y ψ)) x)
            atTop (𝓝 (Y s x)) := fun x => by
          have h1 := (hY_cont x).tendsto s |>.comp hr_lim
          refine h1.congr fun k => ?_
          by_cases hx : x ∈ E_ok
          · have hok := by by_contra hnot; exact hx (hN_sub hnot)
            simp only [Y, indicator_of_mem hx, ← hok.2 (r k)]
          · simp [Y, indicator_of_notMem hx]
        exact stronglyMeasurable_of_tendsto atTop (fun k =>
          (stronglyMeasurable_condExp.mono (𝓕.mono (hr_le k))).indicator (𝓕.mono (zero_le s) _ hE_ok_m0))
          (tendsto_pi_nhds.2 hY_lim)
    have hY_ae : ∀ s, Y s =ᵐ[Q] condExp (𝓕 s) Q (fun x => tiltedField o q b C hz_pos x ψ) := fun s => by
      filter_upwards [hce_eq s, measure_eq_zero_iff_ae_notMem.1 hN_null] with x hce hnotN
      rw [hce]; exact indicator_of_mem hnotN _
    have hY_mart : Martingale Y 𝓕 Q := by
      refine ⟨hY_adap, fun s t hst => ?_⟩
      have h1 : condExp (𝓕 s) Q (Y t) =ᵐ[Q] condExp (𝓕 s) Q (condExp (𝓕 t) Q (fun x => tiltedField o q b C hz_pos x ψ)) :=
        condExp_congr_ae (hY_ae t)
      exact (h1.trans (condExp_condExp_of_le (𝓕.mono hst) (𝓕.le t))).trans (hY_ae s).symm
    exact ⟨Y, hY_cont, hY_mart, by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN_null] with x hnotN s
      exact indicator_of_mem hnotN _⟩
  exact exists_isSLEEvolutionUpTo_of_far_martingales hq hv 𝓕 o.R hR.le
    (fun x => drvM o x.1) (fun x => stopCap o x.1)
    (fun x => drvM_zero hz_pos x.1) (fun x => continuous_drvM hz_pos x.1)
    hWa hVLa hVRa hT_st hFar_mart

end IGBlueprint.Lib.N24_1
